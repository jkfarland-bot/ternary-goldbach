"""Build a target module by calling `lean` directly, module by module, outside lake.

Usage: python3 tools/direct_build.py GoldbachSolution [jobs]

Why: with Lean/Lake 4.35, `lake build` on this repository prints the runtime warning
"`Task.get` called from a `(sync := true)` task" in a loop; lake holds tens of GB of that
log in memory and is killed. Plain `lean` does not. Per-module time and peak memory are
written to $BUILD_LOG_DIR/stats.jsonl. The last few finite-check shards need about 8 GB
each, so use 1 job for them on a 16 GB machine.
"""
import os, re, sys, subprocess, time, json
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT=ROOT+'/.lake/build/lib/lean'
LEAN=os.environ.get('LEAN','lean')
BD=os.environ.get('BUILD_LOG_DIR','/tmp/direct-build')
os.makedirs(BD,exist_ok=True)
LP=subprocess.run(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,capture_output=True,text=True).stdout.strip()
J=int(sys.argv[2]) if len(sys.argv)>2 else 3
target=sys.argv[1]
def src(m):
    rel=m.replace('.','/')+'.lean'
    for d,lib in ((ROOT,'main'),(ROOT+'/CompactGRH/src','grh')):
        p=os.path.join(d,rel)
        if os.path.exists(p): return p,lib
    return None,None
deps={}; libof={}
def imports(p):
    txt=open(p,encoding='utf-8',errors='ignore').read(60000)
    return [a or b for a,b in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)|^\s*import\s+(\S+)',txt,re.M)]
sys.setrecursionlimit(100000)
order=[]
def visit(m):
    if m in deps: return
    p,lib=src(m)
    if p is None: deps[m]=None; return
    deps[m]=[]; libof[m]=(p,lib)
    for x in imports(p):
        visit(x)
        if deps.get(x) is not None: deps[m].append(x)
    order.append(m)
visit(target)
mods=order
def olean(m): return os.path.join(OUT,m.replace('.','/')+'.olean')
def fresh(m):
    o=olean(m)
    if not os.path.exists(o): return False
    t=os.path.getmtime(o)
    if os.path.getmtime(libof[m][0])>t: return False
    return all(os.path.exists(olean(d)) and os.path.getmtime(olean(d))<=t+1 for d in deps[m])
done=set(); stats={}
statf=BD+'/stats.jsonl'
pending=[m for m in mods]
running={}
log=open(BD+'/driver.log','a')
def start(m):
    p,lib=libof[m]
    o=olean(m); os.makedirs(os.path.dirname(o),exist_ok=True)
    args=[LEAN]
    if lib=='grh':
        args+=['--tstack=400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-DmaxHeartbeats=4000000']
    args+=[p,'-o',o,'-i',o[:-6]+'.ilean']
    msg=open(BD+'/msg/'+m+'.txt','wb')
    env=dict(os.environ,LEAN_PATH=LP,LEAN_BACKTRACE='0')
    pr=subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=ROOT,env=env)
    os.set_blocking(pr.stdout.fileno(),False)
    running[pr.pid]=(m,pr,time.time(),msg,0)
os.makedirs(BD+'/msg',exist_ok=True)
failed=set()
while pending or running:
    # drain output
    for pid,(m,pr,t0,msg,n) in list(running.items()):
        try:
            b=pr.stdout.read()
        except Exception: b=None
        if b:
            if n<20000: msg.write(b[:20000-n])
            running[pid]=(m,pr,t0,msg,n+len(b))
    # reap
    try:
        pid,status,ru=os.wait4(-1,os.WNOHANG)
    except ChildProcessError:
        pid=0
    if pid and pid in running:
        m,pr,t0,msg,n=running.pop(pid)
        try:
            b=pr.stdout.read()
            if b and n<20000: msg.write(b[:20000-n])
        except Exception: pass
        msg.close()
        code=os.waitstatus_to_exitcode(status)
        rec=dict(m=m,code=code,sec=round(time.time()-t0,1),maxrss_mb=round(ru.ru_maxrss/1024),outbytes=n)
        open(statf,'a').write(json.dumps(rec)+'\n')
        log.write(json.dumps(rec)+'\n'); log.flush()
        if code==0: done.add(m)
        else: failed.add(m)
    # launch
    progressed=False
    for m in list(pending):
        if len(running)>=J: break
        if any(d in failed for d in deps[m]):
            pending.remove(m); failed.add(m); log.write(json.dumps(dict(m=m,skipped='dep failed'))+'\n'); continue
        if all((d in done) for d in deps[m]):
            pending.remove(m)
            if fresh(m): done.add(m); continue
            start(m); progressed=True
    time.sleep(0.2 if running else 0.01)
log.write(json.dumps(dict(finished=True,done=len(done),failed=sorted(failed)))+'\n'); log.close()
