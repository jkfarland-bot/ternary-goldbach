module

public import FiniteAtHeightTri
public import TriSinGap

@[expose] public section


open Real TernaryGoldbach
namespace GoldbachFinite

/-- RH gives a prime in `(x - 1.798·10^11, x]` for every `x ∈ [10^15, 2·10^19]`: the
`51.4·√x` window of `TriGap` below `1.2·10^19` and the `40.2·√x` window of `TriSinGap`
above it. -/
theorem prime_near_of_rh (rh : RiemannHypothesis) {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    ∃ p : ℕ, p.Prime ∧ x - 179800000000 < p ∧ (p : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  by_cases hs : x ≤ 1.2e19
  · obtain ⟨p, hp, hl, hu⟩ := GrhGoldbach.TriGap.exists_prime_in_sqrt_interval_tri rh hx (by linarith)
    have hroot : √x ≤ 3464101616 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
    exact ⟨p, hp, by nlinarith, hu⟩
  · obtain ⟨p, hp, hl, hu⟩ :=
      GrhGoldbach.TriSinGap.exists_prime_in_sqrt_interval_sin rh (by linarith) hX
    have hroot : √x ≤ 4472135955 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
    exact ⟨p, hp, by nlinarith, hu⟩

/-- Ternary Goldbach up to `2·10^19` from RH and binary Goldbach up to `180456514560`. -/
theorem through_two_e19_sin (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 180456514560) : TernaryGoldbachUpTo (2*10^19) := by
  intro n hn h5 htop
  by_cases hs : n ≤ 10^15+4
  · exact through_quadrillion (fun m he hm1 hm2 => bg m he hm1 (hm2.trans (by norm_num))) n hn h5 hs
  let x : ℝ := n-4
  have hx : (10:ℝ)^15 ≤ x := by
    have h : (10:ℝ)^15 + 4 < n := by exact_mod_cast lt_of_not_ge hs
    dsimp [x]; linarith
  have hX : x ≤ 2e19 := by
    have h : (n:ℝ) ≤ ((2*10^19 : ℕ) : ℝ) := by exact_mod_cast htop
    dsimp [x]; norm_num at h ⊢; linarith
  obtain ⟨p,hp,hl,hu⟩ := prime_near_of_rh rh (show 1e15 ≤ x by norm_num at hx ⊢; exact hx) hX
  have h4 : p+4 ≤ n := by exact_mod_cast (show (p:ℝ)+4 ≤ n by dsimp [x] at hu; linarith)
  have hdiff : n < p+180456514560+2 := by
    exact_mod_cast (show (n:ℝ)<p+180456514560+2 by dsimp [x] at hl; linarith)
  have hop : Odd p := hp.odd_of_ne_two (by
    intro hp2; subst p
    norm_num at hl hx
    linarith)
  have he := Nat.Odd.sub_odd hn hop
  obtain ⟨q,r,hq,hr,h⟩ := bg (n-p) he (by omega) (by obtain ⟨a,ha⟩ := he; omega)
  exact ⟨p,q,r,hp,hq,hr,by omega⟩

#print axioms through_two_e19_sin
end GoldbachFinite
