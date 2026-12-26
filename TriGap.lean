module

public import TriWeil
public import SharpGap

@[expose] public section


/-! A prime in `(x - 51.4·√x, x]` for every `x ∈ [10^15, 2·10^19]` under RH.

The smoothing is the Gaussian-smoothed staircase triangle `tri` of
`TriSmooth`, with base `24.6/√x`, `16384` steps, Gaussian width `0.25/√x`
and margin `4.4·δ`. Its Mellin transform decays like `1/(L|γ|)` on the
critical line (`TriLine`), so the Weil-weighted zero sum (`TriWeil`) costs
about `24.1·√x` against a main term of about `24.6·√x`. -/

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
open GrhGoldbach.LocalAssembly GrhGoldbach.ZeroBudget GrhGoldbach.LocalWindow
  TernaryGoldbach.Explicit GrhGoldbach.TriWindow

namespace GrhGoldbach.TriGap

/-! ### The majorant `triW` -/

theorem triW_nonneg {L C T₁ δ : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (hT : 0 < T₁) (t : ℝ) :
    0 ≤ triW L C T₁ δ t := by
  rw [triW_eq]
  have h1 := firstW_nonneg hL hC t
  have : 0 < max t T₁ := lt_of_lt_of_le hT (le_max_right _ _)
  positivity

theorem triW_continuous {L C T₁ δ : ℝ} (hC : 0 < C) (hT : 0 < T₁) :
    Continuous (triW L C T₁ δ) := by
  have e : triW L C T₁ δ = fun t => firstW L C t +
      2 / max t T₁ * Real.exp (-(δ ^ 2 * (max t T₁) ^ 2 / 2)) := funext fun t => triW_eq _ _ _ _ _
  rw [e]
  refine (continuous_firstW hC).add (Continuous.mul (continuous_const.div
    (continuous_id.max continuous_const) fun u =>
      (lt_of_lt_of_le hT (le_max_right _ _)).ne') (by fun_prop))

theorem triW_antitone {L C T₁ δ : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (hT : 0 < T₁) :
    AntitoneOn (triW L C T₁ δ) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0:ℝ) ≤ s := hs
  simp only [triW_eq]
  apply add_le_add
  · unfold firstW
    apply div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le hC (le_max_left _ _))
    apply max_le_max le_rfl
    have h1 : L * s ≤ L * t := mul_le_mul_of_nonneg_left hst hL
    have h2 : 0 ≤ L * s := mul_nonneg hL hs0
    nlinarith
  · have hm : max s T₁ ≤ max t T₁ := max_le_max hst le_rfl
    have hp : 0 < max s T₁ := lt_of_lt_of_le hT (le_max_right _ _)
    apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hp hm) _ (Real.exp_pos _).le
      (by positivity)
    apply Real.exp_le_exp.2
    have h3 : (max s T₁) ^ 2 ≤ (max t T₁) ^ 2 := pow_le_pow_left₀ hp.le hm 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
    linarith

/-! ### Numerics for the Weil integral -/

private theorem exp_494 : (139:ℝ) ≤ Real.exp 4.94 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4.94) 25
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem log_le_1976 {A : ℝ} (hA0 : 0 < A) (hA : A ≤ 373000000) : Real.log A ≤ 19.76 := by
  rw [Real.log_le_iff_le_exp hA0]
  have e : Real.exp 19.76 = Real.exp 4.94 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h := pow_le_pow_left₀ (by norm_num) exp_494 4
  norm_num at h
  linarith

private theorem exp_9_lower : (100:ℝ) ≤ Real.exp 9 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp_neg_216 : Real.exp (-216) ≤ 1e-48 := by
  have e : Real.exp 216 = Real.exp 9 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
  have h := pow_le_pow_left₀ (by norm_num) exp_9_lower 24
  rw [Real.exp_neg, e]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num at h ⊢
  linarith

theorem exp_small {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.0001) : Real.exp y ≤ 1.001 := by
  refine (Real.exp_bound_div_one_sub_of_interval hy (by linarith only [hy'])).trans ?_
  rw [div_le_iff₀ (by linarith only [hy'])]
  linarith only [hy']

theorem weil_numeric {v : ℝ} (hvlo : 31000000 ≤ v) (hvhi : v ≤ 4472200000) :
    2 * (113 * (24.6 / v) + (24.6 / v) * (0.16385 * ((2.005 / (24.6 / v)) *
          Real.log (2.005 / (24.6 / v)) - 100 * Real.log 100 - (2.005 / (24.6 / v)) + 100) -
          0.2338 * ((2.005 / (24.6 / v)) - 100) +
          0.16385 * 26 * Real.log ((2.005 / (24.6 / v)) / 100)) +
        4.02 / (24.6 / v) * (lgTail 2e14 - lgTail (2.005 / (24.6 / v)))) +
      5.5 * (2 * (2e14 + 13) * (2 / ((1/8) / ((24.6 / v) / (16384:ℕ))) *
        Real.exp (-((0.25 / v) ^ 2 * ((1/8) / ((24.6 / v) / (16384:ℕ))) ^ 2 / 2)))) ≤ 24.11 := by
  have hv0 : 0 < v := by linarith
  set L := 24.6 / v with hLdef
  set A := 2.005 / L with hAdef
  have hL0 : 0 < L := by positivity
  have hLle : L ≤ 0.000000794 := by rw [hLdef, div_le_iff₀ hv0]; linarith
  have hLA : L * A = 2.005 := by rw [hAdef]; field_simp
  have hAv : A = 2.005 * v / 24.6 := by rw [hAdef, hLdef]; field_simp
  have hAlo : 2500000 ≤ A := by rw [hAv, le_div_iff₀ (by norm_num)]; linarith
  have hAhi : A ≤ 373000000 := by rw [hAv, div_le_iff₀ (by norm_num)]; linarith
  have hA0 : 0 < A := by linarith
  set lA := Real.log A with hlA
  have hlA1 : lA ≤ 19.76 := log_le_1976 hA0 hAhi
  have hlA0 : 0 ≤ lA := Real.log_nonneg (by linarith)
  have hl100 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hlq : Real.log (A / 100) ≤ lA := by
    rw [Real.log_div hA0.ne' (by norm_num)]; linarith
  have hLq : L * Real.log (A / 100) ≤ 0.000000794 * 19.76 := by
    have h0 : 0 ≤ Real.log (A / 100) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    exact mul_le_mul hLle (hlq.trans hlA1) h0 (by norm_num)
  have hLl : 0 ≤ L * Real.log 100 := mul_nonneg hL0.le hl100
  have e1 : L * (0.16385 * (A * lA - 100 * Real.log 100 - A + 100) - 0.2338 * (A - 100) +
      0.16385 * 26 * Real.log (A / 100)) =
      0.16385 * ((L * A) * lA) - 16.385 * (L * Real.log 100) - 0.16385 * (L * A) + 16.385 * L -
        0.2338 * (L * A) + 23.38 * L + 0.16385 * 26 * (L * Real.log (A / 100)) := by ring
  rw [e1, hLA]
  -- the tail of the integral
  have hl2 : 0.999 ≤ Real.log 2e14 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2e14 by norm_num)
    norm_num at this ⊢; linarith
  have hT2 : lgTail 2e14 ≤ 0 := by
    unfold lgTail
    have : (0.2338:ℝ) / 2e14 ≤ 0.16385 * (Real.log 2e14 + 1) / 2e14 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    have h3 : 0 ≤ (0.16385:ℝ) * 13 / (2e14) ^ 2 := by norm_num
    linarith
  have hT2' : 4.02 / L * lgTail 2e14 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hT2
  have hCL : 4.02 / L = 4.02 / 2.005 * A := by
    rw [← hLA]; field_simp
  have hAT : A * lgTail A = -(0.16385 * (lA + 1)) + 0.2338 - 0.16385 * 13 / A := by
    unfold lgTail; rw [← hlA]; field_simp
  have hinvA : 0.16385 * 13 / A ≤ 0.16385 * 13 / 2500000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAlo
  have hinvA0 : 0 ≤ 0.16385 * 13 / A := by positivity
  have e2 : 4.02 / L * (lgTail 2e14 - lgTail A) =
      4.02 / L * lgTail 2e14 - 4.02 / 2.005 * (A * lgTail A) := by
    rw [mul_sub, hCL]; ring
  rw [e2, hAT]
  -- the Gaussian remainder
  have hT1 : (1/8) / (L / (16384:ℕ)) = 2048 / L := by push_cast; field_simp; norm_num
  rw [hT1]
  have hTlo : 2500000000 ≤ 2048 / L := by rw [le_div_iff₀ hL0]; nlinarith
  have hexp : (0.25 / v) ^ 2 * (2048 / L) ^ 2 / 2 ≥ 216 := by
    rw [hLdef]; field_simp; norm_num
  have hg : Real.exp (-((0.25 / v) ^ 2 * (2048 / L) ^ 2 / 2)) ≤ 1e-48 :=
    (Real.exp_le_exp.2 (by linarith)).trans exp_neg_216
  have h2T : 2 / (2048 / L) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hgauss : 5.5 * (2 * (2e14 + 13) * (2 / (2048 / L) *
      Real.exp (-((0.25 / v) ^ 2 * (2048 / L) ^ 2 / 2)))) ≤ 5.5 * (2 * (2e14 + 13) * (1 * 1e-48)) := by
    gcongr
  nlinarith [hgauss, hLq, hLl, hT2', hinvA, hinvA0, hlA1, hLle, hL0]

/-! ### The zeros -/

theorem sqrt_range_tri {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    0 < √x ∧ 31000000 ≤ √x ∧ √x ≤ 4472200000 := by
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.le_sqrt_of_sq_le (by linarith only [hx]),
    (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hX])⟩

theorem low_zeros_tri (hRH : RiemannHypothesis) {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19)
    (T : ℝ) :
    ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(4.4 * (0.25 / √x))) (24.6 / √x)
        ((24.6 / √x) / (16384:ℕ)) (0.25 / √x) 16384 u‖ ≤ 24.14 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have hnum := weil_numeric hvlo hvhi
  set v := √x with hv
  set L := 24.6 / v with hLdef
  set δ := 0.25 / v with hδdef
  set T₁ := (1/8) / (L / (16384:ℕ)) with hT₁
  have hL0 : 0 < L := by positivity
  have hLle : L ≤ 0.000000794 := by rw [hLdef, div_le_iff₀ hv0]; linarith
  have hT0 : 0 < T₁ := by rw [hT₁]; positivity
  have hK : 0 < KRB 0.173 2 13 :=
    lt_of_lt_of_le (mul_pos (by norm_num) kB_pos) (KRB_ge (by norm_num) (by norm_num) (by norm_num))
  have hW := weil_weightedH_of_rh (ℓ := 0.173) (by norm_num) (by norm_num) (m := 2) (by norm_num)
    exp_692_lt (H := 5e14) (Y₁ := 2e14) hRH (by norm_num) (R := 13) (by norm_num) (by norm_num)
    (by norm_num) (g := triW L 4.02 T₁ δ) (triW_nonneg hL0.le (by norm_num) hT0)
    (triW_antitone hL0.le (by norm_num) hT0) (triW_continuous (by norm_num) hT0)
    hK (continuous_PhiUp 0.173 2 20 13) (fun t _ => WPhi_le_PhiUp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) t) T
  have hA : 100 ≤ 2.005 / L := by rw [le_div_iff₀ hL0]; linarith
  have hAY : 2.005 / L ≤ 2e14 := by
    rw [div_le_iff₀ hL0, hLdef, ← sub_nonneg]
    have : 2e14 * (24.6 / v) - 2.005 = (2e14 * 24.6 - 2.005 * v) / v := by field_simp
    rw [this]; apply div_nonneg _ hv0.le; linarith
  have hI := tri_weil_integral (C := 4.02) (δ := δ) hL0 (by norm_num) hT0 hA hAY
  set S := (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14)
  have hline : ∀ u ∈ S, u.re = 1/2 := by
    intro u hu
    obtain ⟨hr, him⟩ := Finset.mem_filter.1 hu
    obtain ⟨hz, h0, h1, -⟩ := zerosRectD_zetaF_strip hr
    exact rhBelow_of_full_rh hRH 2e14 u hz h0 h1 him
  have hh : L / (16384:ℕ) ≤ 0.000001 := by
    push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
  have hTT : T₁ * (L / (16384:ℕ)) = 1 / 8 := by
    rw [hT₁]; field_simp
  have ha : -(4.4 * δ) ≤ 0 := by rw [hδdef]; exact neg_nonpos.mpr (by positivity)
  have hF : ∀ u ∈ S, ‖Mtri (-(4.4 * δ)) L (L / (16384:ℕ)) δ 16384 u‖ ≤
      Real.exp (δ ^ 2 / 8) * triW L 4.02 T₁ δ |u.im| := fun u hu =>
    norm_Mtri_line (by norm_num) ha hL0 hh le_rfl hTT (hline u hu)
  have hS : ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mtri (-(4.4 * δ)) L (L / (16384:ℕ)) δ 16384 u‖ ≤
      Real.exp (δ ^ 2 / 8) * ∑ u ∈ S, (multRectD zetaF T u : ℝ) * triW L 4.02 T₁ δ |u.im| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hF u hu) (Nat.cast_nonneg _)
  have hδs : δ ^ 2 / 8 ≤ 0.0001 := by
    have : δ ≤ 0.01 := by rw [hδdef, div_le_iff₀ hv0]; linarith
    have h0 : 0 ≤ δ := by positivity
    nlinarith
  have he := exp_small (by positivity) hδs
  have hsum := hW.trans (hI.trans hnum)
  have hsum0 : 0 ≤ ∑ u ∈ S, (multRectD zetaF T u : ℝ) * triW L 4.02 T₁ δ |u.im| :=
    Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (triW_nonneg hL0.le (by norm_num) hT0 _)
  calc _ ≤ _ := hS
    _ ≤ 1.001 * 24.11 := mul_le_mul he hsum hsum0 (by norm_num)
    _ ≤ 24.14 := by norm_num

theorem norm_Mtri_le_avg (a₀ L h δ : ℝ) (s : ℂ) :
    ‖Mtri a₀ L h δ 16384 s‖ ≤
      (∑ j ∈ range 16384, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ s‖) / 16384 := by
  unfold Mtri
  rw [norm_div]
  have e : ‖((16384:ℕ):ℂ)‖ = 16384 := by simp
  rw [e]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num)

theorem mid_zeros_tri (hRH : RHBelow 5e14) {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) (T : ℝ) :
    ∑ u ∈ ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter (fun u => ¬ |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(4.4 * (0.25 / √x))) (24.6 / √x)
        ((24.6 / √x) / (16384:ℕ)) (0.25 / √x) 16384 u‖ ≤ 0.001 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  set v := √x with hv
  set L := 24.6 / v with hLdef
  set δ := 0.25 / v with hδdef
  set h := L / (16384:ℕ) with hhdef
  set a₀ := -(4.4 * δ) with ha₀
  set S := ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter (fun u => ¬ |u.im| ≤ 2e14)
  have hL0 : 0 ≤ L := by positivity
  have hh0 : 0 ≤ h := by positivity
  have ha0 : a₀ ≤ 0 := by rw [ha₀]; exact neg_nonpos.mpr (by positivity)
  have hdlo : 8e-14 ≤ δ := by rw [hδdef, le_div_iff₀ hv0]; linarith
  have hdhi : δ ≤ 1e-7 := by rw [hδdef, div_le_iff₀ hv0]; linarith
  have hj : ∀ j ∈ range 16384,
      ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖ ≤ 0.001 := by
    intro j _
    have hja : a₀ - j * h ≤ 0 := by
      have : 0 ≤ (j:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0
      linarith
    exact (line_sum_midH hRH (by norm_num) (by norm_num) _ _ δ T).trans
      (mid_le hja (by linarith) hdlo hdhi)
  calc ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mtri a₀ L h δ 16384 u‖
      ≤ ∑ u ∈ S, (multRectD zetaF T u : ℝ) *
          ((∑ j ∈ range 16384, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / 16384) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (norm_Mtri_le_avg _ _ _ _ _) (Nat.cast_nonneg _)
    _ = (∑ j ∈ range 16384, ∑ u ∈ S,
          (multRectD zetaF T u : ℝ) * ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / 16384 := by
        simp_rw [mul_div_assoc']
        rw [← Finset.sum_div]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ (∑ _j ∈ range 16384, (0.001:ℝ)) / 16384 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hj) (by norm_num)
    _ = 0.001 := by simp

theorem line_tri (hRH : RiemannHypothesis) {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) (T : ℝ) :
    √x * ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(4.4 * (0.25 / √x))) (24.6 / √x)
        ((24.6 / √x) / (16384:ℕ)) (0.25 / √x) 16384 u‖ ≤ 24.141 * √x := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => |u.im| ≤ 2e14), mul_add]
  have e : ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter
      (fun u => |u.im| ≤ 2e14) = (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨h.trans (by norm_num), h⟩⟩
  rw [e]
  have h1 := low_zeros_tri hRH hx hX T
  have h2 := mid_zeros_tri (rhBelow_of_full_rh hRH _) hx hX T
  have hv0 := (sqrt_range_tri hx hX).1.le
  have := mul_le_mul_of_nonneg_left h1 hv0
  have := mul_le_mul_of_nonneg_left h2 hv0
  linarith

/-! ### Tail, vertical and main terms -/

theorem tail_tri {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) : ∀ j ∈ range 16384,
    x * TailBH (-(4.4 * (0.25 / √x)) - j * ((24.6 / √x) / (16384:ℕ))) (0.25 / √x) 5e14 ≤ 1 := by
  intro j hj
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have hx0 : 0 < x := by linarith
  set v := √x
  have hj' : (j:ℝ) ≤ 16384 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
  have hjh0 : 0 ≤ (j:ℝ) * ((24.6 / v) / (16384:ℕ)) := by positivity
  have hjh : (j:ℝ) * ((24.6 / v) / (16384:ℕ)) ≤ 24.6 / v := by
    push_cast
    calc (j:ℝ) * (24.6 / v / 16384) ≤ 16384 * (24.6 / v / 16384) :=
          mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = 24.6 / v := by field_simp
  have h1 : 4.4 * (0.25 / v) + 24.6 / v ≤ 1 := by
    rw [show 4.4 * (0.25 / v) + 24.6 / v = 25.7 / v by ring, div_le_iff₀ hv0]; linarith
  have h2 : 0 ≤ 4.4 * (0.25 / v) := by positivity
  have habs : |-(4.4 * (0.25 / v)) - j * ((24.6 / v) / (16384:ℕ))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdlo : 8e-14 ≤ 0.25 / v := by rw [le_div_iff₀ hv0]; linarith
  have hdhi : 0.25 / v ≤ 1e-7 := by rw [div_le_iff₀ hv0]; linarith
  exact high_le habs hdlo hdhi hx0.le (by linarith)

private theorem contour_le : (2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π) ≤ 253.3 := by
  have hl := Real.log_two_gt_d9
  have hpi := Real.pi_gt_d6
  have hs : (2.5066 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith only [hpi])
  have hp : 0 < √(2 * π) := by positivity
  have he : √(2 * π) / (2 * π) = 1 / √(2 * π) := by
    rw [div_eq_div_iff (by positivity) hp.ne', one_mul, Real.mul_self_sqrt (by positivity)]
  have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.5066) hs
  have hl' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 0.6931471803) hl.le
  rw [mul_div_assoc, he]
  calc
    _ ≤ (2/(0.6931471803:ℝ)+4.8)*82.6*(1/2.5066) := by gcongr
    _ ≤ _ := by norm_num

theorem vertical_tri {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    x ^ (-(1/2):ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp ((0.25 / √x) ^ 2 / 8) *
      Etri (-(4.4 * (0.25 / √x))) (24.6 / √x) * (√(2 * π) / (0.25 / √x))) / (2 * π) ≤ 2100 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have h0 : 0 < x := by linarith
  have hs : x ^ (-(1/2):ℝ) = 1 / √x := by rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hs]
  set v := √x
  have small : ∀ c : ℝ, 0 ≤ c → c ≤ 3100 → Real.exp (c / v) ≤ 1.001 := fun c hc hc' =>
    exp_small (by positivity) ((div_le_iff₀ hv0).2 (by linarith))
  have hE : Etri (-(4.4 * (0.25 / v))) (24.6 / v) ≤ 2.002 * 1.001 := by
    unfold Etri
    rw [show -(-(4.4 * (0.25 / v)) / 2) = 0.55 / v by ring,
      show -((-(4.4 * (0.25 / v)) - 24.6 / v) / 2) = 12.85 / v by ring,
      show 24.6 / v / 2 = 12.3 / v by ring]
    have h1 := small 0.55 (by norm_num) (by norm_num)
    have h2 := small 12.85 (by norm_num) (by norm_num)
    have h3 := small 12.3 (by norm_num) (by norm_num)
    calc _ ≤ (1.001 + 1.001) * 1.001 := mul_le_mul (add_le_add h1 h2) h3 (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hδ : Real.exp ((0.25 / v) ^ 2 / 8) ≤ 1.001 := by
    apply exp_small (by positivity)
    have : 0.25 / v ≤ 0.01 := by rw [div_le_iff₀ hv0]; linarith
    have h0 : 0 ≤ 0.25 / v := by positivity
    nlinarith
  have hE0 : 0 ≤ Etri (-(4.4 * (0.25 / v))) (24.6 / v) := by unfold Etri; positivity
  have e : 1 / v * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp ((0.25 / v) ^ 2 / 8) *
      Etri (-(4.4 * (0.25 / v))) (24.6 / v) * (√(2 * π) / (0.25 / v))) / (2 * π) =
      ((2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π)) * 4 *
        (Real.exp ((0.25 / v) ^ 2 / 8) * Etri (-(4.4 * (0.25 / v))) (24.6 / v)) := by
    field_simp; ring
  rw [e]
  have hp : Real.exp ((0.25 / v) ^ 2 / 8) * Etri (-(4.4 * (0.25 / v))) (24.6 / v) ≤
      1.001 * (2.002 * 1.001) := mul_le_mul hδ hE hE0 (by norm_num)
  calc _ ≤ 253.3 * 4 * (1.001 * (2.002 * 1.001)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right contour_le (by norm_num)) hp
          (mul_nonneg (Real.exp_pos _).le hE0) (by norm_num)
    _ ≤ 2100 := by norm_num

theorem main_tri {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    24.599 * √x ≤ mainTri (-(4.4 * (0.25 / √x))) (24.6 / √x) ((24.6 / √x) / (16384:ℕ))
      (0.25 / √x) 16384 * x := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have hxv : x = √x * √x := (Real.mul_self_sqrt (by linarith)).symm
  set v := √x
  set L := 24.6 / v with hLdef
  have hL0 : 0 < L := by positivity
  set c := (1 - 25.7 / v) * (L / (1 + L)) with hcdef
  have hterm : ∀ j ∈ range 16384, c ≤ Real.exp ((0.25 / v) ^ 2 / 2) *
      (Real.exp (-(4.4 * (0.25 / v)) - j * (L / (16384:ℕ))) -
        Real.exp (-(4.4 * (0.25 / v)) - j * (L / (16384:ℕ)) - L)) := by
    intro j hj
    have hj' : (j:ℝ) ≤ 16384 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
    have hjh : (j:ℝ) * (L / (16384:ℕ)) ≤ L := by
      push_cast
      calc (j:ℝ) * (L / 16384) ≤ 16384 * (L / 16384) :=
            mul_le_mul_of_nonneg_right hj' (by positivity)
        _ = L := by field_simp
    set a := -(4.4 * (0.25 / v)) - j * (L / (16384:ℕ)) with hadef
    have ha : 1 - 25.7 / v ≤ Real.exp a := by
      have h1 := Real.add_one_le_exp a
      have h2 : -(25.7 / v) ≤ a := by
        rw [hadef, show 25.7 / v = 4.4 * (0.25 / v) + L by rw [hLdef]; ring]; linarith
      linarith
    have hexpL : Real.exp (-L) ≤ 1 / (1 + L) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp L])
    have e : Real.exp (a - L) = Real.exp a * Real.exp (-L) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hfrac : L / (1 + L) = 1 - 1 / (1 + L) := by field_simp; ring
    have hea := Real.exp_pos a
    have hdiff : Real.exp a * (L / (1 + L)) ≤ Real.exp a - Real.exp (a - L) := by
      rw [e, hfrac]; nlinarith
    have hc1 : c ≤ Real.exp a * (L / (1 + L)) := mul_le_mul_of_nonneg_right ha (by positivity)
    have h1 : 1 ≤ Real.exp ((0.25 / v) ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hd0 : 0 ≤ Real.exp a - Real.exp (a - L) := le_trans (by positivity) hdiff
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold mainTri
  have key : 24.599 * v ≤ c * (v * v) := by
    have e : c * (v * v) = 24.6 * v * (v - 25.7) / (v + 24.6) := by
      rw [hcdef, hLdef]; field_simp
    rw [e, le_div_iff₀ (by linarith)]; nlinarith
  have hc : c ≤ (∑ j ∈ range 16384, Real.exp ((0.25 / v) ^ 2 / 2) *
      (Real.exp (-(4.4 * (0.25 / v)) - j * (L / (16384:ℕ))) -
        Real.exp (-(4.4 * (0.25 / v)) - j * (L / (16384:ℕ)) - L))) / (16384:ℕ) := by
    rw [le_div_iff₀ (by norm_num)]; push_cast at hsum ⊢; linarith
  rw [hxv]
  calc 24.599 * v ≤ c * (v * v) := key
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### Leak outside the window -/

theorem gsm_shift {a b δ u c : ℝ} (hu : 0 < u) :
    gsm (a - c) (b - c) δ u = gsm a b δ (u * Real.exp c) := by
  unfold gsm
  rw [Real.log_mul hu.ne' (Real.exp_pos c).ne', Real.log_exp]
  ring_nf

private theorem exp_967_lower : (15800 : ℝ) ≤ Real.exp 9.67 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9.67) 30
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem leak_tri {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    let f := fun n : ℕ => Λ n * tri (-(4.4 * (0.25 / √x))) (24.6 / √x) ((24.6 / √x) / (16384:ℕ))
      (0.25 / √x) 16384 (n / x)
    (∑' n, f n) - ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(51.4 / √x))⌋₊ ⌊x⌋₊, f n ≤ 0.197 * √x := by
  intro f
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have hx0 : 0 < x := by linarith
  have hxv : x = √x * √x := (Real.mul_self_sqrt hx0.le).symm
  set v := √x
  set L := 24.6 / v with hLdef
  set δ := 0.25 / v with hδdef
  set h := L / (16384:ℕ) with hhdef
  have hL0 : 0 < L := by positivity
  have hδ0 : 0 < δ := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_iff₀ hv0]; linarith
  set W := Finset.Ioc ⌊x * Real.exp (-(51.4 / v))⌋₊ ⌊x⌋₊
  let fj : ℕ → ℕ → ℝ := fun j n =>
    Λ n * gsm (-(4.4 * δ) - j * h) (-(4.4 * δ) - j * h - L) δ (n / x)
  have hf : f = fun n => (∑ j ∈ range 16384, fj j n) / (16384:ℕ) := by
    funext n; simp only [f, fj, tri]; rw [mul_div_assoc', Finset.mul_sum]
  have hsumm : ∀ j ∈ range 16384, Summable (fj j) := fun j _ =>
    summable_gsm hδ0 (by linarith) hx0
  have ht : ∑' n, f n = (∑ j ∈ range 16384, ∑' n, fj j n) / (16384:ℕ) := by
    rw [hf, tsum_div_const, Summable.tsum_finsetSum hsumm]
  have hw : ∑ n ∈ W, f n = (∑ j ∈ range 16384, ∑ n ∈ W, fj j n) / (16384:ℕ) := by
    rw [hf, ← Finset.sum_div, Finset.sum_comm]
  rw [ht, hw, ← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ (by norm_num)]
  have hper : ∀ j ∈ range 16384, (∑' n, fj j n) - ∑ n ∈ W, fj j n ≤ 0.197 * v := by
    intro j hj
    have hj' : (j:ℝ) ≤ 16384 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
    have hjh0 : 0 ≤ (j:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0
    have hjh : (j:ℝ) * h ≤ L := by
      rw [hhdef]; push_cast
      calc (j:ℝ) * (L / 16384) ≤ 16384 * (L / 16384) :=
            mul_le_mul_of_nonneg_right hj' (by positivity)
        _ = L := by field_simp
    set xj := x * Real.exp (-(j * h)) with hxjdef
    have hxj0 : 0 < xj := by positivity
    have hxj : xj ≤ x :=
      mul_le_of_le_one_right hx0.le (Real.exp_le_one_iff.2 (by linarith))
    set g := fun n : ℕ => Λ n * gsm (-(4.4 * δ)) (-(4.4 * δ) - L) δ (n / xj) with hgdef
    have hfg : fj j = g := by
      funext n
      simp only [fj, g]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hu : (0:ℝ) < n / x := by positivity
        rw [show -(4.4 * δ) - j * h - L = (-(4.4 * δ) - L) - j * h by ring, gsm_shift hu]
        congr 2
        rw [hxjdef, Real.exp_neg]; field_simp
    rw [hfg]
    have hg0 : ∀ n, 0 ≤ g n := fun n =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (gsm_nonneg hδ0 (by linarith) _)
    set l := xj * Real.exp (-(4.4 * δ) - L - 4.4 * δ) with hldef
    have hlx : x * Real.exp (-(51.4 / v)) ≤ l := by
      rw [hldef, hxjdef, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hx0.le
      apply Real.exp_le_exp.2
      have e : 51.4 / v = 2 * L + 8.8 * δ := by rw [hLdef, hδdef]; ring
      rw [e]; linarith
    have hsub : Finset.Ioc ⌊l⌋₊ ⌊xj⌋₊ ⊆ W :=
      Finset.Ioc_subset_Ioc (Nat.floor_mono hlx) (Nat.floor_mono hxj)
    have h1 : (∑' n, g n) - ∑ n ∈ W, g n ≤ (∑' n, g n) - ∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊xj⌋₊, g n :=
      sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hg0 n) _
    have h2 := GrhGoldbach.LocalLeak.diff_sum_le_exterior (f := g) (by simp [g]) hg0
      (l := l) (u := xj) (by positivity) hxj0.le
    have hlog : Real.log xj ≤ 63 := by
      have hl := Real.log_le_log hxj0 (show xj ≤ 10 ^ 27 by linarith)
      rw [Real.log_pow, Real.log_ten_eq] at hl
      norm_num only [Nat.cast_ofNat] at hl
      linarith only [hl, Real.log_two_lt_d9, Real.log_five_lt_d9]
    have h3 := GrhGoldbach.LocalLeak.gaussian_leak_tsum (x := xj) (w := L) (δ := δ) (K := 4.4)
      hxj0 hlog hL0.le hδ0 (by linarith)
    have hex : 2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2 ≤ -9.67 := by
      have : δ ≤ 0.0000001 := by rw [hδdef, div_le_iff₀ hv0]; linarith
      nlinarith
    have hfactor : Real.exp (2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2) ≤ 1 / 15800 := by
      refine (Real.exp_le_exp.mpr hex).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) exp_967_lower
    have hxL : xj * L ≤ 24.6 * v := by
      calc xj * L ≤ x * L := mul_le_mul_of_nonneg_right hxj hL0.le
        _ = 24.6 * v := by rw [hxv, hLdef]; field_simp
    have h4 : 126 * (xj * L + 1) * Real.exp (2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2) ≤ 0.197 * v := by
      calc _ ≤ 126 * (24.6 * v + 1) * (1 / 15800) :=
            mul_le_mul (by linarith) hfactor (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    exact h1.trans (h2.trans (h3.trans h4))
  calc _ ≤ ∑ _j ∈ range 16384, 0.197 * v := Finset.sum_le_sum hper
    _ = 0.197 * v * (16384:ℕ) := by simp [mul_comm]

/-! ### Prime extraction -/

theorem nonprime_mass_tri {x : ℝ} (hlo : 10^15 ≤ x) (hhi : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1) :
    ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(51.4 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      Λ n * w n ≤ 362880 := by
  have hbig := GrhGoldbach.LocalPowers.gaussian_nonprime_mass_le hlo hhi (fun _ => 1)
    (fun _ => le_rfl)
  simp only [mul_one] at hbig
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hlo
  have hv : 0 < √x := Real.sqrt_pos.2 hx
  have hA : ⌊x * Real.exp (-(126.2 / √x))⌋₊ ≤ ⌊x * Real.exp (-(51.4 / √x))⌋₊ := by
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply Real.exp_le_exp.2
    apply neg_le_neg
    exact div_le_div_of_nonneg_right (by norm_num) hv.le
  calc _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(51.4 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        Λ n :=
        sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(126.2 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Finset.Ioc_subset_Ioc_left hA))
          fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := hbig

theorem prime_of_inner_mass_tri {x : ℝ} (hx : 10^15 ≤ x) (hX : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1)
    (hm : 362880 <
      ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(51.4 / √x))⌋₊ ⌊x⌋₊, Λ n * w n) :
    ∃ p : ℕ, p.Prime ∧ x - 51.4 * √x < p ∧ (p : ℝ) ≤ x := by
  have h0 : 0 < x := by linarith only [hx]
  have hv := Real.sqrt_pos.2 h0
  let A := ⌊x * Real.exp (-(51.4 / √x))⌋₊
  let B := ⌊x⌋₊
  have hnon := nonprime_mass_tri hx hX w hw
  have hex : ∃ p ∈ Finset.Ioc A B, Nat.Prime p := by
    by_contra! h
    have heq : (Finset.Ioc A B).filter (fun n => ¬ n.Prime) = Finset.Ioc A B :=
      Finset.filter_true_of_mem h
    change ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬n.Prime), Λ n * w n ≤ _ at hnon
    rw [heq] at hnon
    exact (not_lt_of_ge hnon) hm
  obtain ⟨p, hpm, hpp⟩ := hex
  obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hpm
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(51.4 / √x))) h0.le
  have hre : x * (-(51.4 / √x) + 1) = x - 51.4 * √x := by
    field_simp [hv.ne']
    nlinarith only [Real.sq_sqrt h0.le]
  rw [hre] at hl
  have ha' : x * Real.exp (-(51.4 / √x)) < p := (Nat.floor_lt (by positivity)).mp ha
  exact ⟨p, hpp, hl.trans_lt ha', (Nat.le_floor_iff h0.le).mp hb⟩

/-- Every `x ∈ [10^15, 2·10^19]` has a prime in `(x - 51.4·√x, x]` under RH. -/
theorem exists_prime_in_sqrt_interval_tri (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    ∃ p : ℕ, p.Prime ∧ x - 51.4 * √x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_tri hx hX
  have hδ0 : 0 < 0.25 / √x := by positivity
  have hL0 : 0 < 24.6 / √x := by positivity
  have ha : -(4.4 * (0.25 / √x)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hres := tsum_tri_err (N := 16384) (H := 5e14) (by norm_num) (rhBelow_of_full_rh hRH _)
    hδ0 hL0 ha (by linarith) (line_tri hRH hx hX) (tail_tri hx hX) zero_le_one
  have hleft := (abs_le.1 hres).1
  have hvert := vertical_tri hx hX
  have hmain := main_tri hx hX
  have hleak := leak_tri hx hX
  dsimp only at hleak
  have hx' : 10^15 ≤ x := by norm_num at hx ⊢; exact hx
  have hX' : x ≤ 10^27 := by norm_num at hX ⊢; linarith
  apply prime_of_inner_mass_tri hx' hX'
    (fun n => tri (-(4.4 * (0.25 / √x))) (24.6 / √x) ((24.6 / √x) / (16384:ℕ)) (0.25 / √x) 16384 (n / x))
    (fun n => tri_le_one (by norm_num) hδ0 hL0.le _)
  linarith

#print axioms exists_prime_in_sqrt_interval_tri

end GrhGoldbach.TriGap
