module

public import TriSin
public import TriWeil
public import WeilWeightedGen

@[expose] public section

/-! The zero sum for the staircase triangle with its `sin²` profile kept:
the zeros are weighted by the window majorant `Gs`, which is not antitone. -/

open Complex Finset MeasureTheory Set
open scoped Real Interval
open TernaryGoldbach.Explicit

namespace GrhGoldbach.TriWindow

/-- Numerator of the window majorant. -/
noncomputable def Ps (L t : ℝ) : ℝ := 1.00082 * (2 * |Real.sin (|t| * L / 2)| + 13.5 * L) ^ 2
/-- Denominator of the window majorant. -/
noncomputable def Qs (L t : ℝ) : ℝ := (L * max 0 (|t| - 13)) ^ 2
/-- The window majorant `L · min(1, Ps/Qs)`. -/
noncomputable def Gs (L t : ℝ) : ℝ := L * Ps L t / max (Ps L t) (Qs L t)

theorem Ps_pos {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 < Ps L t := by
  unfold Ps; have : 0 < 2 * |Real.sin (|t| * L / 2)| + 13.5 * L := by positivity
  positivity

theorem continuous_Ps (L : ℝ) : Continuous (Ps L) := by unfold Ps; fun_prop
theorem continuous_Qs (L : ℝ) : Continuous (Qs L) := by unfold Qs; fun_prop

theorem continuous_Gs {L : ℝ} (hL : 0 < L) : Continuous (Gs L) := by
  unfold Gs
  exact (continuous_const.mul (continuous_Ps L)).div ((continuous_Ps L).max (continuous_Qs L))
    fun t => (lt_of_lt_of_le (Ps_pos hL t) (le_max_left _ _)).ne'

theorem Gs_nonneg {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 ≤ Gs L t := by
  unfold Gs
  have := Ps_pos hL t
  have : 0 < max (Ps L t) (Qs L t) := lt_of_lt_of_le this (le_max_left _ _)
  positivity

theorem Gs_le {L : ℝ} (hL : 0 < L) (t : ℝ) : Gs L t ≤ L := by
  unfold Gs
  have hP := Ps_pos hL t
  rw [div_le_iff₀ (lt_of_lt_of_le hP (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le

theorem Gs_le_ratio {L : ℝ} (hL : 0 < L) {t : ℝ} (hQ : 0 < Qs L t) : Gs L t ≤ L * Ps L t / Qs L t := by
  unfold Gs
  exact div_le_div_of_nonneg_left (by have := Ps_pos hL t; positivity) hQ (le_max_right _ _)

theorem Gs_even (L t : ℝ) : Gs L (-t) = Gs L t := by simp [Gs, Ps, Qs, abs_neg]

/-- The zero weight, a function of `|γ|`. -/
noncomputable def gs (L s : ℝ) : ℝ :=
  if s = 0 then L else min L (1.00082 * (2 * |Real.sin (s * L / 2)| + L / 2) ^ 2 / (L * s ^ 2))

theorem abs_sin_abs (x L : ℝ) : |Real.sin (|x| * L / 2)| = |Real.sin (x * L / 2)| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, show -x * L / 2 = -(x * L / 2) by ring, Real.sin_neg, abs_neg]

/-- The window property of `Gs`. -/
theorem gs_le_Gs {L : ℝ} (hL : 0 < L) (γ t : ℝ) (ht : |t - γ| ≤ 13) : gs L |γ| ≤ Gs L t := by
  unfold gs
  split_ifs with h0
  · -- `γ = 0`, so `|t| ≤ 13` and `Gs = L`
    have hγ : γ = 0 := abs_eq_zero.1 h0
    have ht13 : |t| ≤ 13 := by rw [hγ, sub_zero] at ht; exact ht
    have hQ : Qs L t = 0 := by unfold Qs; rw [max_eq_left (by linarith)]; ring
    unfold Gs; rw [hQ, max_eq_left (Ps_pos hL t).le, mul_div_assoc, div_self (Ps_pos hL t).ne',
      mul_one]
  · rcases le_or_gt (Qs L t) (Ps L t) with hle | hlt
    · have : Gs L t = L := by
        unfold Gs; rw [max_eq_left hle, mul_div_assoc, div_self (Ps_pos hL t).ne', mul_one]
      rw [this]; exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have hQ0 : 0 < Qs L t := lt_of_le_of_lt (Ps_pos hL t).le hlt
      have hGeq : Gs L t = L * Ps L t / Qs L t := by unfold Gs; rw [max_eq_right hlt.le]
      rw [hGeq]
      have hm : 0 < max 0 (|t| - 13) := by
        by_contra hc; push Not at hc
        have : max 0 (|t| - 13) = 0 := le_antisymm hc (le_max_left _ _)
        unfold Qs at hQ0; rw [this, mul_zero] at hQ0; norm_num at hQ0
      have htm : max 0 (|t| - 13) = |t| - 13 := max_eq_right (le_of_lt (by
        rcases le_total (|t| - 13) 0 with h | h
        · rw [max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
        · rw [max_eq_right h] at hm; exact hm))
      have hγpos : 0 < |γ| := abs_pos.2 (fun h => h0 (by rw [h, abs_zero]))
      have hγt : |t| - 13 ≤ |γ| := by
        have := abs_sub_abs_le_abs_sub t γ; linarith
      have hsin : |Real.sin (|γ| * L / 2)| ≤ |Real.sin (|t| * L / 2)| + 6.5 * L := by
        have h1 := Real.abs_sin_sub_sin_le (|γ| * L / 2) (|t| * L / 2)
        have h2 : |(|γ| * L / 2) - (|t| * L / 2)| ≤ 6.5 * L := by
          rw [show |γ| * L / 2 - |t| * L / 2 = (|γ| - |t|) * (L / 2) by ring, abs_mul,
            abs_of_pos (by positivity : (0:ℝ) < L / 2)]
          have : |(|γ| - |t|)| ≤ 13 := by
            have := abs_abs_sub_abs_le_abs_sub γ t
            rw [abs_sub_comm] at ht; linarith
          nlinarith
        have := abs_sub_abs_le_abs_sub (Real.sin (|γ| * L / 2)) (Real.sin (|t| * L / 2))
        linarith
      have hnum : (2 * |Real.sin (|γ| * L / 2)| + L / 2) ^ 2 ≤
          (2 * |Real.sin (|t| * L / 2)| + 13.5 * L) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); linarith
      have hden : (L * max 0 (|t| - 13)) ^ 2 ≤ L * (L * |γ| ^ 2) := by
        rw [htm, mul_pow]
        have : (|t| - 13) ^ 2 ≤ |γ| ^ 2 := pow_le_pow_left₀ (by linarith) hγt 2
        nlinarith
      unfold Ps Qs
      rw [div_le_div_iff₀ (by positivity) (by unfold Qs at hQ0; exact hQ0)]
      calc 1.00082 * (2 * |Real.sin (|γ| * L / 2)| + L / 2) ^ 2 * (L * max 0 (|t| - 13)) ^ 2
          ≤ 1.00082 * (2 * |Real.sin (|t| * L / 2)| + 13.5 * L) ^ 2 * (L * (L * |γ| ^ 2)) := by
            gcongr
        _ = L * (1.00082 * (2 * |Real.sin (|t| * L / 2)| + 13.5 * L) ^ 2) * (L * |γ| ^ 2) := by
            ring

/-- On the critical line the transform is at most `e^{δ²/8} L`. -/
theorem norm_Mtri_le_L {a₀ L δ : ℝ} {N : ℕ} (ha : a₀ ≤ 0) (hL : 0 < L) (hN : 0 < N)
    {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Mtri a₀ L (L / N) δ N s‖ ≤ Real.exp (δ ^ 2 / 8) * L := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [Mtri_factor, norm_mul, norm_mul, TernaryGoldbach.Explicit.norm_cexp_gauss, hs]
  have hg : Real.exp (δ ^ 2 * ((1/2:ℝ) ^ 2 - s.im ^ 2) / 2) ≤ Real.exp (δ ^ 2 / 8) := by
    apply Real.exp_le_exp.2; have := sq_nonneg (δ * s.im); nlinarith
  have hI := norm_win_le_width hL.le ha hs
  have hD := norm_dk_le_one (div_pos hL hN').le (by rw [hs]; norm_num : (0:ℝ) ≤ s.re) (N := N)
  calc _ ≤ Real.exp (δ ^ 2 / 8) * L * 1 := by gcongr
    _ = _ := mul_one _

/-- The weight bound for one zero. -/
theorem norm_Mtri_le_gs {a₀ L δ : ℝ} {N : ℕ} (hN : 0 < N) (ha : a₀ ≤ 0) (hL : 0 < L)
    (hh : L / N ≤ 0.000001) {s : ℂ} (hs : s.re = 1 / 2) (hT : |s.im| * (L / N) ≤ 0.07) :
    ‖Mtri a₀ L (L / N) δ N s‖ ≤ Real.exp (δ ^ 2 / 8) * gs L |s.im| := by
  unfold gs
  split_ifs with h0
  · exact norm_Mtri_le_L ha hL hN hs
  · have him : s.im ≠ 0 := fun h => h0 (by rw [h, abs_zero])
    rw [abs_sin_abs, sq_abs]
    have h1 := norm_Mtri_le_L ha hL hN hs (δ := δ)
    have h2 := norm_Mtri_sin hN ha hL hh hs him hT (δ := δ)
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    exact le_min h1 h2

/-- The zero sum below `2·10¹⁴`, as a weighted integral of `Gs`. -/
theorem sin_zero_sum (hRH : RiemannHypothesis) {a₀ L δ : ℝ} {N : ℕ} (hN : 0 < N) (ha : a₀ ≤ 0)
    (hL : 0 < L) (hh : L / N ≤ 0.000001) (hT : 2e14 * (L / N) ≤ 0.07) (T : ℝ) :
    ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14),
        (multRectD zetaF T u : ℝ) * ‖Mtri a₀ L (L / N) δ N u‖ ≤
      Real.exp (δ ^ 2 / 8) * (2 * ∫ t in (0:ℝ)..(2e14 + 13), Gs L t * dens t) := by
  have hK : 0 < KRB 0.173 2 13 :=
    lt_of_lt_of_le (mul_pos (by norm_num) kB_pos) (KRB_ge (by norm_num) (by norm_num) (by norm_num))
  set S := (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14)
  have hW := weil_weightedH_gen_of_rh (ℓ := 0.173) (by norm_num) (by norm_num) (m := 2)
    (by norm_num) exp_692_lt (H := 5e14) (Y₁ := 2e14) hRH (by norm_num) (R := 13) (by norm_num)
    (by norm_num) (by norm_num) (g := gs L) (G := Gs L) (Gs_nonneg hL) (continuous_Gs hL)
    (fun γ t _ ht => gs_le_Gs hL γ t ht) hK (continuous_PhiUp 0.173 2 20 13)
    (fun t _ => WPhi_le_PhiUp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t) T
  have hline : ∀ u ∈ S, u.re = 1/2 := by
    intro u hu
    obtain ⟨hr, him⟩ := Finset.mem_filter.1 hu
    obtain ⟨hz, h0, h1, -⟩ := zerosRectD_zetaF_strip hr
    exact rhBelow_of_full_rh hRH 2e14 u hz h0 h1 him
  have hF : ∀ u ∈ S, ‖Mtri a₀ L (L / N) δ N u‖ ≤ Real.exp (δ ^ 2 / 8) * gs L |u.im| := by
    intro u hu
    have him := (Finset.mem_filter.1 hu).2
    have hT' : |u.im| * (L / N) ≤ 0.07 :=
      le_trans (mul_le_mul_of_nonneg_right him (by positivity)) hT
    exact norm_Mtri_le_gs hN ha hL hh (hline u hu) hT'
  have hS : ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mtri a₀ L (L / N) δ N u‖ ≤
      Real.exp (δ ^ 2 / 8) * ∑ u ∈ S, (multRectD zetaF T u : ℝ) * gs L |u.im| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hF u hu) (Nat.cast_nonneg _)
  refine hS.trans (mul_le_mul_of_nonneg_left (hW.trans ?_) (Real.exp_pos _).le)
  -- `Φ / K ≤ dens`, then fold the even integrand
  set Φ := PhiUp 0.173 2 20 13
  set K := KRB 0.173 2 13
  have hEc : Continuous fun t => Gs L |t| * dens |t| :=
    ((continuous_Gs hL).comp continuous_abs).mul continuous_dens_abs
  have h1 : (∫ t in (-(2e14 + 13:ℝ))..(2e14 + 13), Gs L t * Φ t) / K ≤
      ∫ t in (-(2e14 + 13:ℝ))..(2e14 + 13), Gs L |t| * dens |t| := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((((continuous_Gs hL).mul (continuous_PhiUp 0.173 2 20 13)).div_const _).intervalIntegrable _ _)
      (hEc.intervalIntegrable _ _) fun t ht => ?_
    have hGabs : Gs L |t| = Gs L t := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Gs_even]
    rw [mul_div_assoc, hGabs]
    exact mul_le_mul_of_nonneg_left (phi_div_le_dens t (abs_le.2 ⟨ht.1, ht.2⟩)) (Gs_nonneg hL _)
  refine h1.trans (le_of_eq ?_)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => Gs L |t| * dens |t|) volume a b :=
    fun a b => hEc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
  have e1 : ∫ t in (-(2e14 + 13:ℝ))..0, Gs L |t| * dens |t| =
      ∫ t in (0:ℝ)..(2e14 + 13), Gs L |t| * dens |t| := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 2e14 + 13)
      (fun t => Gs L |t| * dens |t|)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have e2 : ∫ t in (0:ℝ)..(2e14 + 13), Gs L |t| * dens |t| =
      ∫ t in (0:ℝ)..(2e14 + 13), Gs L t * dens t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1]
  rw [e1, e2]; ring

#print axioms sin_zero_sum

end GrhGoldbach.TriWindow
