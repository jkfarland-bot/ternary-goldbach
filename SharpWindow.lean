module

public import ShiftedWeight
public import LocalMellin
public import DensityBound
public import WeilWeightedRH
public import TernaryGoldbach.Explicit.WeilNumC

@[expose] public section


/-! Low-zero estimate for the localized Gaussian window, sharpened for
`x ≤ 2·10^19`.

The existing estimate `localized_low_zeros_lt` uses one density constant for
every zero up to height `2·10^14`, which the range `x ≤ 10^27` needs. When
`x ≤ 2·10^19` the Gaussian factor of the window is already negligible above
height `8·10^9`, where the Weil density is at most `3.52` instead of `5.5`.
The integral against the Weil majorant is split at that height. -/

open MeasureTheory Set
open scoped Interval

namespace GrhGoldbach.SharpWindow
open GrhGoldbach.LocalWindow TernaryGoldbach.Explicit

/-- The numerical Weil majorant at heights up to `8·10^9`. -/
theorem density_le_sharp {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 8e9 + 13) :
    0.24567 / max 1 (0.173*s) ^ 4 + 0.16385 * Real.log (s+13) - 0.23516 +
      (1 / Real.pi) * (1 / (2*(s+13)) + 1 / (16*(s+13)^2)) ≤ 3.52 := by
  have hs0 : 0 < s+13 := by linarith only [hs]
  have hpi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have hmax := le_max_left 1 (0.173*s)
  have hm0 : 0 < max 1 (0.173*s) := zero_lt_one.trans_le hmax
  by_cases hsmall : s ≤ 100
  · have hl : Real.log (s+13) ≤ 5 := by
      apply (Real.log_le_iff_le_exp hs0).2
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith only [h, hsmall]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hmax 4
    norm_num at hpow
    have hp : 0.24567 / max 1 (0.173*s) ^ 4 ≤ (0.24567 : ℝ) := by
      apply (div_le_iff₀ (pow_pos hm0 _)).2
      linarith only [hpow]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 26)
      (show 26 ≤ 2*(s+13) by linarith only [hs])
    have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2704)
      (show 2704 ≤ 16*(s+13)^2 by nlinarith only [hs, sq_nonneg s])
    have hsm := mul_le_mul hpi (add_le_add h1 h2)
      (show 0 ≤ 1/(2*(s+13)) + 1/(16*(s+13)^2) by positivity)
      (show (0:ℝ) ≤ 1/3 by norm_num)
    linarith only [hp, hl, hsm]
  · have hs100 : 100 < s := lt_of_not_ge hsmall
    have hl : Real.log (s+13) ≤ 33 * 0.6931471808 := by
      have h2 : (s+13) ≤ (2:ℝ)^33 := by norm_num; linarith only [ht]
      have h := Real.log_le_log hs0 h2
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, Real.log_two_lt_d9]
    have hbig : (17.3:ℝ) ≤ max 1 (0.173*s) :=
      le_trans (by linarith only [hs100]) (le_max_right 1 (0.173*s))
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17.3) hbig 4
    have hp : 0.24567 / max 1 (0.173*s) ^ 4 ≤ (0.000003 : ℝ) := by
      apply (div_le_iff₀ (pow_pos hm0 _)).2
      nlinarith only [hpow]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 226)
      (show 226 ≤ 2*(s+13) by linarith only [hs100])
    have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 204304)
      (show 204304 ≤ 16*(s+13)^2 by nlinarith only [hs100])
    have hsm := mul_le_mul hpi (add_le_add h1 h2)
      (show 0 ≤ 1/(2*(s+13)) + 1/(16*(s+13)^2) by positivity)
      (show (0:ℝ) ≤ 1/3 by norm_num)
    linarith only [hp, hl, hsm]

private theorem localized_density_sharp {t : ℝ} (ht : |t| ≤ 8e9 + 13) :
    PhiUp 0.173 2 20 13 t / KRB 0.173 2 13 ≤ 3.52 := by
  have hKK : K0 0.173 13 ≤ KRB 0.173 2 13 :=
    KRB_ge (by norm_num) (by norm_num) (by norm_num)
  have h := (PhiUp_div_le (by norm_num) (by norm_num) (by norm_num) kB_pos hKK t).trans
    (PsiB_le_PsiG (by norm_num) p0_le kap1_le kap0_le (abs_nonneg t))
  exact h.trans (by simpa only [PsiG, smallT, sub_eq_add_neg] using
    density_le_sharp (abs_nonneg t) ht)

private theorem localized_density_wide {t : ℝ} (ht : |t| ≤ 2e14 + 13) :
    PhiUp 0.173 2 20 13 t / KRB 0.173 2 13 ≤ 5.5 := by
  have hKK : K0 0.173 13 ≤ KRB 0.173 2 13 :=
    KRB_ge (by norm_num) (by norm_num) (by norm_num)
  have h := (PhiUp_div_le (by norm_num) (by norm_num) (by norm_num) kB_pos hKK t).trans
    (PsiB_le_PsiG (by norm_num) p0_le kap1_le kap0_le (abs_nonneg t))
  exact h.trans (by simpa only [PsiG, smallT, sub_eq_add_neg] using density_le (abs_nonneg t) ht)

private theorem integral_gaussian_derivative' {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ u in a..b, u * Real.exp (-(δ ^ 2 * u ^ 2 / 2)) =
      (Real.exp (-(δ ^ 2 * a ^ 2 / 2)) - Real.exp (-(δ ^ 2 * b ^ 2 / 2))) / δ ^ 2 := by
  have hd : ∀ u ∈ [[a,b]], HasDerivAt (fun u : ℝ => -(Real.exp (-(δ ^ 2 * u ^ 2 / 2)) / δ ^ 2))
      (u * Real.exp (-(δ ^ 2 * u ^ 2 / 2))) u := by
    intro u _
    have h := ((((hasDerivAt_pow 2 u).const_mul (δ ^ 2)).div_const 2).neg.exp.div_const (δ ^ 2)).neg
    change HasDerivAt (fun z : ℝ => -(Real.exp (-(δ^2*z^2/2)) / δ^2))
      (-(Real.exp (-(δ^2*u^2/2)) * -(δ^2*((2:ℕ)*u^(2-1))/2) / δ^2)) u at h
    have he : -(Real.exp (-(δ^2*u^2/2)) * -(δ^2*((2:ℕ)*u^(2-1))/2) / δ^2) =
        u * Real.exp (-(δ^2*u^2/2)) := by
      push_cast <;> norm_num <;> field_simp <;> ring
    rwa [he] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The weight above a height past `1/δ` integrates to at most the Gaussian
value there. -/
theorem integral_weight_tail_le {w δ A Y : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hcut : 2 / w ≤ 1 / δ) (hA : 1 / δ ≤ A) (hAY : A ≤ Y) :
    ∫ t in A..Y, weight w δ t ≤ 2 * Real.exp (-(δ ^ 2 * A ^ 2 / 2)) := by
  have hB0 : 0 < 1 / δ := by positivity
  have hi : ∀ a b : ℝ, IntervalIntegrable (weight w δ) volume a b :=
    (weight_continuous hw δ).intervalIntegrable
  have hpoint : ∀ t ∈ Icc A Y, weight w δ t ≤
      (2 * δ ^ 2) * (t * Real.exp (-(δ ^ 2 * t ^ 2 / 2))) := by
    intro t ht
    have ht0 : 0 < t := hB0.trans_le (hA.trans ht.1)
    have hdt : 1 ≤ δ * t := by
      have := (div_le_iff₀ hδ).1 (show 1 / δ ≤ t from hA.trans ht.1)
      linarith
    have hsq : 1 ≤ (δ * t) ^ 2 := by nlinarith [sq_nonneg (δ*t-1)]
    have hrec : 2 / t ≤ 2 * δ ^ 2 * t := by
      apply (div_le_iff₀ ht0).2
      nlinarith only [hsq]
    unfold weight
    rw [max_eq_left (show 2 / w ≤ t from hcut.trans (hA.trans ht.1))]
    calc _ ≤ Real.exp (-(δ ^ 2 * t ^ 2 / 2)) * (2 * δ ^ 2 * t) :=
            mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
      _ = _ := by ring
  calc ∫ t in A..Y, weight w δ t ≤ ∫ t in A..Y,
            (2 * δ ^ 2) * (t * Real.exp (-(δ ^ 2 * t ^ 2 / 2))) :=
        intervalIntegral.integral_mono_on hAY (hi _ _) (by apply Continuous.intervalIntegrable; fun_prop) hpoint
    _ = 2 * (Real.exp (-(δ ^ 2 * A ^ 2 / 2)) - Real.exp (-(δ ^ 2 * Y ^ 2 / 2))) := by
        rw [intervalIntegral.integral_const_mul, integral_gaussian_derivative' hδ]
        field_simp
    _ ≤ _ := by nlinarith [Real.exp_pos (-(δ ^ 2 * Y ^ 2 / 2))]

private theorem exp_neg_small' {y : ℝ} {n : ℕ} (h : n ≤ y) :
    Real.exp (-y) ≤ 1 / (2:ℝ)^n := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (2:ℝ)^n ≤ (Real.exp 1)^n :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) n
    _ = Real.exp (n:ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.2 h

/-- The Weil-weighted integral, split at height `8·10^9`. -/
theorem split_weil_integral {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hcut : 2 / w ≤ 1 / δ) (hY : 1 / δ ≤ 8e9) (hδY : 5 ≤ δ * 8e9) :
    (∫ t in (-(2e14+13:ℝ))..(2e14+13), weight w δ (max 0 (|t| - 13)) *
        PhiUp 0.173 2 20 13 t) / KRB 0.173 2 13 ≤
      3.52 * (2 * (13 * w + 2 + 2 * Real.log (w / (2 * δ)) + 2 * Real.exp (-(1 / 2)))) +
        5.5 * (4 / 2 ^ 12) := by
  have hK : 0 < KRB 0.173 2 13 :=
    lt_of_lt_of_le (mul_pos (by norm_num) kB_pos) (KRB_ge (by norm_num) (by norm_num) (by norm_num))
  set K := KRB 0.173 2 13
  let G := fun t : ℝ => weight w δ (max 0 (|t| - 13))
  let Φ := PhiUp 0.173 2 20 13
  have hGc : Continuous G :=
    (weight_continuous hw δ).comp (continuous_const.max (continuous_abs.sub continuous_const))
  have hΦc : Continuous Φ := continuous_PhiUp _ _ _ _
  have hG0 : ∀ t, 0 ≤ G t := fun t => weight_nonneg hw δ _
  let F := fun t : ℝ => G t * Φ t / K
  have hFc : Continuous F := (hGc.mul hΦc).div_const _
  have hiF : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have hiG : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => hGc.intervalIntegrable a b
  have hdiv : (∫ t in (-(2e14+13:ℝ))..(2e14+13), G t * Φ t) / K =
      ∫ t in (-(2e14+13:ℝ))..(2e14+13), F t := by
    rw [intervalIntegral.integral_div]
  change (∫ t in (-(2e14+13:ℝ))..(2e14+13), G t * Φ t) / K ≤ _
  rw [hdiv, ← intervalIntegral.integral_add_adjacent_intervals
      (hiF (-(2e14+13)) (-(8e9+13))) (hiF (-(8e9+13)) (2e14+13)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hiF (-(8e9+13)) (8e9+13)) (hiF (8e9+13) (2e14+13))]
  -- the outer pieces use the wide density bound
  have hwide : ∀ t, |t| ≤ 2e14 + 13 → F t ≤ 5.5 * G t := by
    intro t ht
    change G t * Φ t / K ≤ 5.5 * G t
    rw [mul_div_assoc, mul_comm (5.5:ℝ)]
    exact mul_le_mul_of_nonneg_left (localized_density_wide ht) (hG0 t)
  have hnarrow : ∀ t, |t| ≤ 8e9 + 13 → F t ≤ 3.52 * G t := by
    intro t ht
    change G t * Φ t / K ≤ 3.52 * G t
    rw [mul_div_assoc, mul_comm (3.52:ℝ)]
    exact mul_le_mul_of_nonneg_left (localized_density_sharp ht) (hG0 t)
  -- right outer piece
  have hright : ∫ t in (8e9+13:ℝ)..(2e14+13), G t ≤ 2 * Real.exp (-(δ ^ 2 * (8e9:ℝ) ^ 2 / 2)) := by
    have he : (∫ t in (8e9+13:ℝ)..(2e14+13), G t) = ∫ t in (8e9:ℝ)..2e14, weight w δ t := by
      rw [← intervalIntegral.integral_comp_add_right G (a := 8e9) (b := 2e14) 13]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      dsimp [G]
      rw [abs_of_nonneg (by linarith only [ht.1]), add_sub_cancel_right,
        max_eq_right (by linarith only [ht.1])]
    rw [he]
    exact integral_weight_tail_le hw hδ hcut hY (by norm_num)
  have hleft : ∫ t in (-(2e14+13:ℝ))..(-(8e9+13)), G t =
      ∫ t in (8e9+13:ℝ)..(2e14+13), G t := by
    have h := intervalIntegral.integral_comp_neg (a := 8e9+13) (b := 2e14+13) G
    have hG : (fun t => G (-t)) = G := by funext t; dsimp [G]; rw [abs_neg]
    rw [hG] at h
    exact h.symm
  have hgauss : 2 * Real.exp (-(δ ^ 2 * (8e9:ℝ) ^ 2 / 2)) ≤ 2 / 2 ^ 12 := by
    have h : ((12:ℕ):ℝ) ≤ δ ^ 2 * (8e9:ℝ) ^ 2 / 2 := by
      push_cast; nlinarith only [hδY]
    have := exp_neg_small' h
    linarith only [this]
  have hp1 : ∫ t in (-(2e14+13:ℝ))..(-(8e9+13)), F t ≤ 5.5 * (2 / 2 ^ 12) := by
    calc _ ≤ ∫ t in (-(2e14+13:ℝ))..(-(8e9+13)), 5.5 * G t :=
          intervalIntegral.integral_mono_on (by norm_num) (hiF _ _)
            ((continuous_const.mul hGc).intervalIntegrable _ _) (fun t ht => hwide t (abs_le.2
              ⟨ht.1, by linarith only [ht.2]⟩))
      _ = 5.5 * ∫ t in (-(2e14+13:ℝ))..(-(8e9+13)), G t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by rw [hleft]; linarith only [hright, hgauss]
  have hp3 : ∫ t in (8e9+13:ℝ)..(2e14+13), F t ≤ 5.5 * (2 / 2 ^ 12) := by
    calc _ ≤ ∫ t in (8e9+13:ℝ)..(2e14+13), 5.5 * G t :=
          intervalIntegral.integral_mono_on (by norm_num) (hiF _ _)
            ((continuous_const.mul hGc).intervalIntegrable _ _) (fun t ht => hwide t (abs_le.2
              ⟨by linarith only [ht.1], ht.2⟩))
      _ = 5.5 * ∫ t in (8e9+13:ℝ)..(2e14+13), G t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by linarith only [hright, hgauss]
  have hp2 : ∫ t in (-(8e9+13:ℝ))..(8e9+13), F t ≤
      3.52 * (2 * (13 * w + 2 + 2 * Real.log (w / (2 * δ)) + 2 * Real.exp (-(1 / 2)))) := by
    calc _ ≤ ∫ t in (-(8e9+13:ℝ))..(8e9+13), 3.52 * G t :=
          intervalIntegral.integral_mono_on (by norm_num) (hiF _ _)
            ((continuous_const.mul hGc).intervalIntegrable _ _) (fun t ht => hnarrow t (abs_le.2 ht))
      _ = 3.52 * ∫ t in (-(8e9+13:ℝ))..(8e9+13), G t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_weight_integral hw hδ hcut hY) (by norm_num)
  linarith only [hp1, hp2, hp3]

end GrhGoldbach.SharpWindow
