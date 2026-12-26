module

public import TriSinWeil

@[expose] public section

/-! Pointwise majorants for `Gs · dens`, used to bound the zero integral cell by cell. -/

open MeasureTheory Set
open scoped Real Interval

namespace GrhGoldbach.TriWindow

theorem lg_mono {s t : ℝ} (hs : 100 ≤ s) (hst : s ≤ t) : lg s ≤ lg t := by
  unfold lg
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hlog : 1 - s / t ≤ Real.log t - Real.log s := by
    rw [← Real.log_div ht0.ne' hs0.ne']
    have := Real.one_sub_inv_le_log_of_pos (show 0 < t / s by positivity)
    rwa [inv_div] at this
  have e1 : 1 - s / t = (t - s) / t := by field_simp
  have e2 : 26 / t - 26 / s = -(26 * (t - s) / (s * t)) := by field_simp; ring
  have key : 26 * (t - s) / (s * t) ≤ (t - s) / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    have h3 : 0 ≤ (t - s) * t := by have : 0 ≤ t - s := by linarith
                                    positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (26:ℝ) ≤ s by linarith) h3]
  have : 0.16385 * 26 / t - 0.16385 * 26 / s = 0.16385 * (26 / t - 26 / s) := by ring
  nlinarith

theorem lg_nonneg' {u : ℝ} (hu : 100 ≤ u) : 0 ≤ lg u := lg_nonneg hu

theorem dens_le_lg {t : ℝ} (ht : 113 ≤ t) : dens t ≤ lg t :=
  (dens_le_log ht).trans (le_of_eq_of_le rfl (lg_mono (by linarith) (by linarith)))

theorem dens_le_crude {s : ℝ} (hs : 0 ≤ s) : dens s ≤ 0.3 + 0.16385 * Real.log (s + 13) := by
  unfold dens
  have hm := le_max_left 1 (0.173 * s)
  have hm0 : 0 < max 1 (0.173 * s) := zero_lt_one.trans_le hm
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hm 4
  norm_num at hpow
  have hp : 0.24567 / max 1 (0.173 * s) ^ 4 ≤ (0.24567 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hm0 _)).2; linarith
  have hpi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 26) (show 26 ≤ 2 * (s + 13) by linarith)
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2704)
    (show 2704 ≤ 16 * (s + 13) ^ 2 by nlinarith)
  have hsm := mul_le_mul hpi (add_le_add h1 h2) (by positivity) (show (0:ℝ) ≤ 1/3 by norm_num)
  linarith

theorem dens_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ dens s := by
  unfold dens
  have hl : (2.5:ℝ) ≤ Real.log (s + 13) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have h5 : Real.exp 5 ≤ 169 := by
      have e : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have : Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
      linarith
    have h25 : Real.exp 2.5 ≤ 13 := by
      have e : Real.exp 2.5 ^ 2 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos 2.5]
    linarith
  have hm0 : 0 < max 1 (0.173 * s) := zero_lt_one.trans_le (le_max_left _ _)
  have : 0 ≤ 0.24567 / max 1 (0.173 * s) ^ 4 := by positivity
  have : 0 ≤ (1 / Real.pi) * (1 / (2 * (s + 13)) + 1 / (16 * (s + 13) ^ 2)) := by
    have := Real.pi_pos; have : 0 < s + 13 := by linarith
    positivity
  linarith

/-- The cell majorant of `Gs · dens` above `T0`. -/
noncomputable def Hs (L t : ℝ) : ℝ :=
  1.0013 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lg t / (L * t ^ 2)

theorem Gs_dens_le_Hs {L t : ℝ} (hL : 0 < L) (hL' : L ≤ 0.00000001) (ht : 100000 ≤ t) :
    Gs L t * dens t ≤ Hs L t := by
  have ht0 : 0 < t := by linarith
  have habs : |t| = t := abs_of_pos ht0
  have hQ : Qs L t = (L * (t - 13)) ^ 2 := by
    unfold Qs; rw [habs, max_eq_right (by linarith)]
  have ht13 : 0 < t - 13 := by linarith
  have hQ0 : 0 < Qs L t := by rw [hQ]; positivity
  have hG := Gs_le_ratio hL hQ0
  have hd := dens_le_lg (show 113 ≤ t by linarith)
  have hd0 := dens_nonneg ht0.le
  have hlg0 : 0 ≤ lg t := lg_nonneg' (by linarith)
  set s := |Real.sin (t * L / 2)| with hs
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hs0 : 0 ≤ s := abs_nonneg _
  have hP : Ps L t ≤ 1.00082 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) := by
    unfold Ps; rw [habs, ← hs]
    have hsq : Real.sin (t * L / 2) ^ 2 = s ^ 2 := by rw [hs, sq_abs]
    rw [hsq]
    have : (2 * s + 13.5 * L) ^ 2 ≤ 4 * s ^ 2 + 55 * L := by nlinarith
    linarith
  have hratio : L * Ps L t / Qs L t ≤
      1.00082 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * 1.0004 / (L * t ^ 2) := by
    rw [hQ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : t ^ 2 ≤ 1.0004 * (t - 13) ^ 2 := by nlinarith
    have hA0 : 0 ≤ 4 * Real.sin (t * L / 2) ^ 2 + 55 * L := by positivity
    have hP0 := (Ps_pos hL t).le
    calc L * Ps L t * (L * t ^ 2) ≤ L * (1.00082 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L)) *
          (L * (1.0004 * (t - 13) ^ 2)) := by gcongr
      _ = _ := by ring
  have hGd : Gs L t * dens t ≤ (L * Ps L t / Qs L t) * lg t :=
    mul_le_mul hG hd hd0 (by have := (Ps_pos hL t).le; positivity)
  refine hGd.trans ?_
  unfold Hs
  calc L * Ps L t / Qs L t * lg t ≤
      1.00082 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * 1.0004 / (L * t ^ 2) * lg t :=
        mul_le_mul_of_nonneg_right hratio hlg0
    _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lg t := by positivity
        nlinarith

/-- `(1 - u²/24 + u⁴/1920)²`, a majorant of `sinc²(u/2)` on `[0, 4]`. -/
noncomputable def spoly (u : ℝ) : ℝ := (1 - u ^ 2 / 24 + u ^ 4 / 1920) ^ 2

theorem sin_sq_le_spoly {u : ℝ} (hu : 0 ≤ u) (hu4 : u ≤ 4) :
    4 * Real.sin (u / 2) ^ 2 ≤ u ^ 2 * spoly u := by
  have hx : 0 ≤ u / 2 := by linarith
  have hxπ : u / 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h := GrhGoldbach.TrigPoly.abs_sin_le_quintic hx hxπ
  have h0 : 0 ≤ |Real.sin (u / 2)| := abs_nonneg _
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2 - (u / 2) ^ 3 / 6 + (u / 2) ^ 5 / 120) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ h0 h 2
  unfold spoly
  have e : u ^ 2 * (1 - u ^ 2 / 24 + u ^ 4 / 1920) ^ 2 =
      4 * (u / 2 - (u / 2) ^ 3 / 6 + (u / 2) ^ 5 / 120) ^ 2 := by ring
  rw [e]; linarith

theorem Hs_le_poly {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t * L ≤ 4) (hlg : 0 ≤ lg t) :
    Hs L t ≤ 1.0013 * (L * spoly (t * L) + 55 / t ^ 2) * lg t := by
  unfold Hs
  have hu : 0 ≤ t * L := by positivity
  have h := sin_sq_le_spoly hu htL
  rw [show t * L / 2 = (t * L) / 2 from rfl]
  rw [div_le_iff₀ (by positivity)]
  have e : 1.0013 * (L * spoly (t * L) + 55 / t ^ 2) * lg t * (L * t ^ 2) =
      1.0013 * ((t * L) ^ 2 * spoly (t * L) + 55 * L) * lg t := by
    field_simp
  rw [e]
  have : 4 * Real.sin (t * L / 2) ^ 2 + 55 * L ≤ (t * L) ^ 2 * spoly (t * L) + 55 * L := by linarith
  have h0 : 0 ≤ 4 * Real.sin (t * L / 2) ^ 2 + 55 * L := by positivity
  nlinarith

end GrhGoldbach.TriWindow
