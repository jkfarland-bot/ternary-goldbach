module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Two more terms of the alternating Taylor bounds for `cos` and `sin`. -/

open Real

namespace GrhGoldbach.TrigPoly

theorem cos_le_quartic (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x
  · have := this (-x) (by linarith)
    simpa [cos_neg, neg_sq, even_two.neg_pow, Even.neg_pow (by decide : Even 4)] using this
  let f (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv (t : ℝ) : deriv f t = -t + t ^ 3 / 6 + sin t := by
    have h : HasDerivAt f (-(2 * t) / 2 + 4 * t ^ 3 / 24 + sin t) t := by
      have := ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)
      convert this using 1; simp; ring
    rw [h.deriv]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    have := sin_ge_sub_cube (le_of_lt ht)
    linarith
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, cos_zero] at h0
  norm_num at h0
  linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hderiv (t : ℝ) : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    have h : HasDerivAt f (1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120 - cos t) t := by
      have := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120))).sub (hasDerivAt_sin t)
      convert this using 1
      · funext y; simp [f]
    rw [h.deriv]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t _
    rw [hderiv]
    linarith [cos_le_quartic t]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, sin_zero] at h0
  norm_num at h0
  linarith

/-- `|sin x| ≤ x - x³/6 + x⁵/120` on `[0, π]` (the right side is positive there). -/
theorem abs_sin_le_quintic {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    |sin x| ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
  exact sin_le_quintic hx

end GrhGoldbach.TrigPoly
