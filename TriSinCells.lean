module

public import TriSinInt

@[expose] public section

/-! Integral bounds for the majorant `Hs` on blocks, cells and full periods. -/

open MeasureTheory Set
open scoped Real Interval

namespace GrhGoldbach.TriWindow

theorem continuousOn_lg : ContinuousOn lg (Ioi 0) := by
  unfold lg
  have h0 : ∀ x ∈ Ioi (0:ℝ), x ≠ 0 := fun x hx => (mem_Ioi.1 hx).ne'
  exact ((continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => h0 x hx)).sub
    continuousOn_const).add (continuousOn_const.div continuousOn_id h0)

theorem continuousOn_Hs {L : ℝ} (hL : 0 < L) : ContinuousOn (Hs L) (Ioi 0) := by
  unfold Hs
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ continuousOn_lg
    exact (continuous_const.mul ((continuous_const.mul
      ((Real.continuous_sin.comp ((continuous_id.mul continuous_const).div_const 2)).pow 2)).add
        continuous_const)).continuousOn
  · exact (continuous_const.mul (continuous_id.pow 2)).continuousOn
  · intro x hx; have := mem_Ioi.1 hx; positivity

theorem intervalIntegrable_Hs {L a c : ℝ} (hL : 0 < L) (ha : 0 < a) (hac : a ≤ c) :
    IntervalIntegrable (Hs L) volume a c :=
  ((continuousOn_Hs hL).mono fun x hx => mem_Ioi.2 (lt_of_lt_of_le ha hx.1)).intervalIntegrable_of_Icc hac

theorem Hs_nonneg {L t : ℝ} (hL : 0 < L) (ht : 100 ≤ t) : 0 ≤ Hs L t := by
  unfold Hs
  have := lg_nonneg' ht
  have : 0 < t := by linarith
  positivity

theorem integral_inv_sq {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∫ t in a..c, 1 / t ^ 2 = 1 / a - 1 / c := by
  have hd : ∀ t ∈ [[a, c]], HasDerivAt (fun t : ℝ => -t⁻¹) (1 / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hac] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have := (hasDerivAt_inv ht0).neg
    convert this using 1; field_simp
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume a c := by
    refine ContinuousOn.intervalIntegrable_of_Icc hac ?_
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_
    have := lt_of_lt_of_le ha hx.1; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- Cells: a constant bound `A` for `4 sin²` on the cell. -/
theorem cell_le {L a c A M : ℝ} (hL : 0 < L) (ha : 0 < a) (hac : a ≤ c) (h100 : 100 ≤ a / L)
    (hcM : c ≤ M) (hA : ∀ t ∈ Icc (a / L) (c / L), 4 * Real.sin (t * L / 2) ^ 2 ≤ A) :
    ∫ t in a / L..c / L, Hs L t ≤ 1.0013 * (A + 55 * L) * lg (M / L) * (1 / a - 1 / c) := by
  have hacL : a / L ≤ c / L := div_le_div_of_nonneg_right hac hL.le
  have haL : 0 < a / L := by positivity
  have hmono : ∀ t ∈ Icc (a / L) (c / L),
      Hs L t ≤ (1.0013 * (A + 55 * L) * lg (M / L) / L) * (1 / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le haL ht.1
    have h1 : 100 ≤ t := h100.trans ht.1
    have hlg0 := lg_nonneg' h1
    have hlg : lg t ≤ lg (M / L) :=
      lg_mono h1 (ht.2.trans (div_le_div_of_nonneg_right hcM hL.le))
    have hs := hA t ht
    have h0 : 0 ≤ 4 * Real.sin (t * L / 2) ^ 2 + 55 * L := by positivity
    unfold Hs
    rw [show (1.0013 * (A + 55 * L) * lg (M / L) / L) * (1 / t ^ 2) =
      1.0013 * (A + 55 * L) * lg (M / L) / (L * t ^ 2) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lg t ≤ (A + 55 * L) * lg (M / L) :=
      mul_le_mul (by linarith) hlg hlg0 (by linarith)
    nlinarith
  calc ∫ t in a / L..c / L, Hs L t
      ≤ ∫ t in a / L..c / L, (1.0013 * (A + 55 * L) * lg (M / L) / L) * (1 / t ^ 2) :=
        intervalIntegral.integral_mono_on hacL (intervalIntegrable_Hs hL haL hacL)
          ((intervalIntegrable_inv_sq haL hacL).const_mul _) hmono
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sq haL hacL]
        field_simp
where
  intervalIntegrable_inv_sq {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
      IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume a c := by
    refine ContinuousOn.intervalIntegrable_of_Icc hac ?_
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_
    have := lt_of_lt_of_le ha hx.1; positivity

/-- Antiderivative of `spoly`. -/
noncomputable def Pp (u : ℝ) : ℝ := u - u ^ 3 / 36 + u ^ 5 / 1800 - u ^ 7 / 161280 + u ^ 9 / 33177600

theorem hasDerivAt_Pp (u : ℝ) : HasDerivAt Pp (spoly u) u := by
  have h := ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 36)).add
    ((hasDerivAt_pow 5 u).div_const 1800)).sub ((hasDerivAt_pow 7 u).div_const 161280)).add
      ((hasDerivAt_pow 9 u).div_const 33177600)
  have e : Pp = ((((id - fun x : ℝ => x ^ 3 / 36) + fun x => x ^ 5 / 1800) -
      fun x => x ^ 7 / 161280) + fun x => x ^ 9 / 33177600) := by
    funext x; simp only [Pp, Pi.add_apply, Pi.sub_apply, id]
  rw [e]
  convert h using 1
  unfold spoly
  first | (norm_num; ring) | norm_num | ring

theorem spoly_nonneg (u : ℝ) : 0 ≤ spoly u := by unfold spoly; positivity

/-- Blocks near the origin, where `sinc²` is replaced by `spoly`. -/
theorem block_le {L a c M : ℝ} (hL : 0 < L) (ha : 0 < a) (hac : a ≤ c) (hc4 : c ≤ 4)
    (h100 : 100 ≤ a / L) (hcM : c ≤ M) :
    ∫ t in a / L..c / L, Hs L t ≤
      1.0013 * lg (M / L) * ((Pp c - Pp a) + 55 * L * (1 / a - 1 / c)) := by
  have hacL : a / L ≤ c / L := div_le_div_of_nonneg_right hac hL.le
  have haL : 0 < a / L := by positivity
  set K := 1.0013 * lg (M / L) with hK
  have hM100 : 100 ≤ M / L := h100.trans (div_le_div_of_nonneg_right (hac.trans hcM) hL.le)
  have hK0 : 0 ≤ K := by have := lg_nonneg' hM100; positivity
  have hmono : ∀ t ∈ Icc (a / L) (c / L),
      Hs L t ≤ K * (L * spoly (t * L)) + (K * 55) * (1 / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le haL ht.1
    have h1 : 100 ≤ t := h100.trans ht.1
    have hlg0 := lg_nonneg' h1
    have hlg : lg t ≤ lg (M / L) :=
      lg_mono h1 (ht.2.trans (div_le_div_of_nonneg_right hcM hL.le))
    have htL : t * L ≤ 4 := by
      have := mul_le_mul_of_nonneg_right ht.2 hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at this; linarith
    have h := Hs_le_poly hL ht0 htL hlg0
    have hq : 0 ≤ L * spoly (t * L) + 55 / t ^ 2 := by
      have := spoly_nonneg (t * L); positivity
    calc Hs L t ≤ 1.0013 * (L * spoly (t * L) + 55 / t ^ 2) * lg t := h
      _ ≤ 1.0013 * (L * spoly (t * L) + 55 / t ^ 2) * lg (M / L) :=
          mul_le_mul_of_nonneg_left hlg (by positivity)
      _ = _ := by rw [hK]; field_simp
  have hint1 : IntervalIntegrable (fun t => L * spoly (t * L)) volume (a / L) (c / L) := by
    apply Continuous.intervalIntegrable
    unfold spoly; fun_prop
  have hint2 := cell_le.intervalIntegrable_inv_sq haL hacL
  have hP : ∫ t in a / L..c / L, L * spoly (t * L) = Pp c - Pp a := by
    have hd : ∀ t ∈ [[a / L, c / L]], HasDerivAt (fun t => Pp (t * L)) (L * spoly (t * L)) t := by
      intro t _
      have h2 : HasDerivAt (fun y : ℝ => y * L) L t := by simpa using (hasDerivAt_id t).mul_const L
      have h3 := (hasDerivAt_Pp (t * L)).comp t h2
      rw [show L * spoly (t * L) = spoly (t * L) * L by ring]
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
    rw [div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']
  calc ∫ t in a / L..c / L, Hs L t
      ≤ ∫ t in a / L..c / L, (K * (L * spoly (t * L)) + (K * 55) * (1 / t ^ 2)) :=
        intervalIntegral.integral_mono_on hacL (intervalIntegrable_Hs hL haL hacL)
          ((hint1.const_mul K).add (hint2.const_mul _)) hmono
    _ = K * (Pp c - Pp a) + K * 55 * (L / a - L / c) := by
        have hP' : ∫ t in a / L..c / L, K * (L * spoly (t * L)) = K * (Pp c - Pp a) := by
          rw [intervalIntegral.integral_const_mul, hP]
        have hQ' : ∫ t in a / L..c / L, (K * 55) * (1 / t ^ 2) = K * 55 * (L / a - L / c) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq haL hacL, one_div_div,
            one_div_div]
        rw [intervalIntegral.integral_add (hint1.const_mul K) (hint2.const_mul _), hP', hQ']
    _ = _ := by field_simp

/-- A full period of `sin²(tL/2)`. -/
theorem period_le {L : ℝ} (hL : 0 < L) (k : ℕ) (hk : 1 ≤ k) (h100 : 100 ≤ 2 * π * k / L) :
    ∫ t in 2 * π * k / L..2 * π * (k + 1) / L, Hs L t ≤
      1.0013 * lg (2 * π * (k + 1) / L) * (1 + 27.5 * L) / (π * k ^ 2) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hab : 2 * π * k / L ≤ 2 * π * (k + 1) / L :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hL.le
  have ha0 : 0 < 2 * π * k / L := by positivity
  set lgM := lg (2 * π * (k + 1) / L) with hlgM
  have hlgM0 : 0 ≤ lgM := lg_nonneg' (h100.trans hab)
  set D := 1.0013 * lgM * (L / (4 * π ^ 2 * k ^ 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmono : ∀ t ∈ Icc (2 * π * k / L) (2 * π * (k + 1) / L),
      Hs L t ≤ D * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have h1 : 100 ≤ t := h100.trans ht.1
    have hlg0 := lg_nonneg' h1
    have hlg : lg t ≤ lgM := lg_mono h1 ht.2
    have hinv : 1 / (L * t ^ 2) ≤ L / (4 * π ^ 2 * k ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 * π * k / L) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha0.le ht.1 2
      have e : (2 * π * k / L) ^ 2 * L ^ 2 = 4 * π ^ 2 * k ^ 2 := by field_simp; ring
      nlinarith
    have hS0 : 0 ≤ 4 * Real.sin (t * L / 2) ^ 2 + 55 * L := by positivity
    unfold Hs
    rw [hD]
    calc 1.0013 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lg t / (L * t ^ 2)
        = 1.0013 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lg t * (1 / (L * t ^ 2)) := by ring
      _ ≤ 1.0013 * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) * lgM * (L / (4 * π ^ 2 * k ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hint : IntervalIntegrable (fun t => 4 * Real.sin (t * L / 2) ^ 2 + 55 * L) volume
      (2 * π * k / L) (2 * π * (k + 1) / L) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hG : ∫ t in 2 * π * k / L..2 * π * (k + 1) / L, (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) =
      4 * π / L + 110 * π := by
    have hd : ∀ t ∈ [[2 * π * k / L, 2 * π * (k + 1) / L]],
        HasDerivAt (fun t => 2 * t - 2 * Real.sin (t * L) / L + 55 * L * t)
          (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) t := by
      intro t _
      have h := (((hasDerivAt_id t).const_mul 2).sub
        (((Real.hasDerivAt_sin (t * L)).comp t ((hasDerivAt_id t).mul_const L)).const_mul 2
          |>.div_const L)).add ((hasDerivAt_id t).const_mul (55 * L))
      convert h using 1
      · funext s; simp [Function.comp]
      · have e : Real.sin (t * L / 2) ^ 2 = 1 / 2 - Real.cos (2 * (t * L / 2)) / 2 :=
          Real.sin_sq_eq_half_sub _
        rw [e, show 2 * (t * L / 2) = t * L by ring]
        simp; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have s1 : Real.sin (2 * π * k / L * L) = 0 := by
      rw [div_mul_cancel₀ _ hL.ne', show 2 * π * (k:ℝ) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    have s2 : Real.sin (2 * π * (k + 1) / L * L) = 0 := by
      rw [div_mul_cancel₀ _ hL.ne',
        show 2 * π * ((k:ℝ) + 1) = ((2 * (k + 1) : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [s1, s2]
    field_simp; ring
  calc ∫ t in 2 * π * k / L..2 * π * (k + 1) / L, Hs L t
      ≤ ∫ t in 2 * π * k / L..2 * π * (k + 1) / L, D * (4 * Real.sin (t * L / 2) ^ 2 + 55 * L) :=
        intervalIntegral.integral_mono_on hab (intervalIntegrable_Hs hL ha0 hab)
          (hint.const_mul D) hmono
    _ = D * (4 * π / L + 110 * π) := by rw [intervalIntegral.integral_const_mul, hG]
    _ = _ := by rw [hD]; field_simp; ring

end GrhGoldbach.TriWindow
