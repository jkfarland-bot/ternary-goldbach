module

public import TriLine
public import WeilWeightedRH
public import TernaryGoldbach.Explicit.WeilNumC
public import DensityBound

@[expose] public section


/-! The Weil-weighted zero integral for the triangle majorant `triW`, with
the logarithmic density kept inside the integral. -/

open MeasureTheory Set
open scoped Interval Real
open TernaryGoldbach.Explicit

namespace GrhGoldbach.TriWindow

/-- The pointwise Weil density as a function of `s = |t|`. -/
noncomputable def dens (s : ℝ) : ℝ :=
  0.24567 / max 1 (0.173 * s) ^ 4 + 0.16385 * Real.log (s + 13) - 0.23516 +
    (1 / Real.pi) * (1 / (2 * (s + 13)) + 1 / (16 * (s + 13) ^ 2))

theorem phi_div_le_dens (t : ℝ) (ht : |t| ≤ 2e14 + 13) :
    PhiUp 0.173 2 20 13 t / KRB 0.173 2 13 ≤ dens |t| := by
  have hKK : K0 0.173 13 ≤ KRB 0.173 2 13 :=
    KRB_ge (by norm_num) (by norm_num) (by norm_num)
  have h := (PhiUp_div_le (by norm_num) (by norm_num) (by norm_num) kB_pos hKK t).trans
    (PsiB_le_PsiG (by norm_num) p0_le kap1_le kap0_le (abs_nonneg t))
  simpa only [PsiG, smallT, sub_eq_add_neg, dens] using h

theorem continuous_dens_abs : Continuous fun t : ℝ => dens |t| := by
  unfold dens
  have h13 : ∀ t : ℝ, |t| + 13 ≠ 0 := fun t => by have := abs_nonneg t; linarith
  have hmax : ∀ t : ℝ, max 1 (0.173 * |t|) ^ 4 ≠ 0 := fun t =>
    pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hA : Continuous fun t : ℝ => 0.24567 / max 1 (0.173 * |t|) ^ 4 :=
    continuous_const.div (by fun_prop) hmax
  have hB : Continuous fun t : ℝ => 0.16385 * Real.log (|t| + 13) :=
    continuous_const.mul (Continuous.log (by fun_prop) h13)
  have hD : Continuous fun t : ℝ =>
      (1 / Real.pi) * (1 / (2 * (|t| + 13)) + 1 / (16 * (|t| + 13) ^ 2)) :=
    continuous_const.mul (Continuous.add
      (continuous_const.div (by fun_prop) fun t => mul_ne_zero (by norm_num) (h13 t))
      (continuous_const.div (by fun_prop) fun t => mul_ne_zero (by norm_num) (pow_ne_zero _ (h13 t))))
  exact ((hA.add hB).sub continuous_const).add hD

theorem dens_le_one {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 113) : dens s ≤ 1 := by
  unfold dens
  have hs0 : 0 < s + 13 := by linarith
  have hl : Real.log (s + 13) ≤ 5 := by
    apply (Real.log_le_iff_le_exp hs0).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hmax := le_max_left 1 (0.173 * s)
  have hm0 : 0 < max 1 (0.173 * s) := zero_lt_one.trans_le hmax
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hmax 4
  norm_num at hpow
  have hp : 0.24567 / max 1 (0.173 * s) ^ 4 ≤ (0.24567 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hm0 _)).2; linarith
  have hpi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 26) (show 26 ≤ 2 * (s + 13) by linarith)
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2704)
    (show 2704 ≤ 16 * (s + 13) ^ 2 by nlinarith)
  have hsm := mul_le_mul hpi (add_le_add h1 h2) (by positivity) (show (0:ℝ) ≤ 1/3 by norm_num)
  linarith

/-- Above height `113` the density is logarithmic in `s - 13`. -/
theorem dens_le_log {s : ℝ} (hs : 113 ≤ s) :
    dens s ≤ 0.16385 * Real.log (s - 13) - 0.2338 + 0.16385 * 26 / (s - 13) := by
  unfold dens
  have hu : 0 < s - 13 := by linarith
  have hlog : Real.log (s + 13) ≤ Real.log (s - 13) + 26 / (s - 13) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (s + 13) / (s - 13) by positivity)
    rw [Real.log_div (by linarith) hu.ne'] at h
    have : (s + 13) / (s - 13) - 1 = 26 / (s - 13) := by field_simp; ring
    linarith
  have hbig : (19.549:ℝ) ≤ max 1 (0.173 * s) := le_trans (by linarith) (le_max_right _ _)
  have hm0 : 0 < max 1 (0.173 * s) := lt_of_lt_of_le (by norm_num) hbig
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19.549) hbig 4
  have hp : 0.24567 / max 1 (0.173 * s) ^ 4 ≤ (0.000002 : ℝ) := by
    apply (div_le_iff₀ (pow_pos hm0 _)).2; nlinarith
  have hpi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 252) (show 252 ≤ 2 * (s + 13) by linarith)
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 254016)
    (show 254016 ≤ 16 * (s + 13) ^ 2 by nlinarith)
  have hsm := mul_le_mul hpi (add_le_add h1 h2) (by positivity) (show (0:ℝ) ≤ 1/3 by norm_num)
  have : 0.16385 * Real.log (s + 13) ≤ 0.16385 * (Real.log (s - 13) + 26 / (s - 13)) :=
    mul_le_mul_of_nonneg_left hlog (by norm_num)
  have e : 0.16385 * (Real.log (s - 13) + 26 / (s - 13)) =
      0.16385 * Real.log (s - 13) + 0.16385 * 26 / (s - 13) := by ring
  linarith

/-- The log-density integrand above `113`. -/
noncomputable def lg (u : ℝ) : ℝ := 0.16385 * Real.log u - 0.2338 + 0.16385 * 26 / u

theorem lg_nonneg {u : ℝ} (hu : 100 ≤ u) : 0 ≤ lg u := by
  unfold lg
  have h : (4.6:ℝ) ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_bound' (x := 4.6 / 8) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have he : Real.exp 4.6 = Real.exp (4.6 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h8 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
    nlinarith [h8]
  have : 0 ≤ 0.16385 * 26 / u := by positivity
  nlinarith

/-- `∫_a^b lg` for `100 ≤ a ≤ b`. -/
theorem integral_lg {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, lg u = 0.16385 * (b * Real.log b - a * Real.log a - b + a) - 0.2338 * (b - a) +
      0.16385 * 26 * Real.log (b / a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold lg
  have e : (fun u : ℝ => 0.16385 * Real.log u - 0.2338 + 0.16385 * 26 / u) =
      fun u => (0.16385 * Real.log u - 0.2338) + (0.16385 * 26) * u⁻¹ := by
    funext u; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_log, integral_inv_of_pos ha0 hb0,
    intervalIntegral.integral_const]
  · simp; ring
  · exact (Real.continuousOn_log.mono (fun x hx => by
      rw [uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha0 hx.1).ne')).intervalIntegrable.const_mul _
  · exact intervalIntegrable_const
  · exact ((Real.continuousOn_log.mono (fun x hx => by
      rw [uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha0 hx.1).ne')).intervalIntegrable.const_mul _).sub
      intervalIntegrable_const
  · exact ((continuousOn_inv₀.mono (fun x hx => by
      rw [uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha0 hx.1).ne')).intervalIntegrable).const_mul _

/-- The tail antiderivative of `lg u / u²`. -/
noncomputable def lgTail (u : ℝ) : ℝ :=
  -(0.16385 * (Real.log u + 1) / u) + 0.2338 / u - 0.16385 * 13 / u ^ 2

theorem integral_lg_div_sq {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, lg u / u ^ 2 = lgTail b - lgTail a := by
  have ha0 : 0 < a := by linarith
  have hd : ∀ u ∈ [[a, b]], HasDerivAt lgTail (lg u / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
    have h1 : HasDerivAt (fun u => Real.log u + 1) u⁻¹ u := (Real.hasDerivAt_log hu0.ne').add_const 1
    have h2 := ((h1.const_mul 0.16385).div (hasDerivAt_id u) hu0.ne').neg
    have h3 := (hasDerivAt_inv hu0.ne').const_mul 0.2338
    have h4 := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0.ne')).const_mul (0.16385 * 13)
    have h := (h2.add h3).sub h4
    convert h using 1
    · funext v; unfold lgTail; simp [div_eq_mul_inv]; try ring
    · unfold lg; simp; field_simp; try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  apply ContinuousOn.intervalIntegrable
  intro u hu
  rw [uIcc_of_le hab] at hu
  have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
  unfold lg
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div _ (continuousAt_id.pow 2) (pow_ne_zero 2 hu0.ne')
  exact ((continuousAt_const.mul (Real.continuousAt_log hu0.ne')).sub continuousAt_const).add
    (continuousAt_const.div continuousAt_id hu0.ne')

/-! ### The integral -/

/-- The first (polynomially decaying) part of `triW`. -/
noncomputable def firstW (L C u : ℝ) : ℝ := L * C / max C ((L * u) ^ 2)

theorem continuous_firstW {L C : ℝ} (hC : 0 < C) : Continuous (firstW L C) := by
  unfold firstW
  exact continuous_const.div (continuous_const.max (by fun_prop)) fun u =>
    (lt_of_lt_of_le hC (le_max_left _ _)).ne'

theorem firstW_nonneg {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (u : ℝ) : 0 ≤ firstW L C u := by
  unfold firstW
  have : 0 < max C ((L * u) ^ 2) := lt_of_lt_of_le hC (le_max_left _ _)
  positivity

theorem firstW_le {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (u : ℝ) : firstW L C u ≤ L := by
  unfold firstW
  have : 0 < max C ((L * u) ^ 2) := lt_of_lt_of_le hC (le_max_left _ _)
  rw [div_le_iff₀ this]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL

theorem firstW_le_tail {L C : ℝ} (hL : 0 < L) (hC : 0 < C) {u : ℝ} (hu : 0 < u) :
    firstW L C u ≤ C / L * (1 / u ^ 2) := by
  unfold firstW
  have hm : 0 < (L * u) ^ 2 := by positivity
  calc L * C / max C ((L * u) ^ 2) ≤ L * C / (L * u) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hm (le_max_right _ _)
    _ = C / L * (1 / u ^ 2) := by field_simp

theorem triW_eq (L C T₁ δ t : ℝ) :
    triW L C T₁ δ t = firstW L C t + 2 / max t T₁ * Real.exp (-(δ ^ 2 * (max t T₁) ^ 2 / 2)) := rfl

private theorem integral_symm_abs' {f : ℝ → ℝ} (hc : Continuous fun t => f |t|) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫ t in (-Y)..Y, f |t| = 2 * ∫ t in (0 : ℝ)..Y, f t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => f |t|) volume a b :=
    fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Y) 0) (hi 0 Y)]
  have h1 : ∫ t in (-Y)..0, f |t| = ∫ t in (0 : ℝ)..Y, f |t| := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Y) (fun t => f |t|)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have h2 : ∫ t in (0 : ℝ)..Y, f |t| = ∫ t in (0 : ℝ)..Y, f t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hY] at ht; simp only [abs_of_nonneg ht.1]
  rw [h1, h2]; ring

/-- The Weil-weighted integral of `triW`, with the density kept logarithmic. -/
theorem tri_weil_integral {L C T₁ δ A : ℝ} (hL : 0 < L) (hC : 0 < C) (hT : 0 < T₁)
    (hA : 100 ≤ A) (hAY : A ≤ 2e14) :
    (∫ t in (-(2e14+13:ℝ))..(2e14+13), triW L C T₁ δ (max 0 (|t| - 13)) *
        PhiUp 0.173 2 20 13 t) / KRB 0.173 2 13 ≤
      2 * (113 * L + L * (0.16385 * (A * Real.log A - 100 * Real.log 100 - A + 100) -
          0.2338 * (A - 100) + 0.16385 * 26 * Real.log (A / 100)) +
        C / L * (lgTail 2e14 - lgTail A)) +
      5.5 * (2 * (2e14 + 13) * (2 / T₁ * Real.exp (-(δ ^ 2 * T₁ ^ 2 / 2)))) := by
  have hK : 0 < KRB 0.173 2 13 :=
    lt_of_lt_of_le (mul_pos (by norm_num) kB_pos) (KRB_ge (by norm_num) (by norm_num) (by norm_num))
  set K := KRB 0.173 2 13
  set Φ := PhiUp 0.173 2 20 13
  have hΦc : Continuous Φ := continuous_PhiUp _ _ _ _
  set R : ℝ → ℝ := fun u => 2 / max u T₁ * Real.exp (-(δ ^ 2 * (max u T₁) ^ 2 / 2)) with hRdef
  have hRc : Continuous R := by
    refine Continuous.mul (continuous_const.div (continuous_id.max continuous_const) fun u =>
      (lt_of_lt_of_le hT (le_max_right _ _)).ne') (by fun_prop)
  have hR0 : ∀ u, 0 ≤ R u := fun u => by
    have : 0 < max u T₁ := lt_of_lt_of_le hT (le_max_right _ _)
    simp only [hRdef]; positivity
  have hRle : ∀ u, R u ≤ 2 / T₁ * Real.exp (-(δ ^ 2 * T₁ ^ 2 / 2)) := fun u => by
    simp only [hRdef]
    have hm : T₁ ≤ max u T₁ := le_max_right _ _
    apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hT hm) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.2
    have : T₁ ^ 2 ≤ (max u T₁) ^ 2 := pow_le_pow_left₀ hT.le hm 2
    have := mul_le_mul_of_nonneg_left this (sq_nonneg δ)
    linarith
  set Fm : ℝ → ℝ := fun t => firstW L C (max 0 (|t| - 13)) with hFm
  have hFmc : Continuous Fm :=
    (continuous_firstW hC).comp (continuous_const.max (continuous_abs.sub continuous_const))
  set Rm : ℝ → ℝ := fun t => R (max 0 (|t| - 13)) with hRm
  have hRmc : Continuous Rm := hRc.comp (continuous_const.max (continuous_abs.sub continuous_const))
  have hsplit : (∫ t in (-(2e14+13:ℝ))..(2e14+13), triW L C T₁ δ (max 0 (|t| - 13)) * Φ t) / K =
      (∫ t in (-(2e14+13:ℝ))..(2e14+13), Fm t * Φ t / K) +
        ∫ t in (-(2e14+13:ℝ))..(2e14+13), Rm t * Φ t / K := by
    have i1 : IntervalIntegrable (fun t => Fm t * Φ t / K) volume (-(2e14+13:ℝ)) (2e14+13) :=
      ((hFmc.mul hΦc).div_const K).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => Rm t * Φ t / K) volume (-(2e14+13:ℝ)) (2e14+13) :=
      ((hRmc.mul hΦc).div_const K).intervalIntegrable _ _
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add i1 i2]
    congr 1; funext t
    simp only [hFm, hRm, hRdef, triW_eq]; ring
  rw [hsplit]
  have hwide : ∀ t, |t| ≤ 2e14 + 13 → Φ t / K ≤ 5.5 := fun t ht =>
    (phi_div_le_dens t ht).trans (GrhGoldbach.LocalWindow.density_le (abs_nonneg t) ht)
  -- the Gaussian remainder
  have hRpart : ∫ t in (-(2e14+13:ℝ))..(2e14+13), Rm t * Φ t / K ≤
      5.5 * (2 * (2e14 + 13) * (2 / T₁ * Real.exp (-(δ ^ 2 * T₁ ^ 2 / 2)))) := by
    calc _ ≤ ∫ t in (-(2e14+13:ℝ))..(2e14+13), 5.5 * (2 / T₁ * Real.exp (-(δ ^ 2 * T₁ ^ 2 / 2))) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (((hRmc.mul hΦc).div_const _).intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
          have h1 := hwide t (abs_le.2 ⟨ht.1, ht.2⟩)
          rw [mul_div_assoc]
          calc Rm t * (Φ t / K) ≤ Rm t * 5.5 := mul_le_mul_of_nonneg_left h1 (hR0 _)
            _ ≤ (2 / T₁ * Real.exp (-(δ ^ 2 * T₁ ^ 2 / 2))) * 5.5 :=
                mul_le_mul_of_nonneg_right (hRle _) (by norm_num)
            _ = _ := by ring
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- the polynomial part
  set E : ℝ → ℝ := fun s => firstW L C (max 0 (s - 13)) * dens s with hE
  have hEc : Continuous fun t => E |t| :=
    ((continuous_firstW hC).comp (continuous_const.max (continuous_abs.sub continuous_const))).mul
      continuous_dens_abs
  have hFpart1 : ∫ t in (-(2e14+13:ℝ))..(2e14+13), Fm t * Φ t / K ≤
      ∫ t in (-(2e14+13:ℝ))..(2e14+13), E |t| := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hFmc.mul hΦc).div_const _).intervalIntegrable _ _) (hEc.intervalIntegrable _ _) fun t ht => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (phi_div_le_dens t (abs_le.2 ⟨ht.1, ht.2⟩))
      (firstW_nonneg hL.le hC _)
  rw [integral_symm_abs' hEc (by norm_num)] at hFpart1
  have hEi : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → IntervalIntegrable E volume p q := by
    intro p q hp hq
    have hc2 : Continuous fun s => firstW L C (max 0 (s - 13)) * dens |s| :=
      ((continuous_firstW hC).comp (continuous_const.max (continuous_id.sub continuous_const))).mul
        continuous_dens_abs
    have hc : ContinuousOn E (Ici 0) :=
      hc2.continuousOn.congr fun s hs => by simp only [hE, abs_of_nonneg (show (0:ℝ) ≤ s from hs)]
    exact hc.mono (fun x hx => by
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; exact le_trans hp hx.1
      · rw [uIcc_of_ge h] at hx; exact le_trans hq hx.1) |>.intervalIntegrable
  have hlgc : ContinuousOn lg (Ioi 0) := fun u hu => by
    have hu0 : (0:ℝ) < u := hu
    unfold lg
    exact (((continuousAt_const.mul (Real.continuousAt_log hu0.ne')).sub continuousAt_const).add
      (continuousAt_const.div continuousAt_id hu0.ne')).continuousWithinAt
  have hshift : ∀ p q : ℝ, 100 ≤ p → p ≤ q → ContinuousOn (fun s => lg (s - 13)) [[p + 13, q + 13]] := by
    intro p q hp hpq
    refine hlgc.comp (continuous_id.sub continuous_const).continuousOn fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    show (0:ℝ) < s - 13
    linarith [hs.1]
  have hp1 : ∫ s in (0:ℝ)..113, E s ≤ 113 * L := by
    calc _ ≤ ∫ _s in (0:ℝ)..113, L :=
          intervalIntegral.integral_mono_on (by norm_num) (hEi _ _ le_rfl (by norm_num))
            intervalIntegrable_const fun s hs => by
              simp only [hE]
              have h1 := dens_le_one hs.1 hs.2
              have h0 := firstW_nonneg hL.le hC (max 0 (s - 13))
              calc firstW L C (max 0 (s - 13)) * dens s ≤ firstW L C (max 0 (s - 13)) * 1 :=
                    mul_le_mul_of_nonneg_left h1 h0
                _ ≤ L := by rw [mul_one]; exact firstW_le hL.le hC _
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hp2 : ∫ s in (113:ℝ)..(A + 13), E s ≤ L * ∫ u in (100:ℝ)..A, lg u := by
    have hc := hshift 100 A le_rfl hA
    norm_num at hc
    calc _ ≤ ∫ s in (113:ℝ)..(A + 13), L * lg (s - 13) :=
          intervalIntegral.integral_mono_on (by linarith) (hEi _ _ (by norm_num) (by linarith))
            (hc.const_smul L).intervalIntegrable fun s hs => by
              simp only [hE]
              have hs13 : max 0 (s - 13) = s - 13 := max_eq_right (by linarith [hs.1])
              rw [hs13]
              have h1 := dens_le_log hs.1
              have hl0 := lg_nonneg (show 100 ≤ s - 13 by linarith [hs.1])
              have h0 := firstW_nonneg hL.le hC (s - 13)
              calc firstW L C (s - 13) * dens s ≤ firstW L C (s - 13) * lg (s - 13) :=
                    mul_le_mul_of_nonneg_left (by simpa [lg] using h1) h0
                _ ≤ L * lg (s - 13) := mul_le_mul_of_nonneg_right (firstW_le hL.le hC _) hl0
      _ = L * ∫ u in (100:ℝ)..A, lg u := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
            (fun u => lg u) 13]
          norm_num
  have hp3 : ∫ s in (A + 13)..(2e14 + 13), E s ≤ C / L * ∫ u in A..(2e14:ℝ), lg u / u ^ 2 := by
    have hc := hshift A 2e14 hA hAY
    have hc' : ContinuousOn (fun s => C / L * (lg (s - 13) / (s - 13) ^ 2)) [[A + 13, 2e14 + 13]] := by
      refine continuousOn_const.mul (hc.div ((continuous_id.sub continuous_const).pow 2).continuousOn ?_)
      intro s hs; rw [uIcc_of_le (by linarith)] at hs
      have : 0 < s - 13 := by linarith [hs.1]
      positivity
    calc _ ≤ ∫ s in (A + 13)..(2e14 + 13), C / L * (lg (s - 13) / (s - 13) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) (hEi _ _ (by linarith) (by norm_num))
            hc'.intervalIntegrable fun s hs => by
              simp only [hE]
              have hu : 100 ≤ s - 13 := by linarith [hs.1]
              have hs13 : max 0 (s - 13) = s - 13 := max_eq_right (by linarith)
              rw [hs13]
              have h1 := dens_le_log (show 113 ≤ s by linarith)
              have hl0 := lg_nonneg hu
              have h0 := firstW_nonneg hL.le hC (s - 13)
              calc firstW L C (s - 13) * dens s ≤ firstW L C (s - 13) * lg (s - 13) :=
                    mul_le_mul_of_nonneg_left (by simpa [lg] using h1) h0
                _ ≤ C / L * (1 / (s - 13) ^ 2) * lg (s - 13) :=
                    mul_le_mul_of_nonneg_right (firstW_le_tail hL hC (by linarith)) hl0
                _ = C / L * (lg (s - 13) / (s - 13) ^ 2) := by ring
      _ = C / L * ∫ u in A..(2e14:ℝ), lg u / u ^ 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
            (fun u => lg u / u ^ 2) 13]
          norm_num
  have hsum : ∫ s in (0:ℝ)..(2e14 + 13), E s =
      (∫ s in (0:ℝ)..113, E s) + (∫ s in (113:ℝ)..(A + 13), E s) +
        ∫ s in (A + 13)..(2e14 + 13), E s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hEi _ _ le_rfl (by norm_num))
        (hEi _ _ (by norm_num) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (hEi _ _ le_rfl (by linarith))
        (hEi _ _ (by linarith) (by norm_num))]
  rw [integral_lg (le_refl 100) hA] at hp2
  rw [integral_lg_div_sq hA hAY] at hp3
  have hlog100 : (100:ℝ) * Real.log 100 * 0 = 0 := by ring
  have e2 : 0.16385 * (A * Real.log A - 100 * Real.log 100 - A + 100) - 0.2338 * (A - 100) +
      0.16385 * 26 * Real.log (A / 100) =
      0.16385 * (A * Real.log A - 100 * Real.log 100 - A + 100) - 0.2338 * (A - 100) +
      0.16385 * 26 * Real.log (A / 100) := rfl
  linarith [hFpart1, hRpart, hsum, hp1, hp2, hp3]

end GrhGoldbach.TriWindow
