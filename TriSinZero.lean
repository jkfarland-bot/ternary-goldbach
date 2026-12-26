module

public import TriSinTotal

@[expose] public section

/-! The total zero integral: `2 ∫₀^{2·10¹⁴+13} Gs · dens ≤ 19.52` for `L ∈ [4.43·10⁻⁹, 5.731·10⁻⁹]`. -/

open MeasureTheory Set Finset
open scoped Real Interval

namespace GrhGoldbach.TriWindow

theorem Hs_split {L a b c : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ t in a..c, Hs L t = (∫ t in a..b, Hs L t) + ∫ t in b..c, Hs L t :=
  (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_Hs hL ha hab)
    (intervalIntegrable_Hs hL (lt_of_lt_of_le ha hab) hbc)).symm

theorem block_bound {L a c M lM PcU β : ℝ} (hL : 4.43e-9 ≤ L) (hL' : L ≤ 5.731e-9)
    (ha : 0.001 ≤ a) (hac : a ≤ c) (hc4 : c ≤ 4) (hcM : c ≤ M) (hlM : Real.log M ≤ lM)
    (hPc : Pp c ≤ PcU)
    (hβ : 1.0013 * (0.16385 * (lM + 19.2349) - 0.2338 + 0.16385 * 26 * 5.731e-9 / a) *
      ((PcU - Pp a) + 55 * 5.731e-9 / a) ≤ β) :
    ∫ t in a / L..c / L, Hs L t ≤ β := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have h100 : 100 ≤ a / L := by rw [le_div_iff₀ hL0]; nlinarith
  have hB := block_le (M := M) hL0 ha0 hac hc4 h100 hcM
  have hΛ := lg_div_le (Mlo := a) hL hL' ha0 (hac.trans hcM) hlM
  have hlg0 : 0 ≤ lg (M / L) :=
    lg_nonneg' (h100.trans (div_le_div_of_nonneg_right (hac.trans hcM) hL0.le))
  have hmono := monotone_of_hasDerivAt_nonneg hasDerivAt_Pp (fun u => spoly_nonneg u)
  have hPa : Pp a ≤ Pp c := hmono hac
  have hinv : 1 / c ≤ 1 / a := one_div_le_one_div_of_le ha0 hac
  have hinv0 : 0 ≤ 1 / c := by have := lt_of_lt_of_le ha0 hac; positivity
  have hX0 : 0 ≤ (Pp c - Pp a) + 55 * L * (1 / a - 1 / c) := by
    have : 0 ≤ 55 * L * (1 / a - 1 / c) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hX : (Pp c - Pp a) + 55 * L * (1 / a - 1 / c) ≤ (PcU - Pp a) + 55 * 5.731e-9 / a := by
    have h1 : 55 * L * (1 / a - 1 / c) ≤ 55 * 5.731e-9 * (1 / a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h2 : 55 * 5.731e-9 * (1 / a) = 55 * 5.731e-9 / a := by ring
    linarith
  calc ∫ t in a / L..c / L, Hs L t
      ≤ 1.0013 * lg (M / L) * ((Pp c - Pp a) + 55 * L * (1 / a - 1 / c)) := hB
    _ ≤ 1.0013 * (0.16385 * (lM + 19.2349) - 0.2338 + 0.16385 * 26 * 5.731e-9 / a) *
          ((PcU - Pp a) + 55 * 5.731e-9 / a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by norm_num)) hX hX0
          (mul_nonneg (by norm_num) (hlg0.trans hΛ))
    _ ≤ β := hβ

theorem log_inv_two_pow (n : ℕ) : Real.log (1 / 2 ^ n) = -(n * Real.log 2) := by
  rw [one_div, Real.log_inv, Real.log_pow]

set_option maxHeartbeats 2000000 in
theorem zero_integral_le {L : ℝ} (hL : 4.43e-9 ≤ L) (hL' : L ≤ 5.731e-9) :
    2 * ∫ t in (0:ℝ)..(2e14 + 13), Gs L t * dens t ≤ 19.52 := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL8 : L ≤ 1e-8 := by linarith
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set T₀ := 0.001 / L with hT₀
  have hT0 : 100000 ≤ T₀ := by rw [hT₀, le_div_iff₀ hL0]; nlinarith
  have hT0' : T₀ ≤ 225734 := by rw [hT₀, div_le_iff₀ hL0]; nlinarith
  have hTL : T₀ * L = 0.001 := by rw [hT₀]; field_simp
  set Y : ℝ := 2e14 + 13 with hY
  have hTY : T₀ ≤ Y := by rw [hY]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := T₀)
    ((continuousOn_Gs_dens hL0 0 T₀ le_rfl).intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_Gs_dens hL0 T₀ Y (by linarith)).intervalIntegrable_of_Icc hTY)]
  -- the low piece
  have hlow := low_piece hL0 (show 0 ≤ T₀ by linarith)
  have hlog6 : Real.log (T₀ + 13) ≤ 13.8156 := by
    have h1 : Real.log (T₀ + 13) ≤ Real.log (10 ^ 6) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((10:ℝ) ^ 6) = 6 * (Real.log 2 + Real.log 5) := by
      rw [Real.log_pow, show (10:ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      push_cast; ring
    have h5 := Real.log_five_lt_d9
    linarith
  have hlow' : ∫ t in (0:ℝ)..T₀, Gs L t * dens t ≤ 0.001 * (0.3 + 0.16385 * 13.8156) := by
    refine hlow.trans (le_of_eq_of_le (by rw [← mul_assoc, hTL]) ?_)
    nlinarith
  -- the high piece: majorise by `Hs` and extend to a whole number of periods
  set Z : ℝ := 2 * π * (4 + ((10 ^ 6 : ℕ) : ℝ)) / L with hZ
  have hYZ : Y ≤ Z := by
    rw [hZ, hY, le_div_iff₀ hL0]; push_cast; nlinarith
  have hhigh1 : ∫ t in T₀..Y, Gs L t * dens t ≤ ∫ t in T₀..Y, Hs L t :=
    intervalIntegral.integral_mono_on hTY
      ((continuousOn_Gs_dens hL0 T₀ Y (by linarith)).intervalIntegrable_of_Icc hTY)
      (intervalIntegrable_Hs hL0 (by linarith) hTY)
      fun t ht => Gs_dens_le_Hs hL0 hL8 (hT0.trans ht.1)
  have hhigh2 : ∫ t in T₀..Y, Hs L t ≤ ∫ t in T₀..Z, Hs L t := by
    rw [Hs_split hL0 (by linarith) hTY hYZ]
    have : 0 ≤ ∫ t in Y..Z, Hs L t :=
      intervalIntegral.integral_nonneg hYZ fun t ht => Hs_nonneg hL0 (by linarith [ht.1])
    linarith
  -- split `[T₀, Z]` into blocks, cells and periods
  have hc1 : (5 * π / 4) / L = π * 20 / 16 / L := by ring
  have hc2 : π * 128 / 16 / L = 2 * π * 4 / L := by ring
  have hBC : T₀ ≤ (5 * π / 4) / L := div_le_div_of_nonneg_right (by nlinarith) hL0.le
  have hCP : (5 * π / 4) / L ≤ π * 128 / 16 / L := div_le_div_of_nonneg_right (by nlinarith) hL0.le
  have hPZ : π * 128 / 16 / L ≤ Z := by
    rw [hZ]; apply div_le_div_of_nonneg_right _ hL0.le; push_cast; nlinarith
  have hT0pos : 0 < T₀ := by linarith
  rw [Hs_split hL0 hT0pos hBC (hCP.trans hPZ),
    Hs_split hL0 (lt_of_lt_of_le hT0pos hBC) hCP hPZ] at hhigh2
  -- cells
  have hcells := cells_le hL0 hL8
  rw [← hc1] at hcells
  have hcellsN : ∫ t in (5 * π / 4) / L..π * 128 / 16 / L, Hs L t ≤ 1443603 / 1000000 := by
    refine hcells.trans ?_
    have hlog8 : Real.log (8 * π) ≤ 3 * 0.6931471808 + 1.1448 := by
      rw [Real.log_mul (by norm_num) hpi.ne', show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := logpi_le; push_cast; linarith
    have hA := lg_div_le (Mlo := 25) hL hL' (by norm_num) (by nlinarith [Real.pi_gt_d2]) hlog8
    have hlg0 : 0 ≤ lg (8 * π / L) := lg_nonneg' (by rw [le_div_iff₀ hL0]; nlinarith)
    have hB : 16 / π ≤ 16 / 3.141592 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d6.le
    have hC : 16429 / 200000 + 55 * L * (1 / 20 - 1 / 128) ≤
        16429 / 200000 + 55 * 5.731e-9 * (1 / 20 - 1 / 128) := by nlinarith
    have hC0 : 0 ≤ 16429 / 200000 + 55 * L * (1 / 20 - 1 / 128) := by positivity
    calc 1.0013 * lg (8 * π / L) * (16 / π) * (16429 / 200000 + 55 * L * (1 / 20 - 1 / 128))
        ≤ 1.0013 * (0.16385 * (3 * 0.6931471808 + 1.1448 + 19.2349) - 0.2338 +
            0.16385 * 26 * 5.731e-9 / 25) * (16 / 3.141592) *
            (16429 / 200000 + 55 * 5.731e-9 * (1 / 20 - 1 / 128)) := by
          apply mul_le_mul _ hC hC0 (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB (by positivity)
            (by norm_num)
      _ ≤ _ := by norm_num
  -- periods
  have hper := periods_le hL0 hL8 (10 ^ 6)
  rw [← hc2] at hper
  have hperN : Gp L 0 ≤ 165249 / 500000 := by
    unfold Gp C1
    simp only [zero_add]
    have hl45 := log45_le
    have hlog : Real.log (2 * π / L) ≤ 0.6931471808 + 1.1448 + 19.2349 := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hpi.ne']
      linarith [logpi_le, ell_le hL]
    have h26 : 0.16385 * 26 * L / (10 * π) ≤ 0.16385 * 26 * 5.731e-9 / 31.4159 := by
      have h10 : (31.4159:ℝ) ≤ 10 * π := by linarith [Real.pi_gt_d6]
      calc 0.16385 * 26 * L / (10 * π) ≤ 0.16385 * 26 * L / 31.4159 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h10
        _ ≤ 0.16385 * 26 * 5.731e-9 / 31.4159 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hpinv : 1 / π ≤ 1 / 3.141592 :=
      one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
    have hin : (0.16385 * (Real.log 4.5 + 1) +
        (0.16385 * Real.log (2 * π / L) - 0.2338 + 0.16385 * 26 * L / (10 * π))) / 3.5 ≤
        (0.16385 * (1.5041 + 1) + (0.16385 * (0.6931471808 + 1.1448 + 19.2349) - 0.2338 +
          0.16385 * 26 * 5.731e-9 / 31.4159)) / 3.5 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    have hin0 : 0 ≤ (0.16385 * (Real.log 4.5 + 1) +
        (0.16385 * Real.log (2 * π / L) - 0.2338 + 0.16385 * 26 * L / (10 * π))) / 3.5 := by
      have := C1_nonneg hL0 hL8; unfold C1 at this
      have : 0 ≤ Real.log 4.5 := Real.log_nonneg (by norm_num)
      apply div_nonneg _ (by norm_num); linarith
    have hc : 1.0013 * (1 + 27.5 * L) / π ≤ 1.0013 * (1 + 27.5 * 5.731e-9) * (1 / 3.141592) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by nlinarith) hpinv (by positivity) (by norm_num)
    calc _ ≤ 1.0013 * (1 + 27.5 * 5.731e-9) * (1 / 3.141592) *
          ((0.16385 * (1.5041 + 1) + (0.16385 * (0.6931471808 + 1.1448 + 19.2349) - 0.2338 +
            0.16385 * 26 * 5.731e-9 / 31.4159)) / 3.5) :=
          mul_le_mul hc hin hin0 (by norm_num)
      _ ≤ _ := by norm_num
  -- blocks
  have hb8 : (5 * π / 4) ≤ 4 := by nlinarith
  have hb3 : (3:ℝ) ≤ 5 * π / 4 := by nlinarith
  have e1 := Hs_split hL0 hT0pos (c := (5 * π / 4) / L) (b := (1/8) / L)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le)
    (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e2 := Hs_split hL0 (c := (5 * π / 4) / L) (a := (1/8) / L) (b := (1/4) / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e3 := Hs_split hL0 (c := (5 * π / 4) / L) (a := (1/4) / L) (b := (1/2) / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e4 := Hs_split hL0 (c := (5 * π / 4) / L) (a := (1/2) / L) (b := 1 / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e5 := Hs_split hL0 (c := (5 * π / 4) / L) (a := 1 / L) (b := (3/2) / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e6 := Hs_split hL0 (c := (5 * π / 4) / L) (a := (3/2) / L) (b := 2 / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right (by nlinarith) hL0.le)
  have e7 := Hs_split hL0 (c := (5 * π / 4) / L) (a := 2 / L) (b := 3 / L) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hL0.le) (div_le_div_of_nonneg_right hb3 hL0.le)
  have b1 := block_bound (a := 0.001) (c := 1/8) (M := 1/8) (lM := -(3 * 0.6931471803))
    (PcU := Pp (1/8)) (β := 320657/1000000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by have := log_inv_two_pow 3; norm_num at this ⊢; linarith) le_rfl (by norm_num [Pp])
  have b2 := block_bound (a := 1/8) (c := 1/4) (M := 1/4) (lM := -(2 * 0.6931471803))
    (PcU := Pp (1/4)) (β := 335761/1000000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by have := log_inv_two_pow 2; norm_num at this ⊢; linarith) le_rfl (by norm_num [Pp])
  have b3 := block_bound (a := 1/4) (c := 1/2) (M := 1/2) (lM := -0.6931471803)
    (PcU := Pp (1/2)) (β := 693499/1000000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by have := log_inv_two_pow 1; norm_num at this ⊢; linarith) le_rfl (by norm_num [Pp])
  have b4 := block_bound (a := 1/2) (c := 1) (M := 1) (lM := 0)
    (PcU := Pp 1) (β := 695681/500000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by simp) le_rfl (by norm_num [Pp])
  have b5 := block_bound (a := 1) (c := 3/2) (M := 3/2) (lM := 1.0987 - 0.6931471803)
    (PcU := Pp (3/2)) (β := 653801/500000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [Real.log_div (by norm_num) (by norm_num)]; linarith [log3_le]) le_rfl
    (by norm_num [Pp])
  have b6 := block_bound (a := 3/2) (c := 2) (M := 2) (lM := 0.6931471808)
    (PcU := Pp 2) (β := 72927/62500) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    hl2'.le le_rfl (by norm_num [Pp])
  have b7 := block_bound (a := 2) (c := 3) (M := 3) (lM := 1.0987)
    (PcU := Pp 3) (β := 223823/125000) hL hL' (by norm_num) (by norm_num) (by norm_num) le_rfl
    log3_le le_rfl (by norm_num [Pp])
  have hmono := monotone_of_hasDerivAt_nonneg hasDerivAt_Pp (fun u => spoly_nonneg u)
  have b8 := block_bound (a := 3) (c := 5 * π / 4) (M := 4) (lM := 2 * 0.6931471808)
    (PcU := Pp 3.927) (β := 243259/250000) hL hL' (by norm_num) hb3 hb8 hb8
    (by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith)
    (hmono (by nlinarith)) (by norm_num [Pp])
  rw [← hT₀] at b1
  rw [← hZ] at hper
  have hsumB : (∫ t in T₀..(5 * π / 4) / L, Hs L t) ≤ 7.97934 := by
    rw [e1, e2, e3, e4, e5, e6, e7]
    linarith [b1, b2, b3, b4, b5, b6, b7, b8]
  have hsum : (∫ t in T₀..Y, Hs L t) ≤ 9.75344 := by
    linarith [hhigh2, hsumB, hcellsN, hper, hperN]
  have k1 : ∫ t in T₀..Y, Gs L t * dens t ≤ 9.75344 := hhigh1.trans hsum
  have k2 : (∫ t in (0:ℝ)..T₀, Gs L t * dens t) ≤ 0.0026 := hlow'.trans (by norm_num)
  have k3 : (∫ t in (0:ℝ)..T₀, Gs L t * dens t) + ∫ t in T₀..Y, Gs L t * dens t ≤ 9.76 :=
    (add_le_add k2 k1).trans (by norm_num)
  linarith [k3]

#print axioms zero_integral_le

end GrhGoldbach.TriWindow
