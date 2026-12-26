module

public import TriSinCells

@[expose] public section

/-! Cell-by-cell evaluation of the zero integral `∫ Gs · dens`. -/

open MeasureTheory Set Finset
open scoped Real Interval

namespace GrhGoldbach.TriWindow

/-! ### Numerical constants -/

theorem log3_le : Real.log 3 ≤ 1.0987 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.0987) 20
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem logpi_le : Real.log π ≤ 1.1448 := by
  rw [Real.log_le_iff_le_exp Real.pi_pos]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.1448) 20
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [Real.pi_lt_d4]

theorem log45_le : Real.log 4.5 ≤ 1.5041 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.5041) 20
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem ell_le {L : ℝ} (hL : 4.43e-9 ≤ L) : Real.log (1 / L) ≤ 19.2349 := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 19.2349 / 4) 30
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 19.2349 = Real.exp (19.2349 / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 := pow_le_pow_left₀ (by positivity) h 4
  have hinv : 1 / L ≤ 1 / 4.43e-9 := one_div_le_one_div_of_le (by norm_num) hL
  rw [e]
  norm_num at h4 hinv ⊢
  linarith

theorem log_two_pi_div_ge {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1e-8) : 2 ≤ Real.log (2 * π / L) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
  have h3 : (100:ℝ) ≤ 2 * π / L := by
    rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_three]
  rw [e]; nlinarith

theorem lg_div_le {M L lM Mlo : ℝ} (hL : 4.43e-9 ≤ L) (hL' : L ≤ 5.731e-9) (hMlo : 0 < Mlo)
    (hM : Mlo ≤ M) (hlM : Real.log M ≤ lM) :
    lg (M / L) ≤ 0.16385 * (lM + 19.2349) - 0.2338 + 0.16385 * 26 * 5.731e-9 / Mlo := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hM0 : 0 < M := lt_of_lt_of_le hMlo hM
  unfold lg
  have hlog : Real.log (M / L) = Real.log M + Real.log (1 / L) := by
    rw [div_eq_mul_one_div M L, Real.log_mul hM0.ne' (by positivity)]
  have hell := ell_le hL
  have h26 : 0.16385 * 26 / (M / L) ≤ 0.16385 * 26 * 5.731e-9 / Mlo := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ hM0 hMlo]
    have : L * Mlo ≤ 5.731e-9 * M := mul_le_mul hL' hM hMlo.le (by norm_num)
    nlinarith
  rw [hlog]; linarith

/-! ### The low range `[0, T₀]` -/

theorem continuousOn_Gs_dens {L : ℝ} (hL : 0 < L) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun t => Gs L t * dens t) (Icc a b) :=
  ((continuous_Gs hL).mul continuous_dens_abs).continuousOn.congr fun t ht => by
    simp [abs_of_nonneg (ha.trans ht.1)]

theorem low_piece {L T₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T₀) :
    ∫ t in (0:ℝ)..T₀, Gs L t * dens t ≤ T₀ * (L * (0.3 + 0.16385 * Real.log (T₀ + 13))) := by
  have hmono : ∀ t ∈ Icc 0 T₀, Gs L t * dens t ≤ L * (0.3 + 0.16385 * Real.log (T₀ + 13)) := by
    intro t ht
    have hd := dens_le_crude ht.1
    have hd0 := dens_nonneg ht.1
    have hl : Real.log (t + 13) ≤ Real.log (T₀ + 13) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hG := Gs_le hL t
    have hG0 := Gs_nonneg hL t
    calc Gs L t * dens t ≤ L * dens t := mul_le_mul_of_nonneg_right hG hd0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL.le
  have h := intervalIntegral.integral_mono_on (μ := volume) hT
    ((continuousOn_Gs_dens hL 0 T₀ le_rfl).intervalIntegrable_of_Icc hT)
    (continuous_const.intervalIntegrable 0 T₀) hmono
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h

/-! ### Sine values on cells -/

/-- The index `q` with `|sin θ| ≤ sin(π q / 32)` on the `m`-th cell. -/
def qf (m : ℕ) : ℕ := if m % 32 < 16 then m % 32 + 1 else 32 - m % 32

theorem qf_range (m : ℕ) : 1 ≤ qf m ∧ qf m ≤ 16 := by
  unfold qf
  have := Nat.mod_lt m (show 32 > 0 by norm_num)
  split_ifs with h <;> omega

theorem sin_sq_cell (m : ℕ) {θ : ℝ} (h1 : π * m / 32 ≤ θ) (h2 : θ ≤ π * (m + 1) / 32) :
    Real.sin θ ^ 2 ≤ Real.sin (π * qf m / 32) ^ 2 := by
  have hpi := Real.pi_pos
  set n := m / 32 with hn
  set r := m % 32 with hr
  have hmr : (m:ℝ) = 32 * n + r := by
    have := Nat.div_add_mod m 32
    rw [← hn, ← hr] at this
    exact_mod_cast this.symm
  have hr32 : r < 32 := Nat.mod_lt m (by norm_num)
  have hr32' : (r:ℝ) ≤ 31 := by exact_mod_cast Nat.lt_succ_iff.1 hr32
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  set θ' := θ - n * π with hθ'
  have hs : Real.sin θ' ^ 2 = Real.sin θ ^ 2 := by
    rw [hθ', Real.sin_sub_nat_mul_pi, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; simp
  have hlo : π * r / 32 ≤ θ' := by
    rw [hθ']; rw [hmr] at h1; nlinarith
  have hhi : θ' ≤ π * (r + 1) / 32 := by
    rw [hθ']; rw [hmr] at h2; nlinarith
  rw [← hs]
  unfold qf
  rw [← hr]
  split_ifs with hc
  · have hc' : (r:ℝ) + 1 ≤ 16 := by exact_mod_cast hc
    have hy : π * ((r + 1 : ℕ) : ℝ) / 32 ≤ π / 2 := by push_cast; nlinarith
    have h0 : 0 ≤ Real.sin θ' :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have hle : Real.sin θ' ≤ Real.sin (π * ((r + 1 : ℕ) : ℝ) / 32) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) hy (by push_cast; linarith)
    exact pow_le_pow_left₀ h0 hle 2
  · have hc' : (16:ℝ) ≤ r := by exact_mod_cast Nat.le_of_not_lt hc
    have hcast : ((32 - r : ℕ) : ℝ) = 32 - r := by
      rw [Nat.cast_sub hr32.le]; norm_num
    rw [hcast, ← Real.sin_pi_sub θ']
    have hφlo : 0 ≤ π - θ' := by nlinarith
    have hφhi : π - θ' ≤ π * (32 - r) / 32 := by nlinarith
    have hy : π * (32 - (r:ℝ)) / 32 ≤ π / 2 := by nlinarith
    have h0 : 0 ≤ Real.sin (π - θ') :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφlo (by nlinarith)
    have hle : Real.sin (π - θ') ≤ Real.sin (π * (32 - r) / 32) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) hy hφhi
    exact pow_le_pow_left₀ h0 hle 2

/-- Rounded-up values of `4 sin²(π q / 32)` (via the quintic Taylor bound). -/
noncomputable def sv (q : ℕ) : ℝ :=
  if q = 1 then 193/5000 else if q = 2 then 381/2500 else if q = 3 then 843/2500 else
  if q = 4 then 5859/10000 else if q = 5 then 889/1000 else if q = 6 then 3087/2500 else
  if q = 7 then 16101/10000 else if q = 8 then 5001/2500 else if q = 9 then 23909/10000 else
  if q = 10 then 27667/10000 else if q = 11 then 31137/10000 else if q = 12 then 34189/10000 else
  if q = 13 then 36713/10000 else if q = 14 then 1931/500 else if q = 15 then 4981/1250 else
  8073/2000

theorem sin_sq_q_le (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 16) : 4 * Real.sin (π * q / 32) ^ 2 ≤ sv q := by
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have hq16 : (q:ℝ) ≤ 16 := by exact_mod_cast h2
  have hpi := Real.pi_pos
  set x := π * q / 32 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxπ : x ≤ π := by rw [hx]; nlinarith
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ
  have hs := GrhGoldbach.TrigPoly.sin_le_quintic hx0
  have hxh : x ≤ 3.1416 * q / 32 := by rw [hx]; nlinarith [Real.pi_lt_d4]
  have hxl : 3.141592 * q / 32 ≤ x := by rw [hx]; nlinarith [Real.pi_gt_d6]
  have h3 : (3.141592 * q / 32) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxl 3
  have h5 : x ^ 5 ≤ (3.1416 * q / 32) ^ 5 := pow_le_pow_left₀ hx0 hxh 5
  have hrv : Real.sin x ≤ 3.1416 * q / 32 - (3.141592 * q / 32) ^ 3 / 6 +
      (3.1416 * q / 32) ^ 5 / 120 := by linarith
  have hsq := pow_le_pow_left₀ hs0 hrv 2
  have hnum : 4 * (3.1416 * q / 32 - (3.141592 * q / 32) ^ 3 / 6 +
      (3.1416 * q / 32) ^ 5 / 120) ^ 2 ≤ sv q := by
    interval_cases q <;> norm_num [sv]
  linarith

/-! ### The cells between `5π/4` and `8π` -/

theorem cells_le {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1e-8) :
    ∫ t in π * 20 / 16 / L..π * 128 / 16 / L, Hs L t ≤
      1.0013 * lg (8 * π / L) * (16 / π) * (16429 / 200000 + 55 * L * (1 / 20 - 1 / 128)) := by
  have hpi := Real.pi_pos
  set pc : ℕ → ℝ := fun i => π * (20 + (i:ℝ)) / 16 / L with hpc
  have hpc0 : pc 0 = π * 20 / 16 / L := by simp [hpc]
  have hpcN : pc 108 = π * 128 / 16 / L := by simp [hpc]; norm_num
  have hsucc : ∀ i : ℕ, pc (i + 1) = π * (21 + (i:ℝ)) / 16 / L := by
    intro i; simp only [hpc]; push_cast; ring_nf
  have hint : ∀ i < 108, IntervalIntegrable (Hs L) volume (pc i) (pc (i + 1)) := by
    intro i _
    rw [hsucc]
    exact intervalIntegrable_Hs hL (by simp only [hpc]; positivity)
      (div_le_div_of_nonneg_right (by nlinarith) hL.le)
  rw [← hpc0, ← hpcN, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  have key : ∀ i ∈ range 108, ∫ t in pc i..pc (i + 1), Hs L t ≤
      1.0013 * lg (8 * π / L) * (16 / π) *
        ((sv (qf (20 + i)) + 55 * L) * (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ)))) := by
    intro i hi
    have hi' : (i:ℝ) ≤ 107 := by
      have := Finset.mem_range.1 hi; exact_mod_cast Nat.lt_succ_iff.1 this
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    rw [hsucc]
    have ha : 0 < π * (20 + (i:ℝ)) / 16 := by positivity
    have h100 : 100 ≤ π * (20 + (i:ℝ)) / 16 / L := by
      rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_three]
    have hA : ∀ t ∈ Icc (π * (20 + (i:ℝ)) / 16 / L) (π * (21 + (i:ℝ)) / 16 / L),
        4 * Real.sin (t * L / 2) ^ 2 ≤ sv (qf (20 + i)) := by
      intro t ht
      have h1 : π * (20 + (i:ℝ)) / 16 ≤ t * L := (div_le_iff₀ hL).1 ht.1
      have h2 : t * L ≤ π * (21 + (i:ℝ)) / 16 := (le_div_iff₀ hL).1 ht.2
      have hc := sin_sq_cell (20 + i) (θ := t * L / 2) (by push_cast; linarith)
        (by push_cast; linarith)
      obtain ⟨hq1, hq2⟩ := qf_range (20 + i)
      have := sin_sq_q_le (qf (20 + i)) hq1 hq2
      linarith
    have h := cell_le (M := 8 * π) hL ha (by nlinarith) h100 (by nlinarith) hA
    refine h.trans (le_of_eq ?_)
    field_simp
  refine (Finset.sum_le_sum key).trans (le_of_eq_of_le (Finset.mul_sum _ _ _).symm ?_)
  have hlg0 : 0 ≤ lg (8 * π / L) := lg_nonneg' (by rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_three])
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsplit : ∑ i ∈ range 108, (sv (qf (20 + i)) + 55 * L) * (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) =
      ∑ i ∈ range 108, sv (qf (20 + i)) * (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) +
        55 * L * ∑ i ∈ range 108, (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS1 : ∑ i ∈ range 108, sv (qf (20 + i)) * (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) ≤
      16429 / 200000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [sv, qf]
  have hS2 : ∑ i ∈ range 108, (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) = 1 / 20 - 1 / 128 := by
    have := Finset.sum_range_sub' (fun i : ℕ => 1 / (20 + (i:ℝ))) 108
    rw [show ∑ i ∈ range 108, (1 / (20 + (i:ℝ)) - 1 / (21 + (i:ℝ))) =
      ∑ i ∈ range 108, (1 / (20 + (i:ℝ)) - 1 / (20 + ((i + 1 : ℕ):ℝ))) from
        Finset.sum_congr rfl fun i _ => by push_cast; ring_nf]
    rw [this]; norm_num
  rw [hsplit, hS2]
  linarith

end GrhGoldbach.TriWindow
