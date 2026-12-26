module

public import TriSinSum

@[expose] public section

/-! The total zero integral: `2 ∫₀^{2·10¹⁴+13} Gs · dens ≤ 19.52`. -/

open MeasureTheory Set Finset
open scoped Real Interval

namespace GrhGoldbach.TriWindow

/-! ### Full periods: telescoping -/

/-- The constant part of `lg (2π(K+1)/L)`. -/
noncomputable def C1 (L : ℝ) : ℝ :=
  0.16385 * Real.log (2 * π / L) - 0.2338 + 0.16385 * 26 * L / (10 * π)

/-- The telescoping majorant. -/
noncomputable def Gp (L s : ℝ) : ℝ :=
  1.0013 * (1 + 27.5 * L) / π * ((0.16385 * (Real.log (s + 4.5) + 1) + C1 L) / (s + 3.5))

theorem C1_nonneg {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1e-8) : 0 ≤ C1 L := by
  unfold C1
  have := log_two_pi_div_ge hL hL'
  have : 0 ≤ 0.16385 * 26 * L / (10 * π) := by have := Real.pi_pos; positivity
  linarith

theorem period_term_le {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1e-8) (k : ℕ) :
    1.0013 * lg (2 * π * (((4 + k : ℕ) : ℝ) + 1) / L) * (1 + 27.5 * L) / (π * ((4 + k : ℕ) : ℝ) ^ 2) ≤
      Gp L k - Gp L ((k:ℝ) + 1) := by
  have hpi := Real.pi_pos
  set K : ℝ := (k:ℝ) + 4 with hK
  have hK4 : 4 ≤ K := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hcast : ((4 + k : ℕ) : ℝ) = K := by push_cast; ring
  rw [hcast]
  set lgv := lg (2 * π * (K + 1) / L) with hlgv
  have h100 : 100 ≤ 2 * π * (K + 1) / L := by
    rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_three]
  have hlg0 : 0 ≤ lgv := lg_nonneg' h100
  -- lgv ≤ b log (K+1) + C1
  have hlgle : lgv ≤ 0.16385 * Real.log (K + 1) + C1 L := by
    rw [hlgv]; unfold lg C1
    have e : 2 * π * (K + 1) / L = (2 * π / L) * (K + 1) := by ring
    rw [e, Real.log_mul (by positivity) (by linarith)]
    have h26 : 0.16385 * 26 / (2 * π / L * (K + 1)) ≤ 0.16385 * 26 * L / (10 * π) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 10 * π ≤ 2 * π / L * (K + 1) * L := by
        rw [show 2 * π / L * (K + 1) * L = 2 * π * (K + 1) by field_simp]; nlinarith
      nlinarith
    linarith
  -- the telescoping numerator
  set N := 0.16385 * ((K + 1/2) * Real.log (K + 1/2) - (K - 1/2) * Real.log (K + 3/2) + 1) +
    C1 L with hN
  have hl1 : Real.log (K + 3/2) ≤ Real.log (K + 1/2) + 1 / (K + 1/2) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (K + 3/2) / (K + 1/2) by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h
    have e : (K + 3/2) / (K + 1/2) - 1 = 1 / (K + 1/2) := by field_simp; ring
    linarith
  have hl2 : Real.log (K + 1) ≤ Real.log (K + 1/2) + (1/2) / (K + 1/2) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (K + 1) / (K + 1/2) by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h
    have e : (K + 1) / (K + 1/2) - 1 = (1/2) / (K + 1/2) := by field_simp; ring
    linarith
  have hNge : 0.16385 * Real.log (K + 1) + C1 L ≤ N := by
    rw [hN]
    have h3 : (K - 1/2) * Real.log (K + 3/2) ≤
        (K - 1/2) * Real.log (K + 1/2) + (K - 1/2) / (K + 1/2) := by
      have := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ K - 1/2 by linarith)
      rw [mul_add, mul_one_div] at this; exact this
    have h4 : (K - 1/2) / (K + 1/2) = 1 - 1 / (K + 1/2) := by field_simp; ring
    have h5 : (1/2) / (K + 1/2) ≤ 1 / (K + 1/2) :=
      div_le_div_of_nonneg_right (by norm_num) (by linarith)
    nlinarith
  have hG : Gp L k - Gp L ((k:ℝ) + 1) =
      1.0013 * (1 + 27.5 * L) / π * (N / ((K - 1/2) * (K + 1/2))) := by
    unfold Gp
    rw [hN, show (k:ℝ) + 4.5 = K + 1/2 by rw [hK]; ring,
      show (k:ℝ) + 3.5 = K - 1/2 by rw [hK]; ring,
      show (k:ℝ) + 1 + 4.5 = K + 3/2 by rw [hK]; ring,
      show (k:ℝ) + 1 + 3.5 = K + 1/2 by rw [hK]; ring]
    have h1 : K - 1/2 ≠ 0 := by linarith
    have h2 : K + 1/2 ≠ 0 := by linarith
    rw [← mul_sub, div_sub_div _ _ h1 h2]
    congr 1; congr 1
    ring
  rw [hG]
  have hc0 : 0 ≤ 1.0013 * (1 + 27.5 * L) / π := by positivity
  have hN0 : 0 ≤ N := le_trans (le_trans hlg0 hlgle) hNge
  have hden : (K - 1/2) * (K + 1/2) ≤ K ^ 2 := by nlinarith
  have hden0 : 0 < (K - 1/2) * (K + 1/2) := by nlinarith
  calc 1.0013 * lgv * (1 + 27.5 * L) / (π * K ^ 2)
      = 1.0013 * (1 + 27.5 * L) / π * (lgv / K ^ 2) := by field_simp
    _ ≤ 1.0013 * (1 + 27.5 * L) / π * (N / ((K - 1/2) * (K + 1/2))) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        calc lgv / K ^ 2 ≤ N / K ^ 2 :=
              div_le_div_of_nonneg_right (le_trans hlgle hNge) (by positivity)
          _ ≤ N / ((K - 1/2) * (K + 1/2)) := div_le_div_of_nonneg_left hN0 hden0 hden

theorem periods_le {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1e-8) (n : ℕ) :
    ∫ t in 2 * π * 4 / L..2 * π * (4 + n) / L, Hs L t ≤ Gp L 0 := by
  have hpi := Real.pi_pos
  set pp : ℕ → ℝ := fun k => 2 * π * ((4 + k : ℕ) : ℝ) / L with hpp
  have hp0 : pp 0 = 2 * π * 4 / L := by simp [hpp]
  have hpn : pp n = 2 * π * (4 + n) / L := by simp [hpp]
  have hsucc : ∀ k : ℕ, pp (k + 1) = 2 * π * (((4 + k : ℕ) : ℝ) + 1) / L := by
    intro k; simp only [hpp]; push_cast; ring_nf
  have hint : ∀ k < n, IntervalIntegrable (Hs L) volume (pp k) (pp (k + 1)) := by
    intro k _
    rw [hsucc]
    exact intervalIntegrable_Hs hL (by simp only [hpp]; positivity)
      (div_le_div_of_nonneg_right (by nlinarith) hL.le)
  rw [← hp0, ← hpn, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  have key : ∀ k ∈ range n, ∫ t in pp k..pp (k + 1), Hs L t ≤ Gp L k - Gp L ((k:ℝ) + 1) := by
    intro k _
    rw [hsucc]
    have h100 : 100 ≤ 2 * π * ((4 + k : ℕ) : ℝ) / L := by
      rw [le_div_iff₀ hL]; push_cast
      have := Nat.cast_nonneg (α := ℝ) k
      nlinarith [Real.pi_gt_three]
    exact (period_le hL (4 + k) (by omega) h100).trans (period_term_le hL hL' k)
  refine (Finset.sum_le_sum key).trans ?_
  have hsum := Finset.sum_range_sub' (fun k : ℕ => Gp L (k:ℝ)) n
  rw [show ∑ k ∈ range n, (Gp L (k:ℝ) - Gp L ((k:ℝ) + 1)) =
      ∑ k ∈ range n, (Gp L (k:ℝ) - Gp L ((k + 1 : ℕ) : ℝ)) from
    Finset.sum_congr rfl fun k _ => by push_cast; ring_nf, hsum]
  have hGn : 0 ≤ Gp L (n:ℝ) := by
    unfold Gp
    have h1 : 0 ≤ Real.log ((n:ℝ) + 4.5) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have h2 := C1_nonneg hL hL'
    have h3 : 0 < (n:ℝ) + 3.5 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    positivity
  simp only [Nat.cast_zero]
  linarith

end GrhGoldbach.TriWindow
