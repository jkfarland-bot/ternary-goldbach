module

public import TriGap
public import TriSinZero

@[expose] public section

/-! A prime in `(x - 40.2·√x, x]` for every `x ∈ [1.2·10^19, 2·10^19]` under RH.

Same smoothing as `TriGap` (Gaussian-smoothed staircase triangle) with base
`19.85/√x`, `2^25` steps, Gaussian width `0.05/√x` and margin `5·δ`. The zero
sum is bounded with the sine-shaped transform bound (`TriSin`, `TriSinWeil`)
and a cell-by-cell evaluation of the Weil integral (`TriSinZero`): it costs
at most `19.55·√x` against a main term of `19.849·√x`. -/

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
open GrhGoldbach.LocalAssembly GrhGoldbach.ZeroBudget GrhGoldbach.LocalWindow
  TernaryGoldbach.Explicit GrhGoldbach.TriWindow GrhGoldbach.TriGap

namespace GrhGoldbach.TriSinGap

theorem sqrt_range_sin {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) :
    0 < √x ∧ 3464101615 ≤ √x ∧ √x ≤ 4472200000 := by
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.le_sqrt_of_sq_le (by linarith only [hx]),
    (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hX])⟩

theorem L_range {v : ℝ} (hvlo : 3464101615 ≤ v) (hvhi : v ≤ 4472200000) :
    4.43e-9 ≤ 19.85 / v ∧ 19.85 / v ≤ 5.731e-9 := by
  have hv0 : 0 < v := by linarith
  constructor
  · rw [le_div_iff₀ hv0]; linarith
  · rw [div_le_iff₀ hv0]; linarith

/-! ### The zeros -/

theorem low_zeros_sin (hRH : RiemannHypothesis) {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19)
    (T : ℝ) :
    ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(5 * (0.05 / √x))) (19.85 / √x)
        ((19.85 / √x) / (33554432:ℕ)) (0.05 / √x) 33554432 u‖ ≤ 19.54 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  obtain ⟨hLlo, hLhi⟩ := L_range hvlo hvhi
  set v := √x with hv
  set L := 19.85 / v with hLdef
  set δ := 0.05 / v with hδdef
  have hL0 : 0 < L := by positivity
  have ha : -(5 * δ) ≤ 0 := by rw [hδdef]; exact neg_nonpos.mpr (by positivity)
  have hh : L / (33554432:ℕ) ≤ 0.000001 := by
    push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
  have hT : 2e14 * (L / (33554432:ℕ)) ≤ 0.07 := by
    push_cast; rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith
  have h := sin_zero_sum hRH (N := 33554432) (δ := δ) (by norm_num) ha hL0 hh hT T
  have hz := zero_integral_le hLlo hLhi
  have hδs : δ ^ 2 / 8 ≤ 0.0001 := by
    have : δ ≤ 0.01 := by rw [hδdef, div_le_iff₀ hv0]; linarith
    have h0 : 0 ≤ δ := by positivity
    nlinarith
  have he := exp_small (by positivity) hδs
  have hI0 : 0 ≤ 2 * ∫ t in (0:ℝ)..(2e14 + 13), Gs L t * dens t := by
    apply mul_nonneg (by norm_num)
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (Gs_nonneg hL0 t) (dens_nonneg ht.1)
  calc _ ≤ _ := h
    _ ≤ 1.001 * 19.52 := mul_le_mul he hz hI0 (by norm_num)
    _ ≤ 19.54 := by norm_num

theorem norm_Mtri_le_avgN (a₀ L h δ : ℝ) (N : ℕ) (s : ℂ) :
    ‖Mtri a₀ L h δ N s‖ ≤ (∑ j ∈ range N, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ s‖) / N := by
  unfold Mtri
  rw [norm_div]
  have e : ‖((N:ℕ):ℂ)‖ = N := by simp
  rw [e]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem mid_zeros_sin (hRH : RHBelow 5e14) {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) (T : ℝ) :
    ∑ u ∈ ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter (fun u => ¬ |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(5 * (0.05 / √x))) (19.85 / √x)
        ((19.85 / √x) / (33554432:ℕ)) (0.05 / √x) 33554432 u‖ ≤ 0.001 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  set v := √x with hv
  set L := 19.85 / v with hLdef
  set δ := 0.05 / v with hδdef
  set h := L / (33554432:ℕ) with hhdef
  set a₀ := -(5 * δ) with ha₀
  set S := ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter (fun u => ¬ |u.im| ≤ 2e14)
  have hL0 : 0 ≤ L := by positivity
  have hh0 : 0 ≤ h := by positivity
  have ha0 : a₀ ≤ 0 := by rw [ha₀]; exact neg_nonpos.mpr (by positivity)
  have hdlo : 8e-14 ≤ δ := by rw [hδdef, le_div_iff₀ hv0]; linarith
  have hdhi : δ ≤ 1e-7 := by rw [hδdef, div_le_iff₀ hv0]; linarith
  have hj : ∀ j ∈ range 33554432,
      ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖ ≤ 0.001 := by
    intro j _
    have hja : a₀ - j * h ≤ 0 := by
      have : 0 ≤ (j:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0
      linarith
    exact (line_sum_midH hRH (by norm_num) (by norm_num) _ _ δ T).trans
      (mid_le hja (by linarith) hdlo hdhi)
  calc ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mtri a₀ L h δ 33554432 u‖
      ≤ ∑ u ∈ S, (multRectD zetaF T u : ℝ) *
          ((∑ j ∈ range 33554432, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / (33554432:ℕ)) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (norm_Mtri_le_avgN _ _ _ _ _ _) (Nat.cast_nonneg _)
    _ = (∑ j ∈ range 33554432, ∑ u ∈ S,
          (multRectD zetaF T u : ℝ) * ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / (33554432:ℕ) := by
        simp_rw [mul_div_assoc']
        rw [← Finset.sum_div]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ (∑ _j ∈ range 33554432, (0.001:ℝ)) / (33554432:ℕ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hj) (Nat.cast_nonneg _)
    _ = 0.001 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; norm_num

theorem line_sin (hRH : RiemannHypothesis) {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) (T : ℝ) :
    √x * ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14),
      (multRectD zetaF T u : ℝ) * ‖Mtri (-(5 * (0.05 / √x))) (19.85 / √x)
        ((19.85 / √x) / (33554432:ℕ)) (0.05 / √x) 33554432 u‖ ≤ 19.541 * √x := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => |u.im| ≤ 2e14), mul_add]
  have e : ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter
      (fun u => |u.im| ≤ 2e14) = (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨h.trans (by norm_num), h⟩⟩
  rw [e]
  have h1 := low_zeros_sin hRH hx hX T
  have h2 := mid_zeros_sin (rhBelow_of_full_rh hRH _) hx hX T
  have hv0 := (sqrt_range_sin hx hX).1.le
  have := mul_le_mul_of_nonneg_left h1 hv0
  have := mul_le_mul_of_nonneg_left h2 hv0
  linarith

/-! ### Tail, vertical and main terms -/

theorem tail_sin {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) : ∀ j ∈ range 33554432,
    x * TailBH (-(5 * (0.05 / √x)) - j * ((19.85 / √x) / (33554432:ℕ))) (0.05 / √x) 5e14 ≤ 1 := by
  intro j hj
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  have hx0 : 0 < x := by linarith
  set v := √x
  have hj' : (j:ℝ) ≤ 33554432 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
  have hjh0 : 0 ≤ (j:ℝ) * ((19.85 / v) / (33554432:ℕ)) := by positivity
  have hjh : (j:ℝ) * ((19.85 / v) / (33554432:ℕ)) ≤ 19.85 / v := by
    push_cast
    calc (j:ℝ) * (19.85 / v / 33554432) ≤ 33554432 * (19.85 / v / 33554432) :=
          mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = 19.85 / v := by field_simp
  have h1 : 5 * (0.05 / v) + 19.85 / v ≤ 1 := by
    rw [show 5 * (0.05 / v) + 19.85 / v = 20.1 / v by ring, div_le_iff₀ hv0]; linarith
  have h2 : 0 ≤ 5 * (0.05 / v) := by positivity
  have habs : |-(5 * (0.05 / v)) - j * ((19.85 / v) / (33554432:ℕ))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdlo : 8e-14 ≤ 0.05 / v := by rw [le_div_iff₀ hv0]; linarith
  have hdhi : 0.05 / v ≤ 1e-7 := by rw [div_le_iff₀ hv0]; linarith
  exact high_le habs hdlo hdhi hx0.le (by linarith)

private theorem contour_le' : (2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π) ≤ 253.3 := by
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

theorem vertical_sin {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) :
    x ^ (-(1/2):ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp ((0.05 / √x) ^ 2 / 8) *
      Etri (-(5 * (0.05 / √x))) (19.85 / √x) * (√(2 * π) / (0.05 / √x))) / (2 * π) ≤ 10200 := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  have h0 : 0 < x := by linarith
  have hs : x ^ (-(1/2):ℝ) = 1 / √x := by rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hs]
  set v := √x
  have small : ∀ c : ℝ, 0 ≤ c → c ≤ 3100 → Real.exp (c / v) ≤ 1.001 := fun c hc hc' =>
    exp_small (by positivity) ((div_le_iff₀ hv0).2 (by linarith))
  have hE : Etri (-(5 * (0.05 / v))) (19.85 / v) ≤ 2.002 * 1.001 := by
    unfold Etri
    rw [show -(-(5 * (0.05 / v)) / 2) = 0.125 / v by ring,
      show -((-(5 * (0.05 / v)) - 19.85 / v) / 2) = 10.05 / v by ring,
      show 19.85 / v / 2 = 9.925 / v by ring]
    have h1 := small 0.125 (by norm_num) (by norm_num)
    have h2 := small 10.05 (by norm_num) (by norm_num)
    have h3 := small 9.925 (by norm_num) (by norm_num)
    calc _ ≤ (1.001 + 1.001) * 1.001 := mul_le_mul (add_le_add h1 h2) h3 (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  have hδ : Real.exp ((0.05 / v) ^ 2 / 8) ≤ 1.001 := by
    apply exp_small (by positivity)
    have : 0.05 / v ≤ 0.01 := by rw [div_le_iff₀ hv0]; linarith
    have h0 : 0 ≤ 0.05 / v := by positivity
    nlinarith
  have hE0 : 0 ≤ Etri (-(5 * (0.05 / v))) (19.85 / v) := by unfold Etri; positivity
  have e : 1 / v * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp ((0.05 / v) ^ 2 / 8) *
      Etri (-(5 * (0.05 / v))) (19.85 / v) * (√(2 * π) / (0.05 / v))) / (2 * π) =
      ((2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π)) * 20 *
        (Real.exp ((0.05 / v) ^ 2 / 8) * Etri (-(5 * (0.05 / v))) (19.85 / v)) := by
    field_simp; ring
  rw [e]
  have hp : Real.exp ((0.05 / v) ^ 2 / 8) * Etri (-(5 * (0.05 / v))) (19.85 / v) ≤
      1.001 * (2.002 * 1.001) := mul_le_mul hδ hE hE0 (by norm_num)
  calc _ ≤ 253.3 * 20 * (1.001 * (2.002 * 1.001)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right contour_le' (by norm_num)) hp
          (mul_nonneg (Real.exp_pos _).le hE0) (by norm_num)
    _ ≤ 10200 := by norm_num

theorem main_sin {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) :
    19.849 * √x ≤ mainTri (-(5 * (0.05 / √x))) (19.85 / √x) ((19.85 / √x) / (33554432:ℕ))
      (0.05 / √x) 33554432 * x := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  have hxv : x = √x * √x := (Real.mul_self_sqrt (by linarith)).symm
  set v := √x
  set L := 19.85 / v with hLdef
  have hL0 : 0 < L := by positivity
  set c := (1 - 20.1 / v) * (L / (1 + L)) with hcdef
  have hterm : ∀ j ∈ range 33554432, c ≤ Real.exp ((0.05 / v) ^ 2 / 2) *
      (Real.exp (-(5 * (0.05 / v)) - j * (L / (33554432:ℕ))) -
        Real.exp (-(5 * (0.05 / v)) - j * (L / (33554432:ℕ)) - L)) := by
    intro j hj
    have hj' : (j:ℝ) ≤ 33554432 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
    have hjh : (j:ℝ) * (L / (33554432:ℕ)) ≤ L := by
      push_cast
      calc (j:ℝ) * (L / 33554432) ≤ 33554432 * (L / 33554432) :=
            mul_le_mul_of_nonneg_right hj' (by positivity)
        _ = L := by field_simp
    set a := -(5 * (0.05 / v)) - j * (L / (33554432:ℕ)) with hadef
    have ha : 1 - 20.1 / v ≤ Real.exp a := by
      have h1 := Real.add_one_le_exp a
      have h2 : -(20.1 / v) ≤ a := by
        rw [hadef, show 20.1 / v = 5 * (0.05 / v) + L by rw [hLdef]; ring]; linarith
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
    have h1 : 1 ≤ Real.exp ((0.05 / v) ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hd0 : 0 ≤ Real.exp a - Real.exp (a - L) := le_trans (by positivity) hdiff
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold mainTri
  have key : 19.849 * v ≤ c * (v * v) := by
    have e : c * (v * v) = 19.85 * v * (v - 20.1) / (v + 19.85) := by
      rw [hcdef, hLdef]; field_simp
    rw [e, le_div_iff₀ (by linarith)]; nlinarith
  have hc : c ≤ (∑ j ∈ range 33554432, Real.exp ((0.05 / v) ^ 2 / 2) *
      (Real.exp (-(5 * (0.05 / v)) - j * (L / (33554432:ℕ))) -
        Real.exp (-(5 * (0.05 / v)) - j * (L / (33554432:ℕ)) - L))) / (33554432:ℕ) := by
    rw [le_div_iff₀ (by norm_num)]; push_cast at hsum ⊢; linarith
  rw [hxv]
  calc 19.849 * v ≤ c * (v * v) := key
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### Leak outside the window -/

private theorem exp_6245_lower : (515 : ℝ) ≤ Real.exp 6.245 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6.245) 30
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem exp_1249_lower : (265000 : ℝ) ≤ Real.exp 12.49 := by
  have e : Real.exp 12.49 = Real.exp 6.245 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have := pow_le_pow_left₀ (by norm_num) exp_6245_lower 2
  linarith

theorem leak_sin {x : ℝ} (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) :
    let f := fun n : ℕ => Λ n * tri (-(5 * (0.05 / √x))) (19.85 / √x) ((19.85 / √x) / (33554432:ℕ))
      (0.05 / √x) 33554432 (n / x)
    (∑' n, f n) - ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(40.2 / √x))⌋₊ ⌊x⌋₊, f n ≤ 0.0095 * √x := by
  intro f
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  have hx0 : 0 < x := by linarith
  have hxv : x = √x * √x := (Real.mul_self_sqrt hx0.le).symm
  set v := √x
  set L := 19.85 / v with hLdef
  set δ := 0.05 / v with hδdef
  set h := L / (33554432:ℕ) with hhdef
  have hL0 : 0 < L := by positivity
  have hδ0 : 0 < δ := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_iff₀ hv0]; linarith
  set W := Finset.Ioc ⌊x * Real.exp (-(40.2 / v))⌋₊ ⌊x⌋₊
  let fj : ℕ → ℕ → ℝ := fun j n =>
    Λ n * gsm (-(5 * δ) - j * h) (-(5 * δ) - j * h - L) δ (n / x)
  have hf : f = fun n => (∑ j ∈ range 33554432, fj j n) / (33554432:ℕ) := by
    funext n; simp only [f, fj, tri]; rw [mul_div_assoc', Finset.mul_sum]
  have hsumm : ∀ j ∈ range 33554432, Summable (fj j) := fun j _ =>
    summable_gsm hδ0 (by linarith) hx0
  have ht : ∑' n, f n = (∑ j ∈ range 33554432, ∑' n, fj j n) / (33554432:ℕ) := by
    rw [hf, tsum_div_const, Summable.tsum_finsetSum hsumm]
  have hw : ∑ n ∈ W, f n = (∑ j ∈ range 33554432, ∑ n ∈ W, fj j n) / (33554432:ℕ) := by
    rw [hf, ← Finset.sum_div, Finset.sum_comm]
  rw [ht, hw, ← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ (by norm_num)]
  have hper : ∀ j ∈ range 33554432, (∑' n, fj j n) - ∑ n ∈ W, fj j n ≤ 0.0095 * v := by
    intro j hj
    have hj' : (j:ℝ) ≤ 33554432 := by have := Finset.mem_range.1 hj; exact_mod_cast this.le
    have hjh0 : 0 ≤ (j:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0
    have hjh : (j:ℝ) * h ≤ L := by
      rw [hhdef]; push_cast
      calc (j:ℝ) * (L / 33554432) ≤ 33554432 * (L / 33554432) :=
            mul_le_mul_of_nonneg_right hj' (by positivity)
        _ = L := by field_simp
    set xj := x * Real.exp (-(j * h)) with hxjdef
    have hxj0 : 0 < xj := by positivity
    have hxj : xj ≤ x :=
      mul_le_of_le_one_right hx0.le (Real.exp_le_one_iff.2 (by linarith))
    set g := fun n : ℕ => Λ n * gsm (-(5 * δ)) (-(5 * δ) - L) δ (n / xj) with hgdef
    have hfg : fj j = g := by
      funext n
      simp only [fj, g]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hu : (0:ℝ) < n / x := by positivity
        rw [show -(5 * δ) - j * h - L = (-(5 * δ) - L) - j * h by ring, gsm_shift hu]
        congr 2
        rw [hxjdef, Real.exp_neg]; field_simp
    rw [hfg]
    have hg0 : ∀ n, 0 ≤ g n := fun n =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (gsm_nonneg hδ0 (by linarith) _)
    set l := xj * Real.exp (-(5 * δ) - L - 5 * δ) with hldef
    have hlx : x * Real.exp (-(40.2 / v)) ≤ l := by
      rw [hldef, hxjdef, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hx0.le
      apply Real.exp_le_exp.2
      have e : 40.2 / v = 2 * L + 10 * δ := by rw [hLdef, hδdef]; ring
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
    have h3 := GrhGoldbach.LocalLeak.gaussian_leak_tsum (x := xj) (w := L) (δ := δ) (K := 5)
      hxj0 hlog hL0.le hδ0 (by linarith)
    have hex : 2 * δ ^ 2 - (5 - 2 * δ) ^ 2 / 2 ≤ -12.49 := by
      have : δ ≤ 0.0000001 := by rw [hδdef, div_le_iff₀ hv0]; linarith
      nlinarith
    have hfactor : Real.exp (2 * δ ^ 2 - (5 - 2 * δ) ^ 2 / 2) ≤ 1 / 265000 := by
      refine (Real.exp_le_exp.mpr hex).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) exp_1249_lower
    have hxL : xj * L ≤ 19.85 * v := by
      calc xj * L ≤ x * L := mul_le_mul_of_nonneg_right hxj hL0.le
        _ = 19.85 * v := by rw [hxv, hLdef]; field_simp
    have h4 : 126 * (xj * L + 1) * Real.exp (2 * δ ^ 2 - (5 - 2 * δ) ^ 2 / 2) ≤ 0.0095 * v := by
      calc _ ≤ 126 * (19.85 * v + 1) * (1 / 265000) :=
            mul_le_mul (by linarith) hfactor (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    exact h1.trans (h2.trans (h3.trans h4))
  calc _ ≤ ∑ _j ∈ range 33554432, 0.0095 * v := Finset.sum_le_sum hper
    _ = 0.0095 * v * (33554432:ℕ) := by simp [mul_comm]

/-! ### Prime extraction -/

theorem nonprime_mass_sin {x : ℝ} (hlo : 10^15 ≤ x) (hhi : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1) :
    ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(40.2 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      Λ n * w n ≤ 362880 := by
  have hbig := GrhGoldbach.LocalPowers.gaussian_nonprime_mass_le hlo hhi (fun _ => 1)
    (fun _ => le_rfl)
  simp only [mul_one] at hbig
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hlo
  have hv : 0 < √x := Real.sqrt_pos.2 hx
  have hA : ⌊x * Real.exp (-(126.2 / √x))⌋₊ ≤ ⌊x * Real.exp (-(40.2 / √x))⌋₊ := by
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply Real.exp_le_exp.2
    apply neg_le_neg
    exact div_le_div_of_nonneg_right (by norm_num) hv.le
  calc _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(40.2 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        Λ n :=
        sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(126.2 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Finset.Ioc_subset_Ioc_left hA))
          fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := hbig

theorem prime_of_inner_mass_sin {x : ℝ} (hx : 10^15 ≤ x) (hX : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1)
    (hm : 362880 <
      ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(40.2 / √x))⌋₊ ⌊x⌋₊, Λ n * w n) :
    ∃ p : ℕ, p.Prime ∧ x - 40.2 * √x < p ∧ (p : ℝ) ≤ x := by
  have h0 : 0 < x := by linarith only [hx]
  have hv := Real.sqrt_pos.2 h0
  let A := ⌊x * Real.exp (-(40.2 / √x))⌋₊
  let B := ⌊x⌋₊
  have hnon := nonprime_mass_sin hx hX w hw
  have hex : ∃ p ∈ Finset.Ioc A B, Nat.Prime p := by
    by_contra! h
    have heq : (Finset.Ioc A B).filter (fun n => ¬ n.Prime) = Finset.Ioc A B :=
      Finset.filter_true_of_mem h
    change ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬n.Prime), Λ n * w n ≤ _ at hnon
    rw [heq] at hnon
    exact (not_lt_of_ge hnon) hm
  obtain ⟨p, hpm, hpp⟩ := hex
  obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hpm
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(40.2 / √x))) h0.le
  have hre : x * (-(40.2 / √x) + 1) = x - 40.2 * √x := by
    field_simp [hv.ne']
    nlinarith only [Real.sq_sqrt h0.le]
  rw [hre] at hl
  have ha' : x * Real.exp (-(40.2 / √x)) < p := (Nat.floor_lt (by positivity)).mp ha
  exact ⟨p, hpp, hl.trans_lt ha', (Nat.le_floor_iff h0.le).mp hb⟩

/-- Every `x ∈ [1.2·10^19, 2·10^19]` has a prime in `(x - 40.2·√x, x]` under RH. -/
theorem exists_prime_in_sqrt_interval_sin (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1.2e19 ≤ x) (hX : x ≤ 2e19) :
    ∃ p : ℕ, p.Prime ∧ x - 40.2 * √x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨hv0, hvlo, hvhi⟩ := sqrt_range_sin hx hX
  have hδ0 : 0 < 0.05 / √x := by positivity
  have hL0 : 0 < 19.85 / √x := by positivity
  have ha : -(5 * (0.05 / √x)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hres := tsum_tri_err (N := 33554432) (H := 5e14) (by norm_num) (rhBelow_of_full_rh hRH _)
    hδ0 hL0 ha (by linarith) (line_sin hRH hx hX) (tail_sin hx hX) zero_le_one
  have hleft := (abs_le.1 hres).1
  have hvert := vertical_sin hx hX
  have hmain := main_sin hx hX
  have hleak := leak_sin hx hX
  dsimp only at hleak
  have hx' : 10^15 ≤ x := by norm_num at hx ⊢; linarith
  have hX' : x ≤ 10^27 := by norm_num at hX ⊢; linarith
  apply prime_of_inner_mass_sin hx' hX'
    (fun n => tri (-(5 * (0.05 / √x))) (19.85 / √x) ((19.85 / √x) / (33554432:ℕ)) (0.05 / √x)
      33554432 (n / x))
    (fun n => tri_le_one (by norm_num) hδ0 hL0.le _)
  nlinarith

#print axioms exists_prime_in_sqrt_interval_sin

end GrhGoldbach.TriSinGap
