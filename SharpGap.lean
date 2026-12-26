module

public import SharpWindow
public import WeightedBound
public import LeakOutside
public import Vertical

@[expose] public section


/-! A prime in `(x - 81.64·√x, x]` for every `x ∈ [10^15, 2·10^19]` under RH.

This is the argument of `Explicit.exists_prime_in_sqrt_interval` with the
window retuned to the range the ternary assembly actually uses below its
analytic handoff at `2·10^19`: flat width `57/√x` (was `101/√x`), Gaussian
margin `4.4·δ` (was `4.5·δ`), the same `δ = 2.8/√x`, and the sharper
low-zero density of `SharpWindow`. -/

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
open GrhGoldbach.LocalAssembly GrhGoldbach.ZeroBudget GrhGoldbach.LocalWindow
  TernaryGoldbach.Explicit

namespace GrhGoldbach.SharpGap

theorem sqrt_range_sharp {x : ℝ} (hx : 10^15 ≤ x) (hX : x ≤ 2 * 10^19) :
    31000000 ≤ √x ∧ √x ≤ 4472200000 := by
  have h : 0 ≤ x := by linarith only [hx]
  exact ⟨(Real.le_sqrt (by norm_num) h).mpr (by linarith only [hx]),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hX]⟩⟩

/-! ### Scalar budgets -/

private theorem log_ratio_le : Real.log (57 / 5.6) ≤ 2.3204 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 57 / 5.6)).2
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.3204) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith only [h]

private theorem exp_half_le : Real.exp (-(1 / 2)) ≤ 0.606531 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith only [h]

/-- Scalar coefficient of the sharpened low-zero estimate. -/
theorem line_coefficient_sharp {v : ℝ} (hv : 30000000 ≤ v) :
    Real.exp ((2.8 / v) ^ 2 / 8) *
      (3.52 * (2 * (13 * (57 / v) + 2 + 2 * Real.log (57 / 5.6) + 2 * Real.exp (-(1 / 2)))) +
        5.5 * (4 / 2 ^ 12)) < 55.3 := by
  have hv0 : 0 < v := by linarith
  have hw : (57 : ℝ) / v ≤ 0.0000019 := by
    apply (div_le_iff₀ hv0).2
    linarith only [hv]
  have hd : (2.8 : ℝ) / v ≤ 0.0000001 := by
    apply (div_le_iff₀ hv0).2
    linarith only [hv]
  have hd0 : (0 : ℝ) ≤ 2.8 / v := by positivity
  have hs := pow_le_pow_left₀ hd0 hd 2
  have hq : (2.8 / v) ^ 2 / 8 ≤ 0.0000001 := by nlinarith only [hs]
  have hE := Real.exp_bound' (by positivity : (0 : ℝ) ≤ (2.8 / v) ^ 2 / 8)
    (show (2.8 / v) ^ 2 / 8 ≤ 1 by linarith only [hq]) (n := 1) one_pos
  norm_num [Finset.sum_range_succ] at hE
  have hE' : Real.exp ((2.8 / v) ^ 2 / 8) ≤ 1.000001 := by linarith only [hE, hq]
  have hlog := log_ratio_le
  have hhalf := exp_half_le
  have hw0 : (0 : ℝ) ≤ 57 / v := by positivity
  have hinner : 3.52 * (2 * (13 * (57 / v) + 2 + 2 * Real.log (57 / 5.6) +
      2 * Real.exp (-(1 / 2)))) + 5.5 * (4 / 2 ^ 12) ≤ 55.297 := by
    have h12 : (5.5:ℝ) * (4 / 2 ^ 12) ≤ 0.0054 := by norm_num
    linarith only [hw, hlog, hhalf, h12]
  have hpos : 0 ≤ 3.52 * (2 * (13 * (57 / v) + 2 + 2 * Real.log (57 / 5.6) +
      2 * Real.exp (-(1 / 2)))) + 5.5 * (4 / 2 ^ 12) := by
    have hl0 : 0 ≤ Real.log (57 / 5.6) := Real.log_nonneg (by norm_num)
    have he0 := (Real.exp_pos (-(1 / 2))).le
    positivity
  calc _ ≤ 1.000001 * 55.297 := mul_le_mul hE' hinner hpos (by norm_num)
    _ < 55.3 := by norm_num

/-- Lower bound on `x * Mg(a,b,δ,1)` at the retuned parameters. -/
theorem main_lower_sharp {v : ℝ} (hv : 31000000 ≤ v) :
    56.999 * v ≤
      v ^ 2 * (Real.exp ((2.8/v)^2 / 2) * (Real.exp (-12.32/v) - Real.exp (-69.32/v))) := by
  have hp : 0 < v := by linarith only [hv]
  have hab : -12.32/v = (-69.32/v) + 57/v := by ring
  have hdelta := Real.add_one_le_exp (57/v)
  have hlin := Real.add_one_le_exp (-69.32/v)
  have hdiff : Real.exp (-69.32/v) * (57/v) ≤ Real.exp (-12.32/v) - Real.exp (-69.32/v) := by
    rw [hab, Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left hdelta (Real.exp_pos (-69.32/v)).le]
  have hdiff0 : 0 ≤ Real.exp (-12.32/v) - Real.exp (-69.32/v) := le_trans (by positivity) hdiff
  have h1 := (Real.one_le_exp_iff).2 (show 0 ≤ (2.8/v)^2 / 2 by positivity)
  have hmono := le_mul_of_one_le_left hdiff0 h1
  have hlog : -0.0000023 ≤ -69.32 / v := (le_div_iff₀ hp).2 (by linarith only [hv])
  have he : 56.999 ≤ 57 * Real.exp (-69.32/v) := by linarith only [hlin,hlog]
  calc
    _ ≤ (57 * Real.exp (-69.32/v)) * v := mul_le_mul_of_nonneg_right he hp.le
    _ = v ^ 2 * (Real.exp (-69.32/v) * (57/v)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdiff.trans hmono) (sq_nonneg _)

private theorem exp_small' {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.0001) : Real.exp y ≤ 1.001 := by
  refine (Real.exp_bound_div_one_sub_of_interval hy (by linarith only [hy'])).trans ?_
  rw [div_le_iff₀ (by linarith only [hy'])]
  linarith only [hy']

theorem vertical_le_sharp {v : ℝ} (hv : 31000000 ≤ v) :
    253.3 * Real.exp ((2.8/v)^2/8) * (Real.exp (6.16/v) + Real.exp (34.66/v)) / 2.8 ≤ 255 := by
  have hp : 0 < v := by linarith only [hv]
  have hd : 2.8 / v ≤ 0.0001 := (div_le_iff₀ hp).2 (by linarith only [hv])
  have hd0 : 0 ≤ 2.8 / v := by positivity
  have hd2 := mul_le_mul hd hd hd0 (by norm_num)
  have h1 := exp_small' (by positivity : 0 ≤ (2.8/v)^2 / 8) (by nlinarith only [hd2])
  have h2 := exp_small' (by positivity : 0 ≤ 6.16/v)
    ((div_le_iff₀ hp).2 (by linarith only [hv]))
  have h3 := exp_small' (by positivity : 0 ≤ 34.66/v)
    ((div_le_iff₀ hp).2 (by linarith only [hv]))
  have h := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 253.3))
    (add_le_add h2 h3) (by positivity) (by norm_num)
  exact (div_le_iff₀ (by norm_num)).2 (h.trans (by norm_num))

private theorem contourCoefficient_le' :
    (2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π) ≤ 253.3 := by
  have hl := Real.log_two_gt_d9
  have hpi := Real.pi_gt_d6
  have hs : (2.5066 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith only [hpi])
  have hp : 0 < √(2 * π) := by positivity
  have he : √(2 * π) / (2 * π) = 1 / √(2 * π) := by
    rw [div_eq_div_iff (by positivity) hp.ne', one_mul, Real.mul_self_sqrt (by positivity)]
  have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.5066) hs
  have hl' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 0.6931471803) hl.le
  rw [mul_div_assoc,he]
  calc
    _ ≤ (2/(0.6931471803:ℝ)+4.8)*82.6*(1/2.5066) := by gcongr
    _ ≤ _ := by norm_num

theorem vertical_at_x_sharp {x : ℝ} (hx : 1e15 ≤ x) :
    x ^ (-(1/2):ℝ) * verticalFactor (-(12.32/√x)) (-(69.32/√x)) (2.8/√x) / (2*π) ≤ 255 := by
  have h0 : 0 < x := by linarith only [hx]
  have hv : 0 < √x := Real.sqrt_pos.2 h0
  have hvlo : 31000000 ≤ √x := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith only [hx])
  have hs : x ^ (-(1/2):ℝ) = 1 / √x := by rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, one_div]
  let C := (2 / Real.log 2 + 4.8) * 82.6 * √(2 * π) / (2 * π)
  have hc : C ≤ 253.3 := contourCoefficient_le'
  unfold verticalFactor
  rw [hs, show -(-(12.32/√x)/2)=6.16/√x by ring,
    show -(-(69.32/√x)/2)=34.66/√x by ring]
  calc
    _ = C * Real.exp ((2.8/√x)^2/8) * (Real.exp (6.16/√x) + Real.exp (34.66/√x))/2.8 := by
      dsimp [C]
      field_simp
    _ ≤ 253.3 * Real.exp ((2.8/√x)^2/8) * (Real.exp (6.16/√x) + Real.exp (34.66/√x))/2.8 := by
      gcongr
    _ ≤ _ := vertical_le_sharp hvlo

/-! ### Leak outside the buffered interval -/

private theorem exp_967_lower : (15800 : ℝ) ≤ Real.exp 9.67 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9.67) 30
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem leak_factor_sharp {v δ : ℝ} (hv : 1000000 ≤ v) (hd : δ ≤ 0.0000028) :
    126 * (57 * v + 1) * Real.exp (2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2) ≤ 0.46 * v := by
  have hex : 2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2 ≤ -9.67 := by
    nlinarith only [hd]
  have hfactor : Real.exp (2 * δ ^ 2 - (4.4 - 2 * δ) ^ 2 / 2) ≤ 1 / 15800 := by
    refine (Real.exp_le_exp.mpr hex).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) exp_967_lower
  calc
    _ ≤ 126 * (57 * v + 1) * (1 / 15800) :=
      mul_le_mul_of_nonneg_left hfactor (by linarith only [hv])
    _ ≤ _ := by linarith only [hv]

theorem gaussian_leak_sharp {x : ℝ} (hlo : 10 ^ 15 ≤ x) (hhi : x ≤ 10 ^ 27) :
    let v := Real.sqrt x
    let w := 57 / v
    let δ := 2.8 / v
    let K : ℝ := 4.4
    (∑' n : ℕ, if 0 < n ∧ (n : ℝ) ∉ Ioc (x * Real.exp (-(K * δ) - w - K * δ)) x
      then Λ n * gsm (-(K * δ)) (-(K * δ) - w) δ (n / x) else 0) ≤ 0.46 * v := by
  dsimp only
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hlo
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hv : 1000000 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ 15).trans hlo)
  have hd : 2.8 / Real.sqrt x ≤ 0.0000028 := (div_le_iff₀ hs).mpr (by linarith only [hv])
  have hlog : Real.log x ≤ 63 := by
    have hl := Real.log_le_log hx hhi
    rw [Real.log_pow, Real.log_ten_eq] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have ht := GrhGoldbach.LocalLeak.gaussian_leak_tsum (w := 57 / Real.sqrt x)
    (δ := 2.8 / Real.sqrt x) (K := 4.4) hx hlog (by positivity) (by positivity)
    (by linarith only [hd])
  have he : x * (57 / Real.sqrt x) = 57 * Real.sqrt x := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    nlinarith only [Real.sq_sqrt hx.le]
  rw [he] at ht
  exact ht.trans (leak_factor_sharp hv hd)

theorem gaussian_leak_difference_sharp {x : ℝ} (hlo : 10 ^ 15 ≤ x) (hhi : x ≤ 10 ^ 27) :
    let v := Real.sqrt x
    let f := fun n : ℕ => Λ n * gsm (-(12.32 / v)) (-(69.32 / v)) (2.8 / v) (n / x)
    (∑' n, f n) - ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(81.64 / v))⌋₊ ⌊x⌋₊, f n ≤ 0.46 * v := by
  dsimp only
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hlo
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hw : 12.32 / Real.sqrt x ≤ 69.32 / Real.sqrt x :=
    div_le_div_of_nonneg_right (by norm_num) hs.le
  have he := gaussian_leak_sharp hlo hhi
  dsimp only at he
  rw [show -(4.4 * (2.8 / Real.sqrt x)) - 57 / Real.sqrt x - 4.4 * (2.8 / Real.sqrt x) =
      -(81.64 / Real.sqrt x) by ring,
    show -(4.4 * (2.8 / Real.sqrt x)) - 57 / Real.sqrt x = -(69.32 / Real.sqrt x) by ring,
    show -(4.4 * (2.8 / Real.sqrt x)) = -(12.32 / Real.sqrt x) by ring] at he
  refine le_trans (GrhGoldbach.LocalLeak.diff_sum_le_exterior ?_ ?_ (by positivity) hx.le) he
  · simp
  · intro n
    apply mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    apply intervalIntegral.integral_nonneg
    · exact div_le_div_of_nonneg_right (by linarith only [hw]) (by positivity)
    · exact fun z _ => GrhGoldbach.GaussianSource.gpdf_nonneg z

/-! ### Prime extraction -/

theorem nonprime_mass_sharp {x : ℝ} (hlo : 10^15 ≤ x) (hhi : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1) :
    ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(81.64 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      Λ n * w n ≤ 362880 := by
  have hbig := GrhGoldbach.LocalPowers.gaussian_nonprime_mass_le hlo hhi (fun _ => 1) (fun _ => le_rfl)
  simp only [mul_one] at hbig
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hlo
  have hv : 0 < √x := Real.sqrt_pos.2 hx
  have hA : ⌊x * Real.exp (-(126.2 / √x))⌋₊ ≤ ⌊x * Real.exp (-(81.64 / √x))⌋₊ := by
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply Real.exp_le_exp.2
    apply neg_le_neg
    exact div_le_div_of_nonneg_right (by norm_num) hv.le
  calc _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(81.64 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
        sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n)
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊x * Real.exp (-(126.2 / √x))⌋₊ ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Finset.Ioc_subset_Ioc_left hA))
          fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := hbig

theorem prime_of_inner_mass_sharp {x : ℝ} (hx : 10^15 ≤ x) (hX : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1)
    (hm : 362880 <
      ∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(81.64/√x))⌋₊ ⌊x⌋₊, Λ n * w n) :
    ∃ p : ℕ, p.Prime ∧ x - 81.64 * √x < p ∧ (p : ℝ) ≤ x := by
  have h0 : 0 < x := by linarith only [hx]
  have hv := Real.sqrt_pos.2 h0
  let A := ⌊x * Real.exp (-(81.64/√x))⌋₊
  let B := ⌊x⌋₊
  have hnon := nonprime_mass_sharp hx hX w hw
  have hex : ∃ p ∈ Finset.Ioc A B, Nat.Prime p := by
    by_contra! h
    have heq : (Finset.Ioc A B).filter (fun n => ¬ n.Prime) = Finset.Ioc A B :=
      Finset.filter_true_of_mem h
    change ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬n.Prime), Λ n * w n ≤ _ at hnon
    rw [heq] at hnon
    exact (not_lt_of_ge hnon) hm
  obtain ⟨p, hpm, hpp⟩ := hex
  obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hpm
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(81.64/√x))) h0.le
  have hre : x * (-(81.64/√x) + 1) = x - 81.64 * √x := by
    field_simp [hv.ne']
    nlinarith only [Real.sq_sqrt h0.le]
  rw [hre] at hl
  have ha' : x * Real.exp (-(81.64/√x)) < p := (Nat.floor_lt (by positivity)).mp ha
  exact ⟨p, hpp, hl.trans_lt ha', (Nat.le_floor_iff h0.le).mp hb⟩

theorem prime_of_budgets_sharp {x main low mid high vertical smoothed : ℝ}
    (hx : 10^15 ≤ x) (hX : x ≤ 10^27)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1)
    (hmain : 56.999 * √x ≤ main) (hlow : low ≤ 55.3 * √x)
    (hmid : mid ≤ 0.001 * √x) (hhigh : high ≤ 1) (hvertical : vertical ≤ 255)
    (herror : main - (low + mid + high + vertical) ≤ smoothed)
    (hleak : smoothed - (∑ n ∈ Finset.Ioc ⌊x * Real.exp (-(81.64/√x))⌋₊ ⌊x⌋₊, Λ n * w n)
      ≤ 0.46 * √x) :
    ∃ p : ℕ, p.Prime ∧ x - 81.64 * √x < p ∧ (p : ℝ) ≤ x := by
  apply prime_of_inner_mass_sharp hx hX w hw
  linarith only [(sqrt_range hx hX).1, hmain, hlow, hmid, hhigh, hvertical, herror, hleak]

/-! ### The low zeros -/

theorem localized_low_zeros_sharp (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1e15 ≤ x) (hX : x ≤ 2e19) (T : ℝ) :
    let v := √x
    let a := -(12.32 / v)
    let w := 57 / v
    let δ := 2.8 / v
    v * (∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mg a (a-w) δ u‖) < 55.3 * v := by
  set v := √x with hv
  set a := -(12.32 / v) with ha
  set w := 57 / v with hw
  set δ := 2.8 / v with hδ
  have hv0 : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hvlo : 30000000 ≤ v := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hvhi : v ≤ 4472200000 := (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hX])
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hK : 0 < KRB 0.173 2 13 :=
    lt_of_lt_of_le (mul_pos (by norm_num) kB_pos) (KRB_ge (by norm_num) (by norm_num) (by norm_num))
  have hW := weil_weightedH_of_rh (ℓ := 0.173) (by norm_num) (by norm_num) (m := 2) (by norm_num)
    exp_692_lt (H := 5e14) (Y₁ := 2e14) hRH (by norm_num) (R := 13) (by norm_num) (by norm_num)
    (by norm_num) (weight_nonneg hw0 δ) (weight_antitone hw0 δ) (weight_continuous hw0 δ)
    hK (continuous_PhiUp 0.173 2 20 13) (fun t _ => WPhi_le_PhiUp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t) T
  have hcut : 2 / w ≤ 1 / δ := by
    dsimp [w, δ]; field_simp; linarith only [hv0]
  have hY : 1 / δ ≤ 8e9 := by
    dsimp [δ]; field_simp; linarith only [hvhi]
  have hδY : 5 ≤ δ * 8e9 := by
    dsimp [δ]; rw [div_mul_eq_mul_div, le_div_iff₀ hv0]; linarith only [hvhi]
  have hratio : w / (2 * δ) = 57 / 5.6 := by dsimp [w, δ]; field_simp; ring
  have hsplit := GrhGoldbach.SharpWindow.split_weil_integral hw0 hδ0 hcut hY hδY
  rw [hratio] at hsplit
  set S := (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14)
  have hline : ∀ u ∈ S, u.re = 1/2 := by
    intro u hu
    obtain ⟨hr, him⟩ := Finset.mem_filter.1 hu
    obtain ⟨hz, h0, h1, -⟩ := zerosRectD_zetaF_strip hr
    exact rhBelow_of_full_rh hRH 2e14 u hz h0 h1 him
  have hF : ∀ u ∈ S, ‖Mg a (a-w) δ u‖ ≤ Real.exp (δ^2/8) * weight w δ |u.im| := fun u hu =>
    localized_mellin_integral_le hw0 (by dsimp [a]; exact neg_nonpos.mpr (by positivity)) (hline u hu)
  have hS : ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mg a (a-w) δ u‖ ≤
      Real.exp (δ^2/8) * ∑ u ∈ S, (multRectD zetaF T u : ℝ) * weight w δ |u.im| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (hF u hu) (Nat.cast_nonneg _)
  have htotal := hS.trans (mul_le_mul_of_nonneg_left (hW.trans hsplit) (Real.exp_pos _).le)
  have hc := line_coefficient_sharp hvlo
  have hlt : ∑ u ∈ S, (multRectD zetaF T u : ℝ) * ‖Mg a (a-w) δ u‖ < 55.3 :=
    htotal.trans_lt hc
  simpa only [mul_comm (55.3:ℝ) v] using mul_lt_mul_of_pos_left hlt hv0

/-! ### The prime in the short interval -/

theorem localized_prime_sharp {x : ℝ} (hx : 1e15 ≤ x) (hX : x ≤ 2e19)
    (hRH : RHBelow 5e14)
    (hlow : ∀ T : ℝ, √x * ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14),
      (multRectD zetaF T u : ℝ) * ‖Mg (-(12.32/√x)) (-(69.32/√x)) (2.8/√x) u‖ < 55.3*√x)
    (hleak : let f := fun n : ℕ => Λ n * gsm (-(12.32/√x)) (-(69.32/√x)) (2.8/√x) (n/x)
      (∑' n, f n) - ∑ n ∈ Finset.Ioc ⌊x*Real.exp (-(81.64/√x))⌋₊ ⌊x⌋₊, f n ≤ 0.46*√x) :
    ∃ p : ℕ, p.Prime ∧ x - 81.64 * √x < p ∧ (p : ℝ) ≤ x := by
  have hvert0 := vertical_at_x_sharp hx
  set v := √x
  set a := -(12.32/v)
  set b := -(69.32/v)
  set δ := 2.8/v
  have hx0 : 0 < x := by linarith only [hx]
  have hv : 0 < v := Real.sqrt_pos.2 hx0
  have ha : a ≤ 0 := by exact neg_nonpos.mpr (by positivity)
  have hb : b ≤ 0 := by exact neg_nonpos.mpr (by positivity)
  have hab : b ≤ a := by
    dsimp [a,b]; exact neg_le_neg (div_le_div_of_nonneg_right (by norm_num) hv.le)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hx' : 10^15 ≤ x := by norm_num at hx ⊢; exact hx
  have hX' : x ≤ 10^27 := by norm_num at hX ⊢; linarith only [hX]
  obtain ⟨hvlo,hvhi⟩ := sqrt_range hx' hX'
  change 31000000 ≤ v at hvlo
  change v ≤ 31623000000000 at hvhi
  obtain ⟨hdlo,hdhi⟩ := delta_range hvlo hvhi
  have hAa : |a| ≤ 1 := by
    rw [abs_of_nonpos ha]
    change - - (12.32/v) ≤ 1
    rw [neg_neg]
    exact (div_le_iff₀ hv).2 (by linarith only [hvlo])
  have hmid : Real.exp (δ^2/8) * (Real.exp (a/2)+Real.exp (b/2)) *
      Real.exp (-(δ^2*(2e14:ℝ)^2/2)) * LWH 5e14 ≤ 0.001 := mid_le ha hb hdlo hdhi
  have htail : x * TailBH a δ 5e14 ≤ 1 := high_le hAa hdlo hdhi hx0.le (by norm_num at hX ⊢; linarith only [hX])
  have hvert : x ^ (-(1/2):ℝ) * Vg a b δ / (2*π) ≤ 255 := hvert0
  have hline (T : ℝ) : v * ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14),
      (multRectD zetaF T u : ℝ) * ‖Mg a b δ u‖ ≤ 55.3*v + 0.001*v := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => |u.im| ≤ 2e14), mul_add]
    have e : ((zerosRectD zetaF T).filter (fun u => |u.im| ≤ 5e14)).filter
        (fun u => |u.im| ≤ 2e14) = (zerosRectD zetaF T).filter (fun u => |u.im| ≤ 2e14) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨h.trans (by norm_num), h⟩⟩
    rw [e, mul_comm (0.001:ℝ)]
    exact add_le_add (hlow T).le <| mul_le_mul_of_nonneg_left
      ((line_sum_midH hRH (by norm_num) (by norm_num) a b δ T).trans hmid) hv.le
  have hres := tsum_gsm_err_of_line (by norm_num) hRH hd hab hb
    (show 1 ≤ x by linarith only [hx]) hline htail
  have hleft := (abs_le.1 hres).1
  have hmain : 56.999*v ≤ Real.exp (δ^2/2)*(Real.exp a - Real.exp b)*x := by
    have h := main_lower_sharp hvlo
    change 56.999*√x ≤ (√x)^2*(Real.exp ((2.8/√x)^2/2) *
      (Real.exp (-12.32/√x)-Real.exp (-69.32/√x))) at h
    rw [Real.sq_sqrt hx0.le, mul_comm x] at h
    simpa only [a,b,δ,v,neg_div] using h
  apply prime_of_budgets_sharp hx' hX' (fun n => gsm a b δ (n/x)) (fun n => gsm_le_one hd hab (n/x))
    hmain (le_refl (55.3*v)) (le_refl (0.001*v)) (le_refl 1) hvert _ hleak
  linarith only [hleft]

/-- Every `x ∈ [10^15, 2·10^19]` has a prime in `(x - 81.64·√x, x]` under RH. -/
theorem exists_prime_in_sqrt_interval_sharp (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1e15 ≤ x) (hX : x ≤ 2e19) :
    ∃ p : ℕ, p.Prime ∧ x - 81.64 * √x < p ∧ (p : ℝ) ≤ x := by
  apply localized_prime_sharp hx hX (rhBelow_of_full_rh hRH _)
  · intro T
    have h := localized_low_zeros_sharp hRH hx hX T
    dsimp only at h
    rwa [show -(12.32/√x) - 57/√x = -(69.32/√x) by ring] at h
  · have hx' : 10^15 ≤ x := by norm_num at hx ⊢; exact hx
    have hX' : x ≤ 10^27 := by norm_num at hX ⊢; linarith only [hX]
    exact gaussian_leak_difference_sharp hx' hX'

#print axioms exists_prime_in_sqrt_interval_sharp

end GrhGoldbach.SharpGap
