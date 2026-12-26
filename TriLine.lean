module

public import TriSmooth

@[expose] public section


/-! Bounds for the Mellin transform of the staircase triangle, and the
explicit-formula error for the averaged smoothing. -/

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
open TernaryGoldbach.Explicit

namespace GrhGoldbach.TriWindow

/-- Antitone majorant of the triangle transform on the critical line. -/
noncomputable def triW (L C T₁ δ t : ℝ) : ℝ :=
  L * C / max C ((L * t) ^ 2) + 2 / max t T₁ * Real.exp (-(δ ^ 2 * (max t T₁) ^ 2 / 2))

/-! ### The single window -/

theorem norm_win_le_width {a₀ L : ℝ} (hL : 0 ≤ L) (ha : a₀ ≤ 0) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖ ≤ L := by
  have hab : a₀ - L ≤ a₀ := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a₀ - L) (b := a₀) (C := (1:ℝ)) (f := fun t : ℝ => cexp (s * t)) (fun t ht => by
      rw [uIoc_of_le hab] at ht
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hs]
      exact Real.exp_le_one_iff.mpr (by linarith only [ht.2, ha]))
  simpa only [show a₀ - (a₀ - L) = L by ring, abs_of_nonneg hL, mul_one, one_mul] using h

theorem norm_win_le_recip {a₀ L : ℝ} (hL : 0 ≤ L) (ha : a₀ ≤ 0) {s : ℂ} (hs : s.re = 1 / 2)
    (him : s.im ≠ 0) :
    ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖ ≤ 2 / |s.im| := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hq := norm_intExp_le' (a := a₀) (b := a₀ - L) hs0
  rw [hs] at hq
  have h1 : Real.exp (a₀ * (1/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : Real.exp ((a₀ - L) * (1/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 < |s.im| := abs_pos.2 him
  calc _ ≤ _ := hq
    _ ≤ 2 / ‖s‖ := div_le_div_of_nonneg_right (by linarith only [h1, h2]) (norm_nonneg _)
    _ ≤ 2 / |s.im| := div_le_div_of_nonneg_left (by norm_num) hpos (Complex.abs_im_le_norm s)

/-! ### The Dirichlet kernel -/

private theorem exp_nat_mul_neg (s : ℂ) (h : ℝ) (j : ℕ) :
    cexp (-(s * (j * h))) = cexp (-(s * h)) ^ j := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem norm_dk_le_one {h : ℝ} (hh : 0 ≤ h) {N : ℕ} {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(∑ j ∈ range N, cexp (-(s * (j * h)))) / N‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [norm_div, Complex.norm_natCast, div_le_one hN']
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j ∈ range N, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.2
        have : (-(s * ((j:ℝ) * h : ℂ))).re = -(s.re * (j * h)) := by
          simp [Complex.mul_re]
        push_cast at this ⊢
        rw [this]
        have : 0 ≤ s.re * (j * h) := mul_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hh)
        linarith
    _ = N := by simp

private theorem sin_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) : x * (255/256) ≤ Real.sin x := by
  have h := Real.sin_gt_sub_cube hx
  have hx2 : x ^ 2 ≤ 1/64 := by nlinarith
  have hx3 : x ^ 3 ≤ x * (1/64) := by
    rw [pow_succ]; nlinarith
  linarith

private theorem abs_sin_lower {y : ℝ} (hy : y ≠ 0) (hy' : |y| ≤ 1/8) :
    |y| * (255/256) ≤ |Real.sin y| := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [abs_of_neg hneg]
    have := sin_lower (x := -y) (by linarith) (by rw [abs_of_neg hneg] at hy'; exact hy')
    rw [Real.sin_neg] at this
    have : Real.sin y ≤ 0 := by linarith
    rw [abs_of_nonpos this]; linarith
  · rw [abs_of_pos hpos] at hy' ⊢
    have := sin_lower hpos hy'
    rw [abs_of_nonneg (by linarith)]; exact this

private theorem exp_half_small {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 0.000001) :
    Real.exp (h / 2) ≤ 1.000001 := by
  refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The Dirichlet kernel decays like `1/(L|γ|)` below the first alias. -/
theorem norm_dk_le_recip {L : ℝ} {N : ℕ} (hN : 0 < N) (hL : 0 < L) (hh : L / N ≤ 0.000001)
    {s : ℂ} (hs : s.re = 1 / 2) (him : s.im ≠ 0) (hT : |s.im| * (L / N) ≤ 1 / 8) :
    ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖ ≤ 2.007852 / (L * |s.im|) := by
  set h := L / N with hhdef
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < h := div_pos hL hN'
  have hNh : (N:ℝ) * h = L := by rw [hhdef]; field_simp
  set r := cexp (-(s * h)) with hr
  have hre : (-(s * (h:ℂ))).re = -(h/2) := by simp [Complex.mul_re, hs]; ring
  have him' : (-(s * (h:ℂ))).im = -(s.im * h) := by simp [Complex.mul_im]
  have hrn : ‖r‖ = Real.exp (-(h/2)) := by rw [hr, Complex.norm_exp, hre]
  have hr1 : r ≠ 1 := by
    intro h1
    have : ‖r‖ < 1 := by rw [hrn]; exact Real.exp_lt_one_iff.2 (by linarith)
    rw [h1, norm_one] at this; exact lt_irrefl _ this
  have hsum : ∑ j ∈ range N, cexp (-(s * (j * h))) = (r ^ N - 1) / (r - 1) := by
    rw [← geom_sum_eq hr1]
    exact Finset.sum_congr rfl fun j _ => by rw [hr]; exact_mod_cast exp_nat_mul_neg s h j
  have hnum : ‖r ^ N - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hrn, norm_one]
    have : Real.exp (-(h/2)) ^ N ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    linarith
  have hden : Real.exp (-(h/2)) * (|s.im| * h * (255/256)) ≤ ‖r - 1‖ := by
    have him_r : (r - 1).im = Real.exp (-(h/2)) * Real.sin (-(s.im * h)) := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, hr, Complex.exp_im, hre, him']
    have h1 := Complex.abs_im_le_norm (r - 1)
    rw [him_r, abs_mul, abs_of_pos (Real.exp_pos _), Real.sin_neg, abs_neg] at h1
    have hy0 : s.im * h ≠ 0 := mul_ne_zero him hh0.ne'
    have hy1 : |s.im * h| ≤ 1/8 := by rw [abs_mul, abs_of_pos hh0]; exact hT
    have h2 := abs_sin_lower hy0 hy1
    rw [abs_mul, abs_of_pos hh0] at h2
    exact le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h1
  have hpos : 0 < Real.exp (-(h/2)) * (|s.im| * h * (255/256)) := by
    have := abs_pos.2 him; positivity
  rw [hsum, norm_div, Complex.norm_natCast, norm_div]
  have hq : ‖r ^ N - 1‖ / ‖r - 1‖ ≤ 2 / (Real.exp (-(h/2)) * (|s.im| * h * (255/256))) :=
    div_le_div₀ (by norm_num) hnum hpos hden
  have he := exp_half_small hh0.le hh
  have hexp : Real.exp (-(h/2)) * Real.exp (h/2) = 1 := by rw [← Real.exp_add]; simp
  have hL' : 0 < L * |s.im| := mul_pos hL (abs_pos.2 him)
  calc ‖r ^ N - 1‖ / ‖r - 1‖ / N ≤ 2 / (Real.exp (-(h/2)) * (|s.im| * h * (255/256))) / N :=
        div_le_div_of_nonneg_right hq hN'.le
    _ = 2 * Real.exp (h/2) * (256/255) / (L * |s.im|) := by
        rw [← hNh]
        field_simp
        try (rw [← hexp]; ring)
        try exact hexp.symm
    _ ≤ 2.007852 / (L * |s.im|) := by
        apply div_le_div_of_nonneg_right _ hL'.le
        nlinarith

/-- The transform of the staircase triangle on the critical line. -/
theorem norm_Mtri_line {a₀ L δ C T₁ : ℝ} {N : ℕ} (hN : 0 < N) (ha : a₀ ≤ 0) (hL : 0 < L)
    (hh : L / N ≤ 0.000001) (hC : 4.02 ≤ C) (hT : T₁ * (L / N) = 1 / 8)
    {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Mtri a₀ L (L / N) δ N s‖ ≤ Real.exp (δ ^ 2 / 8) * triW L C T₁ δ |s.im| := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < L / N := div_pos hL hN'
  have hT0 : 0 < T₁ := by
    by_contra hc; push Not at hc
    have : T₁ * (L / N) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hh0.le
    linarith
  rw [Mtri_factor, norm_mul, norm_mul, norm_cexp_gauss, hs]
  set γ := s.im
  have hg : Real.exp (δ ^ 2 * ((1/2:ℝ) ^ 2 - γ ^ 2) / 2) =
      Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) := by
    rw [← Real.exp_add, sq_abs]; congr 1; ring
  rw [hg]
  set I := ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖
  set D := ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖
  have hI0 : 0 ≤ I := norm_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  have hIL : I ≤ L := norm_win_le_width hL.le ha hs
  have hD1 : D ≤ 1 := norm_dk_le_one hh0.le (by rw [hs]; norm_num)
  have hG1 : Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := sq_nonneg (δ * |γ|); nlinarith)
  have hC0 : 0 < C := by linarith
  have hmaxC : 0 < max C ((L * |γ|) ^ 2) := lt_of_lt_of_le hC0 (le_max_left _ _)
  have hfirst0 : 0 ≤ L * C / max C ((L * |γ|) ^ 2) := by positivity
  have hsecond0 : 0 ≤ 2 / max |γ| T₁ * Real.exp (-(δ ^ 2 * (max |γ| T₁) ^ 2 / 2)) := by
    have : 0 < max |γ| T₁ := lt_of_lt_of_le hT0 (le_max_right _ _)
    positivity
  have he8 : 0 < Real.exp (δ ^ 2 / 8) := Real.exp_pos _
  unfold triW
  by_cases hbig : T₁ < |γ|
  · -- above the alias cut: only the window decay and the Gaussian
    have hγ0 : γ ≠ 0 := by intro h0; rw [h0, abs_zero] at hbig; linarith
    have hIr : I ≤ 2 / |γ| := norm_win_le_recip hL.le ha hs hγ0
    rw [max_eq_left hbig.le]
    calc Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) * I * D
        ≤ Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) * (2 / |γ|) * 1 := by gcongr
      _ = Real.exp (δ ^ 2 / 8) * (2 / |γ| * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ he8.le
        linarith
  · push Not at hbig
    have hID : I * D ≤ L * C / max C ((L * |γ|) ^ 2) := by
      by_cases hsmall : (L * |γ|) ^ 2 ≤ C
      · rw [max_eq_left hsmall, mul_div_assoc, div_self hC0.ne', mul_one]
        calc I * D ≤ L * 1 := mul_le_mul hIL hD1 hD0 hL.le
          _ = L := mul_one L
      · push Not at hsmall
        have hγ0 : γ ≠ 0 := by
          intro h0; rw [h0, abs_zero, mul_zero] at hsmall; norm_num at hsmall; linarith
        have hγp : 0 < |γ| := abs_pos.2 hγ0
        rw [max_eq_right hsmall.le]
        have hIr : I ≤ 2 / |γ| := norm_win_le_recip hL.le ha hs hγ0
        have hTh : |γ| * (L / N) ≤ 1 / 8 := by
          calc |γ| * (L / N) ≤ T₁ * (L / N) := mul_le_mul_of_nonneg_right hbig hh0.le
            _ = 1 / 8 := hT
        have hDr := norm_dk_le_recip hN hL hh hs hγ0 hTh
        have hLg : 0 < L * |γ| := mul_pos hL hγp
        calc I * D ≤ (2 / |γ|) * (2.007852 / (L * |γ|)) := mul_le_mul hIr hDr hD0 (by positivity)
          _ = 4.015704 / (L * |γ| ^ 2) := by field_simp; ring
          _ ≤ C / (L * |γ| ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = L * C / (L * |γ|) ^ 2 := by field_simp
    calc Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) * I * D
        = Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 * |γ| ^ 2 / 2)) * (I * D) := by ring
      _ ≤ Real.exp (δ ^ 2 / 8) * 1 * (L * C / max C ((L * |γ|) ^ 2)) := by gcongr
      _ ≤ _ := by
        rw [mul_one]
        apply mul_le_mul_of_nonneg_left _ he8.le
        linarith

/-! ### The left vertical line -/

/-- The left-contour integral from a Gaussian-type bound on the transform. -/
theorem norm_integral_hZeta_of_bound {φ : ℝ → ℂ} {M : ℂ → ℂ} (hM : ∀ s, mellin φ s = M s)
    {δ E x : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hx : 0 < x)
    (hb : ∀ y : ℝ, ‖M (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) * (E / ‖(((-1 / 2 : ℝ) : ℂ) + y * I)‖)) :
    ‖∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      x ^ (-(1 / 2) : ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp (δ ^ 2 / 8) * E *
        (√(2 * π) / δ)) := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  set A := c₁ * 82.6 * Real.exp (δ ^ 2 / 8) * E with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * A * Real.exp (-(δ ^ 2 / 2) * y ^ 2) with hg
  have hgi : Integrable g := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre, hM]
    have hζ := norm_logDeriv_zeta_left y
    have hsn1 : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hsre] at this; norm_num at this; linarith
    have hsn2 : |y| ≤ ‖s‖ := by have := Complex.abs_im_le_norm s; rwa [hsim] at this
    have hspos : 0 < ‖s‖ := by linarith
    have hratio : (3 + 37 + 2.6 * |y|) / ‖s‖ ≤ 82.6 := by
      rw [div_le_iff₀ hspos]; nlinarith [abs_nonneg y]
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e3 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖M s‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (3 + 37 + 2.6 * |y|)) * ((Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) *
            (E / ‖s‖)) * x ^ (-1 / 2 : ℝ)) := by
          gcongr
          exact hb y
      _ = x ^ (-1 / 2 : ℝ) * (c₁ * ((3 + 37 + 2.6 * |y|) / ‖s‖) * Real.exp (δ ^ 2 / 8) * E) *
          Real.exp (-(δ ^ 2 / 2) * y ^ 2) := by
          field_simp
      _ ≤ x ^ (-1 / 2 : ℝ) * A * Real.exp (-(δ ^ 2 / 2) * y ^ 2) := by
          rw [hA]; gcongr
      _ = g y := by rw [hg, e3]
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_gaussian]
  have : √(π / (δ ^ 2 / 2)) = √(2 * π) / δ := by
    rw [show π / (δ ^ 2 / 2) = (2 * π) / δ ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hδ.le]
  rw [this]; ring

/-- The vertical constant of the triangle. -/
noncomputable def Etri (a₀ L : ℝ) : ℝ :=
  (Real.exp (-(a₀ / 2)) + Real.exp (-((a₀ - L) / 2))) * Real.exp (L / 2)

theorem norm_Mtri_left {a₀ L δ : ℝ} {N : ℕ} (hL : 0 ≤ L) (y : ℝ) :
    ‖Mtri a₀ L (L / N) δ N (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) *
        (Etri a₀ L / ‖(((-1 / 2 : ℝ) : ℂ) + y * I)‖) := by
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; norm_num at hsre
  rw [Mtri_factor, norm_mul, norm_mul, norm_cexp_gauss, hsre, hsim]
  have hg : Real.exp (δ ^ 2 * ((-1 / 2) ^ 2 - y ^ 2) / 2) =
      Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hg]
  have hI := norm_intExp_le' (a := a₀) (b := a₀ - L) hs0
  rw [hsre] at hI
  have e1 : Real.exp (a₀ * (-1 / 2)) = Real.exp (-(a₀ / 2)) := by congr 1; ring
  have e2 : Real.exp ((a₀ - L) * (-1 / 2)) = Real.exp (-((a₀ - L) / 2)) := by congr 1; ring
  rw [e1, e2] at hI
  have hD : ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖ ≤ Real.exp (L / 2) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp; positivity
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN']
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range N, Real.exp (L / 2) := by
          refine sum_le_sum fun j hj => ?_
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.2
          have hre : (-(s * ((j:ℂ) * ((L / N : ℝ) : ℂ)))).re = j * (L / N) / 2 := by
            simp [Complex.mul_re, hsre]; ring
          rw [hre]
          have hj : (j:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hj).le
          have : (j:ℝ) * (L / N) ≤ L := by
            calc (j:ℝ) * (L / N) ≤ N * (L / N) := mul_le_mul_of_nonneg_right hj (by positivity)
              _ = L := by field_simp
          linarith
      _ = N * Real.exp (L / 2) := by simp
      _ = _ := by ring
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  unfold Etri
  calc Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) * ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖ *
        ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖
      ≤ Real.exp (δ ^ 2 / 8) * Real.exp (-(δ ^ 2 / 2) * y ^ 2) *
          ((Real.exp (-(a₀ / 2)) + Real.exp (-((a₀ - L) / 2))) / ‖s‖) * Real.exp (L / 2) := by
        gcongr
    _ = _ := by ring

/-! ### The explicit-formula error -/

/-- The main term `Mtri(1)` as a real number. -/
noncomputable def mainTri (a₀ L h δ : ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ range N, Real.exp (δ ^ 2 / 2) * (Real.exp (a₀ - j * h) - Real.exp (a₀ - j * h - L))) / N

theorem Mtri_one (a₀ L h δ : ℝ) (N : ℕ) : Mtri a₀ L h δ N 1 = ((mainTri a₀ L h δ N : ℝ) : ℂ) := by
  unfold Mtri mainTri
  rw [Finset.sum_congr rfl fun j _ => Mg_one]
  push_cast; rfl

theorem tsum_tri_err {a₀ L δ x H line tail : ℝ} {N : ℕ} (hH : 0 < H) (hRH : RHBelow H)
    (hδ : 0 < δ) (hL : 0 < L) (ha : a₀ ≤ 0) (hx : 1 ≤ x)
    (hline : ∀ T : ℝ, √x * ∑ u ∈ (zerosRectD zetaF T).filter (fun u => |u.im| ≤ H),
      (multRectD zetaF T u : ℝ) * ‖Mtri a₀ L (L / N) δ N u‖ ≤ line)
    (htail : ∀ j ∈ range N, x * TailBH (a₀ - j * (L / N)) δ H ≤ tail) (htail0 : 0 ≤ tail) :
    |(∑' n : ℕ, Λ n * tri a₀ L (L / N) δ N (n / x)) - mainTri a₀ L (L / N) δ N * x| ≤
        line + tail + x ^ (-(1/2):ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 * Real.exp (δ ^ 2 / 8) *
          Etri a₀ L * (√(2 * π) / δ)) / (2*π) := by
  have hx0 : 0 < x := by linarith only [hx]
  set h := L / N with hhdef
  have hh0 : 0 ≤ h := by positivity
  set φ : ℝ → ℂ := fun u => ((tri a₀ L h δ N u : ℝ) : ℂ) with hφ
  have hgood := goodSmoothing_tri (a₀ := a₀) (N := N) hδ hL.le hh0
  have hM : mellin φ = Mtri a₀ L h δ N := funext (mellin_tri hδ hL.le)
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta hgood hx0
  set I0 := ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hbound (T : ℝ) : ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) *
      (mellin φ u * (x : ℂ) ^ u)‖ ≤ line + tail := by
    set Z := zerosRectD zetaF T with hZ
    set m : ℂ → ℝ := fun u => (multRectD zetaF T u : ℝ) with hm
    have h1 : ‖∑ u ∈ Z, (multRectD zetaF T u : ℂ) * (mellin φ u * (x:ℂ)^u)‖ ≤
        ∑ u ∈ Z, m u * (‖Mtri a₀ L h δ N u‖ * x ^ u.re) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x hx0, hM]
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => |u.im| ≤ H)]
    refine add_le_add ?_ ?_
    · set S := Z.filter (fun u => |u.im| ≤ H)
      have heq (u) (hu : u ∈ S) :
          m u * (‖Mtri a₀ L h δ N u‖ * x ^ u.re) = √x * (m u * ‖Mtri a₀ L h δ N u‖) := by
        obtain ⟨hr, him⟩ := Finset.mem_filter.1 hu
        obtain ⟨hz, h0, h1, -⟩ := zerosRectD_zetaF_strip hr
        rw [hRH u hz h0 h1 him, ← Real.sqrt_eq_rpow]; ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      exact hline T
    · set S := Z.filter (fun u => ¬ |u.im| ≤ H)
      have hSZ : S ⊆ Z := Finset.filter_subset _ _
      have him : ∀ u ∈ S, H < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        simp only [Mtri, Finset.range_zero, Finset.sum_empty, zero_div, norm_zero, zero_mul,
          mul_zero, Finset.sum_const_zero]
        exact htail0
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      have hpt : ∀ u ∈ S, m u * (‖Mtri a₀ L h δ N u‖ * x ^ u.re) ≤
          (∑ j ∈ range N, m u * (‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖ * x ^ u.re)) / N := by
        intro u _
        have hn : ‖Mtri a₀ L h δ N u‖ ≤
            (∑ j ∈ range N, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / N := by
          unfold Mtri; rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (norm_sum_le _ _) hN'.le
        calc m u * (‖Mtri a₀ L h δ N u‖ * x ^ u.re)
            ≤ m u * ((∑ j ∈ range N, ‖Mg (a₀ - j * h) (a₀ - j * h - L) δ u‖) / N * x ^ u.re) := by
              have hm0 : 0 ≤ m u := Nat.cast_nonneg _
              have hxr : 0 ≤ x ^ u.re := Real.rpow_nonneg hx0.le _
              gcongr
          _ = _ := by
              rw [div_mul_eq_mul_div, mul_div_assoc', Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_div, Finset.sum_comm]
      rw [div_le_iff₀ hN']
      calc _ ≤ ∑ _j ∈ range N, tail := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hb : a₀ - j * h - L ≤ 0 := by
              have : 0 ≤ (j:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0
              linarith
            exact (tail_sum_gauss hH hδ hb hx S hSZ him).trans (htail j hj)
        _ = tail * N := by simp [mul_comm]
  have h1 : ‖mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x -
        (1 / (2 * π) : ℂ) * I0‖ ≤ line + tail :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hbound (Tk k)
  have hE0 : 0 ≤ Etri a₀ L := by unfold Etri; positivity
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 *
      Real.exp (δ ^ 2 / 8) * Etri a₀ L * (√(2 * π) / δ)) / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_of_bound (fun s => by rw [hM]) hδ hE0 hx0
      (fun y => norm_Mtri_left hL.le y)) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) φ x - Mtri a₀ L h δ N 1 * x =
      -((mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by rw [hM]; ring
  have hfin : ‖SsumG (1 : DirichletCharacter ℂ 1) φ x - Mtri a₀ L h δ N 1 * x‖ ≤
      line + tail + x ^ (-(1 / 2) : ℝ) * ((2 / Real.log 2 + 4.8) * 82.6 *
      Real.exp (δ ^ 2 / 8) * Etri a₀ L * (√(2 * π) / δ)) / (2 * π) := by
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [hφ, SsumG_one_ofReal, Mtri_one] at hfin
  rw [show ((∑' n : ℕ, Λ n * tri a₀ L h δ N (n / x) : ℝ) : ℂ) -
      ((mainTri a₀ L h δ N : ℝ) : ℂ) * (x : ℂ) =
      ((∑' n : ℕ, Λ n * tri a₀ L h δ N (n / x) - mainTri a₀ L h δ N * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at hfin
  exact hfin

end GrhGoldbach.TriWindow
