module

public import TriLine
public import TrigPoly

@[expose] public section

/-! The staircase triangle transform keeps its `sin²` shape on the critical line:
`‖Mtri(1/2+iτ)‖ ≲ (2|sin(τL/2)| + L/2)² / (L τ²)`. -/

open Complex Finset Real
open scoped Interval

namespace GrhGoldbach.TriWindow

/-- `‖1 - e^{-sc}‖ ≤ 2|sin(τc/2)| + c/2` on the critical line. -/
theorem norm_one_sub_exp_line {s : ℂ} (hs : s.re = 1 / 2) {c : ℝ} (hc : 0 ≤ c) :
    ‖1 - cexp (-(s * c))‖ ≤ 2 * |Real.sin (s.im * c / 2)| + c / 2 := by
  have hsplit : -(s * (c:ℂ)) = ((-(c/2) : ℝ) : ℂ) + I * ((-(s.im * c) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hs]; ring
  rw [hsplit, Complex.exp_add]
  set e := cexp (I * ((-(s.im * c) : ℝ) : ℂ)) with he
  have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_I_mul_ofReal]
  have h1 : (1:ℂ) - cexp ((-(c/2) : ℝ)) * e = (1 - e) + e * (1 - cexp ((-(c/2) : ℝ))) := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have ha : ‖1 - e‖ = 2 * |Real.sin (s.im * c / 2)| := by
    rw [norm_sub_rev, he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two]
    congr 1
    rw [show -(s.im * c) / 2 = -(s.im * c / 2) by ring, Real.sin_neg, abs_neg]
  have hb : ‖e * (1 - cexp ((-(c/2) : ℝ)))‖ ≤ c / 2 := by
    rw [norm_mul, hen, one_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hle : Real.exp (-(c/2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith)]
    have := Real.add_one_le_exp (-(c/2))
    linarith
  linarith

private theorem exp_nat_mul_neg' (s : ℂ) (h : ℝ) (j : ℕ) :
    cexp (-(s * (j * h))) = cexp (-(s * h)) ^ j := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- The window factor. -/
theorem norm_win_le_sin {a₀ L : ℝ} (hL : 0 ≤ L) (ha : a₀ ≤ 0) {s : ℂ} (hs : s.re = 1 / 2)
    (him : s.im ≠ 0) :
    ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖ ≤ (2 * |Real.sin (s.im * L / 2)| + L / 2) / |s.im| := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  rw [integral_exp_mul_complex hs0, norm_div]
  have hfac : cexp (s * a₀) - cexp (s * ↑(a₀ - L)) = cexp (s * a₀) * (1 - cexp (-(s * L))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul]
  have hn : ‖cexp (s * a₀)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    simp [Complex.mul_re, hs]; linarith
  have hnum := norm_one_sub_exp_line hs hL
  have hpos : 0 < |s.im| := abs_pos.2 him
  calc ‖cexp (s * a₀)‖ * ‖1 - cexp (-(s * L))‖ / ‖s‖
      ≤ 1 * (2 * |Real.sin (s.im * L / 2)| + L / 2) / |s.im| := by
        apply div_le_div₀ (by positivity) (mul_le_mul hn hnum (norm_nonneg _) zero_le_one) hpos
          (Complex.abs_im_le_norm s)
    _ = _ := by rw [one_mul]

/-- The Dirichlet kernel factor. -/
theorem norm_dk_le_sin {L : ℝ} {N : ℕ} (hN : 0 < N) (hL : 0 < L) (hh : L / N ≤ 0.000001)
    {s : ℂ} (hs : s.re = 1 / 2) (him : s.im ≠ 0) (hT : |s.im| * (L / N) ≤ 0.07) :
    ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖ ≤
      1.00082 * (2 * |Real.sin (s.im * L / 2)| + L / 2) / (L * |s.im|) := by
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
    exact Finset.sum_congr rfl fun j _ => by rw [hr]; exact_mod_cast exp_nat_mul_neg' s h j
  have hrN : r ^ N = cexp (-(s * L)) := by
    rw [hr, ← Complex.exp_nat_mul]; congr 1; rw [← hNh]; push_cast; ring
  have hnum : ‖r ^ N - 1‖ ≤ 2 * |Real.sin (s.im * L / 2)| + L / 2 := by
    rw [hrN, norm_sub_rev]; exact norm_one_sub_exp_line hs hL.le
  set y := |s.im| * h with hy
  have hy0 : 0 < y := mul_pos (abs_pos.2 him) hh0
  have hy1 : y ≤ 0.07 := hT
  have hden : Real.exp (-(h/2)) * (y * 0.999183) ≤ ‖r - 1‖ := by
    have him_r : (r - 1).im = Real.exp (-(h/2)) * Real.sin (-(s.im * h)) := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, hr, Complex.exp_im, hre, him']
    have h1 := Complex.abs_im_le_norm (r - 1)
    rw [him_r, abs_mul, abs_of_pos (Real.exp_pos _), Real.sin_neg, abs_neg] at h1
    have hsy : y * 0.999183 ≤ |Real.sin (s.im * h)| := by
      have hx : |s.im * h| = y := by rw [abs_mul, abs_of_pos hh0]
      have hsy0 : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_gt_three])
      have hsabs : |Real.sin (s.im * h)| = Real.sin y := by
        rcases le_total 0 (s.im * h) with hp | hn
        · have e : s.im * h = y := by rw [← hx, abs_of_nonneg hp]
          rw [e, abs_of_nonneg hsy0]
        · have e : s.im * h = -y := by rw [← hx, abs_of_nonpos hn]; ring
          rw [e, Real.sin_neg, abs_neg, abs_of_nonneg hsy0]
      rw [hsabs]
      have h3 := Real.sin_ge_sub_cube hy0.le
      have hy2 : y ^ 2 ≤ 0.0049 := by nlinarith
      have : y ^ 3 ≤ 0.0049 * y := by nlinarith
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hsy (Real.exp_pos _).le) h1
  have hpos : 0 < Real.exp (-(h/2)) * (y * 0.999183) := by positivity
  rw [hsum, norm_div, Complex.norm_natCast, norm_div]
  have hq : ‖r ^ N - 1‖ / ‖r - 1‖ ≤
      (2 * |Real.sin (s.im * L / 2)| + L / 2) / (Real.exp (-(h/2)) * (y * 0.999183)) :=
    div_le_div₀ (by positivity) hnum hpos hden
  have he : Real.exp (h / 2) ≤ 1.000001 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hexp : Real.exp (-(h/2)) * Real.exp (h/2) = 1 := by rw [← Real.exp_add]; simp
  have hL' : 0 < L * |s.im| := mul_pos hL (abs_pos.2 him)
  set A := 2 * |Real.sin (s.im * L / 2)| + L / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  calc ‖r ^ N - 1‖ / ‖r - 1‖ / N ≤ A / (Real.exp (-(h/2)) * (y * 0.999183)) / N :=
        div_le_div_of_nonneg_right hq hN'.le
    _ = Real.exp (h/2) * A / 0.999183 / (L * |s.im|) := by
        rw [hy, ← hNh]
        have he0 : Real.exp (-(h/2)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
        rw [mul_assoc, hexp, mul_one]
    _ ≤ 1.00082 * A / (L * |s.im|) := by
        apply div_le_div_of_nonneg_right _ hL'.le
        rw [div_le_iff₀ (by norm_num)]
        nlinarith

/-- The transform of the staircase triangle keeps its `sin²` shape. -/
theorem norm_Mtri_sin {a₀ L δ : ℝ} {N : ℕ} (hN : 0 < N) (ha : a₀ ≤ 0) (hL : 0 < L)
    (hh : L / N ≤ 0.000001) {s : ℂ} (hs : s.re = 1 / 2) (him : s.im ≠ 0)
    (hT : |s.im| * (L / N) ≤ 0.07) :
    ‖Mtri a₀ L (L / N) δ N s‖ ≤
      Real.exp (δ ^ 2 / 8) * (1.00082 * (2 * |Real.sin (s.im * L / 2)| + L / 2) ^ 2 /
        (L * s.im ^ 2)) := by
  rw [Mtri_factor, norm_mul, norm_mul, TernaryGoldbach.Explicit.norm_cexp_gauss, hs]
  set γ := s.im
  have hg : Real.exp (δ ^ 2 * ((1/2:ℝ) ^ 2 - γ ^ 2) / 2) ≤ Real.exp (δ ^ 2 / 8) := by
    apply Real.exp_le_exp.2
    have := sq_nonneg (δ * γ); nlinarith
  have hI := norm_win_le_sin hL.le ha hs him
  have hD := norm_dk_le_sin hN hL hh hs him hT
  have hγ : 0 < |γ| := abs_pos.2 him
  set A := 2 * |Real.sin (γ * L / 2)| + L / 2
  have hA0 : 0 ≤ A := by positivity
  calc Real.exp (δ ^ 2 * ((1/2:ℝ) ^ 2 - γ ^ 2) / 2) * ‖∫ w in (a₀ - L)..a₀, cexp (s * w)‖ *
        ‖(∑ j ∈ range N, cexp (-(s * (j * ((L / N : ℝ) : ℂ))))) / N‖
      ≤ Real.exp (δ ^ 2 / 8) * (A / |γ|) * (1.00082 * A / (L * |γ|)) := by
        gcongr
    _ = Real.exp (δ ^ 2 / 8) * (1.00082 * A ^ 2 / (L * γ ^ 2)) := by
        rw [← sq_abs γ]; field_simp

#print axioms norm_Mtri_sin

end GrhGoldbach.TriWindow
