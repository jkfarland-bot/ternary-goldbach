module

public import TernaryGoldbach.Explicit.PsiExplicit
public import TernaryGoldbach.Explicit.WeilLineSum
public import WeightedBound

@[expose] public section


/-! A Gaussian-smoothed staircase triangle.

`tri a₀ L h δ N` is the average of the `N` Gaussian-smoothed windows
`gsm (a₀ - j h) (a₀ - j h - L) δ`, `j < N`. With `h = L / N` it is a
Gaussian-smoothed staircase approximation of a triangle of base `2L`.
Its Mellin transform factors as the Mellin transform of one window times
a Dirichlet kernel, which decays like `1 / (L |γ|)` on the critical line,
so the zero sum converges like `∑ 1/γ²` instead of `∑ 1/|γ|`. -/

open Complex Set Filter MeasureTheory Finset
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt
open TernaryGoldbach.Explicit

namespace GrhGoldbach.TriWindow

/-- The averaged smoothing. -/
noncomputable def tri (a₀ L h δ : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (∑ j ∈ range N, gsm (a₀ - j * h) (a₀ - j * h - L) δ u) / N

/-- Its Mellin transform. -/
noncomputable def Mtri (a₀ L h δ : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (∑ j ∈ range N, Mg (a₀ - j * h) (a₀ - j * h - L) δ s) / N

theorem tri_ofReal (a₀ L h δ : ℝ) (N : ℕ) (u : ℝ) :
    ((tri a₀ L h δ N u : ℝ) : ℂ) =
      (∑ j ∈ range N, ((gsm (a₀ - j * h) (a₀ - j * h - L) δ u : ℝ) : ℂ)) / N := by
  unfold tri; push_cast; rfl

theorem tri_le_one {a₀ L h δ : ℝ} {N : ℕ} (hN : 0 < N) (hδ : 0 < δ) (hL : 0 ≤ L) (u : ℝ) :
    tri a₀ L h δ N u ≤ 1 := by
  unfold tri
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_one hN']
  calc _ ≤ ∑ _j ∈ range N, (1 : ℝ) :=
        sum_le_sum fun j _ => gsm_le_one hδ (by linarith) u
    _ = N := by simp

theorem tri_nonneg {a₀ L h δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hL : 0 ≤ L) (u : ℝ) :
    0 ≤ tri a₀ L h δ N u := by
  unfold tri
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg fun j _ => ?_
  apply intervalIntegral.integral_nonneg
  · exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact fun z _ => (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))

private theorem mellin_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) (s : ℂ)
    (hf : ∀ i ∈ S, MellinConvergent (f i) s) :
    mellin (fun u => ∑ i ∈ S, f i u) s = ∑ i ∈ S, mellin (f i) s := by
  unfold mellin
  simp_rw [Finset.smul_sum]
  exact integral_finset_sum S fun i hi => hf i hi

theorem mellinConvergent_tri {a₀ L h δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hL : 0 ≤ L) (s : ℂ) :
    MellinConvergent (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) s := by
  have e : (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) =
      fun u => (1 / (N : ℂ)) • ∑ j ∈ range N, ((gsm (a₀ - j * h) (a₀ - j * h - L) δ u : ℝ) : ℂ) := by
    funext u; rw [tri_ofReal, smul_eq_mul]; ring
  rw [e]
  apply MellinConvergent.const_smul
  unfold MellinConvergent
  simp_rw [Finset.smul_sum]
  exact integrable_finset_sum _ fun j _ => mellinConvergent_gsm hδ (by linarith) s

theorem mellin_tri {a₀ L h δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hL : 0 ≤ L) (s : ℂ) :
    mellin (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) s = Mtri a₀ L h δ N s := by
  have e : (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) =
      fun u => (1 / (N : ℂ)) • ∑ j ∈ range N, ((gsm (a₀ - j * h) (a₀ - j * h - L) δ u : ℝ) : ℂ) := by
    funext u; rw [tri_ofReal, smul_eq_mul]; ring
  rw [e, mellin_const_smul, mellin_finset_sum _ _ _ fun j _ => mellinConvergent_gsm hδ (by linarith) s]
  unfold Mtri
  rw [smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ => mellin_gsm hδ (by linarith) s]
  ring

theorem differentiable_Mtri (a₀ L h δ : ℝ) (N : ℕ) : Differentiable ℂ (Mtri a₀ L h δ N) := by
  unfold Mtri
  exact (Differentiable.fun_sum fun j _ => differentiable_Mg _ _ _).div_const _

/-- A uniform strip constant. -/
noncomputable def Ktri (a₀ L h δ : ℝ) (N : ℕ) : ℝ :=
  L * Real.exp ((2 * |a₀| + 2 * (N * h) + L) * (3 / 2)) * Real.exp (9 * δ ^ 2 / 8) * Real.exp (1 / 2)

theorem goodSmoothing_tri {a₀ L h δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hL : 0 ≤ L) (hh : 0 ≤ h) :
    GoodSmoothing (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) (Ktri a₀ L h δ N) δ where
  continuousAt := fun y hy => by
    have : (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) =
        fun u => (∑ j ∈ range N, ((gsm (a₀ - j * h) (a₀ - j * h - L) δ u : ℝ) : ℂ)) / N := by
      funext u; exact tri_ofReal _ _ _ _ _ _
    rw [this]
    refine ContinuousAt.div_const ?_ _
    have hc : ∀ j ∈ range N, ContinuousAt
        (fun u => ((gsm (a₀ - j * h) (a₀ - j * h - L) δ u : ℝ) : ℂ)) y := fun j _ =>
      Complex.continuous_ofReal.continuousAt.comp (continuous_gsm hy)
    exact tendsto_finset_sum (range N) hc
  conv := mellinConvergent_tri hδ hL _
  diff := fun s _ => by
    rw [show mellin (fun u => ((tri a₀ L h δ N u : ℝ) : ℂ)) = Mtri a₀ L h δ N from
      funext (mellin_tri hδ hL)]
    exact differentiable_Mtri _ _ _ _ _ s
  c_pos := hδ
  strip := fun s h1 h2 => by
    rw [mellin_tri hδ hL]
    by_cases hN : N = 0
    · subst hN; simp [Mtri]
      unfold Ktri; positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    unfold Mtri
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN']
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range N, Ktri a₀ L h δ N * Real.exp (-(δ * |s.im|)) := by
          refine sum_le_sum fun j hj => ?_
          have hg := (goodSmoothing_gsm hδ (show a₀ - j * h - L ≤ a₀ - j * h by linarith)).strip s h1 h2
          rw [mellin_gsm hδ (by linarith)] at hg
          refine hg.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          have hj' : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hj).le
          have hjh : (j : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hj' hh
          have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
          have habs : |a₀ - j * h| + |a₀ - j * h - L| ≤ 2 * |a₀| + 2 * (N * h) + L := by
            have e1 := abs_sub (a₀) (j * h)
            have e2 := abs_sub (a₀ - j * h) L
            rw [abs_of_nonneg hj0] at e1
            rw [abs_of_nonneg hL] at e2
            linarith
          unfold Ktri
          rw [show a₀ - j * h - (a₀ - j * h - L) = L by ring]
          gcongr
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The window integral after a shift by `j h`. -/
theorem int_shift (a₀ L c : ℝ) (s : ℂ) :
    ∫ w in (a₀ - c - L)..(a₀ - c), cexp (s * w) = cexp (-(s * c)) * ∫ w in (a₀ - L)..a₀, cexp (s * w) := by
  have h := intervalIntegral.integral_comp_sub_right (fun w : ℝ => cexp (s * w)) (a := a₀ - L) (b := a₀) c
  rw [show a₀ - c - L = a₀ - L - c by ring, ← h, ← intervalIntegral.integral_const_mul]
  congr 1; funext w
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `Mtri` factors as one window times a Dirichlet kernel. -/
theorem Mtri_factor (a₀ L h δ : ℝ) (N : ℕ) (s : ℂ) :
    Mtri a₀ L h δ N s = cexp ((δ : ℂ) ^ 2 * s ^ 2 / 2) * (∫ w in (a₀ - L)..a₀, cexp (s * w)) *
      ((∑ j ∈ range N, cexp (-(s * (j * h)))) / N) := by
  unfold Mtri Mg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show a₀ - j * h - L = a₀ - j * h - L from rfl]
  have := int_shift a₀ L (j * h) s
  push_cast at this ⊢
  rw [this]; ring

end GrhGoldbach.TriWindow
