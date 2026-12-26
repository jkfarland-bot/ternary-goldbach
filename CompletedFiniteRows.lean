module

public import ProfileAssembly
public import ProductPrefix231996122112
public import ProfileGroup0
public import ProfileGroup1
public import ProfileGroup2
public import ProfileGroup3

@[expose] public section

open TernaryGoldbach
namespace GoldbachFinite
theorem completed_of_release (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) : Statement := by
  have bg : BinaryGoldbachUpTo 231996122112 :=
    SmallGoldbach.ProductPrefix231996122112.binaryGoldbachUpTo
  exact ternary_of_profiles rh grh bg
    ProfileGroup0.rows
    ProfileGroup1.rows
    ProfileGroup2.rows
    ProfileGroup3.rows
#print axioms completed_of_release
end GoldbachFinite
