module

public import FiniteAtHeightSin

@[expose] public section


open Real TernaryGoldbach
namespace GoldbachFinite

/-- Finite cost of lowering the large-odd theorem to 2 * 10^19. With the
`51.4·√x` window of `TriGap` below `1.2·10^19` and the `40.2·√x` window of
`TriSinGap` above it, the binary input stops at 180456514560 (it was
564383557524 with the uniform `126.2·√x` window). -/
theorem through_two_e19_of_rh (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 180456514560) : TernaryGoldbachUpTo (2*10^19) :=
  through_two_e19_sin rh bg

#print axioms through_two_e19_of_rh
end GoldbachFinite
