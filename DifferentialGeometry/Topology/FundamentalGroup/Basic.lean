module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_map_const {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (c : Z) (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.const X c) x g = 1 := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (p.map continuous_const) = Path.Homotopic.Quotient.refl c
    rw [← Path.Homotopic.Quotient.mk_refl]
    congr 1

end DifferentialGeometry.Topology
