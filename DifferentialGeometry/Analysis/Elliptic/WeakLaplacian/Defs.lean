module
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceWeakLaplacianDefs : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace Geometry.Operator

structure IsLaplacianLEDistributionalOn
    (g : SmoothRiemannianMetric I M) (u b : M → Real) (U : Set M) : Prop where
  isOpen : IsOpen U
  function_locallyIntegrableOn : LocallyIntegrableOn u U
    (riemannianVolumeMeasure (I := I) (M := M) g)
  bound_locallyIntegrableOn : LocallyIntegrableOn b U
    (riemannianVolumeMeasure (I := I) (M := M) g)
  test_le : ∀ φ : C^∞⟮I, M; Real⟯,
    φ ∈ compactlySupportedSmoothFunctions I M →
    tsupport (φ : M → Real) ⊆ U →
    (∀ x : M, 0 ≤ φ x) →
    (∫ x, u x * ΔG (I := I) g φ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      ∫ x, b x * φ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)

end Geometry.Operator
end DifferentialGeometry
end
end
