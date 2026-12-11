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
import all Mathlib.Basic.FunLike.Basic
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
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceWeakLaplacianDefs : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace Analysis.Elliptic.WeakLaplacian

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

end Analysis.Elliptic.WeakLaplacian
end DifferentialGeometry
end

section LipschitzSupersolutionBody

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Elliptic.WeakLaplacian.IsLaplacianLEDistributionalOn

open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem neg_integral_bound_mul_le_integral_gradient_pairing
    (g : SmoothRiemannianMetric I M)
    {u b : M → Real} {U : Set M} {L : NNReal}
    (h : IsLaplacianLEDistributionalOn (I := I) g u b U)
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) *
      riemannianEDistOf (I := I) g x y)
    (φ : C^∞⟮I, M; Real⟯)
    (hφ : φ ∈ compactlySupportedSmoothFunctions I M)
    (hφU : tsupport (φ : M → Real) ⊆ U)
    (hφ0 : ∀ x : M, 0 ≤ φ x) :
    -(∫ x, b x * φ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      ∫ x, tangentSectionAction (I := I) (gradG (I := I) g φ) u x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hgrad_cs : HasCompactSupport
      (gradG (I := I) g φ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
    hasCompactSupport_grad_g (I := I) g φ hφ
  have hgreen :=
    (integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      (I := I) g (gradG (I := I) g φ) hgrad_cs hu).2
  calc
    -(∫ x, b x * φ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
        -(∫ x, u x * ΔG (I := I) g φ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) :=
      neg_le_neg (h.test_le φ hφ hφU hφ0)
    _ = ∫ x, tangentSectionAction (I := I) (gradG (I := I) g φ) u x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      simpa only [Δ_g_def] using hgreen.symm

theorem integral_gradient_pairing_nonneg
    (g : SmoothRiemannianMetric I M)
    {u : M → Real} {U : Set M} {L : NNReal}
    (h : IsLaplacianLEDistributionalOn (I := I) g u (fun _ ↦ 0) U)
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) *
      riemannianEDistOf (I := I) g x y)
    (φ : C^∞⟮I, M; Real⟯)
    (hφ : φ ∈ compactlySupportedSmoothFunctions I M)
    (hφU : tsupport (φ : M → Real) ⊆ U)
    (hφ0 : ∀ x : M, 0 ≤ φ x) :
    0 ≤ ∫ x, tangentSectionAction (I := I) (gradG (I := I) g φ) u x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  simpa only [zero_mul, integral_zero, neg_zero] using
    h.neg_integral_bound_mul_le_integral_gradient_pairing
      (I := I) g hu φ hφ hφU hφ0

end DifferentialGeometry.Analysis.Elliptic.WeakLaplacian.IsLaplacianLEDistributionalOn

end

end LipschitzSupersolutionBody
end
