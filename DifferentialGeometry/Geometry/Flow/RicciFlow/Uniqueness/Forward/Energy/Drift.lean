module

public import DifferentialGeometry.Geometry.Curvature.RicciAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Remainder
public import DifferentialGeometry.Analysis.Multilinear.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.LowerTriNorm
import all DifferentialGeometry.Geometry.Curvature.RicciAction

@[expose] public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
section Core

variable {x : M}

omit [SigmaCompactSpace M] in
theorem ricciDrift_sub (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    ricciDrift (I := I) g₁ x - ricciDrift (I := I) g₂ x =
      driftSlots (I := I)
        (lowerTri (I := I)
          (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x)
          (riemannOp (metricCov (I := I) g₁) x)) +
      driftSlots (I := I)
        (lowerTri (I := I) (metricRicciAt (I := I) g₂ x)
          (rmDiffVec (I := I) g₁ g₂ x)) := by
  rw [ricciDrift, ricciDrift, driftSlots_sub, DifferentialGeometry.Analysis.lowerTri_sub, driftSlots_add]
  rfl

end Core

section Components

variable [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciDrift_low
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv) :
    lowOfComp (I := I) g basis
        (fun i j k l =>
          (∑ p : Idx,
            (∑ a : Idx, gInv p a *
              metricRicciAt (I := I) g x (vec2 (I := I) (basis i) (basis a))) *
            metricRm04At (I := I) g x
              (vec4 (I := I) (basis p) (basis j) (basis k) (basis l))) +
          (∑ p : Idx,
            (∑ a : Idx, gInv p a *
              metricRicciAt (I := I) g x (vec2 (I := I) (basis j) (basis a))) *
            metricRm04At (I := I) g x
              (vec4 (I := I) (basis i) (basis p) (basis k) (basis l))) +
          (∑ p : Idx,
            (∑ a : Idx, gInv p a *
              metricRicciAt (I := I) g x (vec2 (I := I) (basis k) (basis a))) *
            metricRm04At (I := I) g x
              (vec4 (I := I) (basis i) (basis j) (basis p) (basis l))) +
          (∑ p : Idx,
            (∑ a : Idx, gInv p a *
              metricRicciAt (I := I) g x (vec2 (I := I) (basis l) (basis a))) *
            metricRm04At (I := I) g x
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis p)))) =
      ricciDrift (I := I) g x := by
  apply lowOfComp_ext (I := I)
  intro i j k l
  exact ricciDrift_comp (I := I) g basis gInv hinv i j k l

end Components

end DifferentialGeometry.RicciFlow
