module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck





variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem ricci2_pcc_eq (g₀ g₁ : SmoothRiemannianMetric I M) :
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
        + (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀) =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 2
              (Equiv.swap (0 : Fin 2) 1)
              (PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁))
            Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulSlotPerm
        - PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ := by
  exact PrincipalCometric.ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum (I := I) (M := M) g₀ g₁




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck
