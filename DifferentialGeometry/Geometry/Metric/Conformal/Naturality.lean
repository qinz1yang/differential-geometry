module

public import DifferentialGeometry.Geometry.Metric.Conformal.VectorField
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem isConformalVectorField_pullbackMetric_iff
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsConformalVectorField (Diffeomorph.pullbackMetric g Φ) X ↔
      IsConformalVectorField g
        ⟨Diffeomorph.pushforward Φ X,
          Diffeomorph.pushforward_contMDiff Φ X.contMDiff⟩ := by
  rw [isConformalVectorField_iff_lieDerivMetric,
    isConformalVectorField_iff_lieDerivMetric]
  have hnatural (x : M) (v w : TangentSpace I x) :
      RicciFlow.DeTurck.lieDerivMetric (Diffeomorph.pullbackMetric g Φ) X x v w =
        RicciFlow.DeTurck.lieDerivMetric g
          ⟨Diffeomorph.pushforward Φ X,
            Diffeomorph.pushforward_contMDiff Φ X.contMDiff⟩
          (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) :=
    DifferentialGeometry.RicciFlow.Pullback.lie_derivative_metric_pullback_natural_under_diffeomorphism_pointwise
      g Φ X X.contMDiff (Diffeomorph.pushforward_contMDiff Φ X.contMDiff) x v w
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ Φ.symm, ?_⟩
    intro y v w
    obtain ⟨x, rfl⟩ := Φ.surjective y
    obtain ⟨v, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    obtain ⟨w, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
    change RicciFlow.DeTurck.lieDerivMetric g _
      (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = _
    rw [← hnatural, hφ, Diffeomorph.pullbackMetric_inner]
    change φ x * g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
      φ (Φ.symm (Φ x)) * g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w)
    rw [Φ.symm_apply_apply]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ Φ, fun x v w => ?_⟩
    rw [hnatural, hφ, Diffeomorph.pullbackMetric_inner]
    rfl

end DifferentialGeometry.Geometry
