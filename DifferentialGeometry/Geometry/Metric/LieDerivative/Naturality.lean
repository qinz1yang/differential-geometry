module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.CovariantDerivative.Pointwise
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan

public section


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.LieDerivative

open _root_.Bundle
open scoped Manifold ContDiff

open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lie_derivative_metric_pullback_natural_under_diffeomorphism_pointwise
    (g : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (Y : ∀ x : M, TangentSpace I x)
    (hY_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x)))
    (hPush_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y x)))
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)
        ⟨Y, hY_smooth⟩ x v w
      = lieDerivMetric (I := I) g
          ⟨DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y, hPush_smooth⟩ (Φ x)
            (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  rw [cartan_formula_for_lie_deriv_metric (I := I)
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) ⟨Y, hY_smooth⟩ x v w]
  rw [cartan_formula_for_lie_deriv_metric (I := I) g
    ⟨DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y, hPush_smooth⟩ (Φ x)
    (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)]
  change (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x
        ((leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) Y x v) w
      + (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x v
        ((leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) Y x w)
    = g.inner (Φ x) ((leviCivitaConnection (I := I) g)
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x) (mfderiv I I (⇑Φ) x v))
        (mfderiv I I (⇑Φ) x w)
      + g.inner (Φ x) (mfderiv I I (⇑Φ) x v) ((leviCivitaConnection (I := I) g)
        (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ Y) (Φ x) (mfderiv I I (⇑Φ) x w))
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) g Φ x
        ((leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) Y x v) w,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) g Φ x v
        ((leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) Y x w)]
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hY_mdiff : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x :=
    (hY_smooth x).mdifferentiableAt hinfty
  rw [leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ v
      hY_mdiff,
    leviCivitaConnection_covariantDerivative_pullback_pointwise (I := I) g Φ w
      hY_mdiff]

end DifferentialGeometry.Geometry.Metric
