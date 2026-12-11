module

public import DifferentialGeometry.Analysis.Integration.Measure.Pullback
public import DifferentialGeometry.Geometry.Bundle.VectorField.Pushforward
public import DifferentialGeometry.Geometry.Operator.Scalar.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open Bundle MeasureTheory
open Geometry.Operator
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_inner_gradientFun_pullbackMetric
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (f : M → ℝ) (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (X : ∀ x : M, TangentSpace I x) :
    (∫ x, (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x
      (gradientFun (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) (f ∘ Φ) x) (X x)
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ)) =
      ∫ y, g.inner y (gradientFun g f y) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X y)
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
  have hpoint (x : M) : (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ).inner x
      (gradientFun (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) (f ∘ Φ) x) (X x) =
      g.inner (Φ x) (gradientFun g f (Φ x)) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X (Φ x)) :=
    (inner_gradientFun (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) (f ∘ Φ) x (X x)).trans
      ((mvfderiv_comp_apply x (hf (Φ x))
          (Φ.contMDiff.mdifferentiableAt (by decide)) (X x)).trans
        ((inner_gradientFun g f (Φ x) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X (Φ x))).trans
          (congrArg (fun v : TangentSpace I (Φ x) => mvfderiv I f (Φ x) v)
            (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image Φ X x))).symm)
  have he : MeasurableEmbedding (Φ.symm : M → M) :=
    Φ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [riemannianVolumeMeasure_pullback, he.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    (hpoint (Φ.symm y)).trans
      (congrArg (fun z : M => g.inner z (gradientFun g f z) (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ X z))
        (Φ.apply_symm_apply y)))

end DifferentialGeometry.Analysis.Integration.Measure
