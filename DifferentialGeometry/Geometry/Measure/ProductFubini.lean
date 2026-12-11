module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import DifferentialGeometry.Geometry.Measure.Product

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local instance productFubiniMeasurableM : MeasurableSpace M := borel M
local instance productFubiniBorelM : BorelSpace M := ⟨rfl⟩

private theorem lintegral_cast_measurableSpace {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      ∫⁻ x, f x ∂μ := by
  cases hm
  rfl

theorem lintegral_riemannianVolumeMeasure_prod_real
    (h : SmoothRiemannianMetric I M) {A : M → ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ z, A z.1 * B z.2 ∂(riemannianVolumeMeasure (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × ℝ) (h.prod (euclideanMetric (E := ℝ)))) =
      (∫⁻ x, A x ∂riemannianVolumeMeasure (I := I) (M := M) h) *
        ∫⁻ t, B t ∂(volume : Measure ℝ) := by
  rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq
    (I := I) (M := M) h (h.prod (euclideanMetric (E := ℝ))) (fun y s v w a c => by
      refine (SmoothRiemannianMetric.prod_inner (I := I) (J := 𝓘(ℝ, ℝ)) h
        (euclideanMetric (E := ℝ)) (y, s) (v, a) (w, c)).trans ?_
      change h.inner y v w + inner ℝ a c = h.inner y v w + a * c
      rw [show inner ℝ a c = c * a from rfl]
      ring_nf)]
  rw [lintegral_cast_measurableSpace (BorelSpace.measurable_eq (α := M × ℝ))]
  rw [lintegral_prod]
  · rw [lintegral_congr (fun x => lintegral_const_mul'' (A x) hB.aemeasurable)]
    rw [lintegral_mul_const'' _ hA.aemeasurable]
  · exact ((hA.comp measurable_fst).mul (hB.comp measurable_snd)).aemeasurable

end DifferentialGeometry.Geometry
