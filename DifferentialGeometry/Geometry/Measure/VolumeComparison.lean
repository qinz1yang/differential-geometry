module

public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback

@[expose] public section

noncomputable section

open Set Function MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Measure

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance VolumeComparison.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem riemannianVolumeMeasure_image_le_of_metric_upper
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    {S : Set M} (hS : MeasurableSet S) {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ x ∈ S, ∀ v : TangentSpace I x,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
        C * g.inner x v v) :
    riemannianVolumeMeasure J N h (f '' S) ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g S := by
  let k := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph
    h f hf hinj
  have hk : ∀ (x : M) (v w : TangentSpace I x), k.inner x v w =
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner
      h f hf hinj
  have himage := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    k h f hf hinj hk hS
  rw [← himage]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on
    g k hS hC (fun x hx v => by simpa only [hk x v v] using hcomp x hx v)

theorem riemannianVolumeMeasure_le_image_of_metric_lower
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    {S : Set M} (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ x ∈ S, ∀ v : TangentSpace I x,
      c * g.inner x v v ≤
        h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)) :
    ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g S ≤
      riemannianVolumeMeasure J N h (f '' S) := by
  let k := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph
    h f hf hinj
  have hk : ∀ (x : M) (v w : TangentSpace I x), k.inner x v w =
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner
      h f hf hinj
  have himage := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    k h f hf hinj hk hS
  have hcomp' : ∀ x ∈ S, ∀ v : TangentSpace I x,
      g.inner x v v ≤ c⁻¹ * k.inner x v v := by
    intro x hx v
    calc
      g.inner x v v = c⁻¹ * (c * g.inner x v v) := by
        field_simp [hc.ne']
      _ ≤ c⁻¹ * k.inner x v v :=
        mul_le_mul_of_nonneg_left (by simpa only [hk x v v] using hcomp x hx v)
          (inv_nonneg.mpr hc.le)
  have hle := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on
    k g hS (inv_pos.mpr hc) hcomp'
  have hroot_real : Real.sqrt (c ^ Module.finrank ℝ E) *
      Real.sqrt ((c⁻¹) ^ Module.finrank ℝ E) = 1 := by
    rw [← Real.sqrt_mul (pow_nonneg hc.le _), ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow,
      Real.sqrt_one]
  have hroot : ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
      ENNReal.ofReal (Real.sqrt ((c⁻¹) ^ Module.finrank ℝ E)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hroot_real, _root_.ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g S
        ≤ ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
            (ENNReal.ofReal (Real.sqrt ((c⁻¹) ^ Module.finrank ℝ E)) *
              riemannianVolumeMeasure I M k S) := mul_le_mul' le_rfl hle
    _ = (ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
          ENNReal.ofReal (Real.sqrt ((c⁻¹) ^ Module.finrank ℝ E))) *
            riemannianVolumeMeasure I M k S := by rw [mul_assoc]
    _ = riemannianVolumeMeasure I M k S := by rw [hroot, one_mul]
    _ = riemannianVolumeMeasure J N h (f '' S) := himage

theorem riemannianVolumeMeasure_image_le_of_metric_comparison
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    {S : Set M} (hS : MeasurableSet S) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ x ∈ S, ∀ v : TangentSpace I x,
      c * g.inner x v v ≤
          h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ∧
        h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
          C * g.inner x v v) :
    ENNReal.ofReal (Real.sqrt (c ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g S ≤
      riemannianVolumeMeasure J N h (f '' S) ∧
      riemannianVolumeMeasure J N h (f '' S) ≤
        ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) *
          riemannianVolumeMeasure I M g S := by
  constructor
  · exact riemannianVolumeMeasure_le_image_of_metric_lower g h f hf hinj hS hc
      (fun x hx v => (hcomp x hx v).1)
  · exact riemannianVolumeMeasure_image_le_of_metric_upper g h f hf hinj hS hC
      (fun x hx v => (hcomp x hx v).2)

end DifferentialGeometry.Geometry.Measure
