import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.Pullback.Local

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] [SigmaCompactSpace W]

private local instance measW : MeasurableSpace W := borel W
private local instance borelW : BorelSpace W := ⟨rfl⟩

theorem sqrt_mul_scalar_mul_volume_le_deficit
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    (m : SmoothRiemannianMetric I X) {c T t : ℝ} (hdim : Module.finrank ℝ E = 3)
    (_hTc : 0 < T + c) (ht : 0 < t)
    (hRlow : ∀ x, -(3 / (2 * (T + c))) ≤ metricScalarAt m x)
    (f : W → X) (hf : IsLocalDiffeomorph I I ∞ f)
    (hinj : Function.Injective f) {B : Set W} (hB : MeasurableSet B)
    {kappa : ℝ} (_hκ : 0 ≤ kappa)
    (hkB : ∀ y ∈ B, kappa ≤ metricScalarAt (scaleMetric t⁻¹ (inv_pos.mpr ht)
      (localPullMetric m f hf)) y + 3 * t / (2 * (T + c))) :
    Real.sqrt t * kappa * (riemannianVolumeMeasure I W
      (scaleMetric t⁻¹ (inv_pos.mpr ht) (localPullMetric m f hf)) B).toReal ≤
      (∫ x, metricScalarAt m x ∂(riemannianVolumeMeasure I X m)) +
        3 / (2 * (T + c)) *
          (riemannianVolumeMeasure I X m univ).toReal := by
  let μ := riemannianVolumeMeasure I X m
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := X) _
  set k : ℝ := 3 / (2 * (T + c)) with hk
  have hcont : Continuous (metricScalarAt m) := (metricScalar_smooth m).continuous
  have hint : Integrable (metricScalarAt m) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdef : (∫ x, metricScalarAt m x ∂μ) + 3 / (2 * (T + c)) * (μ univ).toReal =
      ∫ x, (metricScalarAt m x + k) ∂μ := by
    rw [← hk]
    rw [integral_add hint (integrable_const _), integral_const, smul_eq_mul,
      Measure.real_def]
    ring
  have hopen : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hfB : MeasurableSet (f '' B) := hopen.measurableEmbedding.measurableSet_image.mpr hB
  have hnonneg : ∀ x, 0 ≤ metricScalarAt m x + k := fun x => by
    rw [hk]
    linarith [hRlow x]
  have hint2 : Integrable (fun x => metricScalarAt m x + k) μ :=
    hint.add (integrable_const _)
  have hsub : ∫ x in f '' B, (metricScalarAt m x + k) ∂μ ≤
      ∫ x, (metricScalarAt m x + k) ∂μ :=
    setIntegral_le_integral hint2 (Eventually.of_forall hnonneg)
  have hlow : ∀ x ∈ f '' B, kappa / t ≤ metricScalarAt m x + k := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hkB y hy
    rw [metricScalarAt_scaleMetric, inv_inv, metricScalarAt_localPull] at h1
    rw [div_le_iff₀ ht]
    have : 3 * t / (2 * (T + c)) = k * t := by rw [hk]; ring
    rw [this] at h1
    linarith
  have hconst : (kappa / t) * (μ (f '' B)).toReal ≤
      ∫ x in f '' B, (metricScalarAt m x + k) ∂μ := by
    have hfin : μ (f '' B) ≠ ⊤ := measure_ne_top _ _
    have := setIntegral_ge_of_const_le_real hfB hfin hlow hint2.integrableOn
    simpa [Measure.real_def, mul_comm] using this
  have hvol : μ (f '' B) = riemannianVolumeMeasure I W
      (localPullMetric m f hf) B :=
    (Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (localPullMetric m f hf) m f hf hinj (localPullMetric_inner m f hf) hB).symm
  have hscale := volume_scale_apply (I := I) (M := W) t⁻¹ (inv_pos.mpr ht)
    (localPullMetric m f hf) B
  rw [hdim] at hscale
  have hsqrt : Real.sqrt t⁻¹ ^ 3 * t ^ (3 / 2 : ℝ) = 1 := by
    rw [Real.sqrt_inv, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
    rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne']
  have hV : (riemannianVolumeMeasure I W (scaleMetric t⁻¹ (inv_pos.mpr ht)
      (localPullMetric m f hf)) B).toReal =
      Real.sqrt t⁻¹ ^ 3 * (μ (f '' B)).toReal := by
    rw [hscale, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [hdef, hV]
  have hmain : Real.sqrt t * kappa * (Real.sqrt t⁻¹ ^ 3 * (μ (f '' B)).toReal) =
      (kappa / t) * (μ (f '' B)).toReal := by
    have hst : Real.sqrt t * Real.sqrt t⁻¹ ^ 3 = 1 / t := by
      have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      rw [Real.sqrt_inv, inv_pow]
      conv_rhs => rw [← hs]
      field_simp
    calc Real.sqrt t * kappa * (Real.sqrt t⁻¹ ^ 3 * (μ (f '' B)).toReal)
        = (Real.sqrt t * Real.sqrt t⁻¹ ^ 3) * kappa * (μ (f '' B)).toReal := by ring
      _ = _ := by rw [hst]; ring
  rw [hmain]
  exact hconst.trans hsub

end DifferentialGeometry.Geometry.Metric
