module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Measure.MetricComparison

@[expose] public section

noncomputable section
open Set Function Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpacePatchVolume : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem riemannianVolumeMeasure_preimage_ge_of_curvature_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    {a b K : ℝ} (hK : 0 ≤ K) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2)
    (hterminal : ∀ x (v w : TangentSpace I x),
      (S.metric b).inner x v w =
        g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (U : Set N) (hU : MeasurableSet U) (hinside : U ⊆ range f)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) ^ 3 * K * (b - t)))) *
      riemannianVolumeMeasure J N g U ≤
        riemannianVolumeMeasure I M (S.metric t) (f ⁻¹' U) := by
  have hB : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  let A := (Module.finrank ℝ E : ℝ) ^ 3 * K * (b - t)
  let C := Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * (b - t))
  have hcm : ContMDiff I J ∞ f := hf.contMDiff
  have hpre : MeasurableSet (f ⁻¹' U) := hcm.continuous.measurable hU
  have hmetric (x : M) (v : TangentSpace I x) :
      (S.metric b).inner x v v ≤ C * (S.metric t).inner x v v := by
    have hh := (metric_inner_exp_bounds_of_curvature_bound (I := I) (M := M) (E := E) (H := H)
      S hS hcarrier hregular x (fun u hu => hRm u hu x) hB ht v).2
    rw [Real.sqrt_sq hK, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
    exact hh
  have hvol := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le (I := I) (M := M)
    (S.metric t) (S.metric b) (Real.exp_pos _) hpre (fun x _ => hmetric x)
  have hconst : Real.sqrt (C ^ Module.finrank ℝ E) = Real.exp A := by
    rw [show C = Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * (b - t)) from rfl,
      ← Real.exp_nat_mul, ← Real.exp_half]
    congr 1
    dsimp [A]
    ring
  rw [hconst] at hvol
  have heq := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (I := I) (J := J) (M := M) (N := N) (S.metric b) g f hf hinj hterminal hpre
  rw [image_preimage_eq_of_subset hinside] at heq
  rw [heq] at hvol
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-A)) *
        (ENNReal.ofReal (Real.exp A) * _) :=
      mul_le_mul' le_rfl hvol
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end DifferentialGeometry.RicciFlow
