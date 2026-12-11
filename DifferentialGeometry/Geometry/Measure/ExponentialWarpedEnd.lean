module

public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity.LinearChange
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.EuclideanHalfSpace
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.ExponentialProduct
public import DifferentialGeometry.Geometry.Measure.ProductMetric
public import DifferentialGeometry.Analysis.Integration.Measure.MeasureCast
public import DifferentialGeometry.Geometry.Metric.Product.SurfaceProductVolume

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exponential_metric_congruence
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1)
    (v w : TangentSpace (I.prod (𝓡∂ 1)) p) :
    (g.exponentialWarpedEnd κ).inner p v w =
      (g.exponentialWarpedEnd 0).inner p
        ((Real.exp (-κ * p.2.val 0) • v.1, v.2) : E × EuclideanSpace ℝ (Fin 1))
        ((Real.exp (-κ * p.2.val 0) • w.1, w.2) : E × EuclideanSpace ℝ (Fin 1)) := by
  erw [SmoothRiemannianMetric.exponentialWarpedEnd_inner,
    SmoothRiemannianMetric.exponentialWarpedEnd_inner]
  have he : Real.exp (-κ * p.2.val 0) ^ 2 = Real.exp (-2 * κ * p.2.val 0) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hscale (a : ℝ) (u z : TangentSpace I p.1) :
      g.inner p.1 (a • u) (a • z) = a ^ 2 * g.inner p.1 u z := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
  erw [hscale]
  rw [he]

private theorem exponential_density_pow [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1) :
    Analysis.Integration.Measure.riemannianVolumeDensity (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p =
      Real.exp (-κ * p.2.val 0) ^ Module.finrank ℝ E := by
  let L : TangentSpace (I.prod (𝓡∂ 1)) p →ₗ[ℝ] TangentSpace (I.prod (𝓡∂ 1)) p :=
    (Real.exp (-κ * p.2.val 0) • (LinearMap.id : E →ₗ[ℝ] E)).prodMap
      (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
  have hL (v w : TangentSpace (I.prod (𝓡∂ 1)) p) :
      (g.exponentialWarpedEnd κ).inner p v w =
        (g.exponentialWarpedEnd 0).inner p (L v) (L w) :=
    exponential_metric_congruence g κ p v w
  rw [Analysis.Integration.Measure.riemannianVolumeDensity_apply_of_mem_chart_source
      (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p
      (mem_chart_source _ p),
    Analysis.Integration.Measure.VolumeDensity.chartDensity_eq_abs_det_mul_of_inner_eq
      (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p p
      (mem_chart_source _ p) L hL]
  rw [mul_div_cancel_right₀ _
    (ne_of_gt (Analysis.Integration.Measure.Chart.chartDensity_pos (g.exponentialWarpedEnd 0) p
      (mem_chart_source _ p)))]
  have hd : LinearMap.det L = Real.exp (-κ * p.2.val 0) ^ Module.finrank ℝ E := by
    dsimp [L]
    erw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    ring
  rw [hd, abs_of_pos (pow_pos (Real.exp_pos _) _)]

theorem withDensity_prod_snd_apply_prod {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite ν] (f : B → ℝ≥0∞) (hf : Measurable f)
    (s : Set A) (t : Set B) (ht : MeasurableSet t) :
    (μ.prod ν).withDensity (fun p => f p.2) (s ×ˢ t) =
      μ s * ∫⁻ y in t, f y ∂ν := by
  rw [← prod_withDensity_right hf, Measure.prod_prod, withDensity_apply f ht]

theorem riemannianVolumeDensity_exponentialWarpedEnd [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1) :
    Analysis.Integration.Measure.riemannianVolumeDensity (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p =
      Real.exp (-(Module.finrank ℝ E : ℝ) * κ * p.2.val 0) := by
  rw [exponential_density_pow, ← Real.exp_nat_mul]
  congr 1
  ring

theorem riemannianVolumeMeasure_exponentialWarpedEnd [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) =
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd 0)).withDensity
          (fun p => ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * κ * p.2.val 0))) := by
  rw [Analysis.Integration.Measure.riemannianVolumeMeasure_eq_withDensity (g.exponentialWarpedEnd 0)
    (g.exponentialWarpedEnd κ)]
  congr 1
  funext p
  rw [riemannianVolumeDensity_exponentialWarpedEnd]

section

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (EuclideanHalfSpace 1) := borel (EuclideanHalfSpace 1)
private local instance : BorelSpace (EuclideanHalfSpace 1) := ⟨rfl⟩

theorem riemannianVolumeMeasure_exponentialWarpedEnd_prod [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) {p | p.2.val 0 ∈ T} =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g Set.univ *
        ∫⁻ r in T, ENNReal.ofReal
          (Real.exp (-(Module.finrank ℝ E : ℝ) * κ * r)) ∂volume.restrict (Set.Ici 0) := by
  let ν := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 1) (EuclideanHalfSpace 1)
    (euclideanHalfSpaceMetric 1)
  let : SigmaFinite ν := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_sigmaFinite (euclideanHalfSpaceMetric 1)
  let fr : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * κ * r))
  let fB : EuclideanHalfSpace 1 → ℝ≥0∞ := fun r => fr (r.val 0)
  let f : M × EuclideanHalfSpace 1 → ℝ≥0∞ := fun p => fB p.2
  have hd : Measurable (fun r : EuclideanHalfSpace 1 => r.val 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      continuous_subtype_val).borel_measurable
  have hfr : Measurable fr := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Real.measurable_exp.comp (by fun_prop)
  have hfB : Measurable fB := hfr.comp hd
  have hf : Measurable f := hfB.comp measurable_snd
  have hdens : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
      (g.exponentialWarpedEnd κ) =
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd 0)).withDensity f := by
    rw [riemannianVolumeMeasure_exponentialWarpedEnd]
  let T' : Set (EuclideanHalfSpace 1) := {r | r.val 0 ∈ T}
  have hT' : MeasurableSet T' := hd hT
  have hset : {p : M × EuclideanHalfSpace 1 | p.2.val 0 ∈ T} = Set.univ ×ˢ T' := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, T']
  have hmap := setLIntegral_map (μ := ν) (g := fun r : EuclideanHalfSpace 1 => r.val 0)
    (s := T) (f := fr) hT hfr hd
  rw [Analysis.Integration.Measure.Riemannian.map_riemannianVolumeMeasure_halfLine_depth] at hmap
  have hborel : Prod.instMeasurableSpace = borel (M × EuclideanHalfSpace 1) :=
    BorelSpace.measurable_eq (α := M × EuclideanHalfSpace 1)
  rw [hdens, SmoothRiemannianMetric.exponentialWarpedEnd_zero_eq_prod,
    ProductMetric.riemannianVolumeMeasure_prod, DifferentialGeometry.Geometry.Measure.cast_measure_withDensity hborel,
    DifferentialGeometry.Analysis.Integration.Measure.measure_cast_apply hborel, hset,
    withDensity_prod_snd_apply_prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) ν fB hfB Set.univ T' hT']
  exact congrArg (fun x => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g Set.univ * x) hmap.symm

end

end DifferentialGeometry.Geometry.Measure
