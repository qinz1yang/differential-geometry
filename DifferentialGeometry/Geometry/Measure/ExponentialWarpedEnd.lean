import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity.LinearChange
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.Embedding
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.WarpedProduct.Exponential
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
import DifferentialGeometry.Geometry.TensorField.Field
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Metric.WarpedProduct.ExponentialProduct
import DifferentialGeometry.Geometry.Measure.ProductMetric

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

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
    riemannianVolumeDensity (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p =
      Real.exp (-κ * p.2.val 0) ^ Module.finrank ℝ E := by
  let L : TangentSpace (I.prod (𝓡∂ 1)) p →ₗ[ℝ] TangentSpace (I.prod (𝓡∂ 1)) p :=
    (Real.exp (-κ * p.2.val 0) • (LinearMap.id : E →ₗ[ℝ] E)).prodMap
      (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
  have hL (v w : TangentSpace (I.prod (𝓡∂ 1)) p) :
      (g.exponentialWarpedEnd κ).inner p v w =
        (g.exponentialWarpedEnd 0).inner p (L v) (L w) :=
    exponential_metric_congruence g κ p v w
  rw [riemannianVolumeDensity_eq_abs_det_of_inner_eq _ _ p L hL]
  have hd : LinearMap.det L = Real.exp (-κ * p.2.val 0) ^ Module.finrank ℝ E := by
    dsimp [L]
    erw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    ring
  rw [hd, abs_of_pos (pow_pos (Real.exp_pos _) _)]

private theorem cast_measure_apply {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (S : Set X) :
    (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) S = μ S := by
  cases hm
  rfl

private theorem cast_measure_withDensity {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ≥0∞) :
    (@Measure.withDensity X m₂
        (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) f)
      = cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm)
          (@Measure.withDensity X m₁ μ f) := by
  cases hm
  rfl

private theorem withDensity_prod_snd_apply_prod {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite ν] (f : B → ℝ≥0∞) (hf : Measurable f)
    (s : Set A) (t : Set B) (ht : MeasurableSet t) :
    (μ.prod ν).withDensity (fun p => f p.2) (s ×ˢ t) =
      μ s * ∫⁻ y in t, f y ∂ν := by
  rw [← prod_withDensity_right hf, Measure.prod_prod, withDensity_apply f ht]

theorem riemannianVolumeDensity_exponentialWarpedEnd [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) (p : M × EuclideanHalfSpace 1) :
    riemannianVolumeDensity (g.exponentialWarpedEnd 0) (g.exponentialWarpedEnd κ) p =
      Real.exp (-(Module.finrank ℝ E : ℝ) * κ * p.2.val 0) := by
  rw [exponential_density_pow, ← Real.exp_nat_mul]
  congr 1
  ring

theorem riemannianVolumeMeasure_exponentialWarpedEnd [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (κ : ℝ) :
    riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) =
      (riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd 0)).withDensity
          (fun p => ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * κ * p.2.val 0))) := by
  rw [riemannianVolumeMeasure_eq_withDensity (g.exponentialWarpedEnd 0)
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
    riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd κ) {p | p.2.val 0 ∈ T} =
      riemannianVolumeMeasure I M g Set.univ *
        ∫⁻ r in T, ENNReal.ofReal
          (Real.exp (-(Module.finrank ℝ E : ℝ) * κ * r)) ∂volume.restrict (Set.Ici 0) := by
  let ν := riemannianVolumeMeasure (𝓡∂ 1) (EuclideanHalfSpace 1)
    (euclideanHalfSpaceMetric 1)
  let : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite (euclideanHalfSpaceMetric 1)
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
  have hdens : riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
      (g.exponentialWarpedEnd κ) =
      (riemannianVolumeMeasure (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1)
        (g.exponentialWarpedEnd 0)).withDensity f := by
    rw [riemannianVolumeMeasure_exponentialWarpedEnd]
  let T' : Set (EuclideanHalfSpace 1) := {r | r.val 0 ∈ T}
  have hT' : MeasurableSet T' := hd hT
  have hset : {p : M × EuclideanHalfSpace 1 | p.2.val 0 ∈ T} = Set.univ ×ˢ T' := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, T']
  have hmap := setLIntegral_map (μ := ν) (g := fun r : EuclideanHalfSpace 1 => r.val 0)
    (s := T) (f := fr) hT hfr hd
  rw [map_riemannianVolumeMeasure_halfLine_depth] at hmap
  have hborel : Prod.instMeasurableSpace = borel (M × EuclideanHalfSpace 1) :=
    BorelSpace.measurable_eq (α := M × EuclideanHalfSpace 1)
  rw [hdens, SmoothRiemannianMetric.exponentialWarpedEnd_zero_eq_prod,
    riemannianVolumeMeasure_prod, cast_measure_withDensity hborel,
    cast_measure_apply hborel, hset,
    withDensity_prod_snd_apply_prod (riemannianVolumeMeasure I M g) ν fB hfB Set.univ T' hT']
  exact congrArg (fun x => riemannianVolumeMeasure I M g Set.univ * x) hmap.symm

end

end DifferentialGeometry.Integral.Measure
