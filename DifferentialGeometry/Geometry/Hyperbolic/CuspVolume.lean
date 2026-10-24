import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Hyperbolic.CuspMetric
import DifferentialGeometry.Geometry.Measure.ExponentialWarpedEnd
import DifferentialGeometry.Geometry.Measure.ProductMetric
import DifferentialGeometry.Geometry.Metric.WarpedProduct.ExponentialProduct

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory Module
open scoped Manifold ContDiff ENNReal Matrix
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Hyperbolic

private local instance : MeasurableSpace Topology.Torus := borel Topology.Torus
private local instance : BorelSpace Topology.Torus := ⟨rfl⟩
private local instance : MeasurableSpace (EuclideanHalfSpace 1) := borel (EuclideanHalfSpace 1)
private local instance : BorelSpace (EuclideanHalfSpace 1) := ⟨rfl⟩

private theorem cusp_exponential_integrand (T : Set ℝ) :
    (∫⁻ r in T, ENNReal.ofReal
      (Real.exp (-(Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ) * (1 / 2) * r))
      ∂volume.restrict (Set.Ici 0)) =
    ∫⁻ r in T, ENNReal.ofReal (Real.exp (-r)) ∂volume.restrict (Set.Ici 0) := by
  apply lintegral_congr
  intro r
  congr 1
  rw [show Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 by
    simp [Module.finrank_prod]]
  ring_nf

theorem HyperbolicCusp.volume_tail (H : HyperbolicCusp) {a : ℝ} (ha : 0 ≤ a) :
    riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric
      {p | a < p.2.val 0} =
      riemannianVolumeMeasure torusModel Topology.Torus H.torusMetric Set.univ *
        ENNReal.ofReal (Real.exp (-a)) := by
  have h := riemannianVolumeMeasure_exponentialWarpedEnd_prod
    (I := torusModel) (M := Topology.Torus)
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    H.torusMetric (1 / 2) (T := Set.Ioi a) measurableSet_Ioi
  rw [H.metric_eq_exponentialWarpedEnd]
  simp only [halfCollarModel, CuspHalfSpace, Set.mem_Ioi] at h ⊢
  rw [h, cusp_exponential_integrand, lintegral_exp_neg_halfLine_tail ha]

theorem HyperbolicCusp.volume_closed_tail (H : HyperbolicCusp) {a : ℝ} (ha : 0 ≤ a) :
    riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric
      {p | a ≤ p.2.val 0} =
      riemannianVolumeMeasure torusModel Topology.Torus H.torusMetric Set.univ *
        ENNReal.ofReal (Real.exp (-a)) := by
  have h := riemannianVolumeMeasure_exponentialWarpedEnd_prod
    (I := torusModel) (M := Topology.Torus)
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    H.torusMetric (1 / 2) (T := Set.Ici a) measurableSet_Ici
  rw [H.metric_eq_exponentialWarpedEnd]
  simp only [halfCollarModel, CuspHalfSpace, Set.mem_Ici] at h ⊢
  rw [h, cusp_exponential_integrand, lintegral_exp_neg_halfLine_closed_tail ha]

theorem HyperbolicCusp.volume_univ (H : HyperbolicCusp) :
    riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric Set.univ =
      riemannianVolumeMeasure torusModel Topology.Torus H.torusMetric Set.univ := by
  have h := HyperbolicCusp.volume_closed_tail H (a := 0) le_rfl
  have hs : ({p : CuspHalfSpace | 0 ≤ p.2.val 0}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact p.2.property
  simpa [hs] using h

theorem HyperbolicCusp.volume_isFiniteMeasure (H : HyperbolicCusp) :
    IsFiniteMeasure (riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric) := by
  let h := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace H.torusMetric
  refine ⟨?_⟩
  rw [HyperbolicCusp.volume_univ]
  exact measure_lt_top _ _

open Filter
open scoped _root_.Topology

theorem HyperbolicCusp.volume_closed_tail_tendsto_zero (H : HyperbolicCusp) :
    Tendsto (fun a : ℝ =>
      riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric
        {p | a ≤ p.2.val 0}) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure torusModel Topology.Torus H.torusMetric
  let h := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace H.torusMetric
  have hf : Tendsto (fun a : ℝ => ENNReal.ofReal (Real.exp (-a))) atTop (𝓝 0) := by
    convert! (ENNReal.continuous_ofReal.tendsto 0).comp
      Real.tendsto_exp_neg_atTop_nhds_zero using 1
    simp only [ENNReal.ofReal_zero]
  have ht := ENNReal.Tendsto.const_mul hf (Or.inr (measure_ne_top μ Set.univ))
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  exact (HyperbolicCusp.volume_closed_tail H ha).symm

end DifferentialGeometry.Geometry.Hyperbolic
