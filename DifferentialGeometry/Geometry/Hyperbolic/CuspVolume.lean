module

public import DifferentialGeometry.Geometry.Hyperbolic.CuspMetric
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.CuspVolume
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Distance.Topology
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Analysis.Integration.Measure.SliceVolume
public import DifferentialGeometry.Analysis.Integration.Measure.ExpDensity
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory Module
open scoped Manifold ContDiff ENNReal Matrix
open DifferentialGeometry

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Analysis.Integration.Measure.Riemannian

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
  rw [H.metric_eq_exponentialWarpedEnd]
  convert DifferentialGeometry.Geometry.Metric.WarpedProduct.volume_tail
    H.torusMetric (1 / 2) (by norm_num) (by norm_num [Module.finrank_prod])
    (a := a) ha using 1
  norm_num [Module.finrank_prod]

theorem HyperbolicCusp.volume_closed_tail (H : HyperbolicCusp) {a : ℝ} (ha : 0 ≤ a) :
    riemannianVolumeMeasure halfCollarModel CuspHalfSpace H.metric
      {p | a ≤ p.2.val 0} =
      riemannianVolumeMeasure torusModel Topology.Torus H.torusMetric Set.univ *
        ENNReal.ofReal (Real.exp (-a)) := by
  have h := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_exponentialWarpedEnd_prod
    (I := torusModel) (M := Topology.Torus)
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    H.torusMetric (1 / 2) (T := Set.Ici a) measurableSet_Ici
  rw [H.metric_eq_exponentialWarpedEnd]
  simp only [halfCollarModel, CuspHalfSpace, Set.mem_Ici] at h ⊢
  rw [h, cusp_exponential_integrand, Analysis.Integration.Measure.lintegral_exp_neg_halfLine_closed_tail ha]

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

theorem measurableSet_halfEllipsoid (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    (x : Topology.Torus) (z₁ ρ : ℝ) :
    MeasurableSet[borel (Topology.Torus × ℝ)] {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} := by
  let : MeasurableSpace (Topology.Torus × ℝ) := borel (Topology.Torus × ℝ)
  have : BorelSpace (Topology.Torus × ℝ) := ⟨rfl⟩
  have hD : Continuous fun t : Topology.Torus => (riemannianEDistOf gT x t).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      (Comparison.Distance.continuous_riemannianEDist gT x) fun t => riemannianEDistOf_ne_top gT x t
  exact (isClosed_le continuous_const continuous_snd).measurableSet.inter
    (isOpen_lt (((continuous_snd.sub continuous_const).pow 2).add ((hD.comp continuous_fst).pow 2))
      continuous_const).measurableSet

theorem halfEllipsoid_measure_ne_top (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    (x : Topology.Torus) (z₁ ρ : ℝ) :
    (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
        (riemannianVolumeMeasure torusModel Topology.Torus gT) volume)
      {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} ≠ ⊤ := by
  have : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus gT) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus) gT
  have hsub : {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf gT x p.1).toReal ^ 2 < ρ ^ 2} ⊆
      univ ×ˢ Icc (z₁ - |ρ|) (z₁ + |ρ|) := by
    rintro p ⟨-, hp⟩
    have h2 : (p.2 - z₁) ^ 2 < |ρ| ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (riemannianEDistOf gT x p.1).toReal]
    have := abs_lt_of_sq_lt_sq' h2 (abs_nonneg ρ)
    exact ⟨mem_univ _, by linarith [this.1], by linarith [this.2]⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

theorem cusp_measure_le_torusArea_mul (Hc : HyperbolicCusp) {S : Set (Topology.Torus × ℝ)} {a b : ℝ}
    (hS : ∀ q ∈ S, 0 ≤ q.2 ∧ a < q.2 ∧ q.2 < b) :
    (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
        (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) volume).withDensity
          (fun q => ENNReal.ofReal (Real.exp (-q.2))) S ≤
      riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ * ENNReal.ofReal (b - a) := by
  let : MeasurableSpace Topology.Torus := borel Topology.Torus
  let : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus)
      Hc.torusMetric
  set μ₀ := (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric).prod
    (volume : Measure ℝ) with hμ₀
  set T : Set (Topology.Torus × ℝ) := univ ×ˢ (Ioo a b ∩ Ici 0) with hT
  have hTm : MeasurableSet T := MeasurableSet.univ.prod (measurableSet_Ioo.inter measurableSet_Ici)
  have hST : S ⊆ T := fun q hq => ⟨mem_univ _, ⟨(hS q hq).2.1, (hS q hq).2.2⟩, (hS q hq).1⟩
  have hgen : μ₀.withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) T ≤ μ₀ T :=
    MeasureTheory.withDensity_exp_le_prod
      (mu := riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric)
      (S := T) hTm fun q hq => hq.2.2
  calc μ₀.withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) S
      ≤ μ₀.withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) T := measure_mono hST
    _ ≤ μ₀ T := hgen
    _ ≤ riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ *
          volume (Ioo a b ∩ Ici 0) := (Measure.prod_prod _ _).le
    _ ≤ riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ * ENNReal.ofReal (b - a) := by
        gcongr
        exact (measure_mono inter_subset_left).trans (Real.volume_Ioo).le

theorem torus_halfProduct_volume_eq (Hc : HyperbolicCusp) (x : Topology.Torus) {z₁ r : ℝ} (hr : 0 ≤ r) :
    let A : ℝ → ℝ := fun s => (DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x s).toReal
    let μ₀ := @Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
      (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) volume
    (μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}).toReal =
      ∫ y in max (-r) (-z₁)..r, A (Real.sqrt (r ^ 2 - y ^ 2)) := by
  intro A μ₀
  let : MeasurableSpace Topology.Torus := borel Topology.Torus
  have : BorelSpace Topology.Torus := ⟨rfl⟩
  let metricTorus : PseudoMetricSpace Topology.Torus := Hc.torusMetric.toPseudoMetricSpace
  let edistTorus : EDist Topology.Torus := metricTorus.toEDist
  let μ := riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel)
      (M := Topology.Torus) Hc.torusMetric
  have hball (s : ℝ) : DifferentialGeometry.Geometry.Measure.ballVolume Hc.torusMetric x s = μ (Metric.ball x s) := by
    rw [DifferentialGeometry.Geometry.Measure.ballVolume]
    congr 1
    ext t
    simp only [riemannianBallOf, mem_ofPred_eq, Metric.mem_ball']
    rw [← edist_lt_ofReal, SmoothRiemannianMetric.toPseudoMetricSpace_edist]
  have h := MeasureTheory.prod_halfEllipsoid_volume_eq μ x z₁ r hr
  have hset : {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2} =
      {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2} := by
    ext p
    change 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2 ↔
      0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2
    rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist (I := torusModel)
      (M := Topology.Torus) Hc.torusMetric]
  have hμ : (μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}) =
      (μ.prod volume) {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2} := by
    rw [hset]
  have hmeasure : μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2} =
      ENNReal.ofReal (∫ y in max (-r) (-z₁)..r,
        (μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))).toReal) := by
    rw [hμ]
    exact h
  let B : ℝ → ℝ := fun y => (μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))).toReal
  have hB0 : ∀ y, r ^ 2 - y ^ 2 ≤ 0 → B y = 0 := by
    intro y hy
    simp only [B, Real.sqrt_eq_zero'.2 hy, Metric.ball_zero, measure_empty,
      ENNReal.toReal_zero]
  have hI : 0 ≤ ∫ y in max (-r) (-z₁)..r, B y := by
    by_cases hle : max (-r) (-z₁) ≤ r
    · apply intervalIntegral.integral_nonneg hle
      intro y hy
      exact ENNReal.toReal_nonneg
    · have hzero : ∫ y in max (-r) (-z₁)..r, B y = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with y hy
        rw [uIoc_of_ge (le_of_not_ge hle)] at hy
        apply hB0
        nlinarith [hr, hy.1, sq_nonneg (y - r)]
      rw [hzero]
  rw [hmeasure]
  rw [ENNReal.toReal_ofReal hI]
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [A, B, hball]

end DifferentialGeometry.Geometry.Hyperbolic
