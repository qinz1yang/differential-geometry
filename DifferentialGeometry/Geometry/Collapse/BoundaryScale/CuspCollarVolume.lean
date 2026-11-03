module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBalls
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspTorusDiameter
public import DifferentialGeometry.Analysis.Integration.Measure.ExpDensity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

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
          volume (Ioo a b ∩ Ici 0) := Measure.prod_prod_le _ _
    _ ≤ riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric univ * ENNReal.ofReal (b - a) := by
        gcongr
        exact (measure_mono inter_subset_left).trans (Real.volume_Ioo).le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.ballVolume_le_of_volume_transfer {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) (hδ : δ ≤ 1 / 100)
    (hA : (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric univ).toReal ≤
      4 * Real.pi * δ ^ 2)
    (hV : ∀ S : Set (Topology.Torus × ℝ), MeasurableSet[borel (Topology.Torus × ℝ)] S →
      (∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth) →
      riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
            (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) volume).withDensity
              (fun q => ENNReal.ofReal (Real.exp (-q.2))) S)
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) {r : ℝ} (hr : r ≤ 1) :
    ballVolume g (e.toFun p) r ≤ ENNReal.ofReal (1000 * δ ^ 2 * r) := by
  have hδ0 : 0 ≤ δ := e.delta_nonneg
  rcases le_or_gt r 0 with hr0 | hr0
  · have hempty : riemannianBallOf g (e.toFun p) r = ∅ := by
      ext y
      simp only [riemannianBallOf, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
        ENNReal.ofReal_of_nonpos hr0, zero_le]
    rw [ballVolume, hempty, measure_empty]
    exact zero_le
  set z : ℝ := p.2.val 0 with hz
  set c : ℝ := 101 / 100 * r with hc
  set S : Set (Topology.Torus × ℝ) := Prod.snd ⁻¹' {s : ℝ | 0 ≤ s ∧ |s - z| < c ∧ s < 98} with hS
  have hball : riemannianBallOf g (e.toFun p) r ⊆
      e.toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S) := by
    refine (e.riemannianBallOf_subset_image_window_of_le_hundredth hδ hp hr).trans ?_
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨q, ⟨(q.1, q.2.val 0), ⟨q.2.2, hq1, hq2⟩, ?_⟩, rfl⟩
    exact Prod.ext rfl (halfSpaceOneLift_val_zero_self q.2)
  have hSm : MeasurableSet[borel (Topology.Torus × ℝ)] S := by
    have hA' : MeasurableSet {s : ℝ | 0 ≤ s ∧ |s - z| < c ∧ s < 98} :=
      measurableSet_Ici.inter ((measurableSet_lt
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const).inter measurableSet_Iio)
    have hA'' : MeasurableSet[borel ℝ] {s : ℝ | 0 ≤ s ∧ |s - z| < c ∧ s < 98} := by
      rw [← BorelSpace.measurable_eq]
      exact hA'
    exact continuous_snd.borel_measurable hA''
  have hSd : ∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth := fun q hq =>
    ⟨hq.1, lt_trans hq.2.2 (by norm_num [cuspDepth])⟩
  have hμ := cusp_measure_le_torusArea_mul e.cusp (S := S) (a := z - c) (b := z + c)
    fun q hq => ⟨hq.1, by linarith [(abs_lt.mp hq.2.1).1], by linarith [(abs_lt.mp hq.2.1).2]⟩
  have hfin : riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric univ ≠ ⊤ := by
    let : MeasurableSpace Topology.Torus := borel Topology.Torus
    have : IsFiniteMeasure (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel) (M := Topology.Torus)
        e.cusp.torusMetric
    exact measure_ne_top _ _
  have hAe : riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric univ ≤
      ENNReal.ofReal (4 * Real.pi * δ ^ 2) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hA
  have hpow : (1 + δ) ^ ((3 : ℝ) / 2) ≤ 2 := by
    have h1 : (1 + δ) ^ ((3 : ℝ) / 2) ≤ (1 + δ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h1
    nlinarith
  have hpos : 0 ≤ (1 + δ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hnum : (1 + δ) ^ ((3 : ℝ) / 2) * (4 * Real.pi * δ ^ 2 * (z + c - (z - c))) ≤
      1000 * δ ^ 2 * r := by
    have hπ := Real.pi_le_four
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hX : 0 ≤ 4 * Real.pi * δ ^ 2 * (z + c - (z - c)) := by
      have := Real.pi_pos
      rw [show z + c - (z - c) = 2 * c by ring, hc]
      positivity
    calc (1 + δ) ^ ((3 : ℝ) / 2) * (4 * Real.pi * δ ^ 2 * (z + c - (z - c)))
        ≤ 2 * (4 * Real.pi * δ ^ 2 * (z + c - (z - c))) := mul_le_mul_of_nonneg_right hpow hX
      _ = 404 / 25 * Real.pi * δ ^ 2 * r := by rw [hc]; ring
      _ ≤ 1000 * δ ^ 2 * r := by
          have : 0 ≤ δ ^ 2 * r := mul_nonneg hδ2 hr0.le
          nlinarith
  calc ballVolume g (e.toFun p) r
      ≤ riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) :=
        measure_mono hball
    _ ≤ _ := hV S hSm hSd
    _ ≤ ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (ENNReal.ofReal (4 * Real.pi * δ ^ 2) * ENNReal.ofReal (z + c - (z - c))) := by
        gcongr
        exact hμ.trans (by gcongr)
    _ = ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2) *
          (4 * Real.pi * δ ^ 2 * (z + c - (z - c)))) := by
        rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_mul (p := 4 * Real.pi * δ ^ 2) (by positivity)]
    _ ≤ ENNReal.ofReal (1000 * δ ^ 2 * r) := ENNReal.ofReal_le_ofReal hnum

theorem NearlyCuspidalBoundary.ballVolume_le_of_volume_transfer {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) (i : Fin B.count)
    (hV : ∀ S : Set (Topology.Torus × ℝ), MeasurableSet[borel (Topology.Torus × ℝ)] S →
      (∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth) →
      riemannianVolumeMeasure W.model W.Carrier g
          ((B.collar i).toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
            (riemannianVolumeMeasure torusModel Topology.Torus (B.collar i).cusp.torusMetric)
              volume).withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) S)
    {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) {r : ℝ} (hr : r ≤ 1) :
    ballVolume g ((B.collar i).toFun p) r ≤ ENNReal.ofReal (1000 * δ ^ 2 * r) :=
  (B.collar i).ballVolume_le_of_volume_transfer hδ (B.torus_area_le_four_pi_mul_sq hδ i) hV hp hr

end DifferentialGeometry.Geometry.Collapse
