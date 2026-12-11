module

public import Mathlib.Topology.EMetricSpace.Diam
public import DifferentialGeometry.Geometry.Neck.SpatialNeckAmbientDistance
public import DifferentialGeometry.Geometry.Metric.ChartDistance.HeightBand
public import DifferentialGeometry.Geometry.Neck.ChartHeight
public import DifferentialGeometry.Geometry.Neck.EndNeckCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.MetricSpace.GeodesicSeparator
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck.StaticCap
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff _root_.Topology NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace



variable {h : SmoothRiemannianMetric I N} {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem marked_antipodal_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (z : spatialNeckBuffer epsilon) (hz : |z.val.2| ≤ 5 * Real.pi)
    (hanti : z.val.1 = -yStar) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
      riemannianEDistOf (I := I) h p (W.embedding z) := by
  let c := spatialNeckCentralPoint epsilon W.epsilon_pos yStar
  have hc : |c.val.2| ≤ 5 * Real.pi := by
    change |(0 : ℝ)| ≤ 5 * Real.pi
    rw [abs_zero]
    positivity
  have hlower := W.band_antipodal_edist_lower hsmall c z hc hz hanti
  change ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
    riemannianEDistOf (I := I) h
      (W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos yStar)) (W.embedding z) at hlower
  rwa [W.marked] at hlower

theorem outward_slice_comparisonAngle_lt (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x.val.2 = 5 * Real.pi) (hy : y.val.2 = 5 * Real.pi) :
    comparisonAngle
      (riemannianEDistOf (I := I) h p (W.embedding x)).toReal
      (riemannianEDistOf (I := I) h p (W.embedding y)).toReal
      (riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y)).toReal < Real.pi / 6 := by
  let c := spatialNeckCentralPoint epsilon W.epsilon_pos yStar
  have hc : |c.val.2| ≤ 5 * Real.pi := by
    change |(0 : ℝ)| ≤ 5 * Real.pi
    rw [abs_zero]
    positivity
  have hxb : |x.val.2| ≤ 5 * Real.pi := by rw [hx, abs_of_pos (by positivity)]
  have hyb : |y.val.2| ≤ 5 * Real.pi := by rw [hy, abs_of_pos (by positivity)]
  have hcmark : W.embedding c = p := W.marked
  have hlower (z : spatialNeckBuffer epsilon) (hz : z.val.2 = 5 * Real.pi)
      (hzb : |z.val.2| ≤ 5 * Real.pi) :
      (11 / 12 : ℝ) * (5 * Real.pi) * spatialNeckScale h p ≤
        (riemannianEDistOf (I := I) h p (W.embedding z)).toReal := by
    have hedist := W.band_axial_edist_lower hsmall c z hc hzb
    have hfin : riemannianEDistOf (I := I) h (W.embedding c) (W.embedding z) ≠ ⊤ :=
      ne_of_lt ((W.band_edist_lt hsmall c z hc hzb).trans_le le_top)
    have hr := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hedist
    change 11 / 12 * spatialNeckScale h p * |z.val.2 - 0| ≤
      (riemannianEDistOf (I := I) h (W.embedding c) (W.embedding z)).toReal at hr
    rw [sub_zero, hz, abs_of_pos (by positivity), hcmark] at hr
    nlinarith
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hpair := W.slice_edist_upper hsmall x y (mem_spatialNeckClosedCore_of_abs_second_le W.epsilon_pos hsmall x hxb)
    (mem_spatialNeckClosedCore_of_abs_second_le W.epsilon_pos hsmall y hyb) (hy.trans hx.symm)
  have hpairReal := ENNReal.toReal_le_of_le_ofReal
    (by positivity : 0 ≤ 13 / 12 * spatialNeckScale h p * Real.pi) hpair
  apply bufferedNeck_comparisonAngle_lt_pi_div_six hscale
    (hlower x hx hxb) (hlower y hy hyb) ENNReal.toReal_nonneg
  nlinarith

section CompatibleMetric

variable [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [PseudoEMetricSpace N] [IsRiemannianManifold I N]

omit [I.Boundaryless] in
omit [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)] in
theorem band_ediam_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon) :
    Metric.ediam (W.embedding '' {x : spatialNeckBuffer epsilon | |x.val.2| ≤ 5 * Real.pi}) ≤
      ENNReal.ofReal (11 * Real.pi * spatialNeckScale h p) := by
  apply (@Metric.ediam_image_le_iff _ N
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance _ _ _).mpr
  intro x hx y hy
  rw [IsRiemannianManifold.out (I := I),
    ← riemannianEDistOf_eq_riemannianEDist h hEnorm]
  exact (W.band_edist_lt hsmall x y hx hy).le

omit [I.Boundaryless] in
omit [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)] in
theorem slice_ediam_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon) (s : ℝ) (hs : |s| ≤ 5 * Real.pi) :
    Metric.ediam (W.embedding '' {x : spatialNeckBuffer epsilon | x.val.2 = s}) ≤
      ENNReal.ofReal (13 / 12 * spatialNeckScale h p * Real.pi) := by
  apply (@Metric.ediam_image_le_iff _ N
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance _ _ _).mpr
  intro x hx y hy
  have hxb : |x.val.2| ≤ 5 * Real.pi := by rw [hx]; exact hs
  have hyb : |y.val.2| ≤ 5 * Real.pi := by rw [hy]; exact hs
  rw [IsRiemannianManifold.out (I := I),
    ← riemannianEDistOf_eq_riemannianEDist h hEnorm]
  exact W.slice_edist_upper hsmall x y (mem_spatialNeckClosedCore_of_abs_second_le W.epsilon_pos hsmall x hxb)
    (mem_spatialNeckClosedCore_of_abs_second_le W.epsilon_pos hsmall y hyb) (hy.trans hx.symm)

end CompatibleMetric



end DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness

namespace DifferentialGeometry.Geometry

private theorem isCompact_neckHeightLe (δ c : ℝ) (hc : c ≤ δ⁻¹) :
    IsCompact {y : neckBuffer δ | |y.1.2| ≤ c} := by
  rw [Topology.IsEmbedding.isCompact_iff
    (Topology.IsEmbedding.subtypeVal (p := fun q => q ∈ neckBuffer δ))]
  have himg : (Subtype.val '' {y : neckBuffer δ | |y.1.2| ≤ c} : Set NeckCylinder) =
      (Set.univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc (-c) c := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Set.mem_univ _, abs_le.mp hy⟩
    · rintro ⟨-, hq⟩
      refine ⟨⟨q, ?_⟩, abs_le.mpr hq, rfl⟩
      change -δ⁻¹ - 1 < q.2 ∧ q.2 < δ⁻¹ + 1
      constructor <;> linarith [hq.1, hq.2]
  rw [himg]
  exact isCompact_univ.prod isCompact_Icc

private theorem closure_height_set_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    {δ : ℝ} {c : neckBuffer δ → M}
    (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c) {T : Set ℝ}
    (hT : ∀ z ∈ T, |z| ≤ δ⁻¹) :
    closure {p : M | p ∈ Set.range c ∧ Neck.chartHeight c p ∈ T} ⊆ Set.range c := by
  have hK : IsCompact (c '' {y : neckBuffer δ | |y.1.2| ≤ δ⁻¹}) :=
    (isCompact_neckHeightLe δ δ⁻¹ le_rfl).image hc.contMDiff.continuous
  have hsub : {p : M | p ∈ Set.range c ∧ Neck.chartHeight c p ∈ T} ⊆
      c '' {y : neckBuffer δ | |y.1.2| ≤ δ⁻¹} := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [Neck.chartHeight_chart hc.isEmbedding.injective] at hy
    exact ⟨y, hT _ hy, rfl⟩
  exact (closure_minimal hsub hK.isClosed).trans (Set.image_subset_range _ _)

section Band

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem mem_band_of_riemannianEDistOf_lt (g : SmoothRiemannianMetric Background.ThreeModel M)
    {δ : ℝ} {c : neckBuffer δ → M} (hc : IsSmoothEmbedding NeckCylinderModel Background.ThreeModel ∞ c)
    {L : ℝ} (hL : L ≤ δ⁻¹) {K : ℝ≥0} (hK : 0 < K)
    (hdz : ∀ p ∈ Set.range c, |Neck.chartHeight c p| ≤ L → ∀ v : TangentSpace Background.ThreeModel p,
      (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight c) p v) ^ 2 ≤
        (K : ℝ) ^ 2 * g.inner p v v)
    (w₀ : neckBuffer δ) {h₀ : ℝ} (hh₀ : |w₀.1.2| ≤ h₀) (hh₀L : h₀ < L)
    {q : M} (hq : riemannianEDistOf g (c w₀) q < ENNReal.ofReal (L - h₀) / K) :
    q ∈ Set.range c ∧ |Neck.chartHeight c q| < L := by
  refine DifferentialGeometry.Geometry.mem_range_of_riemannianEDistOf_lt_of_height_bound
    g (Neck.isOpen_range_chart_of_embedding hc) ((Neck.contMDiffOn_chartHeight hc).of_le (by norm_num)) ?_ hK hdz
    w₀ ?_ hh₀L hq
  · simpa only [Set.mem_Icc, abs_le] using
      closure_height_set_chart hc (T := Set.Icc (-L) L)
        (fun z hz => (abs_le.mpr hz).trans hL)
  · simpa only [Neck.chartHeight_chart hc.isEmbedding.injective] using hh₀

end Band

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Neck

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {v : M}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem minimizer_mem_boundary_neck_band
    (nk : SpatialNeck g eps v) (heps : eps < 1 / 20000)
    {K : Set M}
    (hfront : frontier K = range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, 0)))
    {gamma : ℝ → M} {a t b : ℝ} (hat : a < t) (htb : t < b)
    (hmin : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      riemannianEDistOf g (gamma s) (gamma u) = ENNReal.ofReal |s - u|)
    (ha : gamma a ∉ interior K) (hb : gamma b ∉ interior K)
    (ht : gamma t ∈ interior K) :
    gamma t ∈ nk.map '' (univ ×ˢ Icc (-50 : ℝ) 50) := by
  let _ : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let _ : RegularSpace M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  by_contra hband
  have hlen : (50 : ℝ) < eps⁻¹ := by
    apply (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
    linarith
  have hroot : 0 < Real.sqrt (metricScalarAt g v) := Real.sqrt_pos.mpr nk.Q_pos
  have hrootlow : 9 / 10 ≤ Real.sqrt (1 - eps) := by
    apply (Real.le_sqrt (by norm_num) (by linarith [nk.eps_pos])).mpr
    nlinarith
  have hfar : ENNReal.ofReal (45 / Real.sqrt (metricScalarAt g v)) ≤
      riemannianEDistOf g v (gamma t) := by
    have hnot : ¬ riemannianEDistOf g v (gamma t) <
        ENNReal.ofReal (50 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g v)) := by
      intro hnear
      exact hband (nk.ball_subset_image_slab (by norm_num) hlen hnear)
    exact (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hroot.le)).trans (le_of_not_gt hnot)
  have hboundary (z : M) (hz : z ∈ frontier K) :
      edist v z ≤ ENNReal.ofReal (14 / Real.sqrt (metricScalarAt g v)) := by
    rw [hfront] at hz
    obtain ⟨w, rfl⟩ := hz
    have hbound := nk.central_sphere_subset_closedBall
      ⟨(w, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    exact hbound.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by norm_num) hroot.le))
  have hgap : ENNReal.ofReal (2 * (14 / Real.sqrt (metricScalarAt g v))) <
      edist v (gamma t) := by
    have hstrict : 2 * (14 / Real.sqrt (metricScalarAt g v)) <
        45 / Real.sqrt (metricScalarAt g v) := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right (by norm_num) hroot
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict).trans_le hfar
  exact (EMetric.not_mem_interior_of_minimizing_of_frontier_edist_lt hat htb hmin ha hb
    (fun x hx y hy => EMetric.edist_lt_edist_add_edist_of_close_to_center (by positivity)
      (hboundary x hx) (hboundary y hy) hgap)) ht

end DifferentialGeometry.Geometry.Neck
