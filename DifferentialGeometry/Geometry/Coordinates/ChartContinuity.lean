module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem exists_dist_lt_of_chart_sub_lt
    (g : SmoothRiemannianMetric I M) (c : M) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I c).source) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta > 0, ∀ p ∈ K, ∀ q : M,
      riemannianEDistOf g p q < ENNReal.ofReal delta →
        q ∈ (extChartAt I c).source ∧
          ‖extChartAt I c q - extChartAt I c p‖ < eps := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : RegularSpace M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hmetric : ∀ p q : M, edist p q = riemannianEDistOf g p q := fun _ _ => rfl
  have hso : IsOpen (extChartAt I c).source := isOpen_extChartAt_source c
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := hK.exists_thickening_subset_open hso hKs
  have hcont : ∀ a ∈ K, ContinuousAt (extChartAt I c) a :=
    fun a ha => continuousAt_extChartAt' (hKs ha)
  have hU := hK.uniformContinuousAt_of_continuousAt (extChartAt I c) hcont
    (Metric.dist_mem_uniformity heps)
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ := mem_uniformity_edist.1 hU
  let δ₂' : ℝ := (min δ₂ 1).toReal
  have hδ₂' : 0 < δ₂' := by
    change 0 < (min δ₂ 1).toReal
    exact ENNReal.toReal_pos (ne_of_gt (lt_min hδ₂ zero_lt_one))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hδ₂'eq : ENNReal.ofReal δ₂' = min δ₂ 1 := by
    change ENNReal.ofReal (min δ₂ 1).toReal = min δ₂ 1
    rw [ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
  refine ⟨min δ₁ δ₂', lt_min hδ₁ hδ₂', fun p hp q hpq => ?_⟩
  have hd : edist p q < ENNReal.ofReal (min δ₁ δ₂') := by
    rw [hmetric p q]
    exact hpq
  have hd₁ : edist p q < ENNReal.ofReal δ₁ :=
    hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hd₂ : edist p q < ENNReal.ofReal δ₂' :=
    hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  constructor
  · refine hδ₁s ((Metric.mem_thickening_iff_exists_edist_lt K q).2 ⟨p, hp, ?_⟩)
    simpa only [edist_comm] using hd₁
  · have hd₂' : edist p q < min δ₂ 1 := by
      simpa only [hδ₂'eq] using hd₂
    have hmem := hδ₂U (lt_of_lt_of_le hd₂' (min_le_left _ _)) hp
    rw [Set.mem_ofPred_eq, dist_comm, dist_eq_norm] at hmem
    exact hmem

theorem exists_riemannianEDist_lt_of_chart_sub_lt
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (c : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I c).target) {eps : ℝ} (heps : 0 < eps) :
    ∃ delta > 0, ∀ y ∈ K, ∀ z : E, ‖z - y‖ < delta →
      z ∈ (extChartAt I c).target ∧
        riemannianEDistOf g ((extChartAt I c).symm y) ((extChartAt I c).symm z)
          < ENNReal.ofReal eps := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : RegularSpace M := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hmetric : ∀ p q : M, edist p q = riemannianEDistOf g p q := fun _ _ => rfl
  have hto : IsOpen (extChartAt I c).target := isOpen_extChartAt_target c
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := hK.exists_thickening_subset_open hto hKt
  have hca : ∀ a ∈ K, ContinuousAt (extChartAt I c).symm a :=
    fun a ha => (continuousOn_extChartAt_symm c).continuousAt (hto.mem_nhds (hKt ha))
  have hU := hK.uniformContinuousAt_of_continuousAt (extChartAt I c).symm hca
    (edist_mem_uniformity (ENNReal.ofReal_pos.mpr heps))
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy z hz => ?_⟩
  have hd : dist y z < min δ₁ δ₂ := by
    rw [dist_comm, dist_eq_norm]
    exact hz
  refine ⟨hδ₁s ((Metric.mem_thickening_iff.2) ⟨y, hy, ?_⟩), ?_⟩
  · rw [dist_comm]
    exact hd.trans_le (min_le_left _ _)
  · have hmem := hδ₂U (a := y) (b := z) (hd.trans_le (min_le_right _ _)) hy
    simpa only [Set.mem_ofPred_eq, hmetric] using hmem


end DifferentialGeometry.Geometry
