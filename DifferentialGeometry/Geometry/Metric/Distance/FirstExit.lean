module

public import DifferentialGeometry.Geometry.Metric.Distance.Closure
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

set_option autoImplicit false

noncomputable section

open Set Topology Bundle Manifold
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_nearest_complement_point_of_riemannianBall_not_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (hcomplete : RiemannianMetricComplete g)
    {U : Set M} (hU : IsOpen U) {y : M} (hy : y ∈ U) {r : ℝ}
    (hcompact : IsCompact (riemannianClosedBallOf g y r))
    (hnot : ¬ riemannianBallOf g y r ⊆ U) :
    ∃ q : M, q ∉ U ∧ ∃ d : ℝ, 0 < d ∧ d < r ∧
      riemannianEDistOf g y q = ENNReal.ofReal d ∧
      riemannianBallOf g y d ⊆ U ∧
      q ∈ closure (riemannianBallOf g y d) := by
  classical
  obtain ⟨z, hz, hzU⟩ := not_subset.mp hnot
  have hzK : z ∈ riemannianClosedBallOf g y r := by
    change riemannianEDistOf g y z ≤ ENNReal.ofReal r
    exact hz.le
  have hKne : ((riemannianClosedBallOf g y r) ∩ Uᶜ).Nonempty :=
    ⟨z, hzK, hzU⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace ThreeModel M
  let : RegularSpace M := inferInstance
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace ThreeModel x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (fun x : M => TangentSpace ThreeModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have hclosed : IsClosed ((riemannianClosedBallOf g y r) ∩ Uᶜ) :=
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g y r).inter hU.isClosed_compl
  have hK : IsCompact ((riemannianClosedBallOf g y r) ∩ Uᶜ) :=
    hcompact.of_isClosed_subset hclosed inter_subset_left
  have hcont : Continuous fun q : M => riemannianEDistOf g y q :=
    DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g y
  obtain ⟨q, hqK, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  have hqU : q ∉ U := hqK.2
  have hqz : riemannianEDistOf g y q < ENNReal.ofReal r :=
    (hmin ⟨hzK, hzU⟩).trans_lt hz
  obtain ⟨c, hc, hball⟩ := setOfPred_riemannianEDist_lt_subset_nhds ThreeModel
    (hU.mem_nhds hy)
  have hcq : (c : ℝ≥0∞) ≤ riemannianEDistOf g y q := by
    by_contra hlt
    exact hqU (hball (not_le.mp hlt))
  have hne : riemannianEDistOf g y q ≠ ⊤ := ne_top_of_lt hqz
  set d := (riemannianEDistOf g y q).toReal with hd
  have hdeq : riemannianEDistOf g y q = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal hne).symm
  have hdpos : 0 < d := by
    have h0 : (0 : ℝ≥0∞) < riemannianEDistOf g y q :=
      lt_of_lt_of_le (by exact_mod_cast hc) hcq
    exact ENNReal.toReal_pos h0.ne' hne
  have hdr : d < r := by
    rw [hdeq] at hqz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdpos.le).mp hqz
  have hsub : riemannianBallOf g y d ⊆ U := by
    intro w hw
    change riemannianEDistOf g y w < ENNReal.ofReal d at hw
    by_contra hwU
    have hwK : w ∈ riemannianClosedBallOf g y r := by
      change riemannianEDistOf g y w ≤ ENNReal.ofReal r
      exact hw.le.trans (ENNReal.ofReal_le_ofReal hdr.le)
    have h1 : riemannianEDistOf g y q ≤ riemannianEDistOf g y w :=
      hmin ⟨hwK, hwU⟩
    rw [hdeq] at h1
    exact (not_lt_of_ge h1) hw
  refine ⟨q, hqU, d, hdpos, hdr, hdeq, hsub, ?_⟩
  rw [closure_riemannianBallOf g hcomplete y hdpos]
  change riemannianEDistOf g y q ≤ ENNReal.ofReal d
  exact hdeq.le

end DifferentialGeometry
