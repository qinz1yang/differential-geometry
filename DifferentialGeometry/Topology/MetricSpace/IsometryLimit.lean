module

public import Mathlib.Topology.MetricSpace.Isometry
public import DifferentialGeometry.Topology.Compactness.MapLimits

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Metric

variable {X T ι : Type*} [PseudoMetricSpace T] [CompactSpace T] [T0Space T]
  {l : Filter ι} [NeBot l]

theorem exists_dist_preserving_clusterPt_of_pairwise_dist_tendsto
    (u : ι → X → T) (delta : X → X → ℝ)
    (hpair : ∀ x y : X, Tendsto (fun i => dist (u i x) (u i y)) l (𝓝 (delta x y)))
    (o : X) (q : T) (hbase : Tendsto (fun i => dist (u i o) q) l (𝓝 0)) :
    ∃ F : X → T, MapClusterPt F l u ∧ (∀ x y : X, dist (F x) (F y) = delta x y) ∧
      F o = q := by
  let : MetricSpace T := MetricSpace.ofT0PseudoMetricSpace T
  obtain ⟨F, hF, hdelta⟩ := Topology.exists_mapClusterPt_of_continuous_pairwise_limits u
    (fun p : T × T => dist p.1 p.2) (continuous_fst.dist continuous_snd) delta hpair
  refine ⟨F, hF, hdelta, ?_⟩
  have hobs : Continuous (fun G : X → T => dist (G o) q) :=
    (continuous_apply o).dist continuous_const
  have hc := hF.continuousAt_comp hobs.continuousAt
  have hzero : dist (F o) q = 0 := eq_of_nhds_neBot (hc.clusterPt.mono hbase)
  exact dist_eq_zero.mp hzero

theorem exists_isometricClusterPt_of_pairwise_dist_tendsto
    {X : Type*} [PseudoMetricSpace X]
    (u : ι → X → T)
    (hpair : ∀ x y : X, Tendsto (fun i => dist (u i x) (u i y)) l (𝓝 (dist x y)))
    (o : X) (q : T) (hbase : Tendsto (fun i => dist (u i o) q) l (𝓝 0)) :
    ∃ F : X → T, MapClusterPt F l u ∧ Isometry F ∧ F o = q := by
  obtain ⟨F, hF, hdist, hq⟩ :=
    exists_dist_preserving_clusterPt_of_pairwise_dist_tendsto (T := T) u
      (fun x y => dist x y) hpair o q hbase
  exact ⟨F, hF, Isometry.of_dist_eq hdist, hq⟩

end Metric
