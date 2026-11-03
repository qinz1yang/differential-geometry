module

public import DifferentialGeometry.Geometry.Metric.ConeDistance.Embedding
public import DifferentialGeometry.Topology.MetricSpace.IsometryLimit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace Metric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]
  {T : Type*} [MetricSpace T] [CompactSpace T] {a b lambda : ℝ}
  {ι : Type*} {l : Filter ι} [NeBot l]

theorem exists_marked_cone_embedding_of_compact_pair_limits
    (ha : 0 < a) (hlambda : 0 < lambda) (D : Set (ℝ × Y))
    (hD : ∀ x ∈ D, x.1 ∈ Icc a b)
    (u : ι → D → T)
    (hpair : ∀ x y : D, Tendsto (fun i => dist (u i x) (u i y)) l
      (𝓝 (lambda * coneDistance (x : ℝ × Y) (y : ℝ × Y))))
    (o : D) (q : T) (hbase : Tendsto (fun i => dist (u i o) q) l (𝓝 0)) :
    ∃ F : D → T, MapClusterPt F l u ∧ Topology.IsEmbedding F ∧ F o = q ∧
      ∀ x y : D, dist (F x) (F y) =
        lambda * coneDistance (x : ℝ × Y) (y : ℝ × Y) := by
  obtain ⟨F, hF, hmetric, hq⟩ :=
    Metric.exists_dist_preserving_clusterPt_of_pairwise_dist_tendsto u
      (fun x y : D => lambda * coneDistance (x : ℝ × Y) (y : ℝ × Y)) hpair o q hbase
  exact ⟨F, hF, isEmbedding_of_scaled_cone_distance ha hlambda D hD F hmetric, hq, hmetric⟩

end Metric
