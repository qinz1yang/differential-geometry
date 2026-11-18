module

public import DifferentialGeometry.Geometry.Neck.SpatialCapConnectedInterior
public import DifferentialGeometry.Topology.ThreeManifold.SphereFilling
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import DifferentialGeometry.Topology.ThreeManifold.FiniteSphereFrontier

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M} {U : Set M}

theorem SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset
    {g : SmoothRiemannianMetric ThreeSpaceModel M} (nk : SpatialNeck g eps p)
    {level : ℝ} (hlevel : |level| ≤ 4) (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U)
    {W R : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hR : IsClosed R)
    (hfront : frontier W = range (fun z : Sphere 2 => nk.map (z, level)) ∪ R)
    (hdis : Disjoint (range (fun z : Sphere 2 => nk.map (z, level))) R) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range (fun z : Sphere 2 => nk.map (z, level)) ∧
      K ⊆ interior U ∧
      (W ⊆ K ∨ K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)) ∧
        closure (interior (W ∪ K)) = W ∪ K ∧ frontier (W ∪ K) = R ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) := by
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
  obtain ⟨K, _, hcompact, hreg, hfrontK, hKin⟩ :=
    cap.exists_cap_core_side_of_sphere_embedding (fun z : Sphere 2 => nk.map (z, level))
      (nk.isSmoothEmbedding_level (hlevel.trans_lt hlen)) hinside
  let A : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, level + z.2)
      invFun := fun z => (z.1, z.2 - level)
      left_inv := fun z => Prod.ext rfl (add_sub_cancel_left level z.2)
      right_inv := fun z => Prod.ext rfl ((add_comm _ _).trans (sub_add_cancel z.2 level))
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := A.transOpenPartialHomeomorph nk.map.toOpenPartialHomeomorph
  have hzero (z : Sphere 2) : T (z, 0) = nk.map (z, level) := by
    change nk.map (z, level + 0) = _
    rw [add_zero]
  have hsrc (z : Sphere 2) : (z, 0) ∈ T.source := by
    change (z, level + 0) ∈ nk.map.source
    rw [add_zero]
    exact nk.domain ⟨mem_univ _,
      (neg_lt_neg hlen).trans_le (abs_le.mp hlevel).1,
      (abs_le.mp hlevel).2.trans_lt hlen⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hboundary : (fun z : Sphere 2 => T (z, 0)) =
      (fun z : Sphere 2 => nk.map (z, level)) := funext hzero
  refine ⟨K, hcompact, hreg, hfrontK, hKin, ?_⟩
  simpa only [hboundary] using
    DifferentialGeometry.Topology.subset_or_fill_of_shared_cylinder_boundary T hsrc hW hreg
      hconn hR (by simpa only [hboundary] using hfront)
      (by simpa only [hboundary] using hfrontK) (by simpa only [hboundary] using hdis)

theorem exists_cap_move_on_finite_spatial_neck_frontier_of_sphere_subset
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hcompact : IsCompact W) (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W))
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j))) :
    ∃ (V K : Set M) (next : Finset ι),
      IsCompact V ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      frontier V = ⋃ j ∈ next, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
          range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior V ∧
          next.card < alive.card)) := by
  classical
  let F (j : ι) := range (fun z : Sphere 2 => (neck j).map (z, level j))
  have hFclosed (j : ι) (hj : j ∈ alive) : IsClosed (F j) := by
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck j).eps_pos).mpr (by linarith [(neck j).eps_small])
    apply IsCompact.isClosed
    apply isCompact_range
    exact (neck j).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun q => (neck j).domain ⟨mem_univ _, by constructor <;>
        linarith [(abs_le.mp (hlevel j hj)).1, (abs_le.mp (hlevel j hj)).2]⟩)
  have hdisjoint' : (alive : Set ι).Pairwise (fun j k => Disjoint (F j) (F k)) := by
    intro j hj k hk hjk
    exact hdisjoint hj hk hjk
  refine DifferentialGeometry.Topology.ThreeManifold.exists_frontier_reduction_of_cap_filling
    alive F hFclosed hdisjoint' i hi hcompact hfront ?_
  intro R hR hfrontR hdisR
  exact (neck i).exists_cap_filling_or_containment_of_sphere_subset (hlevel i hi) cap
    hinside hW hconn hR hfrontR hdisR

theorem exists_connected_cap_move_on_finite_spatial_neck_frontier_of_sphere_subset
    [PreconnectedSpace M] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hcompact : IsCompact W) (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W))
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j))) :
    ∃ (V K : Set M) (next : Finset ι),
      IsCompact V ∧ IsConnected (interior V) ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      frontier V = ⋃ j ∈ next, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
          range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior V ∧
          next.card < alive.card)) := by
  obtain ⟨V, K, next, hV, hVr, hWV, hK, hKr, hKin, hKf, hVf, hnext, hle, hlt, hcases⟩ :=
    exists_cap_move_on_finite_spatial_neck_frontier_of_sphere_subset alive point neck level
      hlevel hdisjoint i hi cap hinside hcompact hW hconn hfront
  have hVc : IsConnected (interior V) := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, hinter, hfill, _⟩
    · exact isConnected_interior_of_compact_regular_neck_boundary (neck i) (hlevel i hi) hK hKr hKf
    · exact isConnected_interior_union_of_neck_cap_filling (neck i) (hlevel i hi) hW hconn
        hK hKr hKf hinter hfill
  exact ⟨V, K, next, hV, hVc, hVr, hWV, hK, hKr, hKin, hKf, hVf, hnext, hle, hlt, hcases⟩

end DifferentialGeometry.Geometry.Neck
