module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCoreSphereFilling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapSlabCapture
public import DifferentialGeometry.Geometry.Neck.SpatialLevelEmbedding
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling

@[expose] public section
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

noncomputable section

open Set _root_.Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
  {eps epsc t : ℝ} {p y : M} {U : Set M}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset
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
  obtain ⟨K, hcompact, hreg, hfrontK, hKin⟩ :=
    cap.exists_compact_side_of_sphere_embedding (fun z : Sphere 2 => nk.map (z, level))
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

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_cap_filling_or_containment
    (nk : SpatialNeck (S.base.metric t) eps p) (heps : eps ≤ 1 / 8646)
    (q : Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hy : nk.map (q, level) = y)
    (cap : LocalCap S epsc y t U)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t y) ≤ metricDistance (S.base.metric t) y z)
    {W R : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hR : IsClosed R)
    (hfront : frontier W = range (fun z : Sphere 2 => nk.map (z, level)) ∪ R)
    (hdis : Disjoint (range (fun z : Sphere 2 => nk.map (z, level))) R) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range (fun z : Sphere 2 => nk.map (z, level)) ∧
      K ⊆ interior cap.core.carrier ∧
      (W ⊆ K ∨ K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)) ∧
        closure (interior (W ∪ K)) = W ∪ K ∧ frontier (W ∪ K) = R ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) := by
  have hcapture := (DifferentialGeometry.Geometry.Neck.SpatialNeck.image_slab_subset_cap_core_of_center_in_slab nk) heps q hlevel hy cap hdepth
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset nk) hlevel cap.coreModel
    (by
      rintro z ⟨v, rfl⟩
      exact hcapture ⟨(v, level), ⟨mem_univ _, abs_le.mp hlevel⟩, rfl⟩)
    hW hconn hR hfront hdis

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
