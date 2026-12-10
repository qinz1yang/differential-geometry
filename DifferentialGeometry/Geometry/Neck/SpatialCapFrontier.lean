module

public import DifferentialGeometry.Geometry.Neck.SpatialCapConnectedInterior
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall
public import DifferentialGeometry.Topology.ThreeManifold.CapFrontier
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import Mathlib.Topology.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Basic
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Neck.CapProfile
public import DifferentialGeometry.Geometry.Neck.CompactDomain
public import DifferentialGeometry.Geometry.Neck.EndNeckDatum
public import DifferentialGeometry.Geometry.Neck.RetainedNeckSide
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial
public import DifferentialGeometry.Geometry.Neck.Scalar
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.SphereSeparation (standardUnitSphereSides)
open DifferentialGeometry.Geometry.Neck (SphereModel)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} {U : Set M}

theorem SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} (nk : SpatialNeck g eps p)
    {level : ℝ} (hlevel : |level| ≤ 4) (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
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
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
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
    [PreconnectedSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore U)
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

private theorem exists_compactDomain_closedBall {r : ℝ} (hr : 0 < r) :
    ∃ K : CompactDomain ThreeSpace, K.carrier = Metric.closedBall (0 : ThreeSpace) r ∧
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) := by
  let F := (LinearEquiv.smulOfNeZero ℝ ThreeSpace r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  let e : Sphere 2 → ThreeSpace := F ∘ Subtype.val
  have he : IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      Subtype.val (isSmoothEmbedding_coe_sphere (E := ThreeSpace) (n := 2)) F
  have hfront : range e = F '' Metric.sphere (0 : ThreeSpace) 1 := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  let K := CompactDomain.ofSphereSides he (standardUnitSphereSides.image F.toHomeomorph) hfront
  have hK : K.carrier = F '' Metric.closedBall (0 : ThreeSpace) 1 := by
    change closure (F.toHomeomorph '' Metric.ball (0 : ThreeSpace) 1) =
      F.toHomeomorph '' Metric.closedBall (0 : ThreeSpace) 1
    rw [← F.toHomeomorph.image_closure, closure_ball _ one_ne_zero]
  have hscale : F '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) r
    := by
    change (fun x : ThreeSpace => r • x) '' Metric.closedBall 0 1 = _
    rw [Set.image_smul, smul_closedBall' hr.ne']
    simp only [smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  refine ⟨K,hK.trans hscale,?_⟩
  rw [hK]
  exact ⟨DifferentialGeometry.Topology.ThreeManifold.CapCore.ball F.toPartialDiffeomorph (fun _ _ => mem_univ _) rfl⟩

theorem exists_spatial_neck_closed_ball_frontier
    {eps r : ℝ} (heps : 0 < eps) (hepssmall : eps < 1 / 11)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r) {s : ℝ}
    (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹) :
    ∃ nk : SpatialNeck Neck.metric eps (r • (spherePoint : ThreeSpace)),
      (∀ z : StaticCap.neckBuffer eps, nk.map z.val = (r + z.val.2) • (z.val.1 : ThreeSpace)) ∧
      ∃ K : CompactDomain ThreeSpace,
        K.carrier = Metric.closedBall (0 : ThreeSpace) (r+s) ∧ Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
        (0 : ThreeSpace) ∈ interior K.carrier ∧
        frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
        (∀ z ∈ frontier K.carrier, metricScalarAt Neck.metric z = 1) ∧
        (∀ q : Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        (∀ z ∈ K.carrier, riemannianEDistOf Neck.metric 0 z ≤ ENNReal.ofReal (r+s)) := by
  let d := Neck.endNeckDatum r eps heps (hepssmall.trans (by norm_num)) hr ⌈eps⁻¹⌉₊ true
  obtain ⟨nk,hmark,hmap⟩ := d.toNormalizedNeck.exists_spatialNeck le_rfl hepssmall le_rfl
  change SpatialNeck Neck.metric eps (r • (spherePoint : ThreeSpace)) at nk
  have hmap' (z : StaticCap.neckBuffer eps) : nk.map z.val = (r+z.val.2) • (z.val.1 : ThreeSpace) := by
    exact (hmap z).trans (Neck.endNeckMap_apply r eps z)
  have hlevel (q : Sphere 2) (v : ℝ) (hv : v ∈ Ioo (-eps⁻¹) eps⁻¹) :
      nk.map (q,v) = (r+v) • (q : ThreeSpace) :=
    hmap' ⟨(q,v),by constructor <;> linarith [hv.1,hv.2]⟩
  have hrs : 0 < r+s := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos,hs.1]
  obtain ⟨K,hK,hmodel⟩ := exists_compactDomain_closedBall hrs
  refine ⟨nk,hmap',K,hK,hmodel,?_,?_,?_,?_,?_,?_⟩
  · rw [hK,interior_closedBall _ hrs.ne']
    exact Metric.mem_ball_self hrs
  · rw [hK,frontier_closedBall _ hrs.ne']
    ext x
    constructor
    · intro hx
      have hn : ‖x‖ = r+s := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
      let q : Sphere 2 := ⟨(r+s)⁻¹ • x,by
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrs),hn]
        exact inv_mul_cancel₀ hrs.ne'⟩
      refine ⟨q, ?_⟩
      change nk.map (q,s) = x
      rw [hlevel q s hs]
      exact smul_inv_smul₀ hrs.ne' x
    · rintro ⟨q,rfl⟩
      change nk.map (q,s) ∈ Metric.sphere (0 : ThreeSpace) (r+s)
      rw [hlevel q s hs]
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hrs]
      have hq : ‖(q : ThreeSpace)‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using q.property
      rw [hq,mul_one]
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro z hz
    rw [hK,frontier_closedBall _ hrs.ne'] at hz
    apply Neck.metricScalarAt_cylindrical
    have hn : ‖z‖ = r+s := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    rw [hn]
    linarith [hs.1]
  · intro q t ht
    rw [hK,hlevel q (s+t) ht,
      Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
    have hp : 0 < r+(s+t) := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos,ht.1]
    have hq : ‖(q : ThreeSpace)‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using q.property
    rw [abs_of_pos hp,hq,mul_one]
    constructor <;> intro hh <;> linarith
  · intro z hz
    rw [hK] at hz
    have hn : ‖z‖ ≤ r+s := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [show riemannianEDistOf Neck.metric 0 z = ENNReal.ofReal ‖z‖ from StandardCap.edist_zero z]
    exact ENNReal.ofReal_le_ofReal hn

end DifferentialGeometry.Geometry.Neck
