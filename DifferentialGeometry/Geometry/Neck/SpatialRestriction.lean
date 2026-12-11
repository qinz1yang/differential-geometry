module

public import DifferentialGeometry.Topology.Manifold.ConnectedComponent
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
public import DifferentialGeometry.Geometry.Neck.SpatialNeckRestriction

public section

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck


open DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem SpatialNeck.exists_restrict_target
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {eps : ℝ}
    (nk : SpatialNeck g eps p) (U : TopologicalSpace.Opens M)
    (hcapture : nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U) :
    ∃ (hp : p ∈ U) (out : SpatialNeck (g.restrictOpen U) eps ⟨p, hp⟩),
      out.center = nk.center ∧
      (∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (out.map z : M) = nk.map z) ∧
      (∀ x : U, out.map.symm x = nk.map.symm (x : M)) ∧
      out.map.target = {x : U | (x : M) ∈ nk.map.target} ∧
      ∀ x : U, metricScalarAt (g.restrictOpen U) x = metricScalarAt g (x : M) := by
  have hcenter : (nk.center, (0 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  have hp : p ∈ U := by
    have hm := hcapture (mem_image_of_mem nk.map hcenter)
    rwa [nk.center_eq] at hm
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨p, hp⟩
  let out := nk.restrictOpen (x := ⟨p, hp⟩) hcapture
  have hitarget : i.target = (U : Set M) := U.openPartialHomeomorphSubtypeCoe_target ⟨p, hp⟩
  refine ⟨hp, out, rfl, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change (((nk.map.trans i.symm) z : U) : M) = nk.map z
    rw [PartialDiffeomorph.trans_apply]
    apply i.right_inv'
    rw [hitarget]
    exact hcapture ⟨z, hz, rfl⟩
  · intro x
    rfl
  · change (nk.map.trans i.symm).target = {x : U | (x : M) ∈ nk.map.target}
    rw [show (nk.map.trans i.symm).target =
      (nk.map.toPartialEquiv.trans i.toPartialEquiv.symm).target from rfl]
    rw [PartialEquiv.trans_target]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · intro hx
      exact ⟨mem_univ _, hx⟩
  · intro x
    exact metricScalarAt_restrictOpen g U x

theorem SpatialNeck.controlled_range_subset_connectedComponent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {eps : ℝ} (nk : SpatialNeck g eps p) :
    nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ connectedComponent p := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hpre : IsPreconnected (nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image nk.map
      (nk.map.contMDiffOn_toFun.continuousOn.mono nk.domain)
  apply hpre.subset_connectedComponent
  exact ⟨(nk.center,0), ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos),
    inv_pos.mpr nk.eps_pos⟩, nk.center_eq⟩

theorem SpatialNeck.exists_of_restrictOpen
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {U : TopologicalSpace.Opens M}
    {p : U} {eps : ℝ} (nk : SpatialNeck (g.restrictOpen U) eps p) :
    ∃ out : SpatialNeck g eps (p : M),
      out.center = nk.center ∧
      (∀ z, out.map z = (nk.map z : M)) ∧
      (∀ x : U, out.map.symm (x : M) = nk.map.symm x) ∧
      out.map.source = nk.map.source ∧
      out.map.target = Subtype.val '' nk.map.target := by
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U ⟨p⟩
  let F := Metric.partialDiffeomorphTransMixed nk.map iU
  have hmap (z : Cylinder) : F z = (nk.map z : M) := rfl
  have hsource : F.source = nk.map.source := by
    ext z
    change (z ∈ nk.map.source ∧ nk.map z ∈ (univ : Set U)) ↔ z ∈ nk.map.source
    simp only [mem_univ, and_true]
  have hder (z : Cylinder) : mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F z = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map z :=
    mfderiv_subtypeVal_comp nk.map z
  have hscalar : metricScalarAt (g.restrictOpen U) p = metricScalarAt g (p : M) :=
    metricScalarAt_restrictOpen g U p
  have hQ : 0 < metricScalarAt g (p : M) := hscalar ▸ nk.Q_pos
  let cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => nk.cylinder.metric 0)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g (p : M)) hQ g)
      F (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) {0} ⌈eps⁻¹⌉₊ eps := {
    pullback := nk.comparison.pullback
    pullback_eq := by
      intro s z hz v
      rw [nk.comparison.pullback_eq s z hz v]
      simp only [scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
        hscalar, hder]
      rfl
    jet := nk.comparison.jet
    jet_zero := nk.comparison.jet_zero
    jet_succ := nk.comparison.jet_succ
    equivalence := nk.comparison.equivalence
    close := nk.comparison.close }
  refine ⟨{
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hQ
    cylinder := nk.cylinder
    map := F
    center := nk.center
    center_eq := congrArg Subtype.val nk.center_eq
    domain := hsource ▸ nk.domain
    comparison := cmp }, rfl, hmap, ?_, hsource, ?_⟩
  · intro x
    change nk.map.symm (iU.symm (x : M)) = nk.map.symm x
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U ⟨p⟩ x.property]
  · ext x
    change (x ∈ iU.target ∧ iU.symm x ∈ nk.map.target) ↔
      x ∈ Subtype.val '' nk.map.target
    constructor
    · rintro ⟨hxU, hx⟩
      exact ⟨iU.symm x, hx, iU.right_inv hxU⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · exact iU.map_source (mem_univ y)
      rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U ⟨p⟩ y.property]
      exact hy

theorem exists_spatial_neck_frontier_on_connectedComponent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ}
    {ι : Type*} (b : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ b, |level i| < eps⁻¹)
    (c : M) {W : Set M} (hW : IsCompact W)
    (hregular : closure (interior W) = W) (hcomponent : W ⊆ connectedComponent c)
    (hfront : frontier W = ⋃ i ∈ b, range (fun q => (neck i).map (q, level i)))
    (hdisjoint : (b : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q => (neck i).map (q, level i)))
        (range (fun q => (neck j).map (q, level j))))) :
    let U := connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) c
    let W' := (Subtype.val : U → M) ⁻¹' W
    ∃ (point' : {i // i ∈ b} → U)
      (neck' : ∀ i, SpatialNeck (g.restrictOpen U) eps (point' i)),
      (∀ i, (point' i : M) = point i.val) ∧
      (∀ i, (neck' i).center = (neck i.val).center) ∧
      (∀ i z, z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ →
        ((neck' i).map z : M) = (neck i.val).map z) ∧
      IsCompact W' ∧ closure (interior W') = W' ∧
      interior W' = (Subtype.val : U → M) ⁻¹' interior W ∧
      frontier W' = ⋃ i, range (fun q => (neck' i).map (q, level i.val)) ∧
      Pairwise (fun i j => Disjoint
        (range (fun q => (neck' i).map (q, level i.val)))
        (range (fun q => (neck' j).map (q, level j.val)))) := by
  classical
  intro U W'
  have hcontrolled (i : {i // i ∈ b}) (q : Sphere 2) :
      (q, level i.val) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    exact ⟨mem_univ _, abs_lt.mp (hlevel i.val i.property)⟩
  have hcapture (i : {i // i ∈ b}) :
      (neck i.val).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U := by
    let x := (neck i.val).map ((neck i.val).center, level i.val)
    have hxfront : x ∈ frontier W := by
      rw [hfront]
      exact mem_iUnion₂.mpr ⟨i.val, i.property, ⟨(neck i.val).center, rfl⟩⟩
    have hxc : x ∈ connectedComponent c := hcomponent (hW.isClosed.frontier_subset hxfront)
    have hxp : x ∈ connectedComponent (point i.val) :=
      DifferentialGeometry.Geometry.Neck.SpatialNeck.controlled_range_subset_connectedComponent (neck i.val)
        ⟨((neck i.val).center, level i.val), hcontrolled i _, rfl⟩
    have heq : connectedComponent (point i.val) = connectedComponent c :=
      (connectedComponent_eq hxp).trans (connectedComponent_eq hxc).symm
    change _ ⊆ connectedComponent c
    rw [← heq]
    exact DifferentialGeometry.Geometry.Neck.SpatialNeck.controlled_range_subset_connectedComponent (neck i.val)
  choose hp nk hspec using
    fun i : {i // i ∈ b} => DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_restrict_target (neck i.val) U (hcapture i)
  have hcenter (i : {i // i ∈ b}) : (nk i).center = (neck i.val).center :=
    (hspec i).1
  have hmap (i : {i // i ∈ b}) (z : Cylinder)
      (hz : z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
      ((nk i).map z : M) = (neck i.val).map z :=
    (hspec i).2.1 z hz
  let point' (i : {i // i ∈ b}) : U := ⟨point i.val, hp i⟩
  have hinterior : interior W' = (Subtype.val : U → M) ⁻¹' interior W :=
    (U.isOpenEmbedding'.isOpenMap.preimage_interior_eq_interior_preimage
      continuous_subtype_val W).symm
  have hrange (i : {i // i ∈ b}) :
      range (fun q => (nk i).map (q, level i.val)) =
        (Subtype.val : U → M) ⁻¹' range (fun q => (neck i.val).map (q, level i.val)) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, (hmap i _ (hcontrolled i q)).symm⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext ((hmap i _ (hcontrolled i q)).trans hq)⟩
  refine ⟨point', nk, fun _ => rfl, hcenter, hmap, ?_, ?_, hinterior, ?_, ?_⟩
  · exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hW
      (fun x hx => ⟨⟨x, hcomponent hx⟩, rfl⟩)
  · rw [hinterior, ← U.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hregular]
  · rw [← U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, hfront]
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨i, hi, hxi⟩
      exact ⟨⟨i, hi⟩, (hrange ⟨i, hi⟩).superset hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨i.val, i.property, (hrange i).subset hxi⟩
  · intro i j hij
    rw [hrange, hrange]
    exact (hdisjoint i.property j.property (fun h => hij (Subtype.ext h))).preimage _

end DifferentialGeometry.Geometry.Neck
