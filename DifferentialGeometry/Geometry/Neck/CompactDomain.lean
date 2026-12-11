module

public import DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonalSlab
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
public import DifferentialGeometry.Topology.Manifold.ULift
public import DifferentialGeometry.Topology.ProjectiveSpace.AffineThreeBall
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ProjectiveSpace.PuncturedThree
public import DifferentialGeometry.Topology.ProjectiveSpace.Real
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreGeometry
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure
public import DifferentialGeometry.Topology.SphereSeparation.Sides
import all DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalSlab

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient
  (closedSlab closedSlab_eq_image isCompact_closedSlab isConnected_closedSlab
    closure_interior_closedSlab exists_boundary_chart_closedSlab_image)

private theorem frontier_image_univ_prod_Icc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    {a b : ℝ} (hab : a ≤ b)
    (Φ : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
    (hsub : Set.univ ×ˢ Set.Icc a b ⊆ Φ.source)
    (hci : IsClosed (Φ '' (Set.univ ×ˢ Set.Icc a b))) :
    frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) = Φ '' (Set.univ ×ˢ ({a, b} : Set ℝ)) := by
  have hImage : Φ.toOpenPartialHomeomorph.IsImage (Set.univ ×ˢ Set.Icc a b)
      (Φ '' (Set.univ ×ˢ Set.Icc a b)) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    change Φ '' (Φ.source ∩ (Set.univ ×ˢ Set.Icc a b)) =
      Φ.target ∩ Φ '' (Set.univ ×ˢ Set.Icc a b)
    have ht : Φ '' (Set.univ ×ˢ Set.Icc a b) ⊆ Φ.target := by
      rintro y ⟨x, hx, rfl⟩
      exact Φ.map_source' (hsub hx)
    rw [inter_eq_right.mpr hsub, inter_eq_right.mpr ht]
  have hcs : IsClosed (Set.univ ×ˢ Set.Icc a b : Set Cylinder) :=
    isClosed_univ.prod isClosed_Icc
  have hs0 : frontier (Set.univ ×ˢ Set.Icc a b) ⊆ Φ.source :=
    fun x hx => hsub (hcs.closure_eq ▸ frontier_subset_closure hx)
  have ht0 : frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) ⊆ Φ '' (Set.univ ×ˢ Set.Icc a b) :=
    fun y hy => hci.closure_eq ▸ frontier_subset_closure hy
  have ht : frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) ⊆ Φ.target := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := ht0 hy
    exact Φ.map_source' (hsub hx)
  have h := hImage.frontier.image_eq
  change Φ '' (Φ.source ∩ frontier (Set.univ ×ˢ Set.Icc a b)) =
    Φ.target ∩ frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) at h
  rw [inter_eq_right.mpr hs0, inter_eq_right.mpr ht] at h
  rw [← h, frontier_univ_prod_eq, frontier_Icc hab]

theorem exists_compactDomain_of_cylinder_slab
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]
    (F : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞) {a b : ℝ} (hab : a < b)
    (hsrc : univ ×ˢ Icc a b ⊆ F.source) :
    ∃ K : CompactDomain M, K.carrier = F '' (univ ×ˢ Icc a b) := by
  let U : Set Cylinder := univ ×ˢ Ioo a b
  let B : Set Cylinder := univ ×ˢ Icc a b
  have hUc : closure U = B := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
  have hUB : U ⊆ B := prod_mono subset_rfl Ioo_subset_Icc_self
  have hBc : IsCompact B := isCompact_univ.prod isCompact_Icc
  have hFc : IsCompact (F '' B) :=
    hBc.image_of_continuousOn (F.contMDiffOn_toFun.continuousOn.mono hsrc)
  let : ConnectedSpace (Sphere 2) := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
  have hconnected : IsConnected B := isConnected_univ.prod
    ((convex_Icc a b).isConnected ⟨a, le_rfl, hab.le⟩)
  have hregular : closure (interior (F '' B)) = F '' B := by
    apply subset_antisymm
    · exact closure_minimal interior_subset hFc.isClosed
    · have hFUopen : IsOpen (F '' U) := DifferentialGeometry.image_opens_isOpen F
        (U := ⟨U, isOpen_univ.prod isOpen_Ioo⟩) (hUB.trans hsrc)
      have hFUi : F '' U ⊆ interior (F '' B) :=
        interior_maximal (image_mono hUB) hFUopen
      have hcont : ContinuousOn F (closure U) := by
        rw [hUc]
        exact F.contMDiffOn_toFun.continuousOn.mono hsrc
      have hh : F '' closure U ⊆ closure (F '' U) := hcont.image_closure
      rw [hUc] at hh
      exact hh.trans (closure_mono hFUi)
  refine ⟨{ carrier := F '' B
            compact := hFc
            connected := hconnected.image F (F.contMDiffOn_toFun.continuousOn.mono hsrc)
            regular_closed := hregular
            boundary_chart := ?_ }, rfl⟩
  intro x hx
  have hf : frontier (F '' B) = F '' (univ ×ˢ ({a, b} : Set ℝ)) :=
    frontier_image_univ_prod_Icc hab.le F hsrc hFc.isClosed
  rw [hf] at hx
  obtain ⟨⟨p, z⟩, hz, rfl⟩ := hx
  rcases (show z = a ∨ z = b from hz.2) with rfl | rfl
  · exact DifferentialGeometry.Topology.Manifold.exists_cylinder_slab_lower_boundary_chart F hab hsrc p
  · exact DifferentialGeometry.Topology.Manifold.exists_cylinder_slab_upper_boundary_chart F hab hsrc p

theorem exists_compact_domain_diagonal_slab_with_cap_core
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) :
    ∃ K : CompactDomain M,
      K.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) := by
  have hr : d '' closedSlab L =
      d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) := by
    rw [closedSlab_eq_image]
    rfl
  let K : CompactDomain M :=
    { carrier := d '' closedSlab L
      compact := (isCompact_closedSlab L).image d.continuous
      connected := (isConnected_closedSlab hL.le).image d d.continuous.continuousOn
      regular_closed := by
        change closure (interior (d.toHomeomorph '' closedSlab L)) = d.toHomeomorph '' closedSlab L
        rw [← d.toHomeomorph.image_interior, ← d.toHomeomorph.image_closure,
          closure_interior_closedSlab hL]
      boundary_chart := fun x hx => exists_boundary_chart_closedSlab_image d hL x hx }
  refine ⟨K, hr, ?_⟩
  change Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (d '' closedSlab L))
  rw [hr]
  exact DifferentialGeometry.Topology.ThreeManifold.nonempty_cap_core_diagonal_slab d hL

theorem exists_compact_domain_diagonal_slab_with_cap_core_around_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) (p : Cylinder) (hp : |p.2| < L) :
    ∃ K : CompactDomain M,
      K.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
      d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) ∈ interior K.carrier := by
  obtain ⟨K,hK,hcore⟩ := exists_compact_domain_diagonal_slab_with_cap_core d hL
  refine ⟨K,hK,hcore,?_⟩
  rw [hK]
  exact (DifferentialGeometry.Geometry.Metric.RicciSoliton.mem_interior_image_slab_iff d L p).2 hp

section

open DifferentialGeometry.Topology (SphereTwo)
open DifferentialGeometry.Topology.SphereSeparation
open DifferentialGeometry.Topology.Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  {e : SphereTwo → M}

def CompactDomain.ofSphereSides
    {A : Set M}
    (he : Manifold.IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e)
    (d : SphereSides A) (hA : Set.range e = A) : CompactDomain M where
  carrier := closure d.compactSide
  compact := d.isCompact_closure_compactSide
  connected := d.isConnected_compactSide.closure
  regular_closed := by rw [d.interior_closure_compactSide]
  boundary_chart := by
    intro x hx
    have hxA : x ∈ A := by
      simpa only [d.frontier_closure_compactSide] using hx
    have hxrange : x ∈ Set.range e := by
      rw [hA]
      exact hxA
    rcases hxrange with ⟨z, rfl⟩
    have hcharts : Nonempty (EmbeddedSphereSideNormalChart e d.compactSide z) := by
      subst A
      exact compactSideNormalChart_nonempty he d z
    obtain ⟨c⟩ := hcharts
    let φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞ :=
      { c.base.normalForm.codChart.toPartialEquiv with
        open_source := c.base.normalForm.codChart.open_source
        open_target := c.base.normalForm.codChart.open_target
        contMDiffOn_toFun :=
          contMDiffOn_of_mem_maximalAtlas c.base.normalForm.codChart_mem_maximalAtlas
        contMDiffOn_invFun :=
          contMDiffOn_symm_of_mem_maximalAtlas c.base.normalForm.codChart_mem_maximalAtlas }
    let L : ThreeSpace ≃L[ℝ] ThreeSpace :=
      (c.base.normalForm.equiv.symm.trans c.orientation.tangentNormalEquiv).trans
        (ContinuousLinearEquiv.neg ℝ)
    let F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞ :=
      (DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ
        c.base.neighborhood c.base.isOpen_neighborhood).trans
          L.toDiffeomorph.toPartialDiffeomorph
    refine ⟨F, ?_, ?_, ?_⟩
    · exact ⟨⟨c.base.neighborhood_subset_codChart_source
        c.base.image_mem_neighborhood, c.base.image_mem_neighborhood⟩, Set.mem_univ _⟩
    · change -(c.coordinate (e z) 0) = 0
      rw [c.coordinate_zero_apply,
        (c.base.normalCoordinate_eq_zero_iff c.base.image_mem_neighborhood).2 ⟨z, rfl⟩]
      cases c.orientation <;> simp [NormalOrientation.orient]
    · intro y hy
      have hyneighborhood : y ∈ c.base.neighborhood := hy.1.2
      change y ∈ closure d.compactSide ↔ -(c.coordinate y 0) ≤ 0
      rw [neg_nonpos]
      exact c.mem_closure_iff_coordinate_nonneg hyneighborhood

@[simp] theorem CompactDomain.ofSphereSides_carrier
    {A : Set M}
    (he : Manifold.IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e)
    (d : SphereSides A) (hA : Set.range e = A) :
    (CompactDomain.ofSphereSides he d hA).carrier = closure d.compactSide := rfl

end

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}

namespace SpatialNeck

theorem exists_compactDomain_eq_image_slab
    (nk : Neck.SpatialNeck g eps x) :
    ∃ K : CompactDomain M, K.carrier = nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) ∧
      x ∈ interior K.carrier ∧
      frontier K.carrier = nk.map '' (univ ×ˢ ({-10, 10} : Set ℝ)) := by
  have hsmall : (10 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
    (by linarith [nk.eps_small])
  have hsrc : univ ×ˢ Icc (-10 : ℝ) 10 ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨K, hK⟩ := exists_compactDomain_of_cylinder_slab nk.map
    (by norm_num : (-10 : ℝ) < 10) hsrc
  have hU : IsOpen (nk.map '' (univ ×ˢ Ioo (-10 : ℝ) 10)) :=
    DifferentialGeometry.image_opens_isOpen nk.map
      (U := ⟨univ ×ˢ Ioo (-10 : ℝ) 10, isOpen_univ.prod isOpen_Ioo⟩)
      ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hsrc)
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hK]
    apply interior_maximal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hU
    exact ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩
  · rw [hK]
    exact frontier_image_univ_prod_Icc (by norm_num) nk.map hsrc (hK ▸ K.compact.isClosed)

end SpatialNeck

end DifferentialGeometry.Geometry.Neck

end
