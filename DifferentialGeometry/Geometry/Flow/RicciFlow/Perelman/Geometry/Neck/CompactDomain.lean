module

public import DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary
public import DifferentialGeometry.Geometry.Neck.Spatial
import all DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (slab_boundary_chart slab_lower_boundary_chart)

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

private theorem frontier_image_univ_prod_Icc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    {a b : ℝ} (hab : a ≤ b)
    (Φ : PartialDiffeomorph CylinderModel ThreeSpaceModel Cylinder M ∞)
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

private theorem exists_compactDomain_of_cylinder_slab
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]
    (F : PartialDiffeomorph CylinderModel ThreeSpaceModel Cylinder M ∞) {a b : ℝ} (hab : a < b)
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
  · exact slab_lower_boundary_chart F hab hsrc p
  · exact slab_boundary_chart F hab hsrc p

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {x : M}

namespace SpatialNeck

theorem exists_compactDomain_eq_image_slab
    (nk : DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.SpatialNeck g eps x) :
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
