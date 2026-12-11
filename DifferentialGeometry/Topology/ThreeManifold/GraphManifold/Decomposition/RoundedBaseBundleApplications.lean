module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedBaseAtlas
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSphereFaces
public import DifferentialGeometry.Topology.FiberBundle.Proper

public section

section roundedBaseBundleDonor

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W)

theorem proj_trivialization_symm (b : R.Base) (y : R.neighborhood b × Circle) :
    R.proj ((R.trivialization b).symm y).val = y.1.val := by
  rw [← R.projection_trivialization b ((R.trivialization b).symm y),
    Diffeomorph.apply_symm_apply]

theorem proj_preimage_eq_image_trivialization_symm (b : R.Base) {A : Set R.Base}
    (hA : A ⊆ R.neighborhood b) :
    R.proj ⁻¹' A = Subtype.val '' ((R.trivialization b).symm ''
      ((Subtype.val ⁻¹' A : Set (R.neighborhood b)) ×ˢ (univ : Set Circle))) := by
  ext x
  constructor
  · intro hx
    have hxb : x ∈ TopologicalSpace.Opens.comap R.proj (R.neighborhood b) := hA hx
    refine ⟨⟨x, hxb⟩, ⟨R.trivialization b ⟨x, hxb⟩, ⟨?_, mem_univ _⟩,
      Diffeomorph.symm_apply_apply _ _⟩, rfl⟩
    change ((R.trivialization b ⟨x, hxb⟩).1 : R.Base) ∈ A
    rw [R.projection_trivialization b ⟨x, hxb⟩]
    exact hx
  · rintro ⟨_, ⟨y, ⟨hy, -⟩, rfl⟩, rfl⟩
    change R.proj ((R.trivialization b).symm y).val ∈ A
    rw [R.proj_trivialization_symm]
    exact hy

theorem proj_surjective : Surjective R.proj := fun b =>
  ⟨((R.trivialization b).symm (⟨b, R.mem_neighborhood b⟩, 1)).val,
    R.proj_trivialization_symm b _⟩

theorem isOpenQuotientMap_proj : _root_.IsOpenQuotientMap R.proj :=
  ⟨R.proj_surjective, R.proj.continuous, R.isOpenMap_proj_of_submersion⟩

theorem secondCountableTopology_base : SecondCountableTopology R.Base :=
  _root_.Topology.IsOpenQuotientMap.secondCountableTopology R.isOpenQuotientMap_proj

theorem isConnected_proj_fibre (b : R.Base) : IsConnected (R.proj ⁻¹' {b}) := by
  rw [R.proj_preimage_eq_image_trivialization_symm b
    (singleton_subset_iff.mpr (R.mem_neighborhood b))]
  have hpt : (Subtype.val ⁻¹' {b} : Set (R.neighborhood b)) = {⟨b, R.mem_neighborhood b⟩} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  rw [hpt]
  exact ((isConnected_singleton.prod isConnected_univ).image _
    (R.trivialization b).symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn

theorem isConnected_proj_preimage {K : Set R.Base} (hK : IsClosed K) (hc : IsConnected K) :
    IsConnected (R.proj ⁻¹' K) :=
  R.isOpenQuotientMap_proj.isQuotientMap.isCoinducing.isConnected_preimage_of_isClosed
    R.isConnected_proj_fibre hK hc

theorem isCompact_proj_preimage {K : Set R.Base} (hK : IsCompact K) :
    IsCompact (R.proj ⁻¹' K) := by
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  exact DifferentialGeometry.Topology.FiberBundle.isCompact_preimage_of_locallyTrivial (fun b => by
    refine ⟨R.neighborhood b, (R.neighborhood b).isOpen.mem_nhds (R.mem_neighborhood b), ?_⟩
    exact ⟨(R.trivialization b).toHomeomorph, fun x => R.projection_trivialization b x⟩) hK

theorem isCompact_rounded : IsCompact R.rounded :=
  (R.isCompact_proj_preimage R.rounded_compact).image continuous_subtype_val

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end roundedBaseBundleDonor

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W)

theorem exists_roundedBase_surfaces :
    ∃ (m : ℕ) (B : Fin m → Geometrization.GraphPresentation.CompactSurface.{u}) (ι : ∀ j, (B j).Carrier → R.Base),
      (∀ j, (B j).kind = .withBoundary) ∧
      (∀ j, ContMDiff (Geometrization.GraphPresentation.SurfaceModel.model (B j).kind) (𝓡 2) ∞ (ι j)) ∧
      (∀ j, Injective (ι j)) ∧ (⋃ j, range (ι j)) = R.roundedBase ∧
      Pairwise (fun j j' => Disjoint (range (ι j)) (range (ι j'))) ∧
      ∀ j b, (Geometrization.GraphPresentation.SurfaceModel.model (B j).kind).IsBoundaryPoint b ↔ R.rounding (ι j b) = 0 := by
  let e := Finite.equivFin (ConnectedComponents R.roundedBase)
  refine ⟨Nat.card (ConnectedComponents R.roundedBase), fun k => R.roundedBaseSurface (e.symm k),
    fun k => R.roundedBaseIncl (e.symm k), fun k => R.roundedBaseSurface_kind _,
    fun k => R.contMDiff_roundedBaseIncl _, fun k => R.roundedBaseIncl_injective _, ?_, ?_,
    fun k b => roundedBaseSurface_isBoundaryPoint_iff⟩
  · exact (e.symm.surjective.iUnion_comp fun j => range (R.roundedBaseIncl j)).trans
      R.iUnion_range_roundedBaseIncl
  · intro k k' hkk'
    exact R.pairwise_disjoint_range_roundedBaseIncl (e.symm.injective.ne hkk')

theorem isCompact_range_roundedBaseIncl (j : ConnectedComponents R.roundedBase) :
    IsCompact (range (R.roundedBaseIncl j)) := by
  rw [R.range_roundedBaseIncl]
  exact (R.isClosed_roundedBaseComponent j).isCompact.image continuous_subtype_val

theorem isConnected_range_roundedBaseIncl (j : ConnectedComponents R.roundedBase) :
    IsConnected (range (R.roundedBaseIncl j)) := by
  rw [R.range_roundedBaseIncl]
  exact (R.isConnected_roundedBaseComponent j).image _ continuous_subtype_val.continuousOn

theorem isCompact_proj_preimage_range_roundedBaseIncl (j : ConnectedComponents R.roundedBase) :
    IsCompact (R.proj ⁻¹' range (R.roundedBaseIncl j)) :=
  R.isCompact_proj_preimage (R.isCompact_range_roundedBaseIncl j)

theorem isConnected_proj_preimage_range_roundedBaseIncl (j : ConnectedComponents R.roundedBase) :
    IsConnected (R.proj ⁻¹' range (R.roundedBaseIncl j)) :=
  R.isConnected_proj_preimage (R.isCompact_range_roundedBaseIncl j).isClosed
    (R.isConnected_range_roundedBaseIncl j)

variable {R} in
theorem isOpen_iff_isOpen_proj_preimage {U : Set R.Base} :
    IsOpen U ↔ IsOpen (R.proj ⁻¹' U) :=
  (R.isOpenQuotientMap_proj.isQuotientMap.isOpen_preimage).symm

theorem metrizableSpace_base : TopologicalSpace.MetrizableSpace R.Base := by
  have := R.secondCountableTopology_base
  have : LocallyCompactSpace R.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) R.Base
  exact Manifold.metrizableSpace (𝓡 2) R.Base

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
