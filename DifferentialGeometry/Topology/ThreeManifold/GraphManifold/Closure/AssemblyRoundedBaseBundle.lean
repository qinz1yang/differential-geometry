import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyRoundedBaseAtlas
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCertificateSphereFaces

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

theorem mem_comap_neighborhood (b : R.Base) {x : R.domain} (hx : R.proj x ∈ R.neighborhood b) :
    x ∈ TopologicalSpace.Opens.comap R.proj (R.neighborhood b) :=
  hx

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
  ⟨R.proj_surjective, R.proj.continuous, R.isOpenMap_proj⟩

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
  have hloc : ∀ b, ∃ C : Set R.Base, IsCompact C ∧ b ∈ interior C ∧ C ⊆ R.neighborhood b :=
    fun b => exists_compact_subset (R.neighborhood b).isOpen (R.mem_neighborhood b)
  choose C hCc hCb hCsub using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun b => interior (C b)) (fun b => isOpen_interior)
    fun b hb => mem_iUnion.mpr ⟨b, hCb b⟩
  have hcov : R.proj ⁻¹' K = ⋃ b ∈ t, R.proj ⁻¹' (K ∩ C b) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (ht hx)
      exact ⟨b, hb, hx, interior_subset hxb⟩
    · rintro ⟨b, -, hx, -⟩
      exact hx
  rw [hcov]
  refine t.isCompact_biUnion fun b _ => ?_
  have hsub : K ∩ C b ⊆ R.neighborhood b := inter_subset_right.trans (hCsub b)
  rw [R.proj_preimage_eq_image_trivialization_symm b hsub]
  have hM : IsCompact (Subtype.val ⁻¹' (K ∩ C b) : Set (R.neighborhood b)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by
      rw [Subtype.range_coe_subtype]
      exact hsub)]
    exact hK.inter_right (hCc b).isClosed
  exact ((hM.prod isCompact_univ).image (R.trivialization b).symm.continuous).image
    continuous_subtype_val

theorem isCompact_rounded : IsCompact R.rounded :=
  (R.isCompact_proj_preimage R.rounded_compact).image continuous_subtype_val

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
