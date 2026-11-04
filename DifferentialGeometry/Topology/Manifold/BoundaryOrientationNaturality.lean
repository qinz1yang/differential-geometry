module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CarrierSurgerySeamOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.Manifold

variable {C D : CompactCarrier.{u}}

theorem boundary_orientation_eq_of_orientation_preserving_comp
    (l : PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (r : PartialDiffeomorph halfCollarModel D.model
      (Torus × EuclideanHalfSpace 1) D.Carrier ∞)
    (hl : l.source = halfCollarSource) (hr : r.source = halfCollarSource)
    (f : C.Carrier → D.Carrier) (p0 : surgeryHalfDomain)
    (hf : MDifferentiableAt C.model D.model f (l p0.val))
    (he : ∀ p ∈ halfCollarSource, r p = f (l p))
    (hpos : ∃ A : TangentSpace C.model (l p0.val) ≃ₗ[ℝ]
        TangentSpace D.model (f (l p0.val)),
      (∀ v, A v = mfderiv C.model D.model f (l p0.val) v) ∧
        Orientation.map (Fin 3) A (C.orientation.orientation (l p0.val)) =
          D.orientation.orientation (f (l p0.val))) :
    ∀ p (hp : p ∈ halfCollarSource),
      Orientation.map (Fin 3) (carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)).symm
        (C.orientation.orientation (l p)) =
      Orientation.map (Fin 3) (carrierSurgeryPatchTangentEquiv r (hr.symm ▸ hp)).symm
        (D.orientation.orientation (r p)) := by
  obtain ⟨OL, hOL⟩ := exists_surgeryHalfCollarOrientation l hl
  obtain ⟨OR, hOR⟩ := exists_surgeryHalfCollarOrientation r hr
  obtain ⟨A, hA, hAo⟩ := hpos
  let L := carrierSurgeryPatchTangentEquiv l
    (hl.symm ▸ (show p0.val ∈ halfCollarSource from p0.property))
  let R := carrierSurgeryPatchTangentEquiv r
    (hr.symm ▸ (show p0.val ∈ halfCollarSource from p0.property))
  have hder : R = L.trans A := by
    apply LinearEquiv.ext
    intro v
    have hg : (r : Torus × EuclideanHalfSpace 1 → D.Carrier) =ᶠ[𝓝 p0.val] f ∘ l := by
      filter_upwards [surgeryHalfDomain.isOpen.mem_nhds p0.property] with p hp
      exact he p hp
    change mfderiv halfCollarModel D.model r p0.val v = A (L v)
    rw [hg.mfderiv_eq]
    change mfderiv halfCollarModel D.model (f ∘ l) p0.val v = A (L v)
    erw [mfderiv_comp_apply p0.val hf
      (l.mdifferentiableAt (by simp)
        (hl.symm ▸ (show p0.val ∈ halfCollarSource from p0.property))), ← hA]
    rfl
  have hpoint : OL.orientation p0 = OR.orientation p0 := by
    apply (Orientation.map (Fin 3) R).injective
    erw [hder, DifferentialGeometry.orientation_map_trans, hOL]
    have hR0 := hOR p0
    rw [show carrierSurgeryPatchTangentEquiv r
        (hr.symm ▸ (show p0.val ∈ halfCollarSource from p0.property)) = L.trans A
        from hder] at hR0
    rw [he p0.val p0.property] at hR0
    exact hAo.trans hR0.symm
  have hsame : OL = OR := OL.eq_of_eq_at OR p0 hpoint
  intro p hp
  let q : surgeryHalfDomain := ⟨p, hp⟩
  have hL := hOL q
  have hR := hOR q
  rw [← hL, ← hR, hsame]
  rw [← Orientation.map_symm (ι := Fin 3)
      (carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)),
    ← Orientation.map_symm (ι := Fin 3)
      (carrierSurgeryPatchTangentEquiv r (hr.symm ▸ hp))]
  exact (Equiv.symm_apply_apply
      (Orientation.map (Fin 3) (carrierSurgeryPatchTangentEquiv l (hl.symm ▸ hp)))
      (OR.orientation q)).trans
    (Equiv.symm_apply_apply
      (Orientation.map (Fin 3) (carrierSurgeryPatchTangentEquiv r (hr.symm ▸ hp)))
      (OR.orientation q)).symm

end DifferentialGeometry.Topology.Manifold
