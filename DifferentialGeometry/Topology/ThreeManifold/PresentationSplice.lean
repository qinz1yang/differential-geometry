module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeProof

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace TorusPresentation

variable {W : CompactCarrier.{u}} (T : TorusPresentation W)

structure LocalCutSystem (k : CarrierModel) (i : Fin T.components.count)
    (R : TorusPresentation (T.Component i)) where
  system : EmbeddedCutSystem (T.Component i) k
  seamEquiv : Fin system.seamCount ≃ Fin R.pairing.count
  seam_eq : ∀ c, system.seam c = R.seam (seamEquiv c)
  matching_eq : ∀ c, system.matching c = R.pairing.matching (seamEquiv c)
  port : Fin system.externalCount ≃ T.OwnedSide i
  port_collar : ∀ l p, p ∈ halfCollarSource →
    Subtype.val (system.fold (system.sideCollar (system.externalSide l) p)) =
      T.sideCollar (port l).val p

namespace LocalCutSystem

variable {T} {k : CarrierModel}

def refinement {R : ∀ i, TorusPresentation (T.Component i)}
    (L : ∀ i, T.LocalCutSystem k i (R i)) : T.Refinement k where
  system i := (L i).system
  port i := (L i).port
  port_collar i := (L i).port_collar

end LocalCutSystem

end TorusPresentation

end DifferentialGeometry.Topology.ThreeManifold.Seifert

open DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation.LocalCutSystem

namespace DifferentialGeometry.Topology.TorusPresentation

namespace LocalCutSystem

variable {W : CompactCarrier.{u}} {T : DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation W}
  {k : CarrierModel}

theorem exists_piecewise_presentation {R : ∀ i, TorusPresentation (T.Component i)}
    (L : ∀ i, T.LocalCutSystem k i (R i)) :
    ∃ S : TorusPresentation W, ∃ hc : S.externalCount = T.externalCount,
      ∃ e : (Fin T.pairing.count ⊕ Σ i, Fin (R i).pairing.count) ≃ Fin S.pairing.count,
        (∀ j p, p ∈ halfCollarSource →
          S.external.collar (Fin.cast hc.symm j) p = T.external.collar j p) ∧
        (∀ j p, p ∈ signedCollarSource → S.seam (e (.inl j)) p = T.seam j p) ∧
        (∀ i j p, p ∈ signedCollarSource →
          S.seam (e (.inr ⟨i, j⟩)) p = T.pieceToCarrier i ((R i).seam j p)) ∧
        (∀ j, S.pairing.matching (e (.inl j)) = T.pairing.matching j) ∧
        (∀ i j, S.pairing.matching (e (.inr ⟨i, j⟩)) = (R i).pairing.matching j) := by
  let Rf := refinement L
  let σ : (Σ i, Fin (R i).pairing.count) ≃ Σ i, Fin (Rf.system i).seamCount :=
    Equiv.sigmaCongrRight fun i => (L i).seamEquiv.symm
  let e : (Fin T.pairing.count ⊕ Σ i, Fin (R i).pairing.count) ≃
      Fin (Rf.newSeamCount + T.pairing.count) :=
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (σ.trans finSigmaFinEquiv) (Equiv.refl _))).trans
      finSumFinEquiv
  refine ⟨Rf.splice.toTorusPresentation, rfl, e, fun j p hp => Rf.splice_external_collar j hp,
    fun j p _ => ?_, fun i j p _ => ?_, fun j => ?_, fun i j => ?_⟩
  · change Rf.splice.toTorusPresentation.seam (finSumFinEquiv (.inr j)) p = _
    rw [Rf.splice_seam_old]
  · have h1 := Rf.seam_new i ((L i).seamEquiv.symm j)
    have h2 := Rf.newSeam_apply ⟨i, (L i).seamEquiv.symm j⟩ p
    have h3 := (L i).seam_eq ((L i).seamEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h3
    calc _ = Rf.newSeam ⟨i, (L i).seamEquiv.symm j⟩ p :=
          congrArg (fun Φ : PartialDiffeomorph signedCollarModel W.model (Torus × ℝ) W.Carrier ∞ =>
            Φ p) h1
      _ = T.cutMap ((L i).system.seam ((L i).seamEquiv.symm j) p).val := h2
      _ = T.cutMap ((R i).seam j p).val := by rw [h3]
  · exact Rf.splice_matching_old j
  · have h1 := Rf.matching_new i ((L i).seamEquiv.symm j)
    have h3 := (L i).matching_eq ((L i).seamEquiv.symm j)
    rw [Equiv.apply_symm_apply] at h3
    exact h1.trans h3

end LocalCutSystem

end DifferentialGeometry.Topology.TorusPresentation
