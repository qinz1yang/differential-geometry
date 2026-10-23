import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksSolid
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierIncidence

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization.MixedStage

variable {Q : ConnectedClosedOrientedManifold.{u} 3}


variable (σ : MixedStage Q)
  (hInc : ∀ k : σ.ProtSeam, ∀ t₀,
    Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀))
  (hp : σ.prot.Nonempty)

include hInc hp in
theorem inner_solid_host_not_one {j : Fin σ.toTorus.pairing.count} (b : Bool)
    (hj : j ∉ σ.prot) (hk : σ.kind (σ.seamPiece j b) = 1) :
    σ.kind (σ.hostPiece j b) ≠ 1 := by
  intro hh
  have hl : σ.kind (σ.toTorus.leftPiece j) = 1 := by cases b <;> first | exact hh | exact hk
  have hr : σ.kind (σ.toTorus.rightPiece j) = 1 := by cases b <;> first | exact hk | exact hh
  let PL : SolidTorusPiece σ.toTorus (σ.toTorus.leftPiece j) := by
    have P : ProductFibredPiece σ.toTorus (σ.toTorus.leftPiece j)
        (σ.kind (σ.toTorus.leftPiece j)) :=
      σ.piece _ (σ.seamPiece_not_mem_frozen hj true)
    rw [hl] at P
    exact P
  let PR : SolidTorusPiece σ.toTorus (σ.toTorus.rightPiece j) := by
    have P : ProductFibredPiece σ.toTorus (σ.toTorus.rightPiece j)
        (σ.kind (σ.toTorus.rightPiece j)) :=
      σ.piece _ (σ.seamPiece_not_mem_frozen hj false)
    rw [hr] at P
    exact P
  obtain ⟨k, hkP⟩ := hp
  have hi := DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation.mem_seamPair_of_solidSides σ.toTorus j PL PR (σ.toTorus.leftPiece k)
  rcases σ.toTorus.eq_or_eq_of_mem_seamPair hi with he | he
  · have hk1 : σ.kind (σ.toTorus.leftPiece k) = 1 := by rw [he]; exact hl
    have hf : σ.toTorus.leftPiece k ∉ σ.frozen := by
      rw [he]; exact σ.seamPiece_not_mem_frozen hj true
    exact σ.solid_seam_not_protected hInc true hf hk1 hkP
  · have hk1 : σ.kind (σ.toTorus.leftPiece k) = 1 := by rw [he]; exact hr
    have hf : σ.toTorus.leftPiece k ∉ σ.frozen := by
      rw [he]; exact σ.seamPiece_not_mem_frozen hj false
    exact σ.solid_seam_not_protected hInc true hf hk1 hkP

include hInc hp in
theorem terminal_inner_solid_host_eq_three (ht : σ.IsTerminal)
    {j : Fin σ.toTorus.pairing.count} (b : Bool) (hj : j ∉ σ.prot)
    (hk : σ.kind (σ.seamPiece j b) = 1) : σ.kind (σ.hostPiece j b) = 3 := by
  have hm := σ.kind_mem (σ.hostPiece j b) (σ.hostPiece_not_mem_frozen hj b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have h1 := σ.inner_solid_host_not_one hInc hp b hj hk
  have h2 := σ.terminal_inner_solid_host_ne_two ht b hj hk
  omega

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization.MixedStage
