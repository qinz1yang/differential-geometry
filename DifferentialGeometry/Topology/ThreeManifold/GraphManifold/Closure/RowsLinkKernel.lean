module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure

theorem zero_link_of_exits {X : Type} [TopologicalSpace X] {W : CompactCarrier.{0}}
    (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W) {ι : Type} (dom inner outer : ι → Set X) (uv : ι → X → ℝ)
    (σ : Fin Zr.count ≃ ι) (F : ι → X → ℝ) (N : ι → Set X)
    (hrange : ∀ i, range (Zr.piece i).map = ψ '' dom (σ i))
    (hbd : ∀ i, pieceBoundary (Zr.piece i) = ψ '' frontier (dom (σ i)))
    (hin : ∀ i, ψ '' inner (σ i) ⊆ interior (ψ '' dom (σ i)))
    (hout : ∀ i, ψ '' dom (σ i) ⊆ ψ '' outer (σ i))
    (hratio : ∀ i x, Zr.ratio i x = F (σ i) (ψ.symm x))
    (hnear : ∀ i, (Zr.near i : Set W.Carrier) = ψ '' N (σ i))
    (hN : ∀ k, IsOpen (N k)) (hfn : ∀ k, frontier (dom k) ⊆ N k)
    (huv : ∀ k z, z ∈ N k → F k z = uv k z) :
    ZeroLink ψ Zr dom inner outer uv := by
  refine ⟨σ, fun i => ⟨hrange i, hbd i, ?_, ?_, ?_,
    F (σ i), N (σ i), hN (σ i), hfn (σ i), huv (σ i), hratio i⟩⟩
  · exact (hrange i).symm ▸ hin i
  · exact (hrange i).symm ▸ hout i
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (show x ∈ ψ '' N (σ i) from hnear i ▸ hx)
    exact (hratio i (ψ z)).trans (huv (σ i) (ψ.symm (ψ z))
      ((ψ.symm_apply_apply z).symm ▸ hz))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure

end
