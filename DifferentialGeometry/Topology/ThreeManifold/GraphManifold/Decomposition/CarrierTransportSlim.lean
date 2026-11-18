module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportCusp
public import DifferentialGeometry.Analysis.Calculus.Manifold.DiffeomorphPullback

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SlimModel.mapCarrier
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} (m : SlimModel P) : SlimModel (P.mapCarrier e) :=
  m.ofMap

theorem slimModelIsInterval_mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} {m : SlimModel P} :
    slimModelIsInterval (m.mapCarrier e) ↔ slimModelIsInterval m := by
  cases m <;> exact Iff.rfl

theorem slimModelEnd_mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {P : PieceEmbedding W₀} (m : SlimModel P) (b : Bool) :
    slimModelEnd (m.mapCarrier e) b = slimModelEnd m b := by
  cases m <;> rfl

def slimEndOfMap (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) {count : ℕ}
    {piece : Fin count → PieceEmbedding W₀} (model : ∀ j, SlimModel (piece j))
    (x : SlimEnd (fun j => (model j).mapCarrier e)) : SlimEnd model :=
  ⟨x.1, (slimModelIsInterval_mapCarrier e (m := model x.1.1)).mp x.2⟩

def SlimPieces.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) :
    SlimPieces W₁ (Z.mapCarrier e) (C.mapCarrier e) where
  count := S.count
  piece j := (S.piece j).mapCarrier e
  model j := (S.model j).mapCarrier e
  disjoint j j' hjj' := by
    change Disjoint (range ((S.piece j).mapCarrier e).map)
      (range ((S.piece j').mapCarrier e).map)
    rw [PieceEmbedding.range_mapCarrier, PieceEmbedding.range_mapCarrier]
    exact (disjoint_image_iff e.injective).mpr (S.disjoint hjj')
  endFace x := S.endFace (slimEndOfMap e S.model x)
  endFace_eq x := by
    rw [S.endFace_eq, slimModelEnd_mapCarrier]
    rfl
  endFace_exhausted j F := by
    obtain ⟨b, h, hF⟩ := S.endFace_exhausted j F
    exact ⟨b, (slimModelIsInterval_mapCarrier e (m := S.model j)).mpr h, hF⟩
  endKind x := S.endKind (slimEndOfMap e S.model x)
  endFn x := S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩ ∘ e.symm
  endNear x := e.imageOpens (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
  endNear_interior x := by
    exact (image_mono (S.endNear_interior _)).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  endFn_smooth x := (S.endFn_smooth _).comp e.symm.contMDiff.contMDiffOn fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hy
    change e.symm (e z) ∈ S.endNear _
    rw [e.symm_apply_apply]
    exact hz
  endFn_regular x y hy h0 := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hz0 : S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩ z = 0 := by
      change S.endFn _ (e.symm (e z)) = 0 at h0
      rwa [e.symm_apply_apply] at h0
    have hd : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ)
        (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) z :=
      ((S.endFn_smooth _ z hz).contMDiffAt ((S.endNear _).isOpen.mem_nhds hz)).mdifferentiableAt
        (by simp)
    refine _root_.DifferentialGeometry.mfderiv_comp_symm_ne_zero e ?_ ?_
    · rw [e.symm_apply_apply]
      exact hd
    · rw [e.symm_apply_apply]
      exact S.endFn_regular _ z hz hz0
  endFn_level x := by
    have h := S.endFn_level ⟨slimEndOfMap e S.model x.1, x.2⟩
    have hA := (image_setOf e (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
      (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) (fun r => r = 0)).trans
      (congrArg (fun s => e '' s) h.symm)
    refine Eq.trans ?_ hA.symm
    rw [slimModelEnd_mapCarrier]
    exact image_comp e _ _
  endFn_eq x := by
    have h := S.endFn_eq ⟨slimEndOfMap e S.model x.1, x.2⟩
    have hA := (image_setOf e (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩)
      (S.endFn ⟨slimEndOfMap e S.model x.1, x.2⟩) (fun r => r ≤ 0)).trans
      (congrArg (fun s => e '' s) h.symm)
    refine Eq.trans ?_ hA.symm
    change range (e ∘ (S.piece x.1.1.1).map) ∩
        e '' (S.endNear ⟨slimEndOfMap e S.model x.1, x.2⟩ : Set W₀.Carrier) = _
    rw [range_comp, image_inter (f := (e : W₀.Carrier → W₁.Carrier)) e.injective]
    rfl

theorem SlimPieces.mapCarrier_union (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E} (S : SlimPieces W₀ Z C) :
    (S.mapCarrier e).union = e '' S.union := by
  rw [SlimPieces.union, SlimPieces.union, image_iUnion]
  exact iUnion_congr fun j => PieceEmbedding.range_mapCarrier e (S.piece j)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
