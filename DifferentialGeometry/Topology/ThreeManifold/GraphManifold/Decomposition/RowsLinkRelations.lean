module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v w

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {X : Type v} [TopologicalSpace X] {W : CompactCarrier.{u}}

def ZeroLink (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W) {ι : Type w}
    (dom inner outer : ι → Set X) (uv : ι → X → ℝ) : Prop :=
  ∃ σ : Fin Zr.count ≃ ι, ∀ i,
    range (Zr.piece i).map = ψ '' dom (σ i) ∧
    pieceBoundary (Zr.piece i) = ψ '' frontier (dom (σ i)) ∧
    ψ '' inner (σ i) ⊆ interior (range (Zr.piece i).map) ∧
    range (Zr.piece i).map ⊆ ψ '' outer (σ i) ∧
    (∀ x ∈ (Zr.near i : Set W.Carrier), Zr.ratio i x = uv (σ i) (ψ.symm x)) ∧
    ∃ (F : X → ℝ) (N : Set X), IsOpen N ∧ frontier (dom (σ i)) ⊆ N ∧
      (∀ z ∈ N, F z = uv (σ i) z) ∧ ∀ x, Zr.ratio i x = F (ψ.symm x)

def SlimLink {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W} {C : CuspCores W E}
    (ψ : X ≃ W.Carrier) (Sl : SlimPieces W Z C) {κ : Type w} (comp : κ → Set X)
    (slimSet : Set X) : Prop :=
  Sl.union = ψ '' slimSet ∧
    ∃ σ : Fin Sl.count ≃ κ, ∀ j, range (Sl.piece j).map = ψ '' comp (σ j)

def EdgeLink {B : Type w} [TopologicalSpace B] (ψ : X ≃ W.Carrier) (P : EdgeBundle W)
    (q : X → B) (Hs : X → ℝ) (lvl : ℝ) (baseOpen cb : Set B) (src edgeSet : Set X) : Prop :=
  ∃ ι : P.Base → B, Topology.IsEmbedding ι ∧ range ι = baseOpen ∧ ι '' P.cbase = cb ∧
    (P.source : Set W.Carrier) = ψ '' src ∧
    (∀ x : P.source, ι (P.proj x) = q (ψ.symm x) ∧ P.height x = Hs (ψ.symm x)) ∧
    P.level = lvl ∧
    (∀ c, P.disk c = ψ '' {p | q p = ι c ∧ Hs p ≤ lvl}) ∧
    (∀ c, P.rim c = ψ '' {p | q p = ι c ∧ Hs p = lvl}) ∧
    P.edgePiece = ψ '' edgeSet

def CircleLink {B : Type w} [TopologicalSpace B] (ψ : X ≃ W.Carrier) (R : CircleBundle W)
    (q : X → B) (baseOpen cb : Set B) (dom reg : Set X) : Prop :=
  ∃ ι : R.Base → B, Topology.IsEmbedding ι ∧ range ι = baseOpen ∧ ι '' R.cbase = cb ∧
    (R.domain : Set W.Carrier) = ψ '' dom ∧
    (∀ x : R.domain, ι (R.proj x) = q (ψ.symm x)) ∧
    (∀ c, R.fibre c = ψ '' (q ⁻¹' {ι c})) ∧
    R.region = ψ '' reg

def RegionsLink {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (ψ : X ≃ W.Carrier) (Rw : Rows W E)
    (M₁ M₂ M₃ : Set X) : Prop :=
  zeroCuspComplement Rw.zero Rw.cusp = ψ '' M₁ ∧ slimExcisedRegion Rw.slim = ψ '' M₂ ∧
    edgeExcisedRegion Rw.slim Rw.edge = ψ '' M₃

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
