module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def BoundaryTori.transport74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (E : BoundaryTori W₀ n) : BoundaryTori W₁ n where
  collar i := (E.collar i).trans e.toPartialDiffeomorph
  source_eq i := by
    rw [← E.source_eq i]
    change (E.collar i).source ∩ (E.collar i) ⁻¹' univ = (E.collar i).source
    rw [preimage_univ, inter_univ]
  boundary_zero i t := by
    exact ((e.isLocalDiffeomorph (E.collar i (t, halfZero))).isBoundaryPoint_iff (by simp)).mp
      (E.boundary_zero i t)
  disjoint i j hij := by
    change Disjoint (univ ∩ e.symm ⁻¹' (E.collar i).target)
      (univ ∩ e.symm ⁻¹' (E.collar j).target)
    rw [univ_inter, univ_inter]
    exact (E.disjoint hij).preimage _

theorem BoundaryTori.transport74_torusMap (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (E : BoundaryTori W₀ n) (i : Fin n) : (E.transport74 e).torusMap i = e ∘ E.torusMap i := by
  rfl

theorem BoundaryTori.transport74_image (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (E : BoundaryTori W₀ n) : (E.transport74 e).image = e '' E.image := by
  rw [BoundaryTori.image, BoundaryTori.image, image_iUnion]
  exact iUnion_congr fun i => range_comp e (E.torusMap i)

theorem BoundaryTori.transport74_target (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (E : BoundaryTori W₀ n) (i : Fin n) :
    ((E.transport74 e).collar i).target = e '' (E.collar i).target := by
  change univ ∩ e.symm ⁻¹' (E.collar i).target = _
  rw [univ_inter]
  exact (e.toEquiv.image_eq_preimage_symm _).symm

theorem BoundaryTori.transport74_ports (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (E : BoundaryTori W₀ n) (h : W₀.model.boundary W₀.Carrier = E.image) :
    W₁.model.boundary W₁.Carrier = (E.transport74 e).image := by
  rw [E.transport74_image, ← h, e.image_boundary (by simp)]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
