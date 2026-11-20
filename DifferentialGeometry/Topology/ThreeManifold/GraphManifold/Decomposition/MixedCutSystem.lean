module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.EmbeddedPieces
public import DifferentialGeometry.Topology.Manifold.Sigma
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace MixedCutSystem

variable {W : CompactCarrier.{u}}

abbrev Cut (count : ℕ) (Piece : Fin count → Type u) : Type u := Σ i, Piece i

def fold {count : ℕ} {Piece : Fin count → Type u}
    (map : ∀ i, Piece i → W.Carrier) (x : Cut count Piece) : W.Carrier :=
  map x.1 x.2

theorem fold_surjective {count : ℕ} {Piece : Fin count → Type u}
    {map : ∀ i, Piece i → W.Carrier}
    (covers : ⋃ i, range (map i) = univ) : Surjective (fold map) := by
  intro y
  have hy : y ∈ ⋃ i, range (map i) := covers ▸ mem_univ y
  obtain ⟨i, x, hx⟩ := mem_iUnion.mp hy
  exact ⟨⟨i, x⟩, hx⟩

theorem fold_smooth {k : CarrierModel} {count : ℕ} {Piece : Fin count → Type u}
    [∀ i, TopologicalSpace (Piece i)] [∀ i, ChartedSpace k.Space (Piece i)]
    [∀ i, IsManifold k.model ∞ (Piece i)]
    {map : ∀ i, Piece i → W.Carrier}
    (map_smooth : ∀ i, ContMDiff k.model W.model ∞ (map i)) :
    ContMDiff k.model W.model ∞ (fold map) :=
  DifferentialGeometry.Topology.Manifold.contMDiff_sigma map_smooth

theorem fold_mfderiv_bijective {k : CarrierModel} {count : ℕ} {Piece : Fin count → Type u}
    [∀ i, TopologicalSpace (Piece i)] [∀ i, ChartedSpace k.Space (Piece i)]
    [∀ i, IsManifold k.model ∞ (Piece i)]
    {map : ∀ i, Piece i → W.Carrier}
    (map_smooth : ∀ i, ContMDiff k.model W.model ∞ (map i))
    (map_mfderiv_bijective : ∀ i x, Bijective (mfderiv k.model W.model (map i) x))
    (x : Cut count Piece) :
    Bijective (mfderiv k.model W.model (fold map) x) := by
  obtain ⟨i, x⟩ := x
  exact DifferentialGeometry.Topology.Manifold.mfderiv_sigma_bijective
    ((fold_smooth map_smooth).mdifferentiableAt (by simp)) (map_mfderiv_bijective i x)

def cutOrientation {k : CarrierModel} {count : ℕ} {Piece : Fin count → Type u}
    [∀ i, TopologicalSpace (Piece i)] [∀ i, ChartedSpace k.Space (Piece i)]
    [∀ i, IsManifold k.model ∞ (Piece i)]
    (map : ∀ i, Piece i → W.Carrier)
    (map_smooth : ∀ i, ContMDiff k.model W.model ∞ (map i))
    (map_mfderiv_bijective : ∀ i x, Bijective (mfderiv k.model W.model (map i) x)) :
    ManifoldOrientation k.model (Cut count Piece) 3 :=
  Manifold.manifoldOrientationPullback k.model W.model finrank_euclideanSpace_fin (fold map)
    (fold_smooth map_smooth)
    (fun x => fold_mfderiv_bijective map_smooth map_mfderiv_bijective x) W.orientation

end MixedCutSystem

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
