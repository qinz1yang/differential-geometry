/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def doublePointSet {X Y : Type*} (f : X → Y) (P : Set X) : Set Y :=
  {y | ∃ x ∈ P, ∃ z ∈ P, x ≠ z ∧ f x = y ∧ f z = y}

open Classical in
def faceStarComplex (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {t | t ∈ K.faces ∧ t ∪ s ∈ K.faces}
  isRelLowerSet_faces := by
    rintro t ⟨ht, hts⟩
    refine ⟨K.nonempty_of_mem_faces ht, fun u hut hu => ⟨K.down_closed ht hut hu, ?_⟩⟩
    exact K.down_closed hts (Finset.union_subset_union_left hut) (hu.mono Finset.subset_union_left)
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

theorem faceStarComplex_faces_subset (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    (faceStarComplex K s).faces ⊆ K.faces := fun _ ht => ht.1

theorem faceStarComplex_faces_finite (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (s :
  Finset E) :
    (faceStarComplex K s).faces.Finite := (Set.toFinite K.faces).subset
      (faceStarComplex_faces_subset K s)

def HasPLDoubleCrossingAt (f : E → F) (P : Set E) (y : F) : Prop :=
  ∃ (a b : E) (A B : Set E), a ∈ A ∧ b ∈ B ∧ f a = y ∧ f b = y ∧
    A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A ∈ 𝓝[P] a ∧ B ∈ 𝓝[P] b ∧
      IsPLHomeomorphOn f A (f '' A) ∧ IsPLHomeomorphOn f B (f '' B) ∧
        HasPLCrossingAt (f '' A) (f '' B) y ∧ ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ A ∪ B

def HasPLBoundaryCrossingAt (M A B : Set E) (x : E) : Prop :=
  ∃ (U V : Set E) (h : E → E) (P Q : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
      Module.finrank ℝ P = 2 ∧ Module.finrank ℝ Q = 2 ∧
        Module.finrank ℝ (P ⊓ Q : Submodule ℝ E) = 1 ∧ P ⊔ Q = ⊤ ∧
          (∃ u ∈ P ⊓ Q, ℓ u = 1) ∧ ∀ᶠ y in 𝓝 x,
            (y ∈ M ↔ 0 ≤ ℓ (h y)) ∧ (y ∈ A ↔ h y ∈ P ∧ 0 ≤ ℓ (h y)) ∧
              (y ∈ B ↔ h y ∈ Q ∧ 0 ≤ ℓ (h y))

def HasPLBoundaryDoubleCrossingAt (f : E → F) (P : Set E) (M : Set F) (y : F) : Prop :=
  ∃ (a b : E) (A B : Set E), a ∈ A ∧ b ∈ B ∧ f a = y ∧ f b = y ∧
    A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A ∈ 𝓝[P] a ∧ B ∈ 𝓝[P] b ∧
      IsPLHomeomorphOn f A (f '' A) ∧ IsPLHomeomorphOn f B (f '' B) ∧
        HasPLBoundaryCrossingAt M (f '' A) (f '' B) y ∧ ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ A ∪ B

end DifferentialGeometry.Topology.PiecewiseLinear

namespace Geometry.SimplicialComplex

open DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFiniteFaceStarComplexFaces
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces] (s : Finset E) :
    Finite (faceStarComplex M s).faces := (faceStarComplex_faces_finite M s).to_subtype

end Geometry.SimplicialComplex
