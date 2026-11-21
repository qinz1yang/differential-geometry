/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

universe u

structure PLPieceIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  map : E → X
  bijOn : BijOn map complex.space Y
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' Y)

structure PLPiece (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  ambientDim : ℕ
  piece : PLPieceIn (EuclideanSpace ℝ (Fin ambientDim)) n X Y

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

def PLPiece.toPLTriangulation (T : PLPiece n X univ) : PLTriangulation n X where
  ambientDim := T.ambientDim
  complex := T.piece.complex
  finite_faces := T.piece.finite_faces.to_subtype
  map := T.piece.map
  bijOn := T.piece.bijOn
  continuousOn := T.piece.continuousOn
  isPiecewiseAffineOn_chart := T.piece.isPiecewiseAffineOn_chart
  isPiecewiseAffineOn_chart_symm := fun e he => by
    have := T.piece.isPiecewiseAffineOn_chart_symm e he
    rwa [preimage_univ, inter_univ] at this

def PLPieceIn.subdivide {Y : Set X} (T : PLPieceIn E n X Y)
    (K' : Geometry.SimplicialComplex ℝ E) (h : IsSubdivision K' T.complex)
    (hfin : K'.faces.Finite) : PLPieceIn E n X Y where
  complex := K'
  finite_faces := hfin
  map := T.map
  bijOn := by
    rw [h.space_eq]
    exact T.bijOn
  continuousOn := by
    rw [h.space_eq]
    exact T.continuousOn
  isPiecewiseAffineOn_chart := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart e he
  isPiecewiseAffineOn_chart_symm := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart_symm e he

theorem space_bot : (⊥ : Geometry.SimplicialComplex ℝ E).space = ∅ := by
  ext x
  simp only [Geometry.SimplicialComplex.space, mem_iUnion, mem_empty_iff_false, iff_false,
    not_exists]
  intro s hs
  exact absurd hs (Set.notMem_empty s)

noncomputable def PLPieceIn.empty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty X]
    :
    PLPieceIn E n X ∅ where
  complex := ⊥
  finite_faces := Set.finite_empty
  map := fun _ => Classical.arbitrary X
  bijOn := by
    rw [space_bot]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x),
      fun y hy => absurd hy (Set.notMem_empty y)⟩
  continuousOn := by
    rw [space_bot]
    exact continuousOn_empty _
  isPiecewiseAffineOn_chart := fun e _ => by
    rw [space_bot, empty_inter]
    exact fun x hx => absurd hx (Set.notMem_empty x)
  isPiecewiseAffineOn_chart_symm := fun e _ => by
    rw [preimage_empty, inter_empty]
    exact fun x hx => absurd hx (Set.notMem_empty x)

end DifferentialGeometry.Topology.PiecewiseLinear
