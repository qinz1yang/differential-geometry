/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPush
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Separation.Connected

@[expose] public section
@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

theorem PLPieceIn.exists_nonsingular_two_cell_of_isPLBall
    {Y : Set X} (T : PLPieceIn E 3 X Y) {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : D ⊆ T.complex.space) :
    ∃ A : SingularTwoCell X, A.IsNonsingular ∧ A '' A.domain = T.map '' D ∧
      Set.range A.boundary = T.map '' (r '' stdSimplexBoundary 2) := by
  classical
  obtain ⟨V, hV, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  have hP : IsPLBall 2 (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isPLBall_convexHull_of_affineIndependent V hV hcard
  obtain ⟨p, hp⟩ := hP
  let P := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))
  let f := r ∘ Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f P D := hp.symm.trans hr
  have hfK : MapsTo f P T.complex.space := fun x hx => hD (hf.bijOn.mapsTo hx)
  let A : SingularTwoCell X :=
    { domain := P
      isPLBall_domain := ⟨p, hp⟩
      toFun := T.map ∘ f
      isPLOn := T.isPLOn_comp hf.isPiecewiseAffineOn hfK }
  refine ⟨A, T.bijOn.injOn.comp hf.bijOn.injOn hfK, ?_, ?_⟩
  · change (T.map ∘ f) '' P = T.map '' D
    rw [image_comp, hf.image_eq]
  · have hfront : p '' stdSimplexBoundary 2 = frontier P :=
      IsPLHomeomorphOn.image_stdSimplexBoundary (n := 1) hp
    change Set.range ((T.map ∘ f) ∘ (Subtype.val : frontier P → _)) = _
    rw [range_comp, Subtype.range_coe, ← hfront, image_image, image_image]
    apply Set.EqOn.image_eq
    intro x hx
    change T.map (r (Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (p x))) = T.map (r x)
    rw [hp.bijOn.invOn_invFunOn.1 hx.1]

theorem exists_nonsingular_two_cell_of_isPLBall_in_combinatorial_manifold
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : D ⊆ K.space) :
    letI := combinatorialChartedSpace K hK
    ∃ A : SingularTwoCell K.space, A.IsNonsingular ∧
      Subtype.val '' (A '' A.domain) = D ∧
      Set.range (fun x => (A.boundary x : E)) = r '' stdSimplexBoundary 2 := by
  classical
  let _ := combinatorialChartedSpace K hK
  obtain ⟨p, hp⟩ := (show IsPLBall 2 D from ⟨r, hr⟩).nonempty
  let T := combinatorialPLPieceIn K hK ⟨p, hD hp⟩
  have hval (x : E) (hx : x ∈ K.space) : (T.map x : E) = x := by
    simp only [T, combinatorialPLPieceIn, dite_eq_left hx]
  have himage (S : Set E) (hS : S ⊆ K.space) : Subtype.val '' (T.map '' S) = S := by
    rw [image_image]
    have h : EqOn ((Subtype.val : K.space → E) ∘ T.map) id S :=
      fun x hx => hval x (hS hx)
    exact h.image_eq.trans (image_id S)
  obtain ⟨A, hA, hAD, hboundary⟩ := T.exists_nonsingular_two_cell_of_isPLBall hr hD
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hAD]
    exact himage D hD
  · change Set.range ((Subtype.val : K.space → E) ∘ A.boundary) = _
    rw [range_comp, hboundary]
    apply himage
    rintro _ ⟨x, hx, rfl⟩
    exact hD (hr.bijOn.mapsTo hx.1)

end DifferentialGeometry.Topology.PiecewiseLinear

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_nonsingular_two_cell_of_boundary_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hD : D ⊆ (boundaryComplex 3 K).space) :
    letI := combinatorialChartedSpace (double 3 K) (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    ∃ A : SingularTwoCell (double 3 K).space, A.IsNonsingular ∧
      Subtype.val '' (A '' A.domain) ⊆ ι '' K.space ∧
      Set.range (fun x => (A.boundary x : E × E × ℝ)) = ι '' (r '' stdSimplexBoundary 2) ∧
      Subtype.val '' (A '' A.domain) ∩ ι '' (boundaryComplex 3 K).space =
        ι '' (r '' stdSimplexBoundary 2) := by
  classical
  let L := double 3 K
  have hL : IsCombinatorialManifold 3 L := isCombinatorialManifold_double_succ_succ K hK
  let _ := combinatorialChartedSpace L hL
  let B := boundaryComplex 3 K
  let ι : E → E × E × ℝ := simplicialMap K (glueEmbed₂ B id)
  have hι : IsPLHomeomorphOn ι K.space (glued₂ K B id).space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ B id) (glueSnd E E) (fun _ _ _ _ => rfl)
  have hcopy : ι '' K.space ⊆ L.space := by
    rw [hι.image_eq]
    change (glued₂ K B id).space ⊆ (double 3 K).space
    rw [double, gluedComplex_space]
    exact subset_union_right
  obtain ⟨Q, q, hq, hQK, hboundary, hinter⟩ :=
    hK.exists_isPLHomeomorphOn_push_boundary_disk hr hD
  have hqcopy := hq.trans (hι.restrict (show IsPLBall 2 Q from ⟨q, hq⟩).isPolyhedron hQK)
  obtain ⟨A, hA, hAQ, hAboundary⟩ :=
    exists_nonsingular_two_cell_of_isPLBall_in_combinatorial_manifold L hL hqcopy
      ((image_mono hQK).trans hcopy)
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · rw [hAQ]
    exact image_mono hQK
  · rw [hAboundary, image_comp, hboundary]
  · rw [hAQ, ← hι.bijOn.injOn.image_inter hQK (boundaryComplex_space_subset 3 K), hinter]

open Classical in
theorem exists_nonsingular_two_cell_of_disk_in_double_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K) (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    ∀ {D : Set (E × E × ℝ)} {r : (Fin 3 → ℝ) → E × E × ℝ},
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → D ⊆ ι '' (boundaryComplex 3 K).space →
      ∃ A : SingularTwoCell (double 3 K).space, A.IsNonsingular ∧
        Subtype.val '' (A '' A.domain) ⊆ ι '' K.space ∧
        Set.range (fun x => (A.boundary x : E × E × ℝ)) = r '' stdSimplexBoundary 2 ∧
        Subtype.val '' (A '' A.domain) ∩ ι '' (boundaryComplex 3 K).space =
          r '' stdSimplexBoundary 2 := by
  classical
  let _ := combinatorialChartedSpace (double 3 K) (isCombinatorialManifold_double_succ_succ K hK)
  let B := boundaryComplex 3 K
  let ι : E → E × E × ℝ := simplicialMap K (glueEmbed₂ B id)
  dsimp only
  intro D r hr hD
  have hι : IsPLHomeomorphOn ι K.space (glued₂ K B id).space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ B id) (glueSnd E E) (fun _ _ _ _ => rfl)
  have hDM : D ⊆ (glued₂ K B id).space :=
    hD.trans ((image_mono (boundaryComplex_space_subset 3 K)).trans hι.image_eq.subset)
  let g := Function.invFunOn ι K.space
  have hr₀ := hr.trans (hι.symm.restrict (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron hDM)
  have hD₀ : g '' D ⊆ B.space := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hD hy
    rw [← hxy]
    change Function.invFunOn ι K.space (ι x) ∈ B.space
    rw [hι.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset 3 K hx)]
    exact hx
  obtain ⟨A, hA, hAM, hboundary, hinter⟩ :=
    exists_nonsingular_two_cell_of_boundary_disk K hK hr₀ hD₀
  have hboundary_eq : ι '' ((g ∘ r) '' stdSimplexBoundary 2) = r '' stdSimplexBoundary 2 := by
    rw [image_image]
    apply Set.EqOn.image_eq
    intro x hx
    exact hι.bijOn.invOn_invFunOn.2 (hDM (hr.bijOn.mapsTo hx.1))
  exact ⟨A, hA, hAM, hboundary.trans hboundary_eq, hinter.trans hboundary_eq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
