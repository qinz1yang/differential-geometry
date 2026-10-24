/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.BallGluing
import DifferentialGeometry.Topology.PiecewiseLinear.DiskUnion
import DifferentialGeometry.Topology.PiecewiseLinear.Product
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallProduct
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem isPLBall_of_linear_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {P : Set E} (f : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (g : E → Fin (n + 1) → ℝ)
    (hf : MapsTo f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) P)
    (hg : MapsTo g P (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))))
    (hgf : LeftInvOn g f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)))) (hfg : RightInvOn g f P) :
    IsPLBall n P := by
  refine ⟨f, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_stdSimplex (Fin (n + 1))).isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope f.toAffineMap
      (isHPolytope_stdSimplex (Fin (n + 1)))) ?_⟩
  exact ⟨hf, hgf.injOn, fun y hy => ⟨g y, hg hy, hfg hy⟩⟩


theorem isPLBall_coordinate_triangle :
    IsPLBall 2 {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 1, v 2]
      map_add' := by intro v w; ext i; fin_cases i <;> rfl
      map_smul' := by intro a v; ext i; fin_cases i <;> rfl }
  let g := fun x : Fin 2 → ℝ => ![1 - x 0 - x 1, x 0, x 1]
  apply isPLBall_of_linear_coordinates (n := 2) f g
  · intro v hv
    have hsum : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hv.2
    refine ⟨hv.1 1, hv.1 2, ?_⟩
    change v 1 + v 2 ≤ 1
    linarith [hv.1 0]
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [g] <;> rcases hx with ⟨h0, h1, hsum⟩ <;> linarith
    · simp [g, Fin.sum_univ_three]
      ring
  · intro v hv
    have hsum : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hv.2
    ext i
    fin_cases i <;> simp [g, f]
    linarith
  · intro x _
    ext i
    fin_cases i <;> rfl


theorem isPLBall_triangle_prism :
    IsPLBall 3 {x : EuclideanSpace ℝ (Fin 3) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} := by
  let P : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
  let Q : Set ℝ := Icc (0 : ℝ) 1
  let R : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  have hP : IsPLBall 2 P := isPLBall_coordinate_triangle
  have hQ : IsPLBall 1 Q := isPLBall_Icc (by norm_num)
  have hprod : IsPLBall 3 (P ×ˢ Q) := IsPLBall.prod hP hQ
  let gL : ((Fin 2 → ℝ) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![x.1 0, x.1 1, x.2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro a x
        ext i
        fin_cases i <;> simp }
  let g : (Fin 2 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := gL
  let h : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ) × ℝ := fun y => (![y 0, y 1], y 2)
  have hg_aff_univ : IsPiecewiseAffineOn g (univ : Set ((Fin 2 → ℝ) × ℝ)) := by
    simpa [g] using isPiecewiseAffineOn_of_affine gL.toAffineMap isOpen_univ
  have hleft : Function.LeftInverse h g := by
    intro x
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [g, gL, h]
    · simp [g, gL, h]
  have hright : Function.RightInverse h g := by
    intro y
    ext i
    fin_cases i <;> simp [g, gL, h]
  have hgMaps : MapsTo g (P ×ˢ Q) R := by
    rintro x ⟨⟨h0, h1, hsum⟩, h2a, h2b⟩
    dsimp [R]
    simp [g, gL, h0, h1, hsum, h2a, h2b]
  have hgSurj : SurjOn g (P ×ˢ Q) R := by
    intro y hy
    refine ⟨h y, ?_, hright y⟩
    dsimp [R] at hy
    dsimp [P, Q]
    exact ⟨⟨hy.1, hy.2.1, hy.2.2.1⟩, hy.2.2.2.1, hy.2.2.2.2⟩
  have hpoly : IsPolyhedron (P ×ˢ Q) := hP.isPolyhedron.prod hQ.isPolyhedron
  have hbij : BijOn g (P ×ˢ Q) R :=
    ⟨hgMaps, hleft.injective.injOn, hgSurj⟩
  have hg : IsPLHomeomorphOn g (P ×ˢ Q) R :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
      (hg_aff_univ.mono_of_isPolyhedron hpoly (subset_univ _)) hbij
  exact hprod.of_isPLHomeomorphOn hg

theorem isPLHomeomorphOn_triangle_prism_coordinates :
    IsPLHomeomorphOn (fun x : EuclideanSpace ℝ (Fin 3) => (![x 0, x 1], x 2))
      {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
      ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} ×ˢ Icc (0 : ℝ) 1) := by
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ((Fin 2 → ℝ) × ℝ) :=
    { toFun := fun x => (![x 0, x 1], x 2)
      map_add' := by
        intro v w
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      map_smul' := by
        intro a v
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl }
  let g := fun x : (Fin 2 → ℝ) × ℝ => WithLp.toLp 2 ![x.1 0, x.1 1, x.2]
  have hleft : Function.LeftInverse g f := by
    intro x
    ext i
    fin_cases i <;> rfl
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isPLBall_triangle_prism.isPolyhedron
    ((isPiecewiseAffineOn_of_affine f.toAffineMap isOpen_univ).mono_of_isPolyhedron
      isPLBall_triangle_prism.isPolyhedron (subset_univ _))
  refine ⟨?_, hleft.injective.injOn, ?_⟩
  · rintro x ⟨h0, h1, hsum, h2, h21⟩
    exact ⟨⟨h0, h1, hsum⟩, h2, h21⟩
  · rintro x ⟨⟨h0, h1, hsum⟩, h2, h21⟩
    refine ⟨g x, ⟨h0, h1, hsum, h2, h21⟩, ?_⟩
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl


theorem isPLBall_three_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set F} (hP : IsPLBall 2 P) (hQ : IsPLBall 1 Q) :
    IsPLBall 3 (P ×ˢ Q) := by
  exact hP.prod hQ

theorem isPLBall_unit_square : IsPLBall 2 (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  exact IsPLBall.prod (isPLBall_Icc (by norm_num : (0 : ℝ) < 1))
    (isPLBall_Icc (by norm_num : (0 : ℝ) < 1))

theorem isPLBall_two_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set F} (hP : IsPLBall 1 P) (hQ : IsPLBall 1 Q) :
    IsPLBall 2 (P ×ˢ Q) := by
  exact hP.prod hQ

end DifferentialGeometry.Topology.PiecewiseLinear
