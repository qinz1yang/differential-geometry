module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryReduce
public import DifferentialGeometry.Analysis.Combinatorics.Bezout
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Int
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Int
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Algebra.Order.Star.Int
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryGenerators

public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace FilledPantsGeometryClassify

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryMoves.FoldRel.map_eq {M : Type*} {g : SmoothRiemannianMetric (𝓡 3) ModelCoordinates}
    {N : Set ModelCoordinates} {F : ModelCoordinates → M} {y y' : ModelCoordinates}
    (h : FilledPantsGeometryMoves.FoldRel g N F y y') : F y' = F y := by
  obtain ⟨γ, -, hyy, U, hyU, -, -, hF⟩ := h
  rw [← hyy]
  exact hF y hyU

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryMoves.FoldRel.mem {M : Type*} {g : SmoothRiemannianMetric (𝓡 3) ModelCoordinates}
    {N : Set ModelCoordinates} {F : ModelCoordinates → M} {y y' : ModelCoordinates}
    (h : FilledPantsGeometryMoves.FoldRel g N F y y') : y' ∈ N := by
  obtain ⟨γ, -, hyy, U, hyU, -, hmaps, -⟩ := h
  rw [← hyy]
  exact hmaps hyU

theorem exists_int_of_eC_eq {s t : ℝ} (h : eC s = eC t) : ∃ m : ℤ, s = t + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_⟩
  rw [hm]
  ring



open ConeShape

section Vertices

variable {σ : ConeShape}

theorem refl_one_vertexOne : σ.refl 1 σ.vertexOne = σ.vertexOne :=
  σ.refl_of_wallSide_eq_zero σ.vertexOne_im_pos (i := 1)
    (show σ.width - σ.vertexOne.re = 0 by rw [vertexOne_re, sub_self])

theorem refl_two_vertexOne : σ.refl 2 σ.vertexOne = σ.vertexOne :=
  σ.refl_of_wallSide_eq_zero σ.vertexOne_im_pos (wallSide_two_vertexOne' σ)

theorem wallSide_two_vertexTwo : σ.wallSide 2 σ.vertexTwo = 0 := by
  change (σ.vertexTwo.re - σ.centre) ^ 2 + σ.vertexTwo.im ^ 2 - 1 / 16 = 0
  rw [vertexTwo_re, vertexTwo_im]
  unfold centre
  nlinarith [Real.sin_sq_add_cos_sq σ.θ₂]

theorem refl_zero_vertexTwo (hθ : 0 < σ.θ₂) : σ.refl 0 σ.vertexTwo = σ.vertexTwo :=
  σ.refl_of_wallSide_eq_zero (vertexTwo_mem_triangle' σ hθ).1 (i := 0)
    (show σ.vertexTwo.re = 0 from vertexTwo_re σ)

theorem refl_two_vertexTwo (hθ : 0 < σ.θ₂) : σ.refl 2 σ.vertexTwo = σ.vertexTwo :=
  σ.refl_of_wallSide_eq_zero (vertexTwo_mem_triangle' σ hθ).1 wallSide_two_vertexTwo

theorem refl_zero_ne_vertexTwo (hθ : 0 < σ.θ₂) {z : ℂ} (hz : z ∉ σ.triangle) :
    σ.refl 0 z ≠ σ.vertexTwo := by
  intro h
  apply hz
  rw [← σ.refl_zero_refl_zero z, h, refl_zero_vertexTwo hθ]
  exact vertexTwo_mem_triangle' σ hθ

end Vertices

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (m₁ m₂ : Fin d.fillingCount) (hk : d.k = 3)
  (hj : ∀ m : Fin d.fillingCount, (C.port (.inr m)).val ≠ 0)
  (hp : ∀ m : Fin d.fillingCount, 0 < (d.fillingSlope m).1)
  {σ : ConeShape} (D : σ.FoldData)
  (hθ₁ : σ.θ₁ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ = Real.pi)
  (hθ₂ : σ.θ₂ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ = Real.pi)
  (hc₁ : C.tubeCentre m₁ = ((3 / 2 : ℝ) : ℂ)) (hc₂ : C.tubeCentre m₂ = ((-(3 / 2) : ℝ) : ℂ))

section Values

include hj hp hc₁ hc₂ in
theorem foldMap_of_triangle {x : ModelCoordinates} (hx : zOf x ∈ σ.triangle)
    (hx1 : zOf x ≠ σ.vertexOne) (hx2 : zOf x ≠ σ.vertexTwo) :
    FilledPantsGeometryOverlap.liftT D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) x ∈ C.puncturedDomain ∧
      FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.puncturedChart hk (FilledPantsGeometryOverlap.liftT D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) x) :=
  ⟨FilledPantsGeometryFold.liftT_mem_puncturedDomain C m₁ m₂ hk hp D hθ₁ hθ₂ hc₁ hc₂
      (triangle_diff_subset_mainSet D hθ₁ hθ₂ hx hx1 hx2),
    FilledPantsGeometryFold.foldMap_of_main C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
      (triangle_diff_subset_mainSet D hθ₁ hθ₂ hx hx1 hx2)⟩

theorem mem_mirrorMain {x : ModelCoordinates} (hx : σ.refl 0 (zOf x) ∈ σ.triangle)
    (hx1 : σ.refl 0 (zOf x) ≠ σ.vertexOne) (hx2 : σ.refl 0 (zOf x) ≠ σ.vertexTwo) :
    zOf x ∈ FilledPantsGeometryDomain.mirrorSet σ (FilledPantsGeometryDomain.mainSet D hθ₁ hθ₂) :=
  ⟨zOf_im_pos x, triangle_diff_subset_mainSet D hθ₁ hθ₂ hx hx1 hx2⟩

include hj hp hc₁ hc₂ in
theorem foldMap_of_mirror {x : ModelCoordinates} (hx : σ.refl 0 (zOf x) ∈ σ.triangle)
    (hx1 : σ.refl 0 (zOf x) ≠ σ.vertexOne) (hx2 : σ.refl 0 (zOf x) ≠ σ.vertexTwo) :
    FilledPantsGeometryOverlap.liftS D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) x ∈ C.puncturedDomain ∧
      FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.puncturedChart hk (FilledPantsGeometryOverlap.liftS D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) x) :=
  ⟨FilledPantsGeometryFold.liftS_mem_puncturedDomain C m₁ m₂ hk hp D hθ₁ hθ₂ hc₁ hc₂
      (mem_mirrorMain C m₁ m₂ D hθ₁ hθ₂ hx hx1 hx2),
    FilledPantsGeometryFold.foldMap_of_mirrorMain C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
      (mem_mirrorMain C m₁ m₂ D hθ₁ hθ₂ hx hx1 hx2)⟩

theorem foldMap_of_vertexOne {x : ModelCoordinates} (hx : zOf x = σ.vertexOne) :
    FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.tubeMap m₁ (0, eC ((FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ *
      (x 2 + FilledPantsGeometryOverlap.betaOne D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) σ.vertexOne))) := by
  rw [FilledPantsGeometryFold.foldMap_of_discOne C m₁ m₂ hk D hθ₁ hθ₂ (by rw [hx]; exact FilledPantsGeometryDomain.vertexOne_mem_discOne D hθ₁)]
  unfold FilledPantsGeometryOverlap.tubeOne
  rw [hx, Hyperbolic.coneDisc_self, zero_mul]

theorem foldMap_of_vertexTwo {x : ModelCoordinates} (hx : zOf x = σ.vertexTwo) :
    FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.tubeMap m₂ (0, eC ((FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ *
      (x 2 + FilledPantsGeometryOverlap.betaTwo D (FilledPantsGeometryFold.chartNumbers C m₁ m₂) σ.vertexTwo))) := by
  rw [FilledPantsGeometryFold.foldMap_of_discTwo C m₁ m₂ hk D hθ₁ hθ₂ (by rw [hx]; exact FilledPantsGeometryDomain.vertexTwo_mem_discTwo D hθ₂)]
  unfold FilledPantsGeometryOverlap.tubeTwo
  rw [hx, Hyperbolic.coneDisc_self, mul_zero, zero_mul]

end Values

section Pairs

theorem norm_zero_lt (w : Circle) : ‖((0 : ℂ), w).1‖ < 1 + C.ε := by
  change ‖(0 : ℂ)‖ < 1 + C.ε
  rw [norm_zero]
  linarith [C.ε_pos]

include hj hp hc₁ hc₂ in
theorem eq_moveTrans_of_triangle {x x' : ModelCoordinates} (hx : zOf x ∈ σ.triangle)
    (hx1 : zOf x ≠ σ.vertexOne) (hx2 : zOf x ≠ σ.vertexTwo) (hx' : zOf x' ∈ σ.triangle)
    (hx1' : zOf x' ≠ σ.vertexOne) (hx2' : zOf x' ≠ σ.vertexTwo)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    ∃ k : ℤ, x' = FilledPantsGeometryMoves.moveTrans k x := by
  obtain ⟨hu, hF⟩ := foldMap_of_triangle C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx hx1 hx2
  obtain ⟨hu', hF'⟩ := foldMap_of_triangle C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx' hx1' hx2'
  rw [hF, hF'] at h
  have hl := C.puncturedChart_injOn hk hj hp hu hu' h
  have hf : D.f (zOf x) = D.f (zOf x') := congrArg Prod.fst hl
  have hz : zOf x = zOf x' := D.bijOn_f.injOn hx hx' hf
  have h2 : eC (x 2) * basePhase (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₂
      (D.f (zOf x)) = eC (x' 2) * basePhase (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁
        (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₂ (D.f (zOf x')) := congrArg Prod.snd hl
  rw [hf] at h2
  obtain ⟨k, hk'⟩ := exists_int_of_eC_eq (mul_right_cancel h2).symm
  exact ⟨k, point_ext (by rw [FilledPantsGeometryMoves.zOf_moveTrans]; exact hz.symm) (by rw [FilledPantsGeometryMoves.moveTrans_two]; exact hk')⟩

include hj hp hc₁ hc₂ in
theorem eq_moveTrans_of_mirror {x x' : ModelCoordinates} (hx : σ.refl 0 (zOf x) ∈ σ.triangle)
    (hx1 : σ.refl 0 (zOf x) ≠ σ.vertexOne) (hx2 : σ.refl 0 (zOf x) ≠ σ.vertexTwo)
    (hx' : σ.refl 0 (zOf x') ∈ σ.triangle) (hx1' : σ.refl 0 (zOf x') ≠ σ.vertexOne)
    (hx2' : σ.refl 0 (zOf x') ≠ σ.vertexTwo)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    ∃ k : ℤ, x' = FilledPantsGeometryMoves.moveTrans k x := by
  obtain ⟨hu, hF⟩ := foldMap_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx hx1 hx2
  obtain ⟨hu', hF'⟩ := foldMap_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx' hx1' hx2'
  rw [hF, hF'] at h
  have hl := congrArg conjPair (C.puncturedChart_injOn hk hj hp hu hu' h)
  unfold FilledPantsGeometryOverlap.liftS at hl
  rw [conjPair_conjPair, conjPair_conjPair] at hl
  have hf : D.f (zOf (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x)) =
      D.f (zOf (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x')) := congrArg Prod.fst hl
  rw [FilledPantsGeometryOverlap.refl_zero_zOf_flip, FilledPantsGeometryOverlap.refl_zero_zOf_flip] at hf
  have hz : σ.refl 0 (zOf x) = σ.refl 0 (zOf x') := D.bijOn_f.injOn hx hx' hf
  have hz' : zOf x = zOf x' := by
    rw [← σ.refl_zero_refl_zero (zOf x), hz, σ.refl_zero_refl_zero]
  have h2 : eC (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x 2) *
      basePhase (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₂
        (D.f (zOf (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x))) =
      eC (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x' 2) *
        basePhase (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₂
          (D.f (zOf (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x'))) := congrArg Prod.snd hl
  rw [FilledPantsGeometryOverlap.refl_zero_zOf_flip, FilledPantsGeometryOverlap.refl_zero_zOf_flip, hf] at h2
  obtain ⟨k, hk'⟩ := exists_int_of_eC_eq (mul_right_cancel h2)
  rw [flipMap_two, flipMap_two] at hk'
  exact ⟨k, point_ext (by rw [FilledPantsGeometryMoves.zOf_moveTrans]; exact hz'.symm)
    (by rw [FilledPantsGeometryMoves.moveTrans_two]; linarith)⟩

include hj hp hc₁ hc₂ in
theorem foldRel_triangle_mirror {x x' : ModelCoordinates} (hx : zOf x ∈ σ.triangle)
    (hx1 : zOf x ≠ σ.vertexOne) (hx2 : zOf x ≠ σ.vertexTwo) (hxT' : zOf x' ∉ σ.triangle)
    (hx' : σ.refl 0 (zOf x') ∈ σ.triangle) (hx1' : σ.refl 0 (zOf x') ≠ σ.vertexOne)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) x x' := by
  have hx2' := refl_zero_ne_vertexTwo (σ.θ₂_pos_of_mul_eq_pi hθ₂) hxT'
  have hreal : ∀ i : Fin 3, ∀ z ∈ σ.triangle, σ.wallSide i z = 0 → (D.f z).im = 0 :=
    fun i z hz h => D.f_real_of_mem_foldWall ⟨hz, h⟩
  obtain ⟨hu, hF⟩ := foldMap_of_triangle C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx hx1 hx2
  obtain ⟨hu', hF'⟩ := foldMap_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx' hx1' hx2'
  have hl := C.puncturedChart_injOn hk hj hp hu hu' (hF.symm.trans (h.trans hF'))
  have hf : D.f (zOf x) = conj (D.f (zOf (flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ x'))) :=
    congrArg Prod.fst hl
  rw [FilledPantsGeometryOverlap.refl_zero_zOf_flip] at hf
  have hext : σ.foldExt D.f (zOf x) = σ.foldExt D.f (zOf x') := by
    rw [σ.foldExt_of_mem_triangle D.f hx, foldExt_of_refl_mem hreal hx', hf]
  rcases pairRel_of_foldExt_eq hreal (fun z hz him => FilledPantsGeometryWalls.exists_wall_of_im_f_eq_zero D hz him)
      D.bijOn_f (Or.inl hx) (σ.mem_domain_iff.2 (Or.inr hx')) hext with
    heq | ⟨i, hi, hw, hside⟩ | ⟨i, -, hw, -⟩
  · exact absurd (heq ▸ hx) hxT'
  · fin_cases i
    · exact absurd rfl hi
    · have hrel := foldRel_gammaOne_patch C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
        (FilledPantsGeometryStable.mem_patchOne_of_wall D hθ₁ hw hx1)
      have hz1 : zOf (gammaOne C m₁ m₂ (σ := σ) x) = zOf x' := by
        rw [zOf_gammaOne, hside]
        rfl
      obtain ⟨k, hk'⟩ := eq_moveTrans_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
        (x := gammaOne C m₁ m₂ (σ := σ) x) (x' := x') (by rw [hz1]; exact hx')
        (by rw [hz1]; exact hx1') (by rw [hz1]; exact hx2') hx' hx1' hx2'
        (hrel.map_eq.trans h)
      rw [hk']
      exact hrel.trans (foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hrel.mem k)
    · have hrel := foldRel_gammaTwo C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
        (FilledPantsGeometryStable.mem_patchTwo_of_wall D hθ₁ hθ₂ hw hx1 hx2)
      have hz1 : zOf (gammaTwo C m₁ m₂ (σ := σ) x) = zOf x' := by
        rw [zOf_gammaTwo C m₁ m₂ x (zOf_im_pos x), hside]
        rfl
      obtain ⟨k, hk'⟩ := eq_moveTrans_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂
        (x := gammaTwo C m₁ m₂ (σ := σ) x) (x' := x') (by rw [hz1]; exact hx')
        (by rw [hz1]; exact hx1') (by rw [hz1]; exact hx2') hx' hx1' hx2'
        (hrel.map_eq.trans h)
      rw [hk']
      exact hrel.trans (foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hrel.mem k)
  · exact absurd hw.1 hxT'

theorem screwOne_iter_vertex {x : ModelCoordinates} (hx : zOf x = σ.vertexOne) (j : ℕ) :
    zOf ((screwOne C m₁ m₂ (σ := σ))^[j] x) = σ.vertexOne ∧
      ((screwOne C m₁ m₂ (σ := σ))^[j] x) 2 = x 2 - j * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ := by
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [Function.iterate_succ_apply', zOf_screwOne, ih.1, refl_two_vertexOne, refl_one_vertexOne,
      screwOne_two, ih.2]
    refine ⟨rfl, ?_⟩
    push_cast
    ring

include hθ₂ in
theorem screwTwo_iter_vertex {x : ModelCoordinates} (hx : zOf x = σ.vertexTwo) (j : ℕ) :
    zOf ((screwTwo C m₁ m₂ (σ := σ))^[j] x) = σ.vertexTwo ∧
      ((screwTwo C m₁ m₂ (σ := σ))^[j] x) 2 = x 2 - j * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₂ := by
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [Function.iterate_succ_apply', zOf_screwTwo, ih.1, refl_zero_vertexTwo (σ.θ₂_pos_of_mul_eq_pi hθ₂),
      refl_two_vertexTwo (σ.θ₂_pos_of_mul_eq_pi hθ₂), screwTwo_two, ih.2]
    refine ⟨rfl, ?_⟩
    push_cast
    ring

include hp in
theorem foldRel_vertexOne {x x' : ModelCoordinates} (hx : zOf x = σ.vertexOne)
    (hx' : zOf x' = σ.vertexOne)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) x x' := by
  rw [foldMap_of_vertexOne C m₁ m₂ hk D hθ₁ hθ₂ hx,
    foldMap_of_vertexOne C m₁ m₂ hk D hθ₁ hθ₂ hx'] at h
  obtain ⟨-, hs⟩ := (C.tubeMap_eq_iff_of_core (norm_zero_lt C _) (norm_zero_lt C _)).1 h
  obtain ⟨m, hm⟩ := exists_int_of_eC_eq (congrArg Prod.snd hs)
  have hp₁ := FilledPantsGeometryWalls.p₁_ne_zero hθ₁
  obtain ⟨j, t, hjt⟩ := DifferentialGeometry.Analysis.exists_int_mul_sub_int_mul_eq_of_coprime hp₁ (FilledPantsGeometryFold.chartNumbers_bezout₁ C m₁ m₂ hp) m
  obtain ⟨hz1, h21⟩ := screwOne_iter_vertex C m₁ m₂ hx j
  have hrel := foldRel_screwOne_iter C m₁ m₂ hk hp D hθ₁ hθ₂
    (by rw [hx]; exact FilledPantsGeometryDomain.vertexOne_mem_discOne D hθ₁) j
  have hk1 := FilledPantsGeometryOverlap.kOne_mul (n := FilledPantsGeometryFold.chartNumbers C m₁ m₂) hθ₁
  have heq : x' = FilledPantsGeometryMoves.moveTrans t ((screwOne C m₁ m₂ (σ := σ))^[j] x) := by
    refine point_ext (by rw [FilledPantsGeometryMoves.zOf_moveTrans, hz1, hx']) ?_
    rw [FilledPantsGeometryMoves.moveTrans_two, h21]
    have hpr : ((FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ : ℝ) ≠ 0 := by exact_mod_cast hp₁
    apply mul_left_cancel₀ hpr
    linear_combination -hm + (j : ℝ) * hk1 - hjt
  rw [heq]
  exact hrel.trans (foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hrel.mem t)

include hp in
theorem foldRel_vertexTwo {x x' : ModelCoordinates} (hx : zOf x = σ.vertexTwo)
    (hx' : zOf x' = σ.vertexTwo)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) x x' := by
  rw [foldMap_of_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ hx,
    foldMap_of_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ hx'] at h
  obtain ⟨-, hs⟩ := (C.tubeMap_eq_iff_of_core (norm_zero_lt C _) (norm_zero_lt C _)).1 h
  obtain ⟨m, hm⟩ := exists_int_of_eC_eq (congrArg Prod.snd hs)
  have hp₂ := FilledPantsGeometryWalls.p₂_ne_zero hθ₂
  obtain ⟨j, t, hjt⟩ := DifferentialGeometry.Analysis.exists_int_mul_sub_int_mul_eq_of_coprime hp₂ (FilledPantsGeometryFold.chartNumbers_bezout₂ C m₁ m₂ hp) m
  obtain ⟨hz1, h21⟩ := screwTwo_iter_vertex C m₁ m₂ hθ₂ hx j
  have hrel := foldRel_screwTwo_iter C m₁ m₂ hk hp D hθ₁ hθ₂
    (by rw [hx]; exact FilledPantsGeometryDomain.vertexTwo_mem_discTwo D hθ₂) j
  have hk2 := FilledPantsGeometryOverlap.kTwo_mul (n := FilledPantsGeometryFold.chartNumbers C m₁ m₂) hθ₂
  have heq : x' = FilledPantsGeometryMoves.moveTrans t ((screwTwo C m₁ m₂ (σ := σ))^[j] x) := by
    refine point_ext (by rw [FilledPantsGeometryMoves.zOf_moveTrans, hz1, hx']) ?_
    rw [FilledPantsGeometryMoves.moveTrans_two, h21]
    have hpr : ((FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ : ℝ) ≠ 0 := by exact_mod_cast hp₂
    apply mul_left_cancel₀ hpr
    linear_combination -hm + (j : ℝ) * hk2 - hjt
  rw [heq]
  exact hrel.trans (foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hrel.mem t)

end Pairs

section Final

theorem exists_foldRel_normal_of_domain {y : ModelCoordinates} (hy : zOf y ∈ σ.domain)
    (hyN : y ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂) :
    ∃ x, FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
        (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y x ∧
      ((zOf x ∈ σ.triangle ∧ zOf x ≠ σ.vertexOne ∧ zOf x ≠ σ.vertexTwo) ∨
        (zOf x ∉ σ.triangle ∧ σ.refl 0 (zOf x) ∈ σ.triangle ∧
          σ.refl 0 (zOf x) ≠ σ.vertexOne) ∨
        zOf x = σ.vertexOne ∨ zOf x = σ.vertexTwo) := by
  have hrefl := FilledPantsGeometryMoves.FoldRel.refl' (g := coordinateModelMetric .hyperbolicProduct)
    (F := FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂).isOpen hyN
  by_cases hT : zOf y ∈ σ.triangle
  · by_cases h1 : zOf y = σ.vertexOne
    · exact ⟨y, hrefl, Or.inr (Or.inr (Or.inl h1))⟩
    by_cases h2 : zOf y = σ.vertexTwo
    · exact ⟨y, hrefl, Or.inr (Or.inr (Or.inr h2))⟩
    exact ⟨y, hrefl, Or.inl ⟨hT, h1, h2⟩⟩
  · have hT' := (σ.mem_domain_iff.1 hy).resolve_left hT
    by_cases h1 : σ.refl 0 (zOf y) = σ.vertexOne
    · have hzx : zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ y)) = σ.vertexOne := by
        rw [FilledPantsGeometryMoves.zOf_rhoOne, FilledPantsGeometryMoves.zOf_rhoZero, h1, refl_one_vertexOne]
      have hrel := foldRel_gammaOne_disc C m₁ m₂ hk D hθ₁ hθ₂
        (y := FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ y))
        (by rw [hzx]; exact FilledPantsGeometryDomain.vertexOne_mem_discOne D hθ₁)
      rw [gammaOne_inv] at hrel
      exact ⟨_, hrel.symm, Or.inr (Or.inr (Or.inl hzx))⟩
    · exact ⟨y, hrefl, Or.inr (Or.inl ⟨hT, hT', h1⟩)⟩

include hj hp hc₁ hc₂ in
theorem exists_foldRel_normal {y : ModelCoordinates} (hy : y ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂) :
    ∃ x, FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
        (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y x ∧
      ((zOf x ∈ σ.triangle ∧ zOf x ≠ σ.vertexOne ∧ zOf x ≠ σ.vertexTwo) ∨
        (zOf x ∉ σ.triangle ∧ σ.refl 0 (zOf x) ∈ σ.triangle ∧
          σ.refl 0 (zOf x) ≠ σ.vertexOne) ∨
        zOf x = σ.vertexOne ∨ zOf x = σ.vertexTwo) := by
  obtain ⟨y₀, hy₀, hrel⟩ := exists_foldRel_domain C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy
  obtain ⟨x, hrel', hx⟩ := exists_foldRel_normal_of_domain C m₁ m₂ hk D hθ₁ hθ₂ hy₀ hrel.mem
  exact ⟨x, hrel.trans hrel', hx⟩

include hj hp hc₁ hc₂ in
theorem foldMap_nonvertex {x : ModelCoordinates}
    (hx : (zOf x ∈ σ.triangle ∧ zOf x ≠ σ.vertexOne ∧ zOf x ≠ σ.vertexTwo) ∨
      (zOf x ∉ σ.triangle ∧ σ.refl 0 (zOf x) ∈ σ.triangle ∧ σ.refl 0 (zOf x) ≠ σ.vertexOne)) :
    ∃ u ∈ C.puncturedDomain, FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.puncturedChart hk u := by
  rcases hx with ⟨hA, hA1, hA2⟩ | ⟨hBT, hB, hB1⟩
  · obtain ⟨hu, hF⟩ := foldMap_of_triangle C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hA hA1 hA2
    exact ⟨_, hu, hF⟩
  · obtain ⟨hu, hF⟩ := foldMap_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hB hB1
      (refl_zero_ne_vertexTwo (σ.θ₂_pos_of_mul_eq_pi hθ₂) hBT)
    exact ⟨_, hu, hF⟩

theorem foldMap_vertex {x : ModelCoordinates} (hx : zOf x = σ.vertexOne ∨ zOf x = σ.vertexTwo) :
    ∃ m w, FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = C.tubeMap m (0, w) := by
  rcases hx with h | h
  · exact ⟨m₁, _, foldMap_of_vertexOne C m₁ m₂ hk D hθ₁ hθ₂ h⟩
  · exact ⟨m₂, _, foldMap_of_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ h⟩

include hj hp hc₁ hc₂ in
theorem foldMap_nonvertex_ne {x x' : ModelCoordinates}
    (hx : (zOf x ∈ σ.triangle ∧ zOf x ≠ σ.vertexOne ∧ zOf x ≠ σ.vertexTwo) ∨
      (zOf x ∉ σ.triangle ∧ σ.refl 0 (zOf x) ∈ σ.triangle ∧ σ.refl 0 (zOf x) ≠ σ.vertexOne))
    (hx' : zOf x' = σ.vertexOne ∨ zOf x' = σ.vertexTwo) :
    FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x ≠ FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x' := by
  obtain ⟨u, hu, hF⟩ := foldMap_nonvertex C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hx
  obtain ⟨m, w, hF'⟩ := foldMap_vertex C m₁ m₂ hk D hθ₁ hθ₂ hx'
  rw [hF, hF']
  exact C.puncturedChart_ne_tubeMap_zero hk hj hp hu m w

include hc₁ hc₂ in
theorem foldMap_vertexOne_ne_vertexTwo {x x' : ModelCoordinates} (hx : zOf x = σ.vertexOne)
    (hx' : zOf x' = σ.vertexTwo) :
    FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x ≠ FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x' := by
  rw [foldMap_of_vertexOne C m₁ m₂ hk D hθ₁ hθ₂ hx, foldMap_of_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ hx']
  intro h
  obtain ⟨hm, -⟩ := (C.tubeMap_eq_iff_of_core (norm_zero_lt C _) (norm_zero_lt C _)).1 h
  rw [hm] at hc₁
  have h3 := congrArg Complex.re (hc₁.symm.trans hc₂)
  simp only [ofReal_re] at h3
  linarith

include hj hp hc₁ hc₂ in
theorem foldRel_of_normal {x x' : ModelCoordinates} (hxN : x ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
    (hx : (zOf x ∈ σ.triangle ∧ zOf x ≠ σ.vertexOne ∧ zOf x ≠ σ.vertexTwo) ∨
      (zOf x ∉ σ.triangle ∧ σ.refl 0 (zOf x) ∈ σ.triangle ∧
        σ.refl 0 (zOf x) ≠ σ.vertexOne) ∨
      zOf x = σ.vertexOne ∨ zOf x = σ.vertexTwo)
    (hx' : (zOf x' ∈ σ.triangle ∧ zOf x' ≠ σ.vertexOne ∧ zOf x' ≠ σ.vertexTwo) ∨
      (zOf x' ∉ σ.triangle ∧ σ.refl 0 (zOf x') ∈ σ.triangle ∧
        σ.refl 0 (zOf x') ≠ σ.vertexOne) ∨
      zOf x' = σ.vertexOne ∨ zOf x' = σ.vertexTwo)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ x') :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) x x' := by
  have hθ := σ.θ₂_pos_of_mul_eq_pi hθ₂
  rcases hx with hA | hB | hV1 | hV2 <;> rcases hx' with hA' | hB' | hV1' | hV2'
  · obtain ⟨k, rfl⟩ := eq_moveTrans_of_triangle C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hA.1 hA.2.1
      hA.2.2 hA'.1 hA'.2.1 hA'.2.2 h
    exact foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hxN k
  · exact foldRel_triangle_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hA.1 hA.2.1 hA.2.2 hB'.1
      hB'.2.1 hB'.2.2 h
  · exact absurd h (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inl hA)
      (Or.inl hV1'))
  · exact absurd h (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inl hA)
      (Or.inr hV2'))
  · exact (foldRel_triangle_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hA'.1 hA'.2.1 hA'.2.2
      hB.1 hB.2.1 hB.2.2 h.symm).symm
  · obtain ⟨k, rfl⟩ := eq_moveTrans_of_mirror C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hB.2.1 hB.2.2
      (refl_zero_ne_vertexTwo hθ hB.1) hB'.2.1 hB'.2.2 (refl_zero_ne_vertexTwo hθ hB'.1) h
    exact foldRel_moveTrans C m₁ m₂ hk D hθ₁ hθ₂ hxN k
  · exact absurd h (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inr hB)
      (Or.inl hV1'))
  · exact absurd h (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inr hB)
      (Or.inr hV2'))
  · exact absurd h.symm (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inl hA')
      (Or.inl hV1))
  · exact absurd h.symm (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inr hB')
      (Or.inl hV1))
  · exact foldRel_vertexOne C m₁ m₂ hk hp D hθ₁ hθ₂ hV1 hV1' h
  · exact absurd h (foldMap_vertexOne_ne_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ hc₁ hc₂ hV1 hV2')
  · exact absurd h.symm (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inl hA')
      (Or.inr hV2))
  · exact absurd h.symm (foldMap_nonvertex_ne C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inr hB')
      (Or.inr hV2))
  · exact absurd h.symm (foldMap_vertexOne_ne_vertexTwo C m₁ m₂ hk D hθ₁ hθ₂ hc₁ hc₂ hV1' hV2)
  · exact foldRel_vertexTwo C m₁ m₂ hk hp D hθ₁ hθ₂ hV2 hV2' h

include hj hp hc₁ hc₂ in
theorem foldRel_of_foldMap_eq {y y' : ModelCoordinates}
    (hy : y ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂) (hy' : y' ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
    (h : FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ y = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ y') :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y y' := by
  obtain ⟨x, hrel, hx⟩ := exists_foldRel_normal C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy
  obtain ⟨x', hrel', hx'⟩ := exists_foldRel_normal C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hy'
  have hxx := foldRel_of_normal C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ hrel.mem hx hx'
    (hrel.map_eq.trans (h.trans hrel'.map_eq.symm))
  exact (hrel.trans hxx).trans hrel'.symm

end Final



end FilledPantsGeometryClassify

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
