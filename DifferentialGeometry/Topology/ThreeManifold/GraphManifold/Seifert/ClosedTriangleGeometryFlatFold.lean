module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryChart
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Rat.Cast.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

open DifferentialGeometry.Geometry.Euclidean

namespace BlockCharts.SeifertBlockCharts

section Data

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)

theorem fillingOrder_closedHoleEquiv (j : Fin 3) :
    d.fillingOrder (C.closedHoleEquiv hc h3 j) = C.holeOrder hc h3 j := by
  have h1 := C.holeOrder_cast hc h3 j
  have h2 := SeifertBlockCharts.fillingSlope_eq_fillingOrder
    (C.fillingSlope_closedHoleEquiv_pos hc h3 j)
  rw [h2] at h1
  exact Nat.cast_inj.mp h1.symm

theorem seamDir_closedHoleEquiv_one :
    C.seamDir (C.closedHoleEquiv hc h3 1) = seamFwd ((3 / 2 : ℝ) : ℂ) (C.holeOrder hc h3 1)
      (C.holeOrder hc h3 1) (C.holeTwist hc h3 1) (C.holeA hc h3 1) (C.holeB hc h3 1) := by
  unfold SeifertBlockCharts.seamDir
  rw [C.tubeCentre_closedHoleEquiv_one hc h3, C.fillingOrder_closedHoleEquiv hc h3,
    C.holeOrder_cast hc h3]
  push_cast
  rfl

theorem seamDir_closedHoleEquiv_two :
    C.seamDir (C.closedHoleEquiv hc h3 2) = seamFwd ((-(3 / 2) : ℝ) : ℂ) (C.holeOrder hc h3 2)
      (C.holeOrder hc h3 2) (C.holeTwist hc h3 2) (C.holeA hc h3 2) (C.holeB hc h3 2) := by
  unfold SeifertBlockCharts.seamDir
  rw [C.tubeCentre_closedHoleEquiv_two hc h3, C.fillingOrder_closedHoleEquiv hc h3,
    C.holeOrder_cast hc h3]
  push_cast
  rfl

theorem outerSeamDir_closedHoleEquiv_zero :
    C.outerSeamDir (C.closedHoleEquiv hc h3 0) = outerFwd (C.holeOrder hc h3 0)
      (C.holeOrder hc h3 0) (C.holeTwist hc h3 0) (C.holeA hc h3 0) (C.holeB hc h3 0) := by
  unfold SeifertBlockCharts.outerSeamDir
  rw [C.fillingOrder_closedHoleEquiv hc h3, C.holeOrder_cast hc h3]
  rfl

theorem closedChart_seamFwd_one {y : ℂ × Circle} (hy0 : y.1 ≠ 0) (hy : ‖y.1‖ < 1) :
    C.closedChart hc h3 (seamFwd ((3 / 2 : ℝ) : ℂ) (C.holeOrder hc h3 1) (C.holeOrder hc h3 1)
      (C.holeTwist hc h3 1) (C.holeA hc h3 1) (C.holeB hc h3 1) y) =
        C.tubeMap (C.closedHoleEquiv hc h3 1) y := by
  have hp := C.fillingSlope_closedHoleEquiv_pos hc h3 1
  rw [← C.seamDir_closedHoleEquiv_one hc h3]
  have hdist : ‖(C.seamDir (C.closedHoleEquiv hc h3 1) y).1 - 3 / 2‖ <
      C.collarRadius (C.closedHoleEquiv hc h3 1) := by
    have h : ‖(C.seamDir (C.closedHoleEquiv hc h3 1) y).1 -
        C.tubeCentre (C.closedHoleEquiv hc h3 1)‖ =
          ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 1) / 2 := norm_seamFwd_sub y
    rw [C.tubeCentre_closedHoleEquiv_one hc h3] at h
    rw [h]
    have h1 : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 1) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hy (SeifertBlockCharts.fillingOrder_pos hp).ne'
    have h2 : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 1) / 2 < 1 / 2 :=
      div_lt_div_of_pos_right h1 (by norm_num)
    exact h2.trans (C.half_lt_collarRadius hp)
  rw [C.closedChart_of_innerCollar_one hc h3 hdist, C.seamInv_seamDir hp hy0]

theorem closedChart_seamFwd_two {y : ℂ × Circle} (hy0 : y.1 ≠ 0) (hy : ‖y.1‖ < 1) :
    C.closedChart hc h3 (seamFwd ((-(3 / 2) : ℝ) : ℂ) (C.holeOrder hc h3 2)
      (C.holeOrder hc h3 2) (C.holeTwist hc h3 2) (C.holeA hc h3 2) (C.holeB hc h3 2) y) =
        C.tubeMap (C.closedHoleEquiv hc h3 2) y := by
  have hp := C.fillingSlope_closedHoleEquiv_pos hc h3 2
  rw [← C.seamDir_closedHoleEquiv_two hc h3]
  have hdist : ‖(C.seamDir (C.closedHoleEquiv hc h3 2) y).1 + 3 / 2‖ <
      C.collarRadius (C.closedHoleEquiv hc h3 2) := by
    have h : ‖(C.seamDir (C.closedHoleEquiv hc h3 2) y).1 -
        C.tubeCentre (C.closedHoleEquiv hc h3 2)‖ =
          ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 2) / 2 := norm_seamFwd_sub y
    rw [C.tubeCentre_closedHoleEquiv_two hc h3, sub_neg_eq_add] at h
    rw [h]
    have h1 : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 2) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hy (SeifertBlockCharts.fillingOrder_pos hp).ne'
    have h2 : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 2) / 2 < 1 / 2 :=
      div_lt_div_of_pos_right h1 (by norm_num)
    exact h2.trans (C.half_lt_collarRadius hp)
  rw [C.closedChart_of_innerCollar_two hc h3 hdist, C.seamInv_seamDir hp hy0]

theorem closedChart_outerFwd {y : ℂ × Circle} (hy : ‖y.1‖ < 1) :
    C.closedChart hc h3 (outerFwd (C.holeOrder hc h3 0) (C.holeOrder hc h3 0)
      (C.holeTwist hc h3 0) (C.holeA hc h3 0) (C.holeB hc h3 0) y) =
        C.tubeMap (C.closedHoleEquiv hc h3 0) y := by
  have hp := C.fillingSlope_closedHoleEquiv_pos hc h3 0
  have hP := SeifertBlockCharts.fillingOrder_pos hp
  rw [← C.outerSeamDir_closedHoleEquiv_zero hc h3]
  have hpow : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) < 1 :=
    pow_lt_one₀ (norm_nonneg _) hy hP.ne'
  have hpowε : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) <
      (1 + C.ε) ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) :=
    pow_lt_pow_left₀ (by linarith only [hy, C.ε_pos]) (norm_nonneg _) hP.ne'
  have hn := norm_outerFwd_fst (P := d.fillingOrder (C.closedHoleEquiv hc h3 0))
    (p := (d.fillingSlope (C.closedHoleEquiv hc h3 0)).1)
    (q := (d.fillingSlope (C.closedHoleEquiv hc h3 0)).2)
    (a := C.a (C.closedHoleEquiv hc h3 0)) (b := C.b (C.closedHoleEquiv hc h3 0))
    (y := y) (lt_trans hpow (by norm_num))
  have hR : C.outerCollarRadius (C.closedHoleEquiv hc h3 0) <
      ‖(C.outerSeamDir (C.closedHoleEquiv hc h3 0) y).1‖ := by
    change _ < ‖(outerFwd _ _ _ _ _ y).1‖
    rw [hn]
    unfold SeifertBlockCharts.outerCollarRadius
    refine max_lt ?_ ?_
    · have hA : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) / 2 <
          (1 + C.ε) ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) / 2 :=
        div_lt_div_of_pos_right hpowε (by norm_num)
      exact sub_lt_sub_left hA (7 / 2)
    · have hB : ‖y.1‖ ^ d.fillingOrder (C.closedHoleEquiv hc h3 0) / 2 < 1 :=
        lt_trans (div_lt_div_of_pos_right hpow (by norm_num)) (by norm_num : (1 : ℝ) / 2 < 1)
      exact lt_of_le_of_lt (by norm_num : (5 : ℝ) / 2 ≤ 7 / 2 - 1) (sub_lt_sub_left hB (7 / 2))
  rw [C.closedChart_of_outerCollar hc h3 hR,
    C.outerSeamInv_outerSeamDir hp (lt_trans hpow (by norm_num))]

end Data

end BlockCharts.SeifertBlockCharts

namespace ClosedTriangleGeometryFlatFold


theorem planeCrossC_vertexOne_vertexTwo (σ : Euclidean.EuclidShape) :
    planeCrossC σ.vertexOne σ.vertexTwo = -ClosedTriangleGeometryFlatDiscs.sProd σ := by
  simp only [planeCrossC, Euclidean.EuclidShape.vertexOne_re, EuclidShape.vertexOne_im, Euclidean.EuclidShape.vertexTwo, ofReal_re, ofReal_im,
    ClosedTriangleGeometryFlatDiscs.sProd]
  ring

section Datum

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (h0 : d.orbChi = 0)

def closedEuler : ℝ :=
  -((C.holeTwist hc h3 1 : ℝ) / (C.holeOrder hc h3 1 : ℕ) +
    (C.holeTwist hc h3 2 : ℝ) / (C.holeOrder hc h3 2 : ℕ) +
      (C.holeTwist hc h3 0 : ℝ) / (C.holeOrder hc h3 0 : ℕ))

theorem closedEuler_eq : closedEuler C hc h3 = (d.euler : ℝ) := by
  rw [C.euler_eq_holes hc h3, Fin.sum_univ_three]
  unfold closedEuler
  push_cast
  ring

theorem closedEuler_eq_zero_iff : closedEuler C hc h3 = 0 ↔ d.euler = 0 := by
  rw [closedEuler_eq]
  exact Rat.cast_eq_zero

def closedStep : ℝ :=
  if d.euler = 0 then 1 else
    -(d.closedConnectionModel.connectionCurvature *
      planeCrossC (C.closedEuclidShape hc h3 h0).vertexOne
        (C.closedEuclidShape hc h3 h0).vertexTwo) / closedEuler C hc h3

include h0 in
theorem connectionCurvature_of_flat :
    d.closedConnectionModel.connectionCurvature = if d.euler = 0 then 0 else -1 := by
  rw [d.closedConnectionModel_of_flat h0]
  split_ifs <;> rfl

theorem closedStep_ne_zero : closedStep C hc h3 h0 ≠ 0 := by
  unfold closedStep
  split_ifs with he
  · exact one_ne_zero
  · rw [connectionCurvature_of_flat h0, planeCrossC_vertexOne_vertexTwo]
    simp only [he, ↓reduceIte]
    have hs := ClosedTriangleGeometryFlatDiscs.sProd_pos (σ := C.closedEuclidShape hc h3 h0)
    have hE : closedEuler C hc h3 ≠ 0 := fun h => he ((closedEuler_eq_zero_iff C hc h3).1 h)
    exact div_ne_zero (by simpa only [neg_mul, mul_neg, neg_neg, one_mul] using
      (neg_ne_zero.mpr hs.ne')) hE

theorem closedStep_closing :
    -d.closedConnectionModel.connectionCurvature *
        planeCrossC (C.closedEuclidShape hc h3 h0).vertexOne
          (C.closedEuclidShape hc h3 h0).vertexTwo =
      closedStep C hc h3 h0 * closedEuler C hc h3 := by
  unfold closedStep
  split_ifs with he
  · rw [connectionCurvature_of_flat h0, (closedEuler_eq_zero_iff C hc h3).2 he]
    simp only [he, ↓reduceIte]
    ring
  · have hE : closedEuler C hc h3 ≠ 0 := fun h => he ((closedEuler_eq_zero_iff C hc h3).1 h)
    rw [div_mul_cancel₀ _ hE, neg_mul]

def flatDatum (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData) : ClosedTriangleGeometryFlatLifts.FlatDatum where
  σ := C.closedEuclidShape hc h3 h0
  D := D
  q₁ := C.holeTwist hc h3 1
  q₂ := C.holeTwist hc h3 2
  q₃ := C.holeTwist hc h3 0
  a₁ := C.holeA hc h3 1
  a₂ := C.holeA hc h3 2
  a₃ := C.holeA hc h3 0
  b₁ := C.holeB hc h3 1
  b₂ := C.holeB hc h3 2
  b₃ := C.holeB hc h3 0
  bez₁ := C.holeBezout hc h3 1
  bez₂ := C.holeBezout hc h3 2
  bez₃ := C.holeBezout hc h3 0
  m := d.closedConnectionModel
  base_flat := d.closedConnectionModel_baseCurvature_eq_zero_iff.2 h0
  ℓ := closedStep C hc h3 h0
  ℓ_ne := closedStep_ne_zero C hc h3 h0
  closing := closedStep_closing C hc h3 h0

end Datum

section Model

variable {σ : Euclidean.EuclidShape} (D : σ.toCompactShape.FoldData)

theorem f_main_props {z : ℂ} (hm : z ∈ ClosedTriangleGeometryFlatPatches.mainSet D) :
    ‖D.f z‖ < 7 / 2 ∧ D.f z ≠ 3 / 2 ∧ D.f z ≠ -(3 / 2) := by
  have hk := ClosedTriangleGeometryFlatDiscs.kap_pos D
  have hne : ∀ w : ℂ, w.im ≠ 0 → w ≠ 3 / 2 ∧ w ≠ -(3 / 2) := by
    intro w hw
    constructor <;> rintro rfl <;> simp at hw
  have hre : ∀ w : ℂ, (w.re < -(3 / 2) ∨ 3 / 2 < w.re ∨ (-(3 / 2) < w.re ∧ w.re < 3 / 2)) →
      w ≠ 3 / 2 ∧ w ≠ -(3 / 2) := by
    intro w hw
    constructor <;> rintro rfl <;> norm_num at hw
  have hrefl : ∀ i : Fin 3, z ∈ D.V i → σ.refl i z ∈ ClosedTriangleGeometryFlatPatches.intT σ → ‖D.f z‖ < 7 / 2 := by
    intro i hV hT
    have := ClosedTriangleGeometryFlatWalls.norm_f_lt D (ClosedTriangleGeometryFlatPatches.intT_subset_triangle hT) (ClosedTriangleGeometryFlatPatches.ne_zero_of_mem_intT hT)
    rwa [f_refl' D i hV, Complex.norm_conj] at this
  have hnorm : ∀ i : Fin 3, z ≠ 0 → z ∈ D.V i →
      (z ∉ σ.triangle → σ.refl i z ∈ ClosedTriangleGeometryFlatPatches.intT σ) → ‖D.f z‖ < 7 / 2 := by
    intro i h0 hV hr
    by_cases hT : z ∈ σ.triangle
    · exact ClosedTriangleGeometryFlatWalls.norm_f_lt D hT h0
    · exact hrefl i hV (hr hT)
  rcases hm with ((h | h) | h) | h
  · exact ⟨ClosedTriangleGeometryFlatWalls.norm_f_lt D (ClosedTriangleGeometryFlatPatches.intT_subset_triangle h) (ClosedTriangleGeometryFlatPatches.ne_zero_of_mem_intT h),
      hne _ (ClosedTriangleGeometryFlatWalls.im_f_pos_of_intT D h).ne'⟩
  · have h0 : z ≠ 0 := by
      rintro rfl
      have := h.2.1
      rw [σ.wallSide_one_zero] at this
      linarith only [this, hk]
    exact ⟨hnorm 0 h0 h.1 (ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchZero D h),
      hre _ (Or.inl h.2.2.2.2.2.1)⟩
  · have h0 : z ≠ 0 := by
      rintro rfl
      have := h.2.1
      rw [σ.wallSide_zero_zero] at this
      linarith only [this, hk]
    exact ⟨hnorm 1 h0 h.1 (ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchOne D h),
      hre _ (Or.inr (Or.inl h.2.2.2.2.2.1))⟩
  · have h0 : z ≠ 0 := by
      rintro rfl
      have := h.2.1
      rw [σ.wallSide_zero_zero] at this
      linarith only [this, hk]
    exact ⟨hnorm 2 h0 h.1 (ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchTwo D h),
      hre _ (Or.inr (Or.inr ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩))⟩

theorem liftP_mem_closedDomain (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hm : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D) : K.liftP x ∈ closedDomain :=
  f_main_props K.D hm

theorem liftM_mem_closedDomain (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hm : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D) : K.liftM x ∈ closedDomain := by
  obtain ⟨h1, h2, h3⟩ := f_main_props K.D hm
  change ‖conj (K.D.f (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)))‖ < 7 / 2 ∧
    conj (K.D.f (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x))) ≠ 3 / 2 ∧
      conj (K.D.f (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x))) ≠ -(3 / 2)
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, Complex.norm_conj]
  refine ⟨h1, fun h => h2 ?_, fun h => h3 ?_⟩
  · have := congrArg conj h
    rwa [Complex.conj_conj, map_div₀, map_ofNat, map_ofNat] at this
  · have := congrArg conj h
    rwa [Complex.conj_conj, map_neg, map_div₀, map_ofNat, map_ofNat] at this

theorem refl_one_mem_discOne {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discOne D) : σ.refl 1 z ∈ ClosedTriangleGeometryFlatDiscs.discOne D := by
  change ‖σ.refl 1 z - σ.vertexOne‖ < ClosedTriangleGeometryFlatDiscs.radOne D
  rw [σ.norm_refl_sub 1 z σ.vertexOne σ.wallSide_one_vertexOne]
  exact hd

end Model

section Map

def flatBase (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : Set ℂ :=
  ClosedTriangleGeometryFlatPatches.mainSet K.D ∪ {z | conj z ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D} ∪ ClosedTriangleGeometryFlatDiscs.discOne K.D ∪ ClosedTriangleGeometryFlatDiscs.discOneMirror K.D ∪ ClosedTriangleGeometryFlatDiscs.discTwo K.D ∪
    ClosedTriangleGeometryFlatDiscs.discThree K.D

theorem isOpen_flatBase (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : IsOpen (flatBase K) := by
  unfold flatBase
  refine ((((((ClosedTriangleGeometryFlatPatches.isOpen_mainSet K.D).union ?_).union (ClosedTriangleGeometryFlatDiscs.isOpen_discOne K.D)).union
    (ClosedTriangleGeometryFlatDiscs.isOpen_discOneMirror K.D)).union (ClosedTriangleGeometryFlatDiscs.isOpen_discTwo K.D)).union (ClosedTriangleGeometryFlatDiscs.isOpen_discThree K.D))
  exact (ClosedTriangleGeometryFlatPatches.isOpen_mainSet K.D).preimage Complex.continuous_conj

def flatDomain (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : TopologicalSpace.Opens ModelCoordinates :=
  ⟨SolidTorus.planeOf ⁻¹' flatBase K, (isOpen_flatBase K).preimage ScrewGroup.contDiff_planeOf.continuous⟩

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)

open Classical in
def flatMap (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (x : ModelCoordinates) : W.pieceInterior ⊤ :=
  if SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D then C.tubeMap (C.closedHoleEquiv hc h3 1) (K.tubeOne x)
  else if SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror K.D then
    C.tubeMap (C.closedHoleEquiv hc h3 1) (K.tubeOne (K.rotThreeInv x))
  else if SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D then C.tubeMap (C.closedHoleEquiv hc h3 2) (K.tubeTwo x)
  else if SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D then C.tubeMap (C.closedHoleEquiv hc h3 0) (K.tubeThree x)
  else if SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D then C.closedChart hc h3 (K.liftP x)
  else C.closedChart hc h3 (K.liftM x)

theorem flatMap_of_discOne (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    flatMap C hc h3 K x = C.tubeMap (C.closedHoleEquiv hc h3 1) (K.tubeOne x) := by
  unfold flatMap
  rw [ite_eq_left hd]

theorem flatMap_of_discOneMirror (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror K.D) :
    flatMap C hc h3 K x = C.tubeMap (C.closedHoleEquiv hc h3 1) (K.tubeOne (K.rotThreeInv x)) := by
  unfold flatMap
  rw [ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discOneMirror K.D) h hd),
    ite_eq_left hd]

theorem flatMap_of_discTwo (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    flatMap C hc h3 K x = C.tubeMap (C.closedHoleEquiv hc h3 2) (K.tubeTwo x) := by
  unfold flatMap
  rw [ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discTwo K.D) h hd),
    ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discTwo_discOneMirror K.D) hd h),
    ite_eq_left hd]

theorem flatMap_of_discThree (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    flatMap C hc h3 K x = C.tubeMap (C.closedHoleEquiv hc h3 0) (K.tubeThree x) := by
  unfold flatMap
  rw [ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discThree K.D) h hd),
    ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discThree_discOneMirror K.D) hd h),
    ite_eq_right (fun h => disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discTwo_discThree K.D) h hd),
    ite_eq_left hd]

theorem flatMap_of_main_off (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hm : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D)
    (h1 : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discOne K.D) (h2 : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discTwo K.D)
    (h3' : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    flatMap C hc h3 K x = C.closedChart hc h3 (K.liftP x) := by
  unfold flatMap
  rw [ite_eq_right h1, ite_eq_right (ClosedTriangleGeometryFlatLifts.not_mem_discOneMirror_of_main K.D hm), ite_eq_right h2,
    ite_eq_right h3', ite_eq_left hm]

theorem flatMap_of_conjMain_off (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hm : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D) (hm' : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatPatches.mainSet K.D)
    (h1 : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discOneMirror K.D) (h2 : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discTwo K.D)
    (h3' : SolidTorus.planeOf x ∉ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    flatMap C hc h3 K x = C.closedChart hc h3 (K.liftM x) := by
  unfold flatMap
  rw [ite_eq_right (ClosedTriangleGeometryFlatLifts.not_mem_discOne_of_conj_main K.D hm), ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3', ite_eq_right hm']

theorem norm_tubeOne_fst (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    ‖(K.tubeOne x).1‖ < 1 := by
  change ‖K.σ.rotOne (SolidTorus.planeOf x) * _‖ < 1
  rw [norm_mul, Circle.norm_coe, mul_one, EuclidShape.norm_rotOne]
  exact lt_of_lt_of_le hd ((ClosedTriangleGeometryFlatDiscs.radOne_le_half K.D).trans (by norm_num))

theorem norm_tubeTwo_fst (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    ‖(K.tubeTwo x).1‖ < 1 := by
  change ‖K.σ.rotTwo (SolidTorus.planeOf x) * _‖ < 1
  rw [norm_mul, Circle.norm_coe, mul_one, EuclidShape.norm_rotTwo]
  exact lt_of_lt_of_le hd ((ClosedTriangleGeometryFlatDiscs.radTwo_le_half K.D).trans (by norm_num))

theorem norm_tubeThree_fst (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) : ‖(K.tubeThree x).1‖ < 1 := by
  change ‖(Circle.exp (Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x * _‖ < 1
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, mul_one]
  exact lt_of_lt_of_le hd ((ClosedTriangleGeometryFlatDiscs.radThree_le_half K.D).trans (by norm_num))

theorem norm_tubeOne_rotThreeInv_fst (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) : ‖(K.tubeOne (K.rotThreeInv x)).1‖ < 1 := by
  change ‖K.σ.rotOne (SolidTorus.planeOf (K.rotThreeInv x)) * _‖ < 1
  rw [norm_mul, Circle.norm_coe, mul_one, ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.planeOf_ofPlane,
    K.σ.rotOne_refl_one, Complex.norm_conj, EuclidShape.norm_rotOne]
  exact lt_of_lt_of_le hd ((ClosedTriangleGeometryFlatDiscs.radOne_le_half K.D).trans (by norm_num))

theorem tubeOne_fst_ne_zero (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (h : K.σ.rotOne (SolidTorus.planeOf x) ≠ 0) : (K.tubeOne x).1 ≠ 0 :=
  mul_ne_zero h (Circle.coe_ne_zero _)

theorem tubeTwo_fst_ne_zero (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (h : K.σ.rotTwo (SolidTorus.planeOf x) ≠ 0) : (K.tubeTwo x).1 ≠ 0 :=
  mul_ne_zero h (Circle.coe_ne_zero _)

variable (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => flatDatum C hc h3 h0 D

theorem tubeOne_eq_liftP {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D)
    (hs : (𝒦).σ.rotOne (SolidTorus.planeOf x) ≠ 0 ∧ -((𝒦).σ.θ₁ / 2) < arg ((𝒦).σ.rotOne (SolidTorus.planeOf x)) ∧
      arg ((𝒦).σ.rotOne (SolidTorus.planeOf x)) < 3 * (𝒦).σ.θ₁ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 1) ((𝒦).tubeOne x) = C.closedChart hc h3 ((𝒦).liftP x) := by
  rw [(𝒦).liftP_eq_seamFwd_tubeOne hd hs]
  exact (C.closedChart_seamFwd_one hc h3 (tubeOne_fst_ne_zero _ hs.1)
    (norm_tubeOne_fst _ hd)).symm

theorem tubeTwo_eq_liftP {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D)
    (hs : (𝒦).σ.rotTwo (SolidTorus.planeOf x) ≠ 0 ∧ -((𝒦).σ.θ₂ / 2) < arg ((𝒦).σ.rotTwo (SolidTorus.planeOf x)) ∧
      arg ((𝒦).σ.rotTwo (SolidTorus.planeOf x)) < 3 * (𝒦).σ.θ₂ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 2) ((𝒦).tubeTwo x) = C.closedChart hc h3 ((𝒦).liftP x) := by
  rw [(𝒦).liftP_eq_seamFwd_tubeTwo hd hs]
  exact (C.closedChart_seamFwd_two hc h3 (tubeTwo_fst_ne_zero _ hs.1)
    (norm_tubeTwo_fst _ hd)).symm

theorem tubeThree_eq_liftP {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D)
    (hs : SolidTorus.planeOf x ≠ 0 ∧ -((𝒦).σ.θ₃ / 2) < arg (SolidTorus.planeOf x) ∧
      arg (SolidTorus.planeOf x) < 3 * (𝒦).σ.θ₃ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 0) ((𝒦).tubeThree x) =
      C.closedChart hc h3 ((𝒦).liftP x) := by
  rw [(𝒦).liftP_eq_outerFwd_tubeThree hd hs]
  exact (C.closedChart_outerFwd hc h3 (norm_tubeThree_fst _ hd)).symm

theorem tubeOne_eq_liftM {x : ModelCoordinates} (hd : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D)
    (hs : (𝒦).σ.rotOne (conj (SolidTorus.planeOf x)) ≠ 0 ∧
      -((𝒦).σ.θ₁ / 2) < arg ((𝒦).σ.rotOne (conj (SolidTorus.planeOf x))) ∧
      arg ((𝒦).σ.rotOne (conj (SolidTorus.planeOf x))) < 3 * (𝒦).σ.θ₁ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 1) ((𝒦).tubeOne ((𝒦).rotThreeInv x)) =
      C.closedChart hc h3 ((𝒦).liftM x) := by
  have hd' : SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x) ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hd
  have hs' : (𝒦).σ.rotOne (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x)) ≠ 0 ∧
      -((𝒦).σ.θ₁ / 2) < arg ((𝒦).σ.rotOne (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x))) ∧
      arg ((𝒦).σ.rotOne (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x))) < 3 * (𝒦).σ.θ₁ / 2 := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hs
  have hne : ((𝒦).tubeOne ((𝒦).rotThreeInv x)).1 ≠ 0 := by
    apply tubeOne_fst_ne_zero
    rw [ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.planeOf_ofPlane, (𝒦).σ.rotOne_refl_one, map_ne_zero]
    exact hs.1
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM
  rw [(𝒦).liftP_eq_seamFwd_tubeOne hd' hs', ← seamFwd_conjPair,
    (𝒦).conjPair_tubeOne_reflect hd]
  exact (C.closedChart_seamFwd_one hc h3 hne (norm_tubeOne_rotThreeInv_fst _ hd)).symm

theorem tubeTwo_eq_liftM {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D)
    (hs : (𝒦).σ.rotTwo (conj (SolidTorus.planeOf x)) ≠ 0 ∧
      -((𝒦).σ.θ₂ / 2) < arg ((𝒦).σ.rotTwo (conj (SolidTorus.planeOf x))) ∧
      arg ((𝒦).σ.rotTwo (conj (SolidTorus.planeOf x))) < 3 * (𝒦).σ.θ₂ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 2) ((𝒦).tubeTwo x) = C.closedChart hc h3 ((𝒦).liftM x) := by
  have hd' : SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x) ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact ClosedTriangleGeometryFlatLifts.conj_mem_discTwo _ hd
  have hs' : (𝒦).σ.rotTwo (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x)) ≠ 0 ∧
      -((𝒦).σ.θ₂ / 2) < arg ((𝒦).σ.rotTwo (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x))) ∧
      arg ((𝒦).σ.rotTwo (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x))) < 3 * (𝒦).σ.θ₂ / 2 := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hs
  have hne : ((𝒦).tubeTwo x).1 ≠ 0 :=
    tubeTwo_fst_ne_zero _ (Geometry.Euclidean.EuclidShape.rotTwo_ne_zero_of_conj _ hs.1)
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM
  rw [(𝒦).liftP_eq_seamFwd_tubeTwo hd' hs', ← seamFwd_conjPair,
    (𝒦).conjPair_tubeTwo_reflect hd]
  exact (C.closedChart_seamFwd_two hc h3 hne (norm_tubeTwo_fst _ hd)).symm

theorem tubeThree_eq_liftM {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D)
    (hs : conj (SolidTorus.planeOf x) ≠ 0 ∧ -((𝒦).σ.θ₃ / 2) < arg (conj (SolidTorus.planeOf x)) ∧
      arg (conj (SolidTorus.planeOf x)) < 3 * (𝒦).σ.θ₃ / 2) :
    C.tubeMap (C.closedHoleEquiv hc h3 0) ((𝒦).tubeThree x) =
      C.closedChart hc h3 ((𝒦).liftM x) := by
  have hd' : SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x) ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact ClosedTriangleGeometryFlatLifts.conj_mem_discThree _ hd
  have hs' : SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x) ≠ 0 ∧
      -((𝒦).σ.θ₃ / 2) < arg (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x)) ∧
      arg (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap (𝒦).c₀ x)) < 3 * (𝒦).σ.θ₃ / 2 := by
    rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hs
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM
  rw [(𝒦).liftP_eq_outerFwd_tubeThree hd' hs', ← ClosedTriangleGeometryFlatLifts.outerFwd_conjPair,
    (𝒦).conjPair_tubeThree_reflect x]
  exact (C.closedChart_outerFwd hc h3 (norm_tubeThree_fst _ hd)).symm

theorem flatMap_of_main {x : ModelCoordinates} (hm : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D) :
    flatMap C hc h3 (𝒦) x = C.closedChart hc h3 ((𝒦).liftP x) := by
  by_cases h1 : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D
  · rw [flatMap_of_discOne C hc h3 _ h1]
    exact tubeOne_eq_liftP C hc h3 h0 D h1 (ClosedTriangleGeometryFlatSectors.sector_one _ hm h1)
  by_cases h2 : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D
  · rw [flatMap_of_discTwo C hc h3 _ h2]
    exact tubeTwo_eq_liftP C hc h3 h0 D h2 (ClosedTriangleGeometryFlatSectors.sector_two _ hm h2)
  by_cases h3' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D
  · rw [flatMap_of_discThree C hc h3 _ h3']
    exact tubeThree_eq_liftP C hc h3 h0 D h3' (ClosedTriangleGeometryFlatSectors.sector_three _ hm h3')
  exact flatMap_of_main_off C hc h3 _ hm h1 h2 h3'

theorem flatMap_of_conjMain {x : ModelCoordinates} (hm : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D) :
    flatMap C hc h3 (𝒦) x = C.closedChart hc h3 ((𝒦).liftM x) := by
  by_cases h1 : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror (𝒦).D
  · rw [flatMap_of_discOneMirror C hc h3 _ h1]
    have hd := (ClosedTriangleGeometryFlatDiscs.mem_discOneMirror_iff _).1 h1
    exact tubeOne_eq_liftM C hc h3 h0 D hd (ClosedTriangleGeometryFlatSectors.sector_one _ hm hd)
  by_cases h2 : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D
  · rw [flatMap_of_discTwo C hc h3 _ h2]
    exact tubeTwo_eq_liftM C hc h3 h0 D h2 (ClosedTriangleGeometryFlatSectors.sector_two _ hm (ClosedTriangleGeometryFlatLifts.conj_mem_discTwo _ h2))
  by_cases h3' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree (𝒦).D
  · rw [flatMap_of_discThree C hc h3 _ h3']
    exact tubeThree_eq_liftM C hc h3 h0 D h3' (ClosedTriangleGeometryFlatSectors.sector_three _ hm (ClosedTriangleGeometryFlatLifts.conj_mem_discThree _ h3'))
  by_cases hm' : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D
  · rw [flatMap_of_main C hc h3 h0 D hm']
    have hz := ClosedTriangleGeometryFlatLifts.mem_patchZero_of_main_conj _ hm' hm
    rw [(𝒦).liftM_eq_liftP hz.1 hz.2.2.2.2.2.1]
  exact flatMap_of_conjMain_off C hc h3 _ hm hm' h1 h2 h3'

theorem isLocalDiffeomorphAt_flatMap {x : ModelCoordinates} (hx : x ∈ flatDomain (𝒦)) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (flatMap C hc h3 (𝒦)) x := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  have hpre : ∀ {S : Set ℂ}, IsOpen S → SolidTorus.planeOf x ∈ S → SolidTorus.planeOf ⁻¹' S ∈ 𝓝 x :=
    fun hS h => (hS.preimage ScrewGroup.contDiff_planeOf.continuous).mem_nhds h
  have htube : ∀ (m : Fin d.fillingCount) {y : ℂ × Circle}, ‖y.1‖ < 1 →
      IsLocalDiffeomorphAt PlaneCircleModel (𝓡 3) ∞ (C.tubeMap m) y :=
    fun m y hy => C.isLocalDiffeomorphAt_tubeMap (by linarith only [hy, C.ε_pos])
  change SolidTorus.planeOf x ∈ flatBase (𝒦) at hx
  simp only [flatBase, mem_union, mem_ofPred_eq] at hx
  rcases hx with ((((hm | hm) | hd) | hd) | hd) | hd
  · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hpre (ClosedTriangleGeometryFlatPatches.isOpen_mainSet _) hm)
          (fun y hy => flatMap_of_main C hc h3 h0 D hy))
        (IsLocalDiffeomorphAt.comp (hf := (𝒦).isLocalDiffeomorphAt_liftP hm)
          (hg := C.isLocalDiffeomorphAt_closedChart hc h3 (liftP_mem_closedDomain _ hm)))
  · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
        (Filter.eventuallyEq_of_mem
          (hpre ((ClosedTriangleGeometryFlatPatches.isOpen_mainSet _).preimage Complex.continuous_conj) hm)
          (fun y hy => flatMap_of_conjMain C hc h3 h0 D hy))
        (IsLocalDiffeomorphAt.comp (hf := (𝒦).isLocalDiffeomorphAt_liftM hm)
          (hg := C.isLocalDiffeomorphAt_closedChart hc h3 (liftM_mem_closedDomain _ hm)))
  · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hpre (ClosedTriangleGeometryFlatDiscs.isOpen_discOne _) hd)
        (fun y hy => flatMap_of_discOne C hc h3 _ hy))
      (IsLocalDiffeomorphAt.comp (hf := (𝒦).isLocalDiffeomorphAt_tubeOne hd)
        (hg := htube _ (norm_tubeOne_fst _ hd)))
  · have hd' : conj (SolidTorus.planeOf x) ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D := (ClosedTriangleGeometryFlatDiscs.mem_discOneMirror_iff _).1 hd
    have hr : SolidTorus.planeOf ((𝒦).screwThree.symm x) ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D := by
      rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_symm, ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.planeOf_ofPlane]
      exact refl_one_mem_discOne _ hd'
    have h1 := IsLocalDiffeomorphAt.comp (hf := (𝒦).screwThree.symm.isLocalDiffeomorph x)
      (hg := (𝒦).isLocalDiffeomorphAt_tubeOne hr)
    have h2 := IsLocalDiffeomorphAt.comp (hf := h1)
      (hg := htube (C.closedHoleEquiv hc h3 1) (by
        change ‖((𝒦).tubeOne ((𝒦).screwThree.symm x)).1‖ < 1
        rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_symm]
        exact norm_tubeOne_rotThreeInv_fst _ hd'))
    refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hpre (ClosedTriangleGeometryFlatDiscs.isOpen_discOneMirror _) hd)
        (fun y hy => ?_)) h2
    rw [flatMap_of_discOneMirror C hc h3 _ hy]
    change _ = C.tubeMap _ ((𝒦).tubeOne ((𝒦).screwThree.symm y))
    rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_symm]
  · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hpre (ClosedTriangleGeometryFlatDiscs.isOpen_discTwo _) hd)
        (fun y hy => flatMap_of_discTwo C hc h3 _ hy))
      (IsLocalDiffeomorphAt.comp (hf := (𝒦).isLocalDiffeomorphAt_tubeTwo hd)
        (hg := htube _ (norm_tubeTwo_fst _ hd)))
  · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hpre (ClosedTriangleGeometryFlatDiscs.isOpen_discThree _) hd)
        (fun y hy => flatMap_of_discThree C hc h3 _ hy))
      (IsLocalDiffeomorphAt.comp (hf := (𝒦).isLocalDiffeomorphAt_tubeThree x)
        (hg := htube _ (norm_tubeThree_fst _ hd)))

end Map

end ClosedTriangleGeometryFlatFold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
