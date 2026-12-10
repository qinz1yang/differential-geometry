module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphSectors
public import DifferentialGeometry.Analysis.Complex.CircleRotation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphWallTwo
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

set_option autoImplicit false

noncomputable section

open Set Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert





namespace ClosedTriangleGeometrySphCover


variable (K : SphDatum)

section Walls

theorem mem_wedge_of_real {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : w ≠ 0) (hre : 0 ≤ w.re)
    (him : w.im = 0) : w ∈ wedgeSet a :=
  ⟨hw, by rw [arg_eq_zero_iff.mpr ⟨hre, him⟩, abs_zero]; exact ha⟩

theorem eq_zero_of_walls {z : ℂ} (h0 : K.σ.wallSide 0 z = 0) (h1 : K.σ.wallSide 1 z = 0) :
    z = 0 := by
  rw [K.σ.wallSide_one_eq] at h1
  rw [K.σ.wallSide_zero_eq] at h0
  rw [h0, mul_zero, sub_zero] at h1
  have hr : z.re = 0 := (mul_eq_zero.mp h1).resolve_left K.σ.sin_θ₃_pos.ne'
  exact Complex.ext (by rw [hr, zero_re]) (by rw [h0, zero_im])


theorem mem_discOne_vertexOne : K.σ.vertexOne ∈ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) := by
  refine ⟨Complex.ne_zero_of_re_pos
    (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K (CompactShape.vertexOne_mem_triangle_sph K.hσ)).1, ?_⟩
  rw [CompactShape.rotOne_vertexOne_sph K.hσ, norm_zero]
  exact ClosedTriangleGeometrySphDiscs.radOne_pos K

theorem mem_discTwo_vertexTwo : K.σ.vertexTwo ∈ discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) := by
  refine ⟨Complex.ne_zero_of_re_pos
    (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K (CompactShape.vertexTwo_mem_triangle_sph K.hσ)).2, ?_⟩
  rw [CompactShape.rotTwo_vertexTwo_sph K.hσ, norm_zero]
  exact ClosedTriangleGeometrySphDiscs.radTwo_pos K

theorem im_rotTwo_eq_zero {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 2 z = 0) :
    (K.σ.rotTwo z).im = 0 := by
  have e := CompactShape.wallSide_two_eq_sph K.hσ z
  have hp := ClosedTriangleGeometrySphSectors.normSq_vertexTwo_pos K (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz).2
  rw [hw] at e
  exact (mul_eq_zero.mp e.symm).resolve_right hp.ne'

theorem goodZero_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 0 z = 0)
    (h0 : z ≠ 0) (h2 : z ≠ K.σ.vertexTwo) : ClosedTriangleGeometrySphPatches.goodZero K z := by
  have hre := ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz
  have hw1 : 0 < K.σ.wallSide 1 z :=
    lt_of_le_of_ne (hz.2 1) (Ne.symm fun e => h0 (eq_zero_of_walls K hw e))
  have hw2 : 0 < K.σ.wallSide 2 z :=
    lt_of_le_of_ne (hz.2 2) (Ne.symm fun e => h2 (K.σ.eq_vertexTwo_of_wallZero hz hw e))
  have hμ := ClosedTriangleGeometrySphDiscs.sphMu_pos K
  refine ⟨hw1, hw2, hre.1, hre.2, (K.D.re_f_wallZero ⟨hz, hw⟩ h0 h2).2, ?_, Or.inr ?_,
    Or.inr ?_⟩
  · rw [show z.im = 0 from hw, abs_zero]
    exact half_pos hμ
  · have hne := ClosedTriangleGeometrySphDiscs.rotTwo_ne_zero K (Complex.ne_zero_of_re_pos hre.2) h2
    refine mem_wedge_of_real (half_pos K.σ.θ₂_pos)
      (mul_ne_zero (Complex.exp_ne_zero _) hne) ?_ ?_
    · rw [DifferentialGeometry.Analysis.re_exp_neg_mul]
      exact add_nonneg (mul_nonneg K.σ.cos_θ₂_nonneg (CompactShape.re_rotTwo_nonneg_sph K.hσ hz))
        (mul_nonneg K.σ.sin_θ₂_pos.le (CompactShape.sector_two_sph K.hσ hz).1)
    · rw [Complex.im_exp_neg_ofReal_mul_I_mul]
      have e := CompactShape.wallSide_zero_eq_rotTwo_sph K.hσ z
      have hp := ClosedTriangleGeometrySphSectors.normSq_vertexTwo_pos K hre.2
      rw [hw, zero_mul] at e
      rw [(mul_eq_zero.mp e.symm).resolve_right hp.ne', neg_zero]
  · exact mem_wedge_of_real (half_pos K.σ.θ₃_pos) h0
      (CompactShape.re_nonneg_of_mem_sph K.hσ hz) hw

theorem goodOne_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 1 z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ K.σ.vertexOne) : ClosedTriangleGeometrySphPatches.goodOne K z := by
  have hre := ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz
  have hw0 : 0 < K.σ.wallSide 0 z :=
    lt_of_le_of_ne (hz.2 0) (Ne.symm fun e => h0 (eq_zero_of_walls K e hw))
  have hw2 : 0 < K.σ.wallSide 2 z :=
    lt_of_le_of_ne (hz.2 2) (Ne.symm fun e => h1 (K.σ.eq_vertexOne_of_wallOne hz hw e))
  refine ⟨hw0, hw2, hre.1, hre.2, (K.D.re_f_wallOne ⟨hz, hw⟩ h0 h1).1, Or.inr ?_, Or.inr ?_⟩
  · refine mem_wedge_of_real (half_pos K.σ.θ₁_pos)
      (ClosedTriangleGeometrySphDiscs.rotOne_ne_zero K (Complex.ne_zero_of_re_pos hre.1) h1) (CompactShape.re_rotOne_nonneg_sph K.hσ hz) ?_
    have e := CompactShape.wallSide_one_eq_rotOne_sph K.hσ z
    have hp : 0 < normSq (1 + conj K.σ.vertexOne * z) := normSq_pos.mpr (Complex.ne_zero_of_re_pos hre.1)
    rw [hw, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hp.ne'
  · refine mem_wedge_of_real (half_pos K.σ.θ₃_pos)
      (mul_ne_zero (Complex.exp_ne_zero _) h0) ?_ ?_
    · rw [DifferentialGeometry.Analysis.re_exp_neg_mul]
      exact add_nonneg (mul_nonneg K.σ.cos_θ₃_nonneg (CompactShape.re_nonneg_of_mem_sph K.hσ hz))
        (mul_nonneg K.σ.sin_θ₃_pos.le (CompactShape.im_nonneg_of_mem_sph K.hσ hz))
    · rw [Complex.im_exp_neg_ofReal_mul_I_mul]
      change -K.σ.wallSide 1 z = 0
      rw [hw, neg_zero]

theorem one_add_mul_rotTwo_pos {z : ℂ} (hz : z ∈ K.σ.triangle) :
    0 < (1 + (K.σ.sphTOneTwo : ℂ) * K.σ.rotTwo z).re := by
  rw [add_re, one_re, re_ofReal_mul]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (CompactShape.tOneTwo_pos_sph K.hσ).le
    (CompactShape.re_rotTwo_nonneg_sph K.hσ hz))

theorem goodTwo_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 2 z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ K.σ.vertexOne) (h2 : z ≠ K.σ.vertexTwo) : ClosedTriangleGeometrySphPatches.goodTwo K z := by
  have hre := ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz
  have hw0 : 0 < K.σ.wallSide 0 z :=
    lt_of_le_of_ne (hz.2 0) (Ne.symm fun e => h2 (K.σ.eq_vertexTwo_of_wallZero hz e hw))
  have hw1 : 0 < K.σ.wallSide 1 z :=
    lt_of_le_of_ne (hz.2 1) (Ne.symm fun e => h1 (K.σ.eq_vertexOne_of_wallOne hz e hw))
  have hf := K.D.re_f_wallTwo ⟨hz, hw⟩ h1 h2
  have hfi := K.D.im_f_of_wall ⟨hz, hw⟩ h0
  have him := im_rotTwo_eq_zero K hz hw
  refine ⟨hw0, hw1, hre.1, hre.2, hf.1, hf.2, ?_, Or.inr ?_, Or.inr ?_⟩
  · rw [normSq_apply, hfi, mul_zero, add_zero]
    have h4 : 0 < 3 / 2 - (K.D.f z).re := sub_pos.mpr hf.2
    have h5 : 0 < (K.D.f z).re + 3 / 2 := by simpa using sub_pos.mpr hf.1
    have h6 : 0 < (3 / 2 - (K.D.f z).re) * ((K.D.f z).re + 3 / 2) := mul_pos h4 h5
    have h7 : (3 / 2 - (K.D.f z).re) * ((K.D.f z).re + 3 / 2) =
        9 / 4 - (K.D.f z).re * (K.D.f z).re := by ring
    have h8 : 0 < 9 / 4 - (K.D.f z).re * (K.D.f z).re := by rw [← h7]; exact h6
    exact lt_trans (sub_pos.mp h8) (by norm_num)
  · refine mem_wedge_of_real (half_pos K.σ.θ₁_pos)
      (mul_ne_zero (Complex.exp_ne_zero _) (ClosedTriangleGeometrySphDiscs.rotOne_ne_zero K (Complex.ne_zero_of_re_pos hre.1) h1)) ?_ ?_
    · rw [DifferentialGeometry.Analysis.re_exp_neg_mul]
      exact add_nonneg (mul_nonneg K.σ.cos_θ₁_nonneg (CompactShape.re_rotOne_nonneg_sph K.hσ hz))
        (mul_nonneg K.σ.sin_θ₁_pos.le (CompactShape.sector_one_sph K.hσ hz).1)
    · rw [Complex.im_exp_neg_ofReal_mul_I_mul]
      have e := CompactShape.wallSide_two_eq_rotOne_sph K.hσ (Complex.ne_zero_of_re_pos hre.1)
        (Complex.ne_zero_of_re_pos hre.2)
      have hp : 0 < normSq (1 + (K.σ.sphTOneTwo : ℂ) * K.σ.rotTwo z) :=
        normSq_pos.mpr (Complex.ne_zero_of_re_pos (one_add_mul_rotTwo_pos K hz))
      rw [him, mul_zero] at e
      rw [(mul_eq_zero.mp e).resolve_right hp.ne', neg_zero]
  · exact mem_wedge_of_real (half_pos K.σ.θ₂_pos)
      (ClosedTriangleGeometrySphDiscs.rotTwo_ne_zero K (Complex.ne_zero_of_re_pos hre.2) h2) (CompactShape.re_rotTwo_nonneg_sph K.hσ hz) him

theorem discA_eq (w : ℂ) : discA K.σ.sideTanTwo w = discV K.σ.vertexTwo w := by
  unfold discA discV
  rw [CompactShape.conj_vertexTwo_sph K.σ]
  rfl

theorem conj_discA_mul {z : ℂ} :
    conj (discA K.σ.sideTanTwo K.σ.vertexOne) * discA K.σ.sideTanTwo z =
      (K.σ.sphTOneTwo : ℂ) * K.σ.rotTwo z := by
  rw [discA_eq, discA_eq]
  have hE := Complex.conj_exp_ofReal_mul_I_mul_exp K.σ.θ₂
  have h1 : exp ((K.σ.θ₂ : ℂ) * I) * discV K.σ.vertexTwo K.σ.vertexOne =
      -(K.σ.sphTOneTwo : ℂ) := by
    have := CompactShape.rotTwo_vertexOne_sph K.hσ
    rw [rotTwo_eq_of_sph K.hσ] at this
    linear_combination -this
  have h1' : conj (exp ((K.σ.θ₂ : ℂ) * I)) * conj (discV K.σ.vertexTwo K.σ.vertexOne) =
      -(K.σ.sphTOneTwo : ℂ) := by
    rw [← map_mul, h1, map_neg, conj_ofReal]
  have h2 : exp ((K.σ.θ₂ : ℂ) * I) * discV K.σ.vertexTwo z = -K.σ.rotTwo z := by
    rw [rotTwo_eq_of_sph K.hσ]
    ring
  calc conj (discV K.σ.vertexTwo K.σ.vertexOne) * discV K.σ.vertexTwo z
      = (conj (exp ((K.σ.θ₂ : ℂ) * I)) * exp ((K.σ.θ₂ : ℂ) * I)) *
          (conj (discV K.σ.vertexTwo K.σ.vertexOne) * discV K.σ.vertexTwo z) := by
        rw [hE, one_mul]
    _ = (conj (exp ((K.σ.θ₂ : ℂ) * I)) * conj (discV K.σ.vertexTwo K.σ.vertexOne)) *
          (exp ((K.σ.θ₂ : ℂ) * I) * discV K.σ.vertexTwo z) := by ring
    _ = (-(K.σ.sphTOneTwo : ℂ)) * (-K.σ.rotTwo z) := by rw [h1', h2]
    _ = (K.σ.sphTOneTwo : ℂ) * K.σ.rotTwo z := by ring

theorem psiS_sub_of_wallTwo {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 2 z = 0) :
    psiS K.σ.vertexOne z - psiS K.σ.vertexTwo z = arg (1 + K.σ.vertexTwo * K.σ.vertexOne) := by
  have hz' : 0 < (1 + (K.σ.sideTanTwo : ℂ) * z).re := by
    have := (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz).2
    rwa [CompactShape.conj_vertexTwo_sph K.σ] at this
  have hB : 0 < (1 + (K.σ.sideTanTwo : ℂ) * K.σ.vertexOne).re := by
    have := (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K (CompactShape.vertexOne_mem_triangle_sph K.hσ)).2
    rwa [CompactShape.conj_vertexTwo_sph K.σ] at this
  have hY : 0 < (1 + conj (discA K.σ.sideTanTwo K.σ.vertexOne) *
      discA K.σ.sideTanTwo z).re := by
    rw [conj_discA_mul]
    exact one_add_mul_rotTwo_pos K hz
  have hY' : (1 + conj (discA K.σ.sideTanTwo K.σ.vertexOne) *
      discA K.σ.sideTanTwo z).im = 0 := by
    rw [conj_discA_mul, add_im, one_im, im_ofReal_mul, im_rotTwo_eq_zero K hz hw, mul_zero,
      zero_add]
  exact psiS_sub_psiS_of_wall (a := K.σ.sideTanTwo) hz' hB hY hY'

theorem mem_patchZero_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 0 z = 0)
    (h0 : z ≠ 0) (h2 : z ≠ K.σ.vertexTwo) : z ∈ ClosedTriangleGeometrySphPatches.patchZero K := by
  have hg := goodZero_of_wall K hz hw h0 h2
  have hr : conj z = z := CompactShape.refl_zero_eq_self_sph hw
  exact ⟨K.D.foldWall_diff_subset_V 0 ⟨⟨hz, hw⟩, h0⟩, hg, by rw [hr]; exact hg⟩

theorem mem_patchOne_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 1 z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ K.σ.vertexOne) : z ∈ ClosedTriangleGeometrySphPatches.patchOne K := by
  have hg := goodOne_of_wall K hz hw h0 h1
  have hr : K.σ.refl 1 z = z := CompactShape.refl_one_eq_self_sph hw
  exact ⟨K.D.foldWall_diff_subset_V 1 ⟨⟨hz, hw⟩, h0⟩, hg, by rw [hr]; exact hg⟩

theorem mem_patchTwo_of_wall {z : ℂ} (hz : z ∈ K.σ.triangle) (hw : K.σ.wallSide 2 z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ K.σ.vertexOne) (h2 : z ≠ K.σ.vertexTwo) : z ∈ ClosedTriangleGeometrySphPatches.patchTwo K := by
  have hg := goodTwo_of_wall K hz hw h0 h1 h2
  have hd : 1 + K.σ.vertexTwo * z ≠ 0 := by
    have := Complex.ne_zero_of_re_pos (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K hz).2
    rwa [CompactShape.conj_vertexTwo_sph K.σ] at this
  have hr : K.σ.refl 2 z = z := CompactShape.refl_two_eq_self_sph K.hσ hw hd
  refine ⟨K.D.foldWall_diff_subset_V 2 ⟨⟨hz, hw⟩, h0⟩, hg, by rw [hr]; exact hg, ?_⟩
  have key := psiS_sub_of_wallTwo K hz hw
  unfold ClosedTriangleGeometrySphPatches.defect
  rw [hr]
  have e : psiS K.σ.vertexOne z + psiS K.σ.vertexOne z - psiS K.σ.vertexTwo z -
      psiS K.σ.vertexTwo z - 2 * arg (1 + K.σ.vertexTwo * K.σ.vertexOne) =
      2 * (psiS K.σ.vertexOne z - psiS K.σ.vertexTwo z -
        arg (1 + K.σ.vertexTwo * K.σ.vertexOne)) := by ring
  rw [e, key, sub_self, mul_zero, abs_zero]
  exact Real.pi_pos

end Walls

section Cover

theorem cover : K.σ.triangle \ {0} ⊆ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
    discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := by
  rintro z ⟨hz, h0⟩
  have h0' : z ≠ 0 := h0
  have hP0 : z ∈ ClosedTriangleGeometrySphPatches.patchZero K → z ∈ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
      discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := fun h =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hP1 : z ∈ ClosedTriangleGeometrySphPatches.patchOne K → z ∈ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
      discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := fun h =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hP2 : z ∈ ClosedTriangleGeometrySphPatches.patchTwo K → z ∈ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
      discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := fun h =>
    Or.inl (Or.inl (Or.inl (Or.inr h)))
  have hD1 : z = K.σ.vertexOne → z ∈ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
      discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := fun h =>
    Or.inl (Or.inl (Or.inr (by rw [h]; exact mem_discOne_vertexOne K)))
  have hD2 : z = K.σ.vertexTwo → z ∈ ClosedTriangleGeometrySphPatches.mainSet K ∪ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) ∪
      discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) ∪ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) := fun h =>
    Or.inl (Or.inr (by rw [h]; exact mem_discTwo_vertexTwo K))
  by_cases hi : ∀ i, 0 < K.σ.wallSide i z
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hz.1, hi⟩)))))
  simp only [not_forall, not_lt] at hi
  obtain ⟨i, hi⟩ := hi
  have hw : K.σ.wallSide i z = 0 := le_antisymm hi (hz.2 i)
  fin_cases i
  · by_cases h2 : z = K.σ.vertexTwo
    · exact hD2 h2
    · exact hP0 (mem_patchZero_of_wall K hz hw h0' h2)
  · by_cases h1 : z = K.σ.vertexOne
    · exact hD1 h1
    · exact hP1 (mem_patchOne_of_wall K hz hw h0' h1)
  · by_cases h1 : z = K.σ.vertexOne
    · exact hD1 h1
    by_cases h2 : z = K.σ.vertexTwo
    · exact hD2 h2
    · exact hP2 (mem_patchTwo_of_wall K hz hw h0' h1 h2)

theorem rotTwo_vertexOne_real : exp (-(2 * (K.σ.θ₂ : ℂ) * I)) *
    conj (discV K.σ.vertexTwo K.σ.vertexOne) = discV K.σ.vertexTwo K.σ.vertexOne := by
  have e : discV K.σ.vertexTwo K.σ.vertexOne =
      -(exp (-((K.σ.θ₂ : ℂ) * I)) * K.σ.sphTOneTwo) :=
    CompactShape.sphMoeb_vertexTwo_vertexOne K.hσ
  rw [e, map_neg, map_mul, Complex.conj_exp_neg_ofReal_mul_I, conj_ofReal]
  have h : exp (-(2 * (K.σ.θ₂ : ℂ) * I)) * exp ((K.σ.θ₂ : ℂ) * I) =
      exp (-((K.σ.θ₂ : ℂ) * I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  linear_combination (-(K.σ.sphTOneTwo : ℂ)) * h

end Cover

end ClosedTriangleGeometrySphCover

theorem exists_sphLayout (K : SphDatum) : Nonempty (SphLayout K) :=
  ⟨{ radOne := ClosedTriangleGeometrySphDiscs.radOne K
     radTwo := ClosedTriangleGeometrySphDiscs.radTwo K
     radThree := ClosedTriangleGeometrySphDiscs.radThree K
     radOne_pos := ClosedTriangleGeometrySphDiscs.radOne_pos K
     radTwo_pos := ClosedTriangleGeometrySphDiscs.radTwo_pos K
     radThree_pos := ClosedTriangleGeometrySphDiscs.radThree_pos K
     radOne_le_apex := ClosedTriangleGeometrySphDiscs.radOne_le_apex K
     radTwo_le_apex := ClosedTriangleGeometrySphDiscs.radTwo_le_apex K
     radThree_le_apex := ClosedTriangleGeometrySphDiscs.radThree_le_apex K
     radOne_le_half := ClosedTriangleGeometrySphDiscs.radOne_le_half K
     radTwo_le_half := ClosedTriangleGeometrySphDiscs.radTwo_le_half K
     radThree_le_half := ClosedTriangleGeometrySphDiscs.radThree_le_half K
     discOne_slit := ClosedTriangleGeometrySphDiscs.discOne_slit K
     discTwo_slit := ClosedTriangleGeometrySphDiscs.discTwo_slit K
     discOne_den := ClosedTriangleGeometrySphDiscs.discOne_den K
     discTwo_den := ClosedTriangleGeometrySphDiscs.discTwo_den K
     discOne_im_pos := ClosedTriangleGeometrySphDiscs.discOne_im_pos K
     disjoint_one_two := ClosedTriangleGeometrySphDiscs.disjoint_one_two K
     disjoint_one_three := ClosedTriangleGeometrySphDiscs.disjoint_one_three K
     disjoint_two_three := ClosedTriangleGeometrySphDiscs.disjoint_two_three K
     disjoint_two_mirror := ClosedTriangleGeometrySphDiscs.disjoint_two_mirror K
     disjoint_three_mirror := ClosedTriangleGeometrySphDiscs.disjoint_three_mirror K
     discOne_sector := ClosedTriangleGeometrySphDiscs.discOne_sector K
     discTwo_sector := ClosedTriangleGeometrySphDiscs.discTwo_sector K
     discThree_sector := ClosedTriangleGeometrySphDiscs.discThree_sector K
     triangle_sector_one := ClosedTriangleGeometrySphDiscs.triangle_sector_one K
     triangle_sector_two := ClosedTriangleGeometrySphDiscs.triangle_sector_two K
     triangle_sector_three := ClosedTriangleGeometrySphDiscs.triangle_sector_three K
     patchZero := ClosedTriangleGeometrySphPatches.patchZero K
     patchOne := ClosedTriangleGeometrySphPatches.patchOne K
     patchTwo := ClosedTriangleGeometrySphPatches.patchTwo K
     isOpen_patchZero := ClosedTriangleGeometrySphPatches.isOpen_patchZero K
     isOpen_patchOne := ClosedTriangleGeometrySphPatches.isOpen_patchOne K
     isOpen_patchTwo := ClosedTriangleGeometrySphPatches.isOpen_patchTwo K
     patchZero_spec := ClosedTriangleGeometrySphPatches.patchZero_spec K
     patchOne_spec := ClosedTriangleGeometrySphPatches.patchOne_spec K
     patchTwo_spec := ClosedTriangleGeometrySphPatches.patchTwo_spec K
     patchZero_out := ClosedTriangleGeometrySphPatches.patchZero_out K
     patchOne_out := ClosedTriangleGeometrySphPatches.patchOne_out K
     patchTwo_out := ClosedTriangleGeometrySphPatches.patchTwo_out K
     main_ne := ClosedTriangleGeometrySphPatches.main_ne K
     main_slit := ClosedTriangleGeometrySphPatches.main_slit K
     main_conj := ClosedTriangleGeometrySphPatches.main_conj K
     main_mirror := ClosedTriangleGeometrySphPatches.main_mirror K
     main_window_one := ClosedTriangleGeometrySphSectors.main_window_one K
     main_window_two := ClosedTriangleGeometrySphSectors.main_window_two K
     main_window_three := ClosedTriangleGeometrySphSectors.main_window_three K
     rotTwo_vertexOne_real := ClosedTriangleGeometrySphCover.rotTwo_vertexOne_real K
     patchTwo_window := ClosedTriangleGeometrySphPatches.patchTwo_window K
     cover := ClosedTriangleGeometrySphCover.cover K }⟩





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
