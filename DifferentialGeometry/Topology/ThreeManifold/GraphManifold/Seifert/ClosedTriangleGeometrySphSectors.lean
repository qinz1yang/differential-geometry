module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphPatches
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Analysis.Complex.CircleRotation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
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

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphSectors








variable (K : SphDatum)

section Germs

theorem mem_apexDisc_one {z : ℂ} (hz : z ∈ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K)) :
    z ∈ K.σ.apexDisc K.σ.vertexOne (K.D.apexRadius 0) := by
  refine ⟨?_, ?_⟩
  · rw [K.σ.eps_of_sph K.hσ]
    have := hz.1
    simpa using this
  · rw [disc_of_sph K.hσ, ← SphLayout.norm_rotOne]
    exact lt_of_lt_of_le hz.2 (ClosedTriangleGeometrySphDiscs.radOne_le_apex K)

theorem mem_apexDisc_two {z : ℂ} (hz : z ∈ discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K)) :
    z ∈ K.σ.apexDisc K.σ.vertexTwo (K.D.apexRadius 1) := by
  refine ⟨?_, ?_⟩
  · rw [K.σ.eps_of_sph K.hσ]
    have := hz.1
    simpa using this
  · rw [disc_of_sph K.hσ, ← SphLayout.norm_rotTwo]
    exact lt_of_lt_of_le hz.2 (ClosedTriangleGeometrySphDiscs.radTwo_le_apex K)

theorem re_f_of_mem_discOne {z : ℂ} (hz : z ∈ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K)) : 1 ≤ (K.D.f z).re := by
  rw [(K.D.f_apexOne z (mem_apexDisc_one K hz)).2]
  have hn : ‖K.σ.rotOne z‖ ≤ 1 / 2 := (le_of_lt hz.2).trans (ClosedTriangleGeometrySphDiscs.radOne_le_half K)
  have hp : ‖K.σ.rotOne z ^ K.σ.p₁ / 2‖ ≤ 1 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_two]
    have h1 : ‖K.σ.rotOne z‖ ^ K.σ.p₁ ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by linarith only [hn])
    linarith only [h1]
  have hb := abs_le.mp ((abs_re_le_norm _).trans hp)
  simp only [div_ofNat_re] at hb
  rw [add_re]
  norm_num
  linarith only [hb.1]

theorem re_f_of_mem_discTwo {z : ℂ} (hz : z ∈ discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K)) : (K.D.f z).re ≤ -1 := by
  rw [(K.D.f_apexTwo z (mem_apexDisc_two K hz)).2]
  have hn : ‖K.σ.rotTwo z‖ ≤ 1 / 2 := (le_of_lt hz.2).trans (ClosedTriangleGeometrySphDiscs.radTwo_le_half K)
  have hp : ‖K.σ.rotTwo z ^ K.σ.p₂ / 2‖ ≤ 1 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_two]
    have h1 : ‖K.σ.rotTwo z‖ ^ K.σ.p₂ ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by linarith only [hn])
    linarith only [h1]
  have hb := abs_le.mp ((abs_re_le_norm _).trans hp)
  simp only [div_ofNat_re] at hb
  rw [add_re]
  norm_num
  linarith only [hb.2]

theorem norm_f_of_mem_discThree {z : ℂ} (hz : z ∈ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K)) (h0 : z ≠ 0) :
    3 ≤ ‖K.D.f z‖ := by
  rw [(K.D.f_outer z (norm_pos_iff.mpr h0) (lt_of_lt_of_le hz (ClosedTriangleGeometrySphDiscs.radThree_le_apex K))).2,
    DifferentialGeometry.Geometry.Euclidean.compactOuterGerm, norm_neg, norm_mul, Complex.norm_real, norm_pow, norm_div,
    Complex.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0), one_pow,
    mul_one]
  have hn : ‖z‖ ^ K.σ.p₃ ≤ 1 :=
    pow_le_one₀ (norm_nonneg _)
      ((le_of_lt hz).trans ((ClosedTriangleGeometrySphDiscs.radThree_le_half K).trans (by norm_num)))
  rw [Real.norm_of_nonneg (by linarith only [hn])]
  linarith only [hn]

end Germs

section Windows

theorem normSq_vertexTwo_pos {z : ℂ} (h : 0 < (1 + conj K.σ.vertexTwo * z).re) :
    0 < normSq (1 + K.σ.vertexTwo * z) := by
  rw [CompactShape.conj_vertexTwo_sph K.σ] at h
  exact normSq_pos.mpr (Complex.ne_zero_of_re_pos h)

theorem im_rotOne_pos {z : ℂ} (hd : 1 + conj K.σ.vertexOne * z ≠ 0)
    (h : 0 < K.σ.wallSide 1 z) : 0 < (K.σ.rotOne z).im := by
  have e := CompactShape.wallSide_one_eq_rotOne_sph K.hσ z
  have hp : 0 < normSq (1 + conj K.σ.vertexOne * z) := normSq_pos.mpr hd
  have ht : 0 < 1 + K.σ.sideTanOne ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg K.σ.sideTanOne)
  by_contra hn
  rw [not_lt] at hn
  have h1 : 0 < K.σ.wallSide 1 z * (1 + K.σ.sideTanOne ^ 2) := mul_pos h ht
  rw [e] at h1
  exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn hp.le))

theorem im_rotTwo_pos {z : ℂ} (hd : 0 < (1 + conj K.σ.vertexTwo * z).re)
    (h : 0 < K.σ.wallSide 2 z) : 0 < (K.σ.rotTwo z).im := by
  have e := CompactShape.wallSide_two_eq_sph K.hσ z
  have hp := normSq_vertexTwo_pos K hd
  by_contra hn
  rw [not_lt] at hn
  have h1 : 0 < (K.σ.rotTwo z).im * normSq (1 + K.σ.vertexTwo * z) := by
    rw [← e]; exact h
  exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn hp.le))

theorem im_rot_rotOne_neg {z : ℂ} (hd1 : 1 + conj K.σ.vertexOne * z ≠ 0)
    (hd2 : 0 < (1 + conj K.σ.vertexTwo * z).re) (h : 0 < K.σ.wallSide 2 z) :
    (exp (-((K.σ.θ₁ : ℂ) * I)) * K.σ.rotOne z).im < 0 := by
  have e := CompactShape.wallSide_two_eq_rotOne_sph K.hσ hd1 (Complex.ne_zero_of_re_pos hd2)
  have h2 := im_rotTwo_pos K hd2 h
  have ht : 0 < 1 + K.σ.sphTOneTwo ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg K.σ.sphTOneTwo)
  have hX : 0 < (exp ((K.σ.θ₁ : ℂ) * I) * conj (K.σ.rotOne z)).im := by
    have hpos : 0 < (exp ((K.σ.θ₁ : ℂ) * I) * conj (K.σ.rotOne z)).im *
        normSq (1 + K.σ.sphTOneTwo * K.σ.rotTwo z) := by
      rw [e]; exact mul_pos ht h2
    by_contra hn
    rw [not_lt] at hn
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn (normSq_nonneg _)))
  rw [Complex.im_exp_neg_ofReal_mul_I_mul]
  exact neg_lt_zero.mpr hX

theorem im_rot_rotTwo_neg {z : ℂ} (hd : 0 < (1 + conj K.σ.vertexTwo * z).re)
    (h : 0 < K.σ.wallSide 0 z) : (exp (-((K.σ.θ₂ : ℂ) * I)) * K.σ.rotTwo z).im < 0 := by
  have e := CompactShape.wallSide_zero_eq_rotTwo_sph K.hσ z
  have hp := normSq_vertexTwo_pos K hd
  have ht : 0 < 1 + K.σ.sideTanTwo ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg K.σ.sideTanTwo)
  have hX : 0 < (exp ((K.σ.θ₂ : ℂ) * I) * conj (K.σ.rotTwo z)).im := by
    have hpos : 0 < (exp ((K.σ.θ₂ : ℂ) * I) * conj (K.σ.rotTwo z)).im *
        normSq (1 + K.σ.vertexTwo * z) := by
      rw [← e]; exact mul_pos h ht
    by_contra hn
    rw [not_lt] at hn
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn hp.le))
  rw [Complex.im_exp_neg_ofReal_mul_I_mul]
  exact neg_lt_zero.mpr hX

theorem im_rot_three_neg {z : ℂ} (h : 0 < K.σ.wallSide 1 z) :
    (exp (-((K.σ.θ₃ : ℂ) * I)) * z).im < 0 := by
  rw [Complex.im_exp_neg_ofReal_mul_I_mul]
  change 0 < (exp ((K.σ.θ₃ : ℂ) * I) * conj z).im at h
  exact neg_lt_zero.mpr h

theorem main_window_one : ∀ z ∈ ClosedTriangleGeometrySphPatches.mainSet K, z ∈ discOneR K (ClosedTriangleGeometrySphDiscs.radOne K) →
    -(K.σ.θ₁ / 2) < arg (K.σ.rotOne z) ∧ arg (K.σ.rotOne z) < 3 * K.σ.θ₁ / 2 := by
  intro z hm hd
  have hnd : ¬ ClosedTriangleGeometrySphDiscs.radOne K < ‖K.σ.rotOne z‖ := not_lt.mpr (le_of_lt hd.2)
  rcases hm with ((h | h) | h) | h
  · have hre := (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K (K.σ.openTriangle_subset h)).2
    obtain ⟨-, a, b⟩ := Complex.arg_mem_of_sides K.σ.θ₁_pos K.σ.θ₁_le (im_rotOne_pos K hd.1 (h.2 1))
      (im_rot_rotOne_neg K hd.1 hre (h.2 2))
    exact ⟨by linarith only [a, K.σ.θ₁_pos], by linarith only [b, K.σ.θ₁_pos]⟩
  · exfalso
    obtain ⟨-, ⟨-, -, -, -, hf, -⟩, -⟩ := h
    have h1 := re_f_of_mem_discOne K hd
    linarith only [h1, hf]
  · obtain ⟨-, ⟨-, -, -, -, -, hw, -⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_wedge h'
      exact ⟨a, by linarith only [b, K.σ.θ₁_pos]⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, hw, -⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_rot_wedge K.σ.θ₁_pos K.σ.θ₁_le h'
      exact ⟨by linarith only [a, K.σ.θ₁_pos], b⟩

theorem main_window_two : ∀ z ∈ ClosedTriangleGeometrySphPatches.mainSet K, z ∈ discTwoR K (ClosedTriangleGeometrySphDiscs.radTwo K) →
    -(K.σ.θ₂ / 2) < arg (K.σ.rotTwo z) ∧ arg (K.σ.rotTwo z) < 3 * K.σ.θ₂ / 2 := by
  intro z hm hd
  have hnd : ¬ ClosedTriangleGeometrySphDiscs.radTwo K < ‖K.σ.rotTwo z‖ := not_lt.mpr (le_of_lt hd.2)
  rcases hm with ((h | h) | h) | h
  · have hre := (ClosedTriangleGeometrySphPatches.re_pos_of_triangle K (K.σ.openTriangle_subset h)).2
    obtain ⟨-, a, b⟩ := Complex.arg_mem_of_sides K.σ.θ₂_pos K.σ.θ₂_le (im_rotTwo_pos K hre (h.2 2))
      (im_rot_rotTwo_neg K hre (h.2 0))
    exact ⟨by linarith only [a, K.σ.θ₂_pos], by linarith only [b, K.σ.θ₂_pos]⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, hw, -⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_rot_wedge K.σ.θ₂_pos K.σ.θ₂_le h'
      exact ⟨by linarith only [a, K.σ.θ₂_pos], b⟩
  · exfalso
    obtain ⟨-, ⟨-, -, -, -, hf, -⟩, -⟩ := h
    have h1 := re_f_of_mem_discTwo K hd
    linarith only [h1, hf]
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, -, hw⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_wedge h'
      exact ⟨a, by linarith only [b, K.σ.θ₂_pos]⟩

theorem main_window_three : ∀ z ∈ ClosedTriangleGeometrySphPatches.mainSet K, z ∈ discThreeR (ClosedTriangleGeometrySphDiscs.radThree K) →
    -(K.σ.θ₃ / 2) < arg z ∧ arg z < 3 * K.σ.θ₃ / 2 := by
  intro z hm hd
  have hnd : ¬ ClosedTriangleGeometrySphDiscs.radThree K < ‖z‖ := not_lt.mpr (le_of_lt hd)
  rcases hm with ((h | h) | h) | h
  · obtain ⟨-, a, b⟩ := Complex.arg_mem_of_sides (w := z) K.σ.θ₃_pos K.σ.θ₃_le (h.2 0)
      (im_rot_three_neg K (h.2 1))
    exact ⟨by linarith only [a, K.σ.θ₃_pos], by linarith only [b, K.σ.θ₃_pos]⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, hw⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_wedge h'
      exact ⟨a, by linarith only [b, K.σ.θ₃_pos]⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, hw⟩, -⟩ := h
    rcases hw with h' | h'
    · exact absurd h' hnd
    · obtain ⟨-, a, b⟩ := ClosedTriangleGeometryFlatSectors.arg_of_rot_wedge K.σ.θ₃_pos K.σ.θ₃_le h'
      exact ⟨by linarith only [a, K.σ.θ₃_pos], b⟩
  · exfalso
    obtain ⟨-, ⟨h0, -, -, -, -, -, hn, -⟩, -⟩ := h
    have hz0 : z ≠ 0 := by
      intro e
      rw [e, CompactShape.wallSide_zero_zero_sph] at h0
      exact lt_irrefl _ h0
    have h3 := norm_f_of_mem_discThree K hd hz0
    rw [normSq_eq_norm_sq] at hn
    nlinarith only [h3, hn, norm_nonneg (K.D.f z)]

end Windows







end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphSectors
