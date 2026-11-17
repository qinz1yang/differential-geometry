module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.AdjustedScale
public import DifferentialGeometry.Analysis.Calculus.WeightedBlendBounds
public import DifferentialGeometry.Topology.Maps.CompactRelativeRemoval
public import DifferentialGeometry.Analysis.LinearAlgebra.RankTwoSurjective
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Topology.Manifold.OneManifold.Embedding
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference
public import DifferentialGeometry.Topology.Maps.ProperRestriction
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.Combinatorics.DegreeTwoMultigraph
public import DifferentialGeometry.Topology.Compactness.FiniteWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

theorem continuous_circle_coe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val

theorem edgeHeight_value_of_adjustedScale {ρ s A P R c₃ κ Δ : ℝ} (hR : 0 < R)
    (hρR : 99 / 100 < ρ / R) (hs : |s - ρ| ≤ κ * ρ) (hA : |A - P| < c₃ * ρ) (ht0 : 0 ≤ P / ρ)
    (ht : P / ρ < 5 * Δ) (hΔ : 1 ≤ Δ) (hκ : 0 ≤ κ) (hϑ : κ * Δ < 1 / 1000000) :
    |A / s - P / ρ| < 2 * c₃ + 10 * (κ * Δ) := by
  have hρ : 0 < ρ := by
    have h := (lt_div_iff₀ hR).mp hρR
    first | linarith only [h, hR]
  have hS : |s / R - ρ / R| ≤ κ * (ρ / R) := by
    rw [← sub_div, abs_div, abs_of_pos hR, mul_div_assoc']
    exact div_le_div_of_nonneg_right hs hR.le
  have hB : |A / R - P / R| < c₃ * (ρ / R) := by
    rw [← sub_div, abs_div, abs_of_pos hR, mul_div_assoc']
    exact div_lt_div_of_pos_right hA hR
  have hq : P / R / (ρ / R) = P / ρ := by
    first | exact div_div_div_cancel_right₀ (a := P) (b := R) (c := ρ) hR.ne' | field_simp
  have hT : A / R / (s / R) = A / s := by
    rcases eq_or_ne s 0 with h0 | h0
    · simp only [h0, zero_div, div_zero]
    · first | exact div_div_div_cancel_right₀ (a := A) (b := R) (c := s) hR.ne' | field_simp
  have h := edgeHeight_quotient_value_lt (p := P / R) (B := A / R) hρR hS hB (by rwa [hq])
    (by rwa [hq]) hΔ hκ hϑ
  rwa [hq, hT] at h

theorem adjustedScale_slow_const {ε : ℝ} (hε : |ε| ≤ 1) (x : ℝ) :
    |(1 - 1 / 2) * 1 + 1 / 2 * (1 + ε) - 1| ≤ 1 * 1 * 1 ∧
      ‖fderiv ℝ (fun _ : ℝ => (1 - 1 / 2) * (1 : ℝ) + 1 / 2 * (1 + ε)) x‖ ≤ (1 + 0 + 1 * 0) * 1 := by
  have h := Analysis.Calculus.adjustedScale_slow (ρ := fun _ : ℝ => (1 : ℝ)) (z := fun _ => 1 + ε)
    (χ := fun _ => 1 / 2) (Λ := 1) (K₁ := 1) (K₂ := 0) (K₃ := 0)
    (by first | exact zero_le_one)
    (by first | (rw [mul_zero, add_zero]))
    (fun _ => differentiableAt_const _) (fun _ => one_pos)
    (fun _ => by first | (rw [fderiv_const_apply, norm_zero]; exact zero_le_one))
    (fun _ => by norm_num)
    (fun _ _ => ⟨differentiableAt_const _, differentiableAt_const _,
      by first | (rw [add_sub_cancel_left, mul_one, mul_one]; exact hε),
      by first | (rw [fderiv_const_apply, norm_zero, zero_mul]),
      by first | (rw [fderiv_const_apply, norm_zero, zero_div])⟩) x
  exact ⟨h.2.1, h.2.2⟩

theorem circleHeight_upper_isProperMap :
    IsProperMap (fun x : ↥((fun z : Circle => (z : ℂ).re) ⁻¹' Ioo (-1 : ℝ) 1 ∩
        {z : Circle | 0 ≤ (z : ℂ).im}) => (⟨(x.1 : ℂ).re, x.2.1⟩ : Ioo (-1 : ℝ) 1)) :=
  Topology.isProperMap_restrictPreimage_inter_isClosed (M := Circle)
    (f := fun z : Circle => (z : ℂ).re) (B := Ioo (-1 : ℝ) 1)
    (V := {z : Circle | 0 ≤ (z : ℂ).im})
    (Complex.continuous_re.comp continuous_circle_coe)
    (isClosed_le continuous_const (Complex.continuous_im.comp continuous_circle_coe))

theorem circle_surjective_of_injective {c : Circle → Circle} (hc : Continuous c)
    (hinj : Function.Injective c) : Function.Surjective c := by
  have hrange := DifferentialGeometry.Topology.Manifold.OneManifold.range_eq_of_range_subset_of_isEmbedding (F := EuclideanSpace ℝ (Fin 1))
    (d := (id : Circle → Circle)) hc hinj Topology.IsEmbedding.id
    (by first | (intro x _; exact ⟨x, rfl⟩))
  rw [range_id] at hrange
  exact range_eq_univ.mp hrange

theorem circle_axis_points_isCompact :
    IsCompact {z : Circle | (z : ℂ).re = 0 ∧ |(z : ℂ).im| < 2} := by
  apply DifferentialGeometry.Topology.isCompact_of_finite_strict_witness (M := Circle) (ι := Unit) isClosed_univ (subset_univ _)
    (fun _ (z : Circle) => (z : ℂ).re) (fun _ (z : Circle) => (z : ℂ).im)
    (fun _ => Complex.continuous_re.comp continuous_circle_coe)
    (fun _ => Complex.continuous_im.comp continuous_circle_coe) (fun _ => 0) (fun _ => 2)
  · rintro z ⟨h1, h2⟩
    exact ⟨(), h1, h2⟩
  · intro z _ _ h1 _
    refine ⟨h1, ?_⟩
    have hz := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hz
    first | linarith only [hz]

theorem corner_pair_plane_bijective :
    Function.Bijective fun w : ℝ × ℝ => ((2 : ℝ) * w.1, w.2) :=
  Analysis.LinearAlgebra.corner_base_pair_bijective (V := ℝ × ℝ) (W := ℝ × ℝ) (by simp)
    (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (fun y => ⟨y, rfl⟩)
    two_ne_zero

end DifferentialGeometry.Geometry.Collapse.EdgeDisk

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loop_cycle_decomposition :
    ∃ (C : Type) (n : C → ℕ), Finite C ∧ (∀ c, 0 < n c) ∧
      ∃ (vtx : (Σ c, Fin (n c)) ≃ Unit) (edg : (Σ c, Fin (n c)) ≃ Unit),
        ∀ c k, s((fun _ : Unit => ()) (edg ⟨c, k⟩), (fun _ : Unit => ()) (edg ⟨c, k⟩)) =
          s(vtx ⟨c, k⟩, vtx ⟨c, finRotate (n c) k⟩) :=
  Combinatorics.exists_cycle_decomposition_of_degree_two (fun _ : Unit => ()) (fun _ : Unit => ()) (by decide)

theorem parallel_pair_cycle_decomposition :
    ∃ (C : Type) (n : C → ℕ), Finite C ∧ (∀ c, 0 < n c) ∧
      ∃ (vtx : (Σ c, Fin (n c)) ≃ Bool) (edg : (Σ c, Fin (n c)) ≃ Bool),
        ∀ c k, s((fun _ : Bool => false) (edg ⟨c, k⟩), (fun _ : Bool => true) (edg ⟨c, k⟩)) =
          s(vtx ⟨c, k⟩, vtx ⟨c, finRotate (n c) k⟩) :=
  Combinatorics.exists_cycle_decomposition_of_degree_two (fun _ : Bool => false) (fun _ : Bool => true)
    (by decide)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
