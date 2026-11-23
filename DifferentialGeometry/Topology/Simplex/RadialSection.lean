module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Simplex.BoundaryRetraction

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {I : Type*} [Fintype I] [Nonempty I]

private def radialSectionMidpoint (b : boundary I) : coordinateSet ℝ I :=
  ⟨(1 / 2 : ℝ) • b.val.val + (1 / 2 : ℝ) • (coordinateBarycenter : coordinateSet ℝ I).val,
    (convex_coordinateSet ℝ I) b.val.property coordinateBarycenter.property
      (by norm_num) (by norm_num) (by norm_num)⟩

private theorem radialSectionMidpoint_apply (b : boundary I) (i : I) :
    (radialSectionMidpoint b).val i = (b.val.val i + (Fintype.card I : ℝ)⁻¹) / 2 := by
  simp [radialSectionMidpoint, coordinateBarycenter_apply, div_eq_mul_inv]
  ring

private theorem minimumCoordinate_radialSectionMidpoint (b : boundary I) :
    minimumCoordinate (radialSectionMidpoint b) = (2 * (Fintype.card I : ℝ))⁻¹ := by
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  apply le_antisymm
  · obtain ⟨i, hi⟩ := b.property
    calc
      minimumCoordinate (radialSectionMidpoint b) ≤ (radialSectionMidpoint b).val i :=
        minimumCoordinate_le _ _
      _ = (Fintype.card I : ℝ)⁻¹ / 2 := by
        rw [radialSectionMidpoint_apply, hi, zero_add]
      _ = (2 * (Fintype.card I : ℝ))⁻¹ := by
        field_simp [ne_of_gt hN]
  · obtain ⟨i, hi⟩ := exists_minimumCoordinate (radialSectionMidpoint b)
    rw [hi, radialSectionMidpoint_apply]
    have hb : 0 ≤ b.val.val i := b.val.property.1 i
    have hc : 0 < (Fintype.card I : ℝ)⁻¹ := inv_pos.mpr hN
    rw [show (2 * (Fintype.card I : ℝ))⁻¹ = (Fintype.card I : ℝ)⁻¹ / 2 by
      field_simp [ne_of_gt hN]]
    linarith

private theorem radialSectionMidpoint_ne (b : boundary I) :
    radialSectionMidpoint b ≠ coordinateBarycenter := by
  obtain ⟨i, hi⟩ := b.property
  intro he
  have h := congrArg (fun x : coordinateSet ℝ I => x.val i) he
  rw [radialSectionMidpoint_apply, coordinateBarycenter_apply, hi, zero_add] at h
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  field_simp [ne_of_gt hN] at h
  norm_num at h

private noncomputable def radialSectionPoint (b : boundary I) :
    {x : punctured I | ∀ i, 0 < x.val.val i} :=
  ⟨⟨radialSectionMidpoint b, radialSectionMidpoint_ne b⟩, by
    intro i
    rw [radialSectionMidpoint_apply]
    have hb : 0 ≤ b.val.val i := b.val.property.1 i
    have hc : 0 < (Fintype.card I : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    positivity⟩

private noncomputable def radialSectionMap :
    C(boundary I, {x : punctured I | ∀ i, 0 < x.val.val i}) :=
  ⟨radialSectionPoint, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun b : boundary I => (radialSectionMidpoint b).val i)
    have h : Continuous (fun b : boundary I => b.val.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc : Continuous (fun _ : boundary I => (Fintype.card I : ℝ)⁻¹) := continuous_const
    simpa only [radialSectionMidpoint_apply, Pi.add_apply] using
      (h.add hc).div_const (2 : ℝ)⟩

private theorem radialRetraction_radialSectionPoint (b : boundary I) :
    radialRetraction (radialSectionPoint b).val = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change ((radialSectionMidpoint b).val i - minimumCoordinate (radialSectionMidpoint b)) /
      (1 - (Fintype.card I : ℝ) * minimumCoordinate (radialSectionMidpoint b)) = b.val.val i
  rw [minimumCoordinate_radialSectionMidpoint, radialSectionMidpoint_apply]
  have hN : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp [hN]
  ring

theorem exists_openSimplex_radialSection (n : ℕ) :
    ∃ s : C(boundary (Fin (n + 1)), {x : punctured (Fin (n + 1)) | ∀ i, 0 < x.val.val i}),
      ∀ b, radialRetraction (s b).val = b := by
  exact ⟨radialSectionMap, radialRetraction_radialSectionPoint⟩

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Simplex

theorem exists_open_simplex_radial_section :
    ∃ s : C(boundary (Fin 3), {x : punctured (Fin 3) | ∀ i, 0 < x.val.val i}),
      ∀ b, radialRetraction (s b).val = b := by
  simpa using exists_openSimplex_radialSection 2

end DifferentialGeometry.Topology.PiecewiseLinear
