module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Homotopy.DeformationRetract
public import DifferentialGeometry.Topology.Attachment.ClosedCellRetract

@[expose] public section

namespace DifferentialGeometry.Topology.Homotopy

open ContinuousMap
open unitInterval

theorem one_minus_norm_mem_Ico {n : ℕ} {x : ClosedCell n}
    (hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · have hle : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := x.2
    linarith
  · have hlt : 0 < ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hx
    linarith

def radialStep (n : ℕ) (t : I) (x : ClosedCell n) : ClosedCell n :=
  ⟨(1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin n)), by
    have ht₀ : 0 ≤ 1 - (t : ℝ) := unitInterval.one_minus_nonneg t
    have hnorm : ‖(1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin n))‖ =
        (1 - (t : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.one_minus_le_one t)).trans x.2⟩

@[simp]
theorem radialStep_zero (n : ℕ) (x : ClosedCell n) : radialStep n 0 x = x :=
  DifferentialGeometry.Topology.closedBallRadialStep_zero (EuclideanSpace ℝ (Fin n)) x

@[simp]
theorem radialStep_one (n : ℕ) (x : ClosedCell n) : radialStep n 1 x = closedCellCenter n := by
  change DifferentialGeometry.Topology.closedBallRadialStep (EuclideanSpace ℝ (Fin n)) 1 x =
    DifferentialGeometry.Topology.closedBallCenter (EuclideanSpace ℝ (Fin n))
  exact DifferentialGeometry.Topology.closedBallRadialStep_one
    (EuclideanSpace ℝ (Fin n)) x

@[simp]
theorem radialStep_center (n : ℕ) (t : I) :
    radialStep n t (closedCellCenter n) = closedCellCenter n := by
  change DifferentialGeometry.Topology.closedBallRadialStep (EuclideanSpace ℝ (Fin n)) t
      (DifferentialGeometry.Topology.closedBallCenter (EuclideanSpace ℝ (Fin n))) =
    DifferentialGeometry.Topology.closedBallCenter (EuclideanSpace ℝ (Fin n))
  exact DifferentialGeometry.Topology.closedBallRadialStep_center
    (EuclideanSpace ℝ (Fin n)) t

theorem radialStep_norm (n : ℕ) (t : I) (x : ClosedCell n) :
    ‖(radialStep n t x : EuclideanSpace ℝ (Fin n))‖ =
      (1 - (t : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
  change ‖(DifferentialGeometry.Topology.closedBallRadialStep
    (EuclideanSpace ℝ (Fin n)) t x : EuclideanSpace ℝ (Fin n))‖ =
      (1 - (t : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin n))‖
  exact DifferentialGeometry.Topology.closedBallRadialStep_norm
    (EuclideanSpace ℝ (Fin n)) t x

noncomputable def boundaryNormalize {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    CellBoundary n :=
  ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

@[simp]
theorem norm_boundaryNormalize {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ‖(boundaryNormalize x hx : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [boundaryNormalize]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem smul_boundaryNormalize {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ‖x‖ • (boundaryNormalize x hx : EuclideanSpace ℝ (Fin n)) = x := by
  rw [boundaryNormalize]
  rw [smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  simp

theorem continuous_radialStep (n : ℕ) :
    Continuous (fun p : I × ClosedCell n => radialStep n p.1 p.2) :=
  DifferentialGeometry.Topology.continuous_closedBallRadialStep
    (EuclideanSpace ℝ (Fin n))

theorem continuous_radialStep_left (n : ℕ) (t : I) : Continuous (radialStep n t) :=
  (continuous_radialStep n).comp (continuous_const.prodMk continuous_id)

def closedCellRetract (n : ℕ) : StrongDeformationRetract ({closedCellCenter n} : Set (ClosedCell n)) where
  retraction := ⟨fun _ => ⟨closedCellCenter n, rfl⟩, continuous_const⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨fun p : I × ClosedCell n => radialStep n p.1 p.2, continuous_radialStep n⟩
      map_zero_left := by
        intro x
        simp
      map_one_left := by
        intro x
        simp
    }
    prop' := by
      intro t x hx
      simp at hx
      simp [hx]
  }

@[simp]
theorem closedCellRetract_retraction_apply (n : ℕ) (x : ClosedCell n) :
    ((closedCellRetract n).retraction x : ClosedCell n) = closedCellCenter n := by
  rfl

@[simp]
theorem closedCellRetract_homotopy_apply (n : ℕ) (t : I) (x : ClosedCell n) :
    (closedCellRetract n).homotopy (t, x) = radialStep n t x := by
  rfl

end DifferentialGeometry.Topology.Homotopy
