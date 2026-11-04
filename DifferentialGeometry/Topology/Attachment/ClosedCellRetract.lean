module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Homotopy.DeformationRetract

@[expose] public section

namespace DifferentialGeometry.Topology

open ContinuousMap
open unitInterval
open DifferentialGeometry.Topology.Homotopy

universe u

def closedBallCenter (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : E | ‖x‖ ≤ 1} :=
  ⟨0, by simp⟩

def closedBallRadialStep (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : I) (x : {x : E | ‖x‖ ≤ 1}) : {x : E | ‖x‖ ≤ 1} :=
  ⟨(1 - (t : ℝ)) • (x : E), by
    have ht₀ : 0 ≤ 1 - (t : ℝ) := unitInterval.one_minus_nonneg t
    have hnorm : ‖(1 - (t : ℝ)) • (x : E)‖ = (1 - (t : ℝ)) * ‖(x : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
    change ‖(1 - (t : ℝ)) • (x : E)‖ ≤ 1
    rw [hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.one_minus_le_one t)).trans x.2⟩

@[simp]
theorem closedBallRadialStep_zero (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : {x : E | ‖x‖ ≤ 1}) : closedBallRadialStep E 0 x = x := by
  apply Subtype.ext
  simp [closedBallRadialStep]

@[simp]
theorem closedBallRadialStep_one (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : {x : E | ‖x‖ ≤ 1}) : closedBallRadialStep E 1 x = closedBallCenter E := by
  apply Subtype.ext
  simp [closedBallRadialStep, closedBallCenter]

@[simp]
theorem closedBallRadialStep_center (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : I) : closedBallRadialStep E t (closedBallCenter E) = closedBallCenter E := by
  apply Subtype.ext
  simp [closedBallRadialStep, closedBallCenter]

theorem closedBallRadialStep_norm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : I) (x : {x : E | ‖x‖ ≤ 1}) :
    ‖(closedBallRadialStep E t x : E)‖ = (1 - (t : ℝ)) * ‖(x : E)‖ := by
  simp [closedBallRadialStep, norm_smul, Real.norm_eq_abs, unitInterval.one_minus_nonneg t]

theorem continuous_closedBallRadialStep (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : I × {x : E | ‖x‖ ≤ 1} => closedBallRadialStep E p.1 p.2) := by
  exact Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))
    (by
      intro p
      have ht₀ : 0 ≤ 1 - (p.1 : ℝ) := unitInterval.one_minus_nonneg p.1
      have hnorm : ‖(1 - (p.1 : ℝ)) • (p.2 : E)‖ =
          (1 - (p.1 : ℝ)) * ‖(p.2 : E)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
      simpa using hnorm.trans_le
        ((mul_le_of_le_one_left (norm_nonneg _)
          (unitInterval.one_minus_le_one p.1)).trans p.2.2))

theorem continuous_closedBallRadialStep_left (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : I) : Continuous (closedBallRadialStep E t) :=
  (continuous_closedBallRadialStep E).comp (continuous_const.prodMk continuous_id)

def closedBallStrongDeformationRetract (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    StrongDeformationRetract ({closedBallCenter E} : Set {x : E | ‖x‖ ≤ 1}) where
  retraction := ⟨fun _ => ⟨closedBallCenter E, by simp⟩, continuous_const⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap :=
        ⟨fun p : I × {x : E | ‖x‖ ≤ 1} => closedBallRadialStep E p.1 p.2,
          continuous_closedBallRadialStep E⟩
      map_zero_left := by
        intro x
        simp
      map_one_left := by
        intro x
        simp
    }
    prop' := by
      intro t x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      simp
  }

@[simp]
theorem closedBallStrongDeformationRetract_retraction_apply (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : {x : E | ‖x‖ ≤ 1}) :
    ((closedBallStrongDeformationRetract E).retraction x : {x : E | ‖x‖ ≤ 1}) =
      closedBallCenter E := by
  rfl

@[simp]
theorem closedBallStrongDeformationRetract_homotopy_apply (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : I) (x : {x : E | ‖x‖ ≤ 1}) :
    (closedBallStrongDeformationRetract E).homotopy (t, x) = closedBallRadialStep E t x := by
  rfl

end DifferentialGeometry.Topology
