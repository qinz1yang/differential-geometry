module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def wbar : ℝ := 1 / 10000

theorem wbar_pos : 0 < wbar := by unfold wbar; norm_num

theorem wbar_lt_euclideanThreeUnitBallVolume : wbar < euclideanThreeUnitBallVolume := by
  unfold wbar euclideanThreeUnitBallVolume
  nlinarith [Real.pi_gt_three]

theorem collarNumerics {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10000) :
    δ < 1 / 2 ∧ (1 - δ)⁻¹ ≤ 100 / 99 ∧ (24 : ℝ) ≤ 25 / Real.sqrt ((1 - δ)⁻¹) ∧
      (3 / 2 : ℝ) ≤ 2 / Real.sqrt ((1 - δ)⁻¹) ∧ Real.sqrt (1 + δ) < 2 := by
  have hden : 0 < 1 - δ := by linarith
  have hinv : (1 - δ)⁻¹ ≤ (100 : ℝ) / 99 := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith
  have hspos : 0 < Real.sqrt ((1 - δ)⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr hden)
  have hsb : Real.sqrt ((1 - δ)⁻¹) ≤ (25 : ℝ) / 24 :=
    (Real.sqrt_le_left (by norm_num)).mpr (hinv.trans (by norm_num))
  refine ⟨by linarith, hinv, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hspos).mpr
    nlinarith
  · apply (le_div_iff₀ hspos).mpr
    nlinarith
  · have hs := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 + δ) (by linarith : 1 + δ < 4)
    norm_num at hs
    exact hs

theorem wbar_collar_bounds :
    0 < wbar ∧ wbar < euclideanThreeUnitBallVolume ∧
      (1 / 10000 : ℝ) ≤ 1 / 10000 ∧ ((1 / 10000 : ℝ) < 1 / 2 ∧
        (24 : ℝ) ≤ 25 / Real.sqrt ((1 - (1 / 10000 : ℝ))⁻¹)) :=
  ⟨wbar_pos, wbar_lt_euclideanThreeUnitBallVolume, le_rfl,
    (collarNumerics (by norm_num) (le_refl _)).1, (collarNumerics (by norm_num) (le_refl _)).2.2.1⟩

end DifferentialGeometry.RicciFlow.LongTime
