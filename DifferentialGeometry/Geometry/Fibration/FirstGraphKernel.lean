module

public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.GraphModelBlocks
public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Analysis.InnerProductSpace.BlockNormBounds
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockDerivatives

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Profiles

theorem exists_circleBump_bounds : ∃ P : ℝ, 1 ≤ P ∧
    ∀ v : ℝ², ‖fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v‖ ≤ P ∧
      ‖fderiv ℝ (fderiv ℝ (circleCutoffBump : ℝ² → ℝ)) v‖ ≤ P := by
  have hsm : ContDiff ℝ ∞ (circleCutoffBump : ℝ² → ℝ) := circleCutoffBump.contDiff
  have hcs : HasCompactSupport (circleCutoffBump : ℝ² → ℝ) :=
    circleCutoffBump.hasCompactSupport
  have hD : ContDiff ℝ 1 (fderiv ℝ (circleCutoffBump : ℝ² → ℝ)) :=
    hsm.fderiv_right (by simp)
  have hDD : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (circleCutoffBump : ℝ² → ℝ))) :=
    hD.fderiv_right (by simp)
  obtain ⟨A, hA⟩ := hD.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hcs.fderiv (𝕜 := ℝ)).norm
  obtain ⟨B, hB⟩ := hDD.continuous.norm.bddAbove_range_of_hasCompactSupport
    ((hcs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).norm
  refine ⟨max 1 (max A B), le_max_left _ _, fun v => ⟨?_, ?_⟩⟩
  · exact (hA ⟨v, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB ⟨v, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exists_tcpProfileBound : ∃ P : ℝ, 1 ≤ P ∧ sgpProfileBound ≤ P ∧
    zeroProfileBound ≤ P ∧
    (∀ v : ℝ², ‖fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v‖ ≤ P ∧
      ‖fderiv ℝ (fderiv ℝ (circleCutoffBump : ℝ² → ℝ)) v‖ ≤ P) ∧
    ∀ f ∈ ({edgeCoordinateProfile, edgeHeightProfile, cgpEdgeH, edgeSumProfile} :
      Set (ℝ → ℝ)), (∀ x, ‖fderiv ℝ f x‖ ≤ P) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P := by
  obtain ⟨Pc, hPc, hc⟩ := exists_circleBump_bounds
  obtain ⟨Ph, hPh, hDh, hDDh⟩ := exists_derivative_bounds_of_constant_tails (a := 1 / 5)
    (b := 9) (cgpEdgeH_contDiff.of_le (by simp) : ContDiff ℝ 2 cgpEdgeH)
    (fun x hx => cgpEdgeH_eq_zero_of_le hx) (fun x hx => cgpEdgeH_eq_zero_of_ge hx)
  set P : ℝ := Pc + Ph + edgeProfileDerivativeBound + sgpProfileBound + zeroProfileBound
    with hP
  have hPe := edgeProfileDerivativeBound_ge_one
  have hPs := sgpProfileBound_spec.1
  have hPz := zeroProfileBound_spec.1
  refine ⟨P, by linarith, by linarith, by linarith, fun v => ⟨?_, ?_⟩, ?_⟩
  · exact (hc v).1.trans (by linarith)
  · exact (hc v).2.trans (by linarith)
  intro f hf
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have h := edgeProfiles_derivative_le (f := edgeCoordinateProfile) (by simp)
    exact ⟨fun x => (h.1 x).trans (by linarith), fun x => (h.2 x).trans (by linarith)⟩
  · have h := edgeProfiles_derivative_le (f := edgeHeightProfile) (by simp)
    exact ⟨fun x => (h.1 x).trans (by linarith), fun x => (h.2 x).trans (by linarith)⟩
  · exact ⟨fun x => (hDh x).trans (by linarith), fun x => (hDDh x).trans (by linarith)⟩
  · have h := edgeProfiles_derivative_le (f := edgeSumProfile) (by simp)
    exact ⟨fun x => (h.1 x).trans (by linarith), fun x => (h.2 x).trans (by linarith)⟩

def tcpProfileBound : ℝ := Classical.choose exists_tcpProfileBound

theorem tcpProfileBound_spec : 1 ≤ tcpProfileBound ∧ sgpProfileBound ≤ tcpProfileBound ∧
    zeroProfileBound ≤ tcpProfileBound ∧
    (∀ v : ℝ², ‖fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v‖ ≤ tcpProfileBound ∧
      ‖fderiv ℝ (fderiv ℝ (circleCutoffBump : ℝ² → ℝ)) v‖ ≤ tcpProfileBound) ∧
    ∀ f ∈ ({edgeCoordinateProfile, edgeHeightProfile, cgpEdgeH, edgeSumProfile} :
      Set (ℝ → ℝ)), (∀ x, ‖fderiv ℝ f x‖ ≤ tcpProfileBound) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ tcpProfileBound :=
  Classical.choose_spec exists_tcpProfileBound

end Profiles

end DifferentialGeometry.Geometry.Collapse
