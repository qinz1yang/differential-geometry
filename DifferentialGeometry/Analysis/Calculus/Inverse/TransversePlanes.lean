import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem range_le_of_not_surjective_coprod
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L K : V →L[ℝ] E)
    (hV : Module.finrank ℝ V = 2) (hE : Module.finrank ℝ E = 3)
    (hL : Function.Injective L)
    (h : ¬ Function.Surjective (L.coprod (-K))) :
    LinearMap.range K.toLinearMap ≤ LinearMap.range L.toLinearMap := by
  let S := LinearMap.range (L.coprod (-K)).toLinearMap
  have hLS : LinearMap.range L.toLinearMap ≤ S := by
    rintro v ⟨w, rfl⟩
    exact ⟨(w, 0), by simp⟩
  have hKS : LinearMap.range K.toLinearMap ≤ S := by
    rintro v ⟨w, rfl⟩
    exact ⟨(0, -w), by simp⟩
  have hSne : S ≠ ⊤ := fun htop => h (LinearMap.range_eq_top.mp htop)
  have hSdim : Module.finrank ℝ S < 3 := by
    simpa only [finrank_top, hE] using
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hSne)
  have hLdim : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hL, hV]
  have hSle : Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
    rw [hLdim]
    exact Nat.lt_succ_iff.mp hSdim
  have hEq : LinearMap.range L.toLinearMap = S :=
    Submodule.eq_of_le_of_finrank_eq hLS
      (le_antisymm (Submodule.finrank_mono hLS) hSle)
  exact hKS.trans hEq.ge

end DifferentialGeometry.Analysis
