module

public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem trace_lt_finrank_of_bilinear_norm_lt_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] (B : V →L[ℝ] V)
    (hsa : ∀ v w, inner ℝ (B v) w = inner ℝ v (B w))
    (hB : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (B v) w| < 1) :
    LinearMap.trace ℝ V B < (Module.finrank ℝ V : ℝ) := by
  classical
  have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos_iff.mpr inferInstance
  let b := stdOrthonormalBasis ℝ V
  have htrace : LinearMap.trace ℝ V B = ∑ i, inner ℝ (B (b i)) (b i) := by
    rw [LinearMap.trace_eq_sum_inner (B : V →ₗ[ℝ] V) b]
    exact Finset.sum_congr rfl (fun i _ => (hsa (b i) (b i)).symm)
  have hlt : ∀ i : Fin (Module.finrank ℝ V), |inner ℝ (B (b i)) (b i)| < 1 := by
    intro i
    have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
    exact hB (b i) (b i) (le_of_eq h1) (le_of_eq h1)
  rw [htrace]
  calc ∑ i, inner ℝ (B (b i)) (b i)
      ≤ ∑ i, |inner ℝ (B (b i)) (b i)| := Finset.sum_le_sum (fun i _ => le_abs_self _)
    _ < ∑ _i : Fin (Module.finrank ℝ V), (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i)) ?_
        exact ⟨⟨0, hpos⟩, Finset.mem_univ _, hlt ⟨0, hpos⟩⟩
    _ = (Module.finrank ℝ V : ℝ) := by simp

end Spectral
end Analysis
end DifferentialGeometry
