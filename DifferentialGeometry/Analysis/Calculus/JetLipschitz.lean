module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
open Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {F : (Fin r → E) → ℝ} {U K : Set (Fin r → E)}

theorem exists_lipschitz_jet_of_contDiffOn
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ v ∈ K,
      |F u - F v| ≤ C * ∑ i, ‖u i - v i‖ := by
  have hloc : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨C, t, ht, hC⟩ :=
      (hF.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨C, t, nhdsWithin_le_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hloc
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro u hu v hv
  have h := hC.dist_le_mul u hu v hv
  rw [Real.dist_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine (dist_pi_le_iff ?_).2 fun i => ?_
  · exact Finset.sum_nonneg fun i _ => norm_nonneg _
  · exact (dist_eq_norm (u i) (v i)).trans_le
      (Finset.single_le_sum (f := fun i => ‖u i - v i‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i))

end DifferentialGeometry.Analysis.Calculus
