module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem contractibleSpace_of_mem_iff (φ : ℂ ≃ₜ ℂ) {S S' : Set ℂ} (h : ∀ z, z ∈ S ↔ φ z ∈ S')
    [ContractibleSpace S'] : ContractibleSpace S := by
  have hS : S = φ.symm '' S' := by
    ext z
    rw [h]
    constructor
    · intro hz
      exact ⟨φ z, hz, φ.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [φ.apply_symm_apply]
  subst hS
  exact (φ.symm.image S').symm.contractibleSpace

end DifferentialGeometry.Topology
