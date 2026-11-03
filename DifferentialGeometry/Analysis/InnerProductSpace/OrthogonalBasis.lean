module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_perp_basis (u : E) (v : Fin (Module.finrank ℝ E - 1) → E)
    (hu : u ≠ 0) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, inner ℝ u (v i) = 0) :
    ∃ B : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ E,
      B none = u ∧ ∀ i, B (some i) = v i := by
  classical
  let φ : E →ₗ[ℝ] ℝ := innerₗ E u
  have hVker : Set.range v ⊆ LinearMap.ker φ := by
    rintro y ⟨i, rfl⟩
    exact hperp i
  have hZspan : u ∉ Submodule.span ℝ (Set.range v) := by
    intro hmem
    have hker : u ∈ LinearMap.ker φ := (Submodule.span_le.2 hVker) hmem
    change inner ℝ u u = 0 at hker
    exact hu (inner_self_eq_zero.mp hker)
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨u, hu⟩
  have hWLI : LinearIndependent ℝ
      (fun o : Option (Fin (Module.finrank ℝ E - 1)) =>
        Option.casesOn' o u v) := hv.option hZspan
  have hcardW : Fintype.card (Option (Fin (Module.finrank ℝ E - 1))) =
      Module.finrank ℝ E := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact Nat.sub_add_cancel hdim
  let B : Module.Basis (Option (Fin (Module.finrank ℝ E - 1))) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hWLI hcardW
  have hB : ∀ o, B o = Option.casesOn' o u v :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hWLI hcardW)
  exact ⟨B, hB none, fun i => hB (some i)⟩

end DifferentialGeometry.Analysis.InnerProductSpace

end
