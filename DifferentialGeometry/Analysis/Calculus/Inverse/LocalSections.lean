module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Set.Function

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_inverse_of_local_sections {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z O : Set H) (hO : IsOpen O) (κ : H → E)
    (D : Set E) (hD : IsOpen D) (hbij : BijOn κ (Z ∩ O) D)
    (hloc : ∀ w ∈ Z ∩ O, ∃ U : Set E, IsOpen U ∧ κ w ∈ U ∧ ∃ γ : E → H, ContDiffOn ℝ ∞ γ U ∧
      (∀ b ∈ U, γ b ∈ Z ∧ κ (γ b) = b) ∧ γ (κ w) = w) :
    ∃ φ : E → H, ContDiffOn ℝ ∞ φ D ∧ InvOn φ κ (Z ∩ O) D ∧ MapsTo φ D (Z ∩ O) := by
  set φ : E → H := invFunOn κ (Z ∩ O) with hφ
  have hinv : InvOn φ κ (Z ∩ O) D := hbij.invOn_invFunOn
  have hmaps : MapsTo φ D (Z ∩ O) := fun b hb => invFunOn_mem (hbij.surjOn hb)
  refine ⟨φ, fun b hb => ?_, hinv, hmaps⟩
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨U, hU, hbU, γ, hγ, hγZ, hγw⟩ := hloc (φ b) (hmaps hb)
  rw [hinv.2 hb] at hbU hγw
  have hγb : ContDiffAt ℝ ∞ γ b := hγ.contDiffAt (hU.mem_nhds hbU)
  have hγO : ∀ᶠ b' in 𝓝 b, γ b' ∈ O :=
    hγb.continuousAt.preimage_mem_nhds (hO.mem_nhds (hγw ▸ (hmaps hb).2))
  have heq : φ =ᶠ[𝓝 b] γ := by
    filter_upwards [hU.mem_nhds hbU, hD.mem_nhds hb, hγO] with b' hb'U hb'D hb'O
    have h1 : γ b' ∈ Z ∩ O := ⟨(hγZ b' hb'U).1, hb'O⟩
    exact hbij.injOn (hmaps hb'D) h1 ((hinv.2 hb'D).trans (hγZ b' hb'U).2.symm)
  exact hγb.congr_of_eventuallyEq heq

end DifferentialGeometry.Analysis
