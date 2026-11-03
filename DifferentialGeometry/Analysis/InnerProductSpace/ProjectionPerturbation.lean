module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

theorem range_eq_of_le_of_bounded_below_of_close_of_close_to_comparison {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : E →L[ℝ] H) [FiniteDimensional ℝ A.range] (B C : F →L[ℝ] H) (N : F → ℝ)
    (V : Submodule ℝ F) {k : ℕ} {μ ε : ℝ}
    (hAfin : Module.finrank ℝ A.range = k) (hV : Module.finrank ℝ V = k)
    (hN : ∀ v ∈ V, v ≠ 0 → 0 < N v) (hC : ∀ v ∈ V, μ * N v ≤ ‖C v‖)
    (hclose : ∀ v ∈ V, ‖B v - C v‖ ≤ ε * N v) (hle : B.range ≤ A.range) (hε : ε < μ) :
    B.range = A.range := by
  have hzero : ∀ v ∈ V, B v = 0 → v = 0 := by
    intro v hv hBv
    by_contra hne
    have hNpos := hN v hv hne
    have hlow := hC v hv
    have hdiff := hclose v hv
    have hCB : ‖C v‖ = ‖B v - C v‖ := by rw [hBv]; simp
    have hleε : μ * N v ≤ ε * N v := by
      rw [hCB] at hlow
      linarith
    have hpos : 0 < (μ - ε) * N v := mul_pos (sub_pos.mpr hε) hNpos
    nlinarith
  have hinj : Function.Injective (B.domRestrict V) := by
    intro x y hxy
    have hsub : (x : F) - (y : F) ∈ V := V.sub_mem x.2 y.2
    have hxy' : B (x : F) = B (y : F) := hxy
    have hBsub : B ((x : F) - (y : F)) = 0 := by
      rw [map_sub, hxy', sub_self]
    have hzero' := hzero ((x : F) - (y : F)) hsub hBsub
    exact Subtype.ext (sub_eq_zero.mp hzero')
  let _ : FiniteDimensional ℝ B.range := Submodule.finiteDimensional_of_le hle
  have hk : k ≤ Module.finrank ℝ B.range := by
    rw [← hV, ← LinearMap.finrank_range_of_inj (f := (B.domRestrict V).toLinearMap)]
    · exact Submodule.finrank_mono (LinearMap.range_domRestrict_le_range B.toLinearMap V)
    · exact hinj
  have hdimle : Module.finrank ℝ B.range ≤ Module.finrank ℝ A.range :=
    Submodule.finrank_mono hle
  have hAle : Module.finrank ℝ A.range ≤ Module.finrank ℝ B.range := by omega
  exact Submodule.eq_of_le_of_finrank_le hle hAle

theorem range_eq_of_le_of_bounded_below_of_close {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : E →L[ℝ] H) [FiniteDimensional ℝ A.range] (B : E →L[ℝ] H) (N : E → ℝ)
    (V : Submodule ℝ E) {k : ℕ} {μ ε : ℝ}
    (hAfin : Module.finrank ℝ A.range = k) (hV : Module.finrank ℝ V = k)
    (hN : ∀ v ∈ V, v ≠ 0 → 0 < N v) (hA : ∀ v ∈ V, μ * N v ≤ ‖A v‖)
    (hclose : ∀ v ∈ V, ‖B v - A v‖ ≤ ε * N v) (hle : B.range ≤ A.range) (hε : ε < μ) :
    B.range = A.range :=
  range_eq_of_le_of_bounded_below_of_close_of_close_to_comparison A B A N V hAfin hV hN hA hclose hle hε

end ContinuousLinearMap
