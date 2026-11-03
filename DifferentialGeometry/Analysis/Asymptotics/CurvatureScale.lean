module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_tendsto_atTop_le_and_inv_sq_le {ι : Type*} {l : Filter ι} {L ε : ι → ℝ}
    (hL : Tendsto L l atTop) (hε0 : ∀ i, 0 ≤ ε i) (hε : Tendsto ε l (𝓝 0)) :
    ∃ H : ι → ℝ, Tendsto H l atTop ∧ (∀ i, H i ≤ L i) ∧
      ∀ i, 0 < H i → ε i ≤ (H i ^ 2)⁻¹ := by
  let H : ι → ℝ := fun i => if ε i = 0 then L i else min (L i) (Real.sqrt (ε i))⁻¹
  have hHL : ∀ i, H i ≤ L i := by
    intro i
    dsimp only [H]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  refine ⟨H, ?_, hHL, ?_⟩
  · rw [tendsto_atTop]
    intro b
    set K : ℝ := max b 1
    have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right b 1)
    have hsmall : ∀ᶠ i in l, ε i < (K ^ 2)⁻¹ :=
      hε (gt_mem_nhds (inv_pos.mpr (pow_pos hKpos 2)))
    filter_upwards [tendsto_atTop.mp hL K, hsmall] with i hLi hεi
    refine le_trans (le_max_left b 1) ?_
    change K ≤ H i
    dsimp only [H]
    split_ifs with h0
    · exact hLi
    · refine le_min hLi ?_
      have hεpos : 0 < ε i := lt_of_le_of_ne (hε0 i) (Ne.symm h0)
      have hs : 0 < Real.sqrt (ε i) := Real.sqrt_pos.mpr hεpos
      have hsK : Real.sqrt (ε i) < K⁻¹ := by
        rw [show K⁻¹ = Real.sqrt ((K ^ 2)⁻¹) by
          rw [Real.sqrt_inv, Real.sqrt_sq hKpos.le]]
        exact Real.sqrt_lt_sqrt (hε0 i) hεi
      rw [le_inv_comm₀ hKpos hs]
      exact hsK.le
  · intro i hi
    dsimp only [H] at hi ⊢
    split_ifs with h0
    · rw [h0]
      positivity
    · simp only [h0, ↓reduceIte] at hi
      have hεpos : 0 < ε i := lt_of_le_of_ne (hε0 i) (Ne.symm h0)
      have hs : 0 < Real.sqrt (ε i) := Real.sqrt_pos.mpr hεpos
      have hle : min (L i) (Real.sqrt (ε i))⁻¹ ≤ (Real.sqrt (ε i))⁻¹ := min_le_right _ _
      have hsq : min (L i) (Real.sqrt (ε i))⁻¹ ^ 2 ≤ ((Real.sqrt (ε i))⁻¹) ^ 2 :=
        pow_le_pow_left₀ hi.le hle 2
      have hinv : ((Real.sqrt (ε i))⁻¹) ^ 2 = (ε i)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hε0 i)]
      rw [hinv] at hsq
      calc ε i = ((ε i)⁻¹)⁻¹ := (inv_inv (ε i)).symm
        _ ≤ (min (L i) (Real.sqrt (ε i))⁻¹ ^ 2)⁻¹ := inv_anti₀ (pow_pos hi 2) hsq

end DifferentialGeometry.Analysis
