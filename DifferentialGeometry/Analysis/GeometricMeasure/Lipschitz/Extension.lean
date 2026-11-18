/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

noncomputable def eLipConst {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (f : α → β) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)

theorem eLipConst_eq_lipschitzConstant
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β}
    (hf : IsLipschitz f) :
    eLipConst f = (lipschitzConstant hf : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · exact iInf₂_le (lipschitzConstant hf) (lipschitzWith_lipschitzConstant hf)
  · unfold eLipConst
    exact le_iInf fun K ↦ le_iInf fun hK ↦ ENNReal.coe_le_coe.mpr
      (lipschitzConstant_le_of_lipschitzWith hK)

theorem exists_lipschitz_extension_eq_eLipConst
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty) (f : A → ℝ)
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    ∃ F : X → ℝ, (∃ K : ℝ≥0, LipschitzWith K F) ∧ eLipConst F = eLipConst f ∧
      ∀ a : A, F a = f a := by
  obtain ⟨F, hFLip, hEq, hconst⟩ := lipschitz_extension_real_optimal hA f hf
  refine ⟨F, hFLip, ?_, hEq⟩
  rw [eLipConst_eq_lipschitzConstant hFLip, eLipConst_eq_lipschitzConstant hf, hconst]

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz
