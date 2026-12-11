/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Schauder

def isHolderCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (α : ℝ) (u : E → F) (W : Set E) : Prop :=
  ContDiffOn ℝ j u W ∧
    (∃ B : ℝ, ∀ i ≤ j, ∀ x ∈ W, ‖iteratedFDeriv ℝ i u x‖ ≤ B) ∧
    ∃ K : ℝ, ∀ x ∈ W, ∀ y ∈ W,
      ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖ ≤ K * ‖x - y‖ ^ α

def isLocallyHolderCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (α : ℝ) (u : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ j u U ∧
    ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖ ≤ C * ‖x - y‖ ^ α

end DifferentialGeometry.Analysis.Schauder
