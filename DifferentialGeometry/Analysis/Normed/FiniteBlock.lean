module

public import DifferentialGeometry.Geometry.Collapse.FiniteBlockMap

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Geometry.Collapse

theorem blockRestrict_congr {κ : Type*} {V : κ → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, InnerProductSpace ℝ (V t)]
    (i₁ i₂ : DecidableEq κ) {s₁ s₂ : Finset κ} (hs : s₁ = s₂) (x : BlockSpace V) :
    (letI := i₁; blockRestrict s₁ x) = (letI := i₂; blockRestrict s₂ x) := by
  subst hs
  rw [Subsingleton.elim i₁ i₂]

end DifferentialGeometry.Analysis
