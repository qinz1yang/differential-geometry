module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Lp.compLpL_injective {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : E →L[ℝ] F} (hL : Function.Injective L) :
    Function.Injective (L.compLpL p μ) := by
  intro f g h
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (p := p) (μ := μ) f,
    L.coeFn_compLpL (p := p) (μ := μ) g] with a hf hg
  apply hL
  calc
    L (f a) = (L.compLpL p μ f) a := hf.symm
    _ = (L.compLpL p μ g) a := congrArg (fun q : Lp F p μ => q a) h
    _ = L (g a) := hg

end MeasureTheory
