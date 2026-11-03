module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Data.Set.Operations

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_rescaled_time_tower
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → ℝ → V) (Q : ℝ) {J K : Set ℝ} (φ : ℝ → ℝ)
    (q : ℕ) (s : ℝ)
    (hφ : HasDerivAt φ Q⁻¹ s)
    (hmap : MapsTo φ J K)
    (hA : ∀ q r, r ∈ K → HasDerivWithinAt (A q) (A (q + 1) r) K r)
    (hs : s ∈ J) :
    HasDerivWithinAt (fun r => (Q * Q⁻¹ ^ q) • A q (φ r))
      ((Q * Q⁻¹ ^ (q + 1)) • A (q + 1) (φ s)) J s := by
  have hd := ((hA q (φ s) (hmap hs)).scomp s
    hφ.hasDerivWithinAt hmap).const_smul (Q * Q⁻¹ ^ q)
  simpa only [HasDerivWithinAt, HasDerivAtFilter, Function.comp_def, Pi.smul_def,
    ← ContinuousLinearMap.toSpanSingleton_smul, smul_smul, pow_succ, mul_assoc] using hd

end DifferentialGeometry.Analysis
