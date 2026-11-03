module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry

theorem mul_pos_preserves_zero_sublevel_regular {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hpos : ∀ x, 0 < g x) :
    ({x | g x * f x ≤ 0} = {x | f x ≤ 0}) ∧
      ({x | g x * f x = 0} = {x | f x = 0}) ∧
      ∀ x, f x = 0 →
        (mfderiv I 𝓘(ℝ, ℝ) (fun y => g y * f y) x ≠ 0 ↔
          mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) := by
  have hle : {x | g x * f x ≤ 0} = {x | f x ≤ 0} := by
    ext x
    constructor
    · intro h
      change g x * f x ≤ 0 at h
      by_contra hf
      change ¬ f x ≤ 0 at hf
      have hfpos : 0 < f x := lt_of_not_ge hf
      have hprod : 0 < g x * f x := mul_pos (hpos x) hfpos
      linarith
    · intro hf
      exact mul_nonpos_of_nonneg_of_nonpos (hpos x).le hf
  have hzero : {x | g x * f x = 0} = {x | f x = 0} := by
    ext x
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (hpos x).ne',
      fun h => mul_eq_zero_of_right _ h⟩
  refine ⟨hle, hzero, ?_⟩
  intro x hx
  have hdf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hdg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg.mdifferentiableAt (by simp)
  have hmv_iff (h : M → ℝ) :
      mvfderiv I h x ≠ 0 ↔ mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0 := by
    constructor
    · intro hmv hmf
      apply hmv
      ext v
      simp [mvfderiv, hmf]
    · intro hmf hmv
      apply hmf
      ext v
      have hv := congrArg (fun L => L v) hmv
      exact (NormedSpace.fromTangentSpace (h x)).injective (by simpa [mvfderiv] using hv)
  have hmul : mvfderiv I (g * f) x =
      g x • mvfderiv I f x := by
    rw [mvfderiv_mul hdg hdf]
    simp [hx]
  change (mfderiv I 𝓘(ℝ, ℝ) (g * f) x ≠ 0 ↔
    mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
  rw [← hmv_iff (g * f), ← hmv_iff f, hmul]
  constructor
  · intro h hf
    exact h (by rw [hf, smul_zero])
  · intro h h0
    exact h ((smul_eq_zero.mp h0).resolve_left (hpos x).ne')

end DifferentialGeometry
