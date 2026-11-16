module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {T : ℝ}

theorem hasMFDerivAt_add_const_one (t₀ r : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t₀) r (1 : ℝ →L[ℝ] ℝ) := by
  have h' := ((hasDerivAt_id r).add_const t₀).hasFDerivAt.hasMFDerivAt
  have hone : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ 1 := by
    ext
    simp
  rw [hone]
  exact h'

theorem exists_lt_seq_of_lt {t₀ t : ℝ} (ht : t < T) :
    ∃ n : ℕ, t < T - (T - t₀) / ((n : ℝ) + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|T - t₀| / (T - t))
  refine ⟨n, ?_⟩
  have hgap : 0 < T - t := sub_pos.mpr ht
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (T - t₀) / ((n : ℝ) + 2) < T - t := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hgap] at hn
    nlinarith [le_abs_self (T - t₀), abs_nonneg (T - t₀)]
  linarith

end DifferentialGeometry.Analysis
