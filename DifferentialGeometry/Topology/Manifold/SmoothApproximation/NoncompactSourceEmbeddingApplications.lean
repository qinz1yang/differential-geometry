module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.PartialDiffeomorphApproximation
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

theorem exists_pointed_smooth_partialDiffeomorph_near_Icc
    (f : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ((2 : ℕ) : ℕ∞ω)) :
    ∃ O : Set ℝ, IsOpen O ∧ Icc (0 : ℝ) 1 ⊆ O ∧ ∃ fs : ℕ → ℝ → ℝ,
      (∀ n, fs n 0 = f 0) ∧ TendstoUniformlyOn fs f atTop O ∧
      ∀ᶠ n in atTop, ∃ d : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
        d.source = O ∧ (d : ℝ → ℝ) = fs n := by
  obtain ⟨O, hO, hCO, -, -, fs, -, hpt, hun, -, hev⟩ :=
    exists_smooth_partialDiffeomorph_seq_near_compact (by norm_num) f.toPartialDiffeomorph
      isCompact_Icc (fun x _ => mem_univ x) (left_mem_Icc.mpr zero_le_one)
  refine ⟨O, hO, hCO, fs, hpt, hun.mono subset_closure, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨d, hd, -, hdf⟩ := hn
  exact ⟨d, hd, hdf⟩

end DifferentialGeometry.Topology.Manifold.SmoothApproximation
