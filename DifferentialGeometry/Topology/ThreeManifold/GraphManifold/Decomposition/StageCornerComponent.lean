module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.Manifold.OneManifold.RegularValue
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

universe u

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

open DifferentialGeometry.Topology.Manifold

theorem EdgeBundle.exists_frontier_defining_function {W : CompactCarrier.{u}} (P : EdgeBundle W)
    (e : P.EdgeEnd) :
    ∃ (b : P.Base → ℝ) (U : TopologicalSpace.Opens P.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ b e.1 = 0 ∧
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      P.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∀ c ∈ U, (c ∈ e.component.1 ↔ 0 ≤ b c) := by
  obtain ⟨U, heU, φ, hφ, hφ0, hreg, hcU⟩ := P.cbase_domain e.1 e.2
  obtain ⟨U', heU', hU'U, hcomp⟩ := exists_nhds_connectedComponentIn_iff_of_regular (C := P.cbase) heU hφ hφ0 hreg
    hcU
  refine ⟨φ, U', heU', hφ.mono hU'U, hφ0, hreg, ?_, hcomp⟩
  ext c
  constructor
  · rintro ⟨hc, hcU'⟩
    exact ⟨hcU', ((Set.ext_iff.1 hcU c).1 ⟨hc, hU'U hcU'⟩).2⟩
  · rintro ⟨hcU', hc0⟩
    exact ⟨((Set.ext_iff.1 hcU c).2 ⟨hU'U hcU', hc0⟩).1, hcU'⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
