module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerComponent
public import DifferentialGeometry.Topology.Manifold.OneManifold.RegularValue
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

universe u

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

open DifferentialGeometry.Topology.Manifold

theorem EdgeBundle.exists_frontier_defining_function_regular {W : CompactCarrier.{u}} (P : EdgeBundle W)
    (e : P.EdgeEnd) :
    ∃ (b : P.Base → ℝ) (U : TopologicalSpace.Opens P.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ b e.1 = 0 ∧
      (∀ c ∈ U, mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b c ≠ 0) ∧
      P.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∀ c ∈ U, (c ∈ e.component.1 ↔ 0 ≤ b c) := by
  obtain ⟨b, U, heU, hb, hb0, hreg, hcU, hcomp⟩ := P.exists_frontier_defining_function e
  obtain ⟨U', heU', hU'U, hreg'⟩ := DifferentialGeometry.Topology.Manifold.exists_nhds_mfderiv_ne_zero heU hb hreg
  refine ⟨b, U', heU', hb.mono hU'U, hb0, hreg', ?_, fun c hc => hcomp c (hU'U hc)⟩
  ext c
  constructor
  · rintro ⟨hc, hcU'⟩
    exact ⟨hcU', ((Set.ext_iff.1 hcU c).1 ⟨hc, hU'U hcU'⟩).2⟩
  · rintro ⟨hcU', hc0⟩
    exact ⟨((Set.ext_iff.1 hcU c).2 ⟨hU'U hcU', hc0⟩).1, hcU'⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
