/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.BranchSignChain
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_arcChartChain_of_imageContract
    (M N : Geometry.SimplicialComplex ℝ E) {n : ℕ} (v : Fin (n + 1) → E)
    (hvertex : ∀ i : Fin (n + 1), ∃ (N₁ : Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
      (φ : E → ℝ × ℝ × ℝ) (a₁ b₁ : ℝ × ℝ × ℝ) (U₀ : Set E) (V₀ : Set (ℝ × ℝ × ℝ))
      (Ψ : E → ℝ × ℝ × ℝ),
      a₁ ≠ b₁ ∧
      (SimplicialComplex.geometricLink N₁ {φ (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ (v i)).2.2} = {a₁, b₁} ∧
      (∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ (v i)}).space, (φ (v i)).2.2 < x.2.2) ∧
      (∃ x ∈ (SimplicialComplex.geometricLink N₁ {φ (v i)}).space, x.2.2 < (φ (v i)).2.2) ∧
      IsOpen U₀ ∧ v i ∈ U₀ ∧ IsPLHomeomorphOn Ψ U₀ V₀ ∧ Ψ (v i) = 0 ∧
      ∀ᶠ y in 𝓝 (v i), (y ∈ M.space → (Ψ y).2.1 = 0) ∧ (y ∈ N.space → (Ψ y).2.2 = 0))
    (τ : Fin n → ZMod 2) :
    ∃ (N₁ : Fin (n + 1) → Geometry.SimplicialComplex ℝ (ℝ × ℝ × ℝ))
      (φ : Fin (n + 1) → E → ℝ × ℝ × ℝ) (a₁ b₁ side : Fin (n + 1) → ℝ × ℝ × ℝ)
      (U : Fin (n + 1) → Set E) (V : Fin (n + 1) → Set (ℝ × ℝ × ℝ))
      (Ψ : Fin (n + 1) → E → ℝ × ℝ × ℝ) (ε : Fin (n + 1) → ZMod 2),
      (∀ i, a₁ i ≠ b₁ i) ∧
      (∀ i, (SimplicialComplex.geometricLink (N₁ i) {φ i (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ i (v i)).2.2} = {a₁ i, b₁ i}) ∧
      (∀ i, side i = if ε i = 0 then a₁ i else b₁ i) ∧
      (∀ i, side i ∈ (SimplicialComplex.geometricLink (N₁ i) {φ i (v i)}).space ∩
          {x : ℝ × ℝ × ℝ | x.2.2 = (φ i (v i)).2.2}) ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, v i ∈ U i) ∧ (∀ i, IsPLHomeomorphOn (Ψ i) (U i) (V i)) ∧
      (∀ i, Ψ i (v i) = 0) ∧
      (∀ i, ∀ᶠ y in 𝓝 (v i), (y ∈ M.space → (Ψ i y).2.1 = 0) ∧
        (y ∈ N.space → (Ψ i y).2.2 = 0)) ∧
      (∀ i : Fin n, ε i.succ = ε i.castSucc + τ i) := by
  choose N₁ φ a₁ b₁ U V Ψ hne hlevel _hpos _hneg hUopen hvU hPL hΨ0 hnear using hvertex
  obtain ⟨ε, hε⟩ := exists_sideChoice_of_chain τ
  refine ⟨N₁, φ, a₁, b₁, fun i => if ε i = 0 then a₁ i else b₁ i, U, V, Ψ, ε, hne, hlevel,
    fun i => rfl, fun i => ?_, hUopen, hvU, hPL, hΨ0, hnear, hε⟩
  rw [hlevel i]
  change (if ε i = 0 then a₁ i else b₁ i) ∈ ({a₁ i, b₁ i} : Set (ℝ × ℝ × ℝ))
  by_cases hεi : ε i = 0
  · rw [ite_eq_left hεi]
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  · rw [ite_eq_right hεi]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))

end DifferentialGeometry.Topology.PiecewiseLinear
