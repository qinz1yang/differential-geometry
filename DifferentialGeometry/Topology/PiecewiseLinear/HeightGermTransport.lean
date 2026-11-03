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
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected

@[expose] public section

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_image_mem_le_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ y ≤ ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_mem_ge_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ (H q) ≤ ℓ y := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_boundary_fiber_iff_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q J : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hboundary : ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' J ↔ y ∈ H '' Q ∧ ℓ y = ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hboundary] with y hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [H.symm_apply_apply] at hy
    have hx' : x ∈ Q ∧ ℓ x = ℓ q := by
      exact hy.mp hx
    exact ⟨⟨x, hx'.1, rfl⟩, by simpa only [hheight] using hx'.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, heq⟩
    simp only [H.symm_apply_apply] at hy
    refine ⟨x, ?_, rfl⟩
    apply hy.mpr
    simpa only [hheight] using And.intro hx heq

end DifferentialGeometry.Topology.PiecewiseLinear
