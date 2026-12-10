module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface.TwoSided
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [CompactSpace S]

theorem exists_smooth_carrier_two_sided {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {n : ℕ} (hn : 1 ≤ n)
    (Φ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) I (S × ℝ) M n) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ Φ.source) :
    ∃ Ŝ : Set M, ∃ hŜ : IsEmbeddedSlice I d Ŝ, Ŝ ⊆ Φ.target ∧
      let _ := embeddedSliceChartedSpace hŜ
      IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Ŝ ∧ CompactSpace Ŝ ∧
        Nonempty (Diffeomorph 𝓘(ℝ, Fin d → ℝ) IS Ŝ S n) := by
  obtain ⟨Ŝ, hŜ, hc, hsub, hrest⟩ :=
    exists_smooth_hypersurface_two_sided hdim hn Φ hε le_rfl hsrc
  refine ⟨Ŝ, hŜ, fun x hx => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hx
    exact Φ.map_source (hsrc hp)
  intro _
  obtain ⟨β, -⟩ := hrest
  exact ⟨embeddedSlice_isManifold hŜ, isCompact_iff_compactSpace.mp hc, ⟨β⟩⟩

theorem exists_smooth_hypersurface_product [FiniteDimensional ℝ ES] [IsManifold IS ∞ S]
    [T2Space S] {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ŝ : Set (S × ℝ),
      ∃ hŜ : IsEmbeddedSlice (IS.prod 𝓘(ℝ, ℝ)) (Module.finrank ℝ ES) Ŝ,
      IsCompact Ŝ ∧ Ŝ ⊆ univ ×ˢ Ioo (-δ) δ ∧
      let _ := embeddedSliceChartedSpace hŜ
      ∃ β : Diffeomorph 𝓘(ℝ, Fin (Module.finrank ℝ ES) → ℝ) IS Ŝ S n, ∀ x, β x = x.1.1 := by
  let Φ := (Diffeomorph.refl (IS.prod 𝓘(ℝ, ℝ)) (S × ℝ) n).toPartialDiffeomorph
  have hdim : Module.finrank ℝ (ES × ℝ) = Module.finrank ℝ ES + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨Ŝ, hŜ, hc, hsub, hrest⟩ := exists_smooth_hypersurface_two_sided
    (I := IS.prod 𝓘(ℝ, ℝ)) hdim hn Φ hδ le_rfl (subset_univ _)
  refine ⟨Ŝ, hŜ, hc, fun x hx => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hx
    exact hp
  intro _
  obtain ⟨β, hβ, -⟩ := hrest
  exact ⟨β, fun x => hβ x⟩

theorem exists_smooth_hypersurface_sphere_product {δ : ℝ} (hδ : 0 < δ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ∃ Ŝ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ),
      ∃ hŜ : IsEmbeddedSlice ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) Ŝ,
      IsCompact Ŝ ∧ Ŝ ⊆ univ ×ˢ Ioo (-δ) δ ∧
      let _ := embeddedSliceChartedSpace hŜ
      ∃ β : Diffeomorph 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) (𝓡 2) Ŝ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1, ∀ x, β x = x.1.1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact exists_smooth_hypersurface_product le_rfl hδ

end DifferentialGeometry.Topology.Manifold.SmoothApproximation.Hypersurface
