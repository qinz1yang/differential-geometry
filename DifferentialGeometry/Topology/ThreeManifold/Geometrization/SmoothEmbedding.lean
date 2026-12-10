module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem isSmoothEmbedding_comp_diffeomorph {EQ HQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] {W₀ W₁ : CompactCarrier.{u}}
    (s₀ : EQ) (hs₀ : s₀ ≠ 0) (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ)
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {φ : Q → W₀.Carrier} (hφ : IsSmoothEmbedding IQ W₀.model ∞ φ) :
    IsSmoothEmbedding IQ W₁.model ∞ (e ∘ φ) := by
  cases W₀ with
  | mk k₀ M₀ o₀ =>
    cases W₁ with
    | mk k₁ M₁ o₁ =>
      cases k₀ <;> cases k₁
      · exact hφ.diffeomorph_comp e
      · exact hφ.diffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I e
      · exact hφ.diffeomorph_comp_fromHalfSpace e
      · exact hφ.diffeomorph_comp e

theorem isSmoothEmbedding_comp_diffeomorph_of_kind {EQ HQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace HQ Q] {W₀ W₁ : CompactCarrier.{u}}
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (hk : W₀.kind = W₁.kind)
    {φ : Q → W₀.Carrier} (hφ : IsSmoothEmbedding IQ W₀.model ∞ φ) :
    IsSmoothEmbedding IQ W₁.model ∞ (e ∘ φ) := by
  cases W₀
  cases W₁
  dsimp only at hk
  subst hk
  exact hφ.diffeomorph_comp e

theorem isSmoothEmbedding_comp_diffeomorph_of_closed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    {W : CompactCarrier.{0}} (s₀ : E) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I)
    (ψ : X ≃ₘ⟮I3, W.model⟯ W.Carrier) {φ : M → X} (hφ : IsSmoothEmbedding I I3 ∞ φ) :
    IsSmoothEmbedding I W.model ∞ (ψ ∘ φ) := by
  cases W with
  | mk k C o =>
    cases k
    · exact hφ.diffeomorph_comp ψ
    · exact hφ.diffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I ψ

theorem isSmoothEmbedding_torus_comp_diffeomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace E3 X] {W : CompactCarrier.{0}}
    (ψ : X ≃ₘ⟮I3, W.model⟯ W.Carrier) {φ : Torus → X}
    (hφ : IsSmoothEmbedding torusModel I3 ∞ φ) :
    IsSmoothEmbedding torusModel W.model ∞ (ψ ∘ φ) :=
  isSmoothEmbedding_comp_diffeomorph_of_closed
    ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0)
    (by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        v.1 0) h
      simp at h1)
    (fun v => prod_shift_range (fun w => modelWithCornersSelf_shift_range _)) ψ hφ

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
