module

public import DifferentialGeometry.Topology.Ehresmann.LoopCircleSubmersion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.SlimBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopExitsOfDiffeo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle
public import DifferentialGeometry.Topology.Manifold.Submersion.CircleFiber

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.slim_loop_circle
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (D : SmoothCompactOneDomain C.slimBs) (j : Fin D.l) :
    IsOpen (C.slimMap ⁻¹' range (D.loop j)) ∧
      IsCompact (C.slimMap ⁻¹' range (D.loop j)) ∧
      ∃ p : X → Circle,
        ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ p (C.slimMap ⁻¹' range (D.loop j)) ∧
        (∀ x ∈ C.slimMap ⁻¹' range (D.loop j),
          Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) p x)) ∧
        (∀ x ∈ C.slimMap ⁻¹' range (D.loop j), ∀ t : ℝ,
          p x = Circle.exp (2 * Real.pi * t) ↔ C.slimMap x = D.loop j t) ∧
        ((∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            (D.loop j 0),
          range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D.loop j) ∧ p x = 1}) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
            (D.loop j 0),
          range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D.loop j) ∧ p x = 1})) := by
  obtain ⟨hOo, hOc, p, hp, hsub, hiff⟩ := exists_loop_circle_submersion
    (P := C.slimSubmersion) (D.loop_smooth j) (D.loop_periodic j) (D.loop_injOn j)
    (D.loop_deriv j) (D.loop_relOpen j)
  have hw : D.loop j 0 ∈ C.slimBs :=
    D.subset_base (by
      rw [D.carrier_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, mem_range_self 0⟩))
  have hfib : ∀ {F₀range : Set X}, F₀range = C.slimMap ⁻¹' {D.loop j 0} →
      F₀range = {x | x ∈ C.slimMap ⁻¹' range (D.loop j) ∧ p x = 1} := by
    intro F₀range h
    rw [h]
    ext x
    constructor
    · intro hx
      have hxO : x ∈ C.slimMap ⁻¹' range (D.loop j) := ⟨0, hx.symm⟩
      refine ⟨hxO, ?_⟩
      have := (hiff x hxO 0).mpr hx
      simpa using this
    · rintro ⟨hxO, hx1⟩
      refine (hiff x hxO 0).mp ?_
      simpa using hx1
  refine ⟨hOo, hOc, p, hp, hsub, hiff, ?_⟩
  rcases C.standard_whole_fibre hK hw with h | h
  · obtain ⟨F₀⟩ := h
    exact Or.inl ⟨F₀, hfib F₀.range_eq⟩
  · obtain ⟨F₀⟩ := h
    exact Or.inr ⟨F₀, hfib F₀.range_eq⟩

end Final

end StageChainWithAdjustmentBound

section Consumer

theorem slim_loop_circle {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      ∀ j : Fin D₃.l, IsOpen (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        IsCompact (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        ∃ p : X → Circle,
          ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ p (C.slimMap ⁻¹' range (D₃.loop j)) ∧
          ∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j),
            Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) p x) := by
  obtain ⟨K₃, D₃, hD, -⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  refine ⟨K₃, D₃, hD, fun j => ?_⟩
  obtain ⟨hOo, hOc, p, hp, hsub, -⟩ := C.slim_loop_circle hK D₃ j
  exact ⟨hOo, hOc, p, hp, hsub⟩

end Consumer

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration


section SlimLoopExitCoordinates
set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.exists_slimLoopExitWithCoordinates
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W}
    {Cu : CuspCores W E} (D : SmoothCompactOneDomain C.slimBs) (j : Fin D.l) :
    ∃ x : SlimPieceExit Z Cu, range x.piece.map = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
      ((∃ l : SphereLoopExit W, x = .sphereLoop l ∧
          l.region.O = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
          ∀ y ∈ l.region.O, ∀ t : ℝ,
            l.p y = Circle.exp (2 * Real.pi * t) ↔ C.slimMap (φ.symm y) = D.loop j t) ∨
        (∃ l : TorusLoopExit W, x = .torusLoop l ∧
          l.region.O = φ '' (C.slimMap ⁻¹' range (D.loop j)) ∧
          ∀ y ∈ l.region.O, ∀ t : ℝ,
            l.p y = Circle.exp (2 * Real.pi * t) ↔ C.slimMap (φ.symm y) = D.loop j t)) := by
  obtain ⟨hOo, hOc, p, hp, hsub, hrel, hF⟩ := C.slim_loop_circle hK D j
  have hrelW : ∀ y ∈ φ '' (C.slimMap ⁻¹' range (D.loop j)), ∀ t : ℝ,
      p (φ.symm y) = Circle.exp (2 * Real.pi * t) ↔
        C.slimMap (φ.symm y) = D.loop j t := by
    rintro y ⟨x, hx, rfl⟩ t
    simpa only [φ.symm_apply_apply] using hrel x hx t
  rcases hF with ⟨F₀, hr⟩ | ⟨F₀, hr⟩
  · have hconn := DifferentialGeometry.Topology.Manifold.isPreconnected_of_circle_submersion hOo hOc hp hsub (by
      rw [← hr]
      exact isPreconnected_range F₀.isSmoothEmbedding.contMDiff.continuous)
    let l : SphereLoopExit W := SphereLoopExit.ofDiffeo φ hW hOo hOc hconn hp hsub
      F₀.isSmoothEmbedding hr
    exact ⟨.sphereLoop l, range_sphereLoopPiece l, Or.inl ⟨l, rfl, rfl, hrelW⟩⟩
  · have hconn := DifferentialGeometry.Topology.Manifold.isPreconnected_of_circle_submersion hOo hOc hp hsub (by
      rw [← hr]
      exact isPreconnected_range F₀.isSmoothEmbedding.contMDiff.continuous)
    let l : TorusLoopExit W := TorusLoopExit.ofDiffeo φ hW hOo hOc hconn hp hsub
      F₀.isSmoothEmbedding hr
    exact ⟨.torusLoop l, range_torusLoopPiece l, Or.inr ⟨l, rfl, rfl, hrelW⟩⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration

end

end SlimLoopExitCoordinates
