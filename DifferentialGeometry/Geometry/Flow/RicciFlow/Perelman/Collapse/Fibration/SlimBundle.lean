module

public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimPieceDecomposition
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimSubmersion
public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimFibres
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.SlimLevelFibreTypes

public section

section SlimWholeFibre

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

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

namespace StageChainWithPlanes

variable {P : Collapse.LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : Collapse.LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.slim_whole_fibre_standard (C : Collapse.StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < Collapse.blockMarkerCLM (V := fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) w)
    (hr : ‖Collapse.blockVectorCLM (V := fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
        w‖ < 4 * (10 ^ 5 * Δ) *
      Collapse.blockMarkerCLM (V := fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w) :
    IsConnected ((fun p => (Collapse.gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' {w}) ∧
      ((∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
          range f = (fun p => (Collapse.gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (C.toChain.E p)) ⁻¹' {w}) ∨
        (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
          range f = (fun p => (Collapse.gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (C.toChain.E p)) ⁻¹' {w})) := by
  obtain ⟨ha, heq, -, hconn⟩ :=
    C.toStageChainWithPlanes.slim_whole_fibre C.c_two_lt w hW i hm hr
  refine ⟨hconn, ?_⟩
  rw [heq]
  exact C.toChain.slim_level_standard C.c_two_lt hK oM i ha

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration
end
end SlimWholeFibre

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

section Submersion

variable {P : Collapse.LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

end Submersion

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.standard_whole_fibre
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.slimBs) :
    Nonempty (StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0} w) ∨
      Nonempty (StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus w) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
  rcases (C.slim_whole_fibre_standard
    (P := P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) hK oM w hw.1 i hi.1 hi.2).2 with
      ⟨f, hf, hfr⟩ | ⟨f, hf, hfr⟩
  · exact Or.inl ⟨⟨f, hf, hfr⟩⟩
  · exact Or.inr ⟨⟨f, hf, hfr⟩⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.slim_arc_product
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (a : SmoothEmbeddedBaseArc C.slimBs) :
    (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
        (a.toFun 0), Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion a F₀)) ∨
      (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus (a.toFun 0),
        Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion a F₀)) := by
  rcases C.standard_whole_fibre (P := P) hK
    (a.mapsTo (left_mem_Icc.mpr zero_le_one)) with h | h
  · obtain ⟨F₀⟩ := h
    exact Or.inl ⟨F₀, exists_standard_surface_interval_product C.slimSubmersion a F₀⟩
  · obtain ⟨F₀⟩ := h
    exact Or.inr ⟨F₀, exists_standard_surface_interval_product C.slimSubmersion a F₀⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.exists_slim_bundle
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      (∀ k : Fin D₃.m,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀))) ∧
      ∀ j : Fin D₃.l, ∀ t₀ ℓ : ℝ, ∀ hℓ : ℓ ∈ Ioo (0 : ℝ) 1,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            ((D₃.loopArc j t₀ ℓ hℓ).toFun 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion
            (D₃.loopArc j t₀ ℓ hℓ) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
            ((D₃.loopArc j t₀ ℓ hℓ).toFun 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion
            (D₃.loopArc j t₀ ℓ hℓ) F₀)) := by
  obtain ⟨K₃, D₃, hD⟩ := C.exists_compact_slim_base_and_interior_domain (P := P) hεr
  exact ⟨K₃, D₃, hD.1, hD.2.1,
    fun k => C.slim_arc_product (P := P) hK (D₃.toRegularEmbeddedArc k),
    fun j t₀ ℓ hℓ => C.slim_arc_product (P := P) hK (D₃.loopArc j t₀ ℓ hℓ)⟩

end Final

end StageChainWithAdjustmentBound

section Consumer

theorem exists_slim_bundle_map {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      ∀ k : Fin D₃.m,
        (∃ m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → X,
          ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, E3) m z)) ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m = C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∨
        (∃ m : Torus × Icc (0 : ℝ) 1 → X,
          ContMDiff (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, E3) m z)) ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m = C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) := by
  obtain ⟨K₃, D₃, hD⟩ := C.exists_slim_bundle (P := P) hεr hK
  refine ⟨K₃, D₃, hD.1, fun k => ?_⟩
  rcases hD.2.2.1 k with ⟨F₀, ⟨W⟩⟩ | ⟨F₀, ⟨W⟩⟩
  · exact Or.inl ⟨W.map, W.smooth, W.injective, W.fullRank, W.proj_eq, W.range_eq⟩
  · exact Or.inr ⟨W.map, W.smooth, W.injective, W.fullRank, W.proj_eq, W.range_eq⟩

end Consumer

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration
