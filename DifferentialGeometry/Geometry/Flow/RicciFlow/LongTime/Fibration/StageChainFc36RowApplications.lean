import DifferentialGeometry.Geometry.Fibration.StageChainFc36Row
import DifferentialGeometry.Geometry.Fibration.StageChainFc36RowApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainFc36Row

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_piece_fibres {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    IsProperMap (C.toChain.slimBase.restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) ∧
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      IsCompact (C.slimPiece K₃.carrier) ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      ∀ k : Fin D₃.m,
        (∃ m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → X,
          ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m ⊆ C.slimPiece K₃.carrier) ∨
        (∃ m : Torus × Icc (0 : ℝ) 1 → X,
          ContMDiff (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m ⊆ C.slimPiece K₃.carrier) := by
  obtain ⟨hrow, K₃, D₃, hD, -, -, -, -, -, hSc, -, himg, -, -, -, -, harc, -⟩ :=
    C.slim_bundle_row hεr hK
  have hmem : ∀ (k : Fin D₃.m) (z : Icc (0 : ℝ) 1), D₃.arc k z.1 ∈ C.slimC3 := fun k z => by
    have h : D₃.arc k z.1 ∈ D₃.carrier := by
      rw [D₃.carrier_eq]
      exact Or.inl (mem_iUnion.mpr ⟨k, z.1, z.2, rfl⟩)
    rw [hD] at h
    exact h.2
  have hmem' : ∀ (k : Fin D₃.m) (z : Icc (0 : ℝ) 1), D₃.arc k z.1 ∈ K₃.carrier := fun k z => by
    have h : D₃.arc k z.1 ∈ D₃.carrier := by
      rw [D₃.carrier_eq]
      exact Or.inl (mem_iUnion.mpr ⟨k, z.1, z.2, rfl⟩)
    rw [hD] at h
    exact h.1
  refine ⟨hrow.2.2.2.1, K₃, D₃, hSc, himg, fun k => ?_⟩
  rcases harc k with ⟨F₀, ⟨W⟩⟩ | ⟨F₀, ⟨W⟩⟩
  · have hp : ∀ z, C.slimMap (W.map z) = D₃.arc k z.2 := W.proj_eq
    refine Or.inl ⟨W.map, W.smooth, W.injective, hp, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ⟨by rw [hp]; exact hmem' k z.2, by rw [hp]; exact hmem k z.2⟩
  · have hp : ∀ z, C.slimMap (W.map z) = D₃.arc k z.2 := W.proj_eq
    refine Or.inr ⟨W.map, W.smooth, W.injective, hp, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ⟨by rw [hp]; exact hmem' k z.2, by rw [hp]; exact hmem k z.2⟩

end DifferentialGeometry.Geometry.Collapse
