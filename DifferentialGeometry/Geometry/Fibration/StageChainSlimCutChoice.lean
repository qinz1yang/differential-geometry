module

public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace SmoothCompactOneDomain

variable {Bs : Set H} (D : SmoothCompactOneDomain Bs)

end SmoothCompactOneDomain

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem cutChoice_slim_spec
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (D : StageChainCutChoice C.toStageChainWithPlanes) :
    D.slimSet = (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ closure (interior D.slimSet) = D.slimSet ∧
      D.slimSet ∩ frontier (interior C.zeroUnion)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' D.slimSet :
          Set ↥(interior C.zeroUnion)ᶜ) ∧
      C.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ := by
  have hreg : D.K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (D.K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := by
    rw [← D.D₃_eq]
    exact D.D₃.subset_closure_relInterior
  obtain ⟨hSeq, hSc, hSreg, -, hcollar, -, -, hcov, -⟩ := C.slimPiece_spec hεr
    D.K₃.isCompact_carrier D.K₃.subset_base (subset_union_right.trans D.K₃_req) hreg
  rw [← D.slimSet_eq] at hSeq hSc hSreg hcollar hcov
  refine ⟨hSeq, hSc, hSreg, hcollar, ?_⟩
  rw [D.M₂_eq]
  exact hcov

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
