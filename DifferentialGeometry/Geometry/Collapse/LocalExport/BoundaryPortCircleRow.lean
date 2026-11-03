module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstPlanes

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

open Classical in
def tcpPrunedModel
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²)
    (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ) (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) :
    ℝ² → BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
  ⇑(blockRestrict (V := fun _ : BlockTag L Z => ℝ²) (firstStageKeepTags L Z (ρ i))) ∘
    blockModelGraph L Z i (listedBlockTags L Z i) (listedEdgeTags L i) Ac cc A1 c1
      Bτ cτ

theorem tcpPrunedModel_marker
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²)
    (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ) (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    (a : MarkerIndex L) (ha : ρ (markerCentre L a) ≤ ρ i / 2) (u : ℝ²) :
    tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u (markerTag L Z a) = 0 := by
  classical
  unfold tcpPrunedModel
  rw [Function.comp_apply, blockRestrict_apply]
  exact ite_eq_right_iff.mpr fun h => absurd h (first_keep_marker L Z a ha)

end Generic

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricSpaceN
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceN
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceC
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem pruned_point
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {eg : ℝ}
    (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Ac : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ²)
    (A1 : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    (hb : ∀ a, ‖fderiv ℝ (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1
          (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1)
          (listedEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn j.1) Ac cc A1 c1 Bτ cτ) a‖ ≤ tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1
          (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1)
          (listedEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn j.1) Ac cc A1 c1 Bτ cτ)) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1
          (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1)
          (listedEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn j.1) Ac cc A1 c1 Bτ cτ)
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1) :
    ContDiff ℝ ∞ (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ) ∧
    (∀ a, tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ a (.inl j) =
      WithLp.toLp 2 (a, 1)) ∧
    (∀ a, ‖fderiv ℝ (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ) a‖ ≤
        tcpGraphConst ∧
      ‖fderiv ℝ (fderiv ℝ (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ))
        a‖ ≤ tcpGraphConst) ∧
    stageGraphComparison P eg (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ)
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1 ∧
    (∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a)
        (fderiv ℝ (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ) u v) = 0) ∧
    ∀ u v, blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
      (fderiv ℝ (tcpPrunedModel P.toLocalChartFamilyWithEdgeFamilyOn P.zero j.1 Ac cc A1 c1 Bτ cτ) u v) = 0 := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hΛ200 : Λ * 200 ≤ 1 / 4 := by nlinarith
  exact pruned_graph_properties P hΔ hΛ hsmall hΛ200 j _
    (contDiff_blockModelGraph _ _ _ _ _ _ _ _ _ _ _)
    (fun u => blockModelGraph_own_apply _ _ _ _ _ _ _ _ _ _ _ j rfl u) hb hTG
    (fun u h => tcpModelGraph_fderiv_scale_block _ _ _ _ _ _ _ _ _ _ _ u h)

end Packets

end DifferentialGeometry.Geometry.Collapse
