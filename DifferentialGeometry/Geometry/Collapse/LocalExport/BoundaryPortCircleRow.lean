import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstPlanes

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
    (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²)
    (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ) (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) :
    ℝ² → BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
  ⇑(blockRestrict (V := fun _ : BlockTag L Z => ℝ²) (firstKeepTags_GAF5_BAUGP L Z (ρ i))) ∘
    tcpModelGraph_BAUGP L Z i (listedBlockTags L Z i) (listedEdgeTags L i) Ac cc A1 c1
      Bτ cτ

theorem tcpPrunedModel_marker
    (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²)
    (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ) (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    (a : CGPMarkerIndex_BAUGP L) (ha : ρ (cgpMarkerCentre_BAUGP L a) ≤ ρ i / 2) (u : ℝ²) :
    tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u (cgpMarkerTag_BAUGP L Z a) = 0 := by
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

local instance instMetricN
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem pruned_point
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {eg : ℝ}
    (j : P.toLocalPacketsOnB.circle.finite_centres.toFinset)
    (Ac : BlockTag P.toLocalPacketsOnB P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P.toLocalPacketsOnB P.zero → ℝ²)
    (A1 : BlockTag P.toLocalPacketsOnB P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P.toLocalPacketsOnB P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    (hb : ∀ a, ‖fderiv ℝ (tcpModelGraph_BAUGP P.toLocalPacketsOnB P.zero j.1
          (listedBlockTags P.toLocalPacketsOnB P.zero j.1)
          (listedEdgeTags P.toLocalPacketsOnB j.1) Ac cc A1 c1 Bτ cτ) a‖ ≤ tcpGraphConst ∧
        ‖fderiv ℝ (fderiv ℝ (tcpModelGraph_BAUGP P.toLocalPacketsOnB P.zero j.1
          (listedBlockTags P.toLocalPacketsOnB P.zero j.1)
          (listedEdgeTags P.toLocalPacketsOnB j.1) Ac cc A1 c1 Bτ cτ)) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg (tcpModelGraph_BAUGP P.toLocalPacketsOnB P.zero j.1
          (listedBlockTags P.toLocalPacketsOnB P.zero j.1)
          (listedEdgeTags P.toLocalPacketsOnB j.1) Ac cc A1 c1 Bτ cτ)
      (circleCoord P.toLocalPacketsOnB j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1) :
    ContDiff ℝ ∞ (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ) ∧
    (∀ a, tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ a (.inl j) =
      WithLp.toLp 2 (a, 1)) ∧
    (∀ a, ‖fderiv ℝ (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ) a‖ ≤
        tcpGraphConst ∧
      ‖fderiv ℝ (fderiv ℝ (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ))
        a‖ ≤ tcpGraphConst) ∧
    stageGraphComparison P eg (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ)
      (circleCoord P.toLocalPacketsOnB j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1 ∧
    (∀ a : CGPMarkerIndex_BAUGP P.toLocalPacketsOnB,
      ρ (cgpMarkerCentre_BAUGP P.toLocalPacketsOnB a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (cgpMarkerTag_BAUGP P.toLocalPacketsOnB P.zero a)
        (fderiv ℝ (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ) u v) = 0) ∧
    ∀ u v, blockMarkerCLM (cgpScaleTag_BAUGP P.toLocalPacketsOnB P.zero)
      (fderiv ℝ (tcpPrunedModel P.toLocalPacketsOnB P.zero j.1 Ac cc A1 c1 Bτ cτ) u v) = 0 := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hΛ200 : Λ * 200 ≤ 1 / 4 := by nlinarith
  exact tcp05_pruned_explicit_PLN_BAUGP P hΔ hΛ hsmall hΛ200 j _
    (contDiff_tcpModelGraph_BAUGP _ _ _ _ _ _ _ _ _ _ _)
    (fun u => tcpModelGraph_own_BAUGP _ _ _ _ _ _ _ _ _ _ _ j rfl u) hb hTG
    (fun u h => tcpModelGraph_scale_fderiv_GAFS_BAUGP _ _ _ _ _ _ _ _ _ _ _ u h)

end Packets

end DifferentialGeometry.Geometry.Collapse
