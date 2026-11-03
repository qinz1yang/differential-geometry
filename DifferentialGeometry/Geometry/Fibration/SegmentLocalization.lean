module

public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Fibration.StageOneCutoff
public import DifferentialGeometry.Geometry.Metric.WholePreimageLocalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

theorem adjustmentMap_apply_eq (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (Pst : H → H) (ψ : H → ℝ) (J : H →L[ℝ] V) (hJQ : ∀ y, J (Q.starProjection y) = J y)
    {x : H} {c : V} (hy : J (Pst (Q.starProjection x)) = c) (hψ : ψ x = 1 ∨ J x = c) :
    J (adjustmentMap Q Pst ψ x) = c := by
  rw [adjustmentMap_apply, map_add, map_smul, map_sub, hy, hJQ]
  rcases hψ with h | h
  · rw [h, one_smul, add_sub_cancel]
  · rw [h, sub_self, smul_zero, add_zero]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem cgpMarkerCutoff_mem_Icc
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (hΔ : 0 < Δ) (i : RetainedMarkerIndex L.toLocalChartFamily) (p : X) :
    cgpMarkerCutoff L.toLocalChartFamily i p ∈ Icc (0 : ℝ) 1 := by
  rcases i with j | j | j
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h := L.circle_cutoff_apply hj p
    change L.circle.cutoff j.1 p ∈ Icc (0 : ℝ) 1
    rw [h]
    split_ifs
    · exact ⟨circleCutoffBump.nonneg, circleCutoffBump.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    change L.toLocalChartFamily.slim.cutoff j.1 p ∈ Icc (0 : ℝ) 1
    rw [slimFamily_cutoff_eq L.toLocalChartFamily hj]
    exact (L.slim.centre j.1 hj).cutoff_mem_Icc p
  · exact cgpEdgeCutoff_mem_Icc L.toLocalChartFamily hΔ j.1 p

theorem cgpGlobalMap_markerBlock
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : RetainedMarkerIndex L) (p : X) :
    blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpMarkerTag L Z i) (cgpGlobalMap L Z p) =
        (ρ (cgpMarkerCentre L i) * cgpMarkerCutoff L i p) • cgpCoord L Z (cgpMarkerTag L Z i) p ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpMarkerTag L Z i) (cgpGlobalMap L Z p) =
        ρ (cgpMarkerCentre L i) * cgpMarkerCutoff L i p := by
  rcases i with j | j | j <;> exact ⟨rfl, rfl⟩

theorem cgpMarkerCutoff_scale
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (i : RetainedMarkerIndex L) (p : X) (hp : 0 < cgpMarkerCutoff L i p) :
    3 * ρ (cgpMarkerCentre L i) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (cgpMarkerCentre L i) / 4 := by
  refine (retained_cloud_marker_radius_bounds L Z hΔ hσs hσs1 hΛ hsmall).1 i p ?_
  rw [cgpMarker, ← blockMarkerCLM_apply, (cgpGlobalMap_markerBlock L Z i p).2]
  exact mul_pos (hρ _) hp

theorem segment_localization
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (E : X → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)) {c₃ ℓ : ℝ}
    (hc₃ : c₃ < 1 / 1000) (hℓ : 1 ≤ ℓ) (i : RetainedMarkerIndex L.toLocalChartFamily)
    (hAM0 : ∀ p, ∀ τ ∈ Icc (0 : ℝ) 1, cgpMarkerCutoff L.toLocalChartFamily i p = 0 →
      |blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i)
          ((1 - τ) • cgpGlobalMap L.toLocalChartFamily Z p + τ • E p)| ≤
        ρ (cgpMarkerCentre L.toLocalChartFamily i) / 32)
    (hAE : ∀ p, ‖E p - cgpGlobalMap L.toLocalChartFamily Z p‖ < c₃ * ρ p) :
    ∀ p, ∀ τ ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre L.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i)
          ((1 - τ) • cgpGlobalMap L.toLocalChartFamily Z p + τ • E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i)
          ((1 - τ) • cgpGlobalMap L.toLocalChartFamily Z p + τ • E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i)
          ((1 - τ) • cgpGlobalMap L.toLocalChartFamily Z p + τ • E p) →
      0 < cgpMarkerCutoff L.toLocalChartFamily i p ∧
        ‖cgpCoord L.toLocalChartFamily Z (cgpMarkerTag L.toLocalChartFamily Z i) p‖ <
          401 / 100 * ℓ := by
  have hΔ0 : 0 < Δ := by linarith
  exact norm_coordinate_lt_of_ratio_on_segment (cgpGlobalMap L.toLocalChartFamily Z) E
    (blockVectorCLM (cgpMarkerTag L.toLocalChartFamily Z i))
    (blockMarkerCLM (cgpMarkerTag L.toLocalChartFamily Z i)) (norm_blockVectorCLM_le _)
    (norm_blockMarkerCLM_le _) (cgpMarkerCutoff L.toLocalChartFamily i) ρ
    (cgpCoord L.toLocalChartFamily Z (cgpMarkerTag L.toLocalChartFamily Z i)) (hρ _) hℓ hc₃
    (cgpGlobalMap_markerBlock L.toLocalChartFamily Z i)
    (fun p => (cgpMarkerCutoff_mem_Icc L hΔ0 i p).1) hAM0
    (cgpMarkerCutoff_scale L.toLocalChartFamily Z hΔ hσs hσs1 hΛ hsmall i) hAE

theorem marker_bounds
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (E : X → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)) {c₃ ℓ : ℝ}
    (hc₃ : c₃ < 1 / 1000) (hℓ : 1 ≤ ℓ) (i : RetainedMarkerIndex L.toLocalChartFamily)
    (hAM0 : ∀ p, cgpMarkerCutoff L.toLocalChartFamily i p = 0 →
      |blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i) (E p)| ≤
        ρ (cgpMarkerCentre L.toLocalChartFamily i) / 32)
    (hAE : ∀ p, ‖E p - cgpGlobalMap L.toLocalChartFamily Z p‖ < c₃ * ρ p) :
    ∀ p, 9 / 10 * ρ (cgpMarkerCentre L.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i) (E p) →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i) (E p) <
        (1 + 1 / 800) * ρ (cgpMarkerCentre L.toLocalChartFamily i) ∧
      (‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i) (E p)‖ <
          4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
            (cgpMarkerTag L.toLocalChartFamily Z i) (E p) →
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily Z => ℝ²)
          (cgpMarkerTag L.toLocalChartFamily Z i) (E p)‖ <
          11 / 2 * ℓ * ρ (cgpMarkerCentre L.toLocalChartFamily i)) := by
  have hΔ0 : 0 < Δ := by linarith
  exact marker_lt_and_norm_lt_of_marker_gt (cgpGlobalMap L.toLocalChartFamily Z) E
    (blockVectorCLM (cgpMarkerTag L.toLocalChartFamily Z i))
    (blockMarkerCLM (cgpMarkerTag L.toLocalChartFamily Z i)) (norm_blockMarkerCLM_le _)
    (cgpMarkerCutoff L.toLocalChartFamily i) ρ
    (cgpCoord L.toLocalChartFamily Z (cgpMarkerTag L.toLocalChartFamily Z i)) (hρ _) hℓ hc₃
    (cgpGlobalMap_markerBlock L.toLocalChartFamily Z i)
    (fun p => (cgpMarkerCutoff_mem_Icc L hΔ0 i p).1)
    (fun p => (cgpMarkerCutoff_mem_Icc L hΔ0 i p).2) hAM0
    (cgpMarkerCutoff_scale L.toLocalChartFamily Z hΔ hσs hσs1 hΛ hsmall i) hAE

theorem first_inclusion
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (E : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {c₃ ℓ : ℝ} (hc₃ : c₃ < 1 / 1000)
    (hℓ : 1 ≤ ℓ) (i : RetainedMarkerIndex L)
    (hAE : ∀ p, ‖E p - cgpGlobalMap L Z p‖ < c₃ * ρ p) :
    ∀ p, cgpMarkerCutoff L i p = 1 → ‖cgpCoord L Z (cgpMarkerTag L Z i) p‖ ≤ 7 / 2 * ℓ →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpMarkerTag L Z i) (E p)‖ <
        4 * ℓ * ρ (cgpMarkerCentre L i) :=
  norm_lt_four_mul_of_full_marker (cgpGlobalMap L Z) E (blockVectorCLM (cgpMarkerTag L Z i))
    (norm_blockVectorCLM_le _) (cgpMarkerCutoff L i) ρ (cgpCoord L Z (cgpMarkerTag L Z i))
    (hρ _) hℓ hc₃ (fun p => (cgpGlobalMap_markerBlock L Z i p).1)
    (cgpMarkerCutoff_scale L Z hΔ hσs hσs1 hΛ hsmall i) hAE

local instance instMetricNSL
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSL
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSL
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stageOne_plateau
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    [Q.HasOrthogonalProjection]
    (Pst : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (J : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] W)
    (hJQ : ∀ y, J (Q.starProjection y) = J y) {c : W} {p : X}
    (hp : ∃ j : P.circle.finite_centres.toFinset, p ∈ ball j.1 (200 * ρ j.1) ∧
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6)
    (hPst : J (Pst (Q.starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))) = c) :
    J (adjustmentMap Q Pst (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
      (gafCircleVector P) (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)) = c :=
  adjustmentMap_apply_eq Q Pst _ J hJQ hPst
    (Or.inl ((stageOne_sourceCutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1).2.2.1 p hp))

end DifferentialGeometry.Geometry.Collapse
