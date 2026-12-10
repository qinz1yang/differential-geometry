module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimModelBlocks
public import DifferentialGeometry.Geometry.Metric.BlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (i : X)
  (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²)
  (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ) (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)

open Classical in
theorem tcpPrunedModel_marker_fderiv (j : L.circle.finite_centres.toFinset)
    {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)} {η u : ℝ²} {eg : ℝ}
    (hs : 99 / 100 ≤ ρ j.1 / ρ i) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100)
    (hη : ‖η‖ ≤ 351 / 49 * 1)
    (hy : y (.inl j) = WithLp.toLp 2 ((ρ j.1 * 1) • η, ρ j.1 * 1))
    (hTG : ‖(ρ i)⁻¹ • y - tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u‖ < eg) (h : ℝ²) :
    blockMarkerCLM (.inl j : BlockTag L Z)
      (fderiv ℝ (tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ) u h) = 0 := by
  let F : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
    blockModelGraph L Z i (listedBlockTags L Z i)
      (listedEdgeTags L i) Ac cc A1 c1 Bτ cτ
  let Kp : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) →L[ℝ]
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
    DifferentialGeometry.Geometry.Metric.blockRestrict (V := fun _ : BlockTag L Z => ℝ²)
      (firstStageKeepTags L Z (ρ i))
  have hdiff : DifferentiableAt ℝ F u :=
    (contDiff_piLp' (p := 2) (contDiff_modelComponent L Z i (listedBlockTags L Z i)
      (listedEdgeTags L i) Ac cc A1 c1 Bτ cτ)).differentiable (by simp) u
  have hderiv : fderiv ℝ (tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ) u =
      Kp.comp (fderiv ℝ F u) :=
    (Kp.hasFDerivAt.comp u hdiff.hasFDerivAt).fderiv
  rw [hderiv, ContinuousLinearMap.comp_apply, blockMarkerCLM_apply]
  dsimp only [Kp]
  rw [DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  split_ifs with hkeep
  swap
  · rfl
  rw [← blockMarkerCLM_apply]
  refine tcpModelGraph_fderiv_marker_block L Z i _ _ Ac cc A1 c1 Bτ cτ j u
    (fun hlist hji => ?_) h
  have hmt : tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u (.inl j) =
      scaledCutoffBlock (ρ j.1 / ρ i) (circleCutoffBump : ℝ² → ℝ)
        (Ac (.inl j) u + cc (.inl j)) := by
    change (Kp (F u)) (.inl j) = _
    dsimp only [Kp]
    simp only [DifferentialGeometry.Geometry.Metric.blockRestrict_apply, hkeep, ite_true]
    change modelComponent L Z i (listedBlockTags L Z i) (listedEdgeTags L i)
      Ac cc A1 c1 Bτ cτ (.inl j) u = _
    simp only [modelComponent, hji, hlist, ite_true, ite_false]
  have hnum := plateau_numbers le_rfl hs heg0 heg
  have hcl := DifferentialGeometry.Geometry.Metric.norm_sub_block_of_fullBlock_eq (κ := BlockTag L Z) (V := fun _ => ℝ²)
    (y := y) (m := tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u)
    (r := ρ i) (e := eg) (R := ρ j.1) (.inl j) (η := η) hTG hy
  rw [hmt] at hcl
  exact scaledCutoffBlock_arg_norm_lt (div_pos (hρ j.1) (hρ i)) hnum.1 hη hcl
    (by simpa only [mul_one] using hnum.2)

open Classical in
theorem tcpPrunedModel_zero_of_not_listed (k : Z.finite_centres.toFinset)
    (habs : (.inr (.inr (.inr (.inl k))) : BlockTag L Z) ∉ listedBlockTags L Z i)
    (u : ℝ²) :
    tcpPrunedModel L Z i Ac cc A1 c1 Bτ cτ u (.inr (.inr (.inr (.inl k)))) = 0 := by
  unfold tcpPrunedModel
  rw [Function.comp_apply, DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  split_ifs
  · change modelComponent L Z i (listedBlockTags L Z i) (listedEdgeTags L i)
      Ac cc A1 c1 Bτ cτ (.inr (.inr (.inr (.inl k)))) u = 0
    simp only [modelComponent, habs, ite_false]
    rfl
  · rfl

end Generic

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instMetricSpaceNBoundaryCircleModel
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instChartedSpaceNBoundaryCircleModel
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instMetricSpaceCBoundaryCircleModel
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_not_listed
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ10 : Λ * 10 ≤ 1 / 4) (hT : 0 < T) (he : e < 1 / 40) {i : X}
    (k : P.zero.finite_centres.toFinset)
    (hρi : 80 / 3 * ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T) < ρ i) :
    (.inr (.inr (.inr (.inl k))) : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) ∉
      listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero i := by
  intro h
  obtain ⟨z, hz, hza⟩ := (mem_listedBlockTags (i := i)).mp h
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have h1 := rho_le_zero_radius_ratio_of_cutoff_tsupport P hT he hk hz
  have h2 := (scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ i) (mem_ball.mp hza) hΛ10).1
  have h3 : 20 * (P.zero.zero k.1 hk).radius / T = 20 * ((P.zero.zero k.1 hk).radius / T) := by
    ring
  linarith

end Packets

end DifferentialGeometry.Geometry.Collapse
