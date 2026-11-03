module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstCloudCoverage
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphTable
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortModelMarkerPlanes
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstTest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStagePlaneTypes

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

local instance instMetricNC14_PLNf_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNf_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNf_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

open Classical in
theorem pruned_graph_properties
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hΛ200 : Λ * 200 ≤ 1 / 4)
    {eg : ℝ} (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hscale : ∀ a h, fderiv ℝ Φ a h (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) = 0) :
    ContDiff ℝ ∞ (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) ∘ Φ) ∧
    (∀ a, (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) ∘ Φ) a (.inl
        j) =
      WithLp.toLp 2 (a, 1)) ∧
    (∀ a, ‖fderiv ℝ (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) ∘
        Φ)
        a‖ ≤ tcpGraphConst ∧
      ‖fderiv ℝ (fderiv ℝ (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero
        (ρ j.1)) ∘ Φ)) a‖ ≤ tcpGraphConst) ∧
    stageGraphComparison P eg (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ
        j.1)) ∘ Φ)
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1 ∧
    (∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a)
        (fderiv ℝ (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) ∘ Φ)
          u v) = 0) ∧
    ∀ u v, blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
      (fderiv ℝ (blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) ∘ Φ)
        u v) = 0 := by
  have hsm2 : ContDiff ℝ 2 Φ := hsm.of_le (by simp)
  have hd : Differentiable ℝ Φ := hsm.differentiable (by simp)
  set Kp := blockRestrict (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
    (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ j.1)) with hKp
  set η := circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) with hη
  have hD : ∀ u, fderiv ℝ (Kp ∘ Φ) u = Kp.comp (fderiv ℝ Φ u) := fun u => by
    rw [fderiv_comp u Kp.differentiableAt (hd u), Kp.fderiv]
  refine ⟨Kp.contDiff.comp hsm, fun a => ?_,
    fun a => clm_comp_bounds Kp (norm_blockRestrict_le _) hsm2 (fun y => (hb y).1)
      (fun y => (hb y).2) a, fun x hx hx8 => ⟨?_, fun w => ?_⟩, fun a ha u v => ?_,
    fun u v => ?_⟩
  · change Kp (Φ a) (.inl j) = _
    rw [hKp, blockRestrict_apply, ite_eq_left (first_keep_own P.toLocalChartFamilyWithEdgeFamilyOn P.zero
        j)]
    exact hown a
  · have hfix := first_prune_global_map P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ hΛ hsmall hΛ200 hx
    have h1 : (ρ j.1)⁻¹ • globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x - (Kp ∘ Φ) (η x) =
        Kp ((ρ j.1)⁻¹ • globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x - Φ (η x)) := by
      rw [map_sub, map_smul]
      change _ = (ρ j.1)⁻¹ • Kp (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x) - _
      rw [hKp, hfix]
      rfl
    rw [h1]
    exact lt_of_le_of_lt (norm_blockRestrict_apply_le _ _) (hTG x hx hx8).1
  · have hfix := first_prune_mvfderiv P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ hΛ hsmall hΛ200 hx w
    have h1 : (ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x w -
        fderiv ℝ (Kp ∘ Φ) (η x) (mvfderiv 𝓘(ℝ, E3) η x w) =
        Kp ((ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x w -
          fderiv ℝ Φ (η x) (mvfderiv 𝓘(ℝ, E3) η x w)) := by
      rw [hD, map_sub, map_smul]
      change _ = (ρ j.1)⁻¹ • Kp (mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
          x w) -
        _
      rw [hKp, hfix]
      rfl
    rw [h1]
    exact (norm_blockRestrict_apply_le _ _).trans ((hTG x hx hx8).2 w)
  · rw [hD]
    exact first_prune_marker P.toLocalChartFamilyWithEdgeFamilyOn P.zero a ha _
  · rw [hD]
    change blockMarkerCLM _ (Kp (fderiv ℝ Φ u v)) = 0
    rw [hKp, blockMarkerCLM_apply, blockRestrict_apply]
    split_ifs
    · rw [hscale u v]
      rfl
    · rfl

private theorem tcp06_explicit_point_aux_finrank_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    (Γ sg eg : ℝ) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    (p : X) (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) (x : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hpx : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p = x) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
        ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
            BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) = 2  := by
  subst hpx
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hC : 0 < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
  have hsm2 : ContDiff ℝ 2 Φ := hsm.of_le (by simp)
  have hpoint := circle_tangent_model_rank_two_and_hausdorffEDist_le P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΛ200 hj j rfl Φ hsm2 hown
    (fun a => (hb a).2) hΓ hΓ1 hsg hsgΓ hC hsgC heg hegΓ (fun y hy hyη => (hTG y hy hyη).1) hp hηp
  exact hpoint.1

private theorem tcp06_explicit_point_aux_hausdorff_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    (Γ sg eg : ℝ) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    (p : X) (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) (x : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hpx : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p = x) :
      hausdorffEDist (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero ''
          circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8 ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ))
        ((AffineSubspace.mk' x (LinearMap.range (fderiv ℝ Φ (circleCoord
            P.toLocalChartFamilyWithEdgeFamilyOn
          j.1 ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) :
            Set (BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x)  := by
  subst hpx
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hC : 0 < tcpGraphConst := lt_of_lt_of_le one_pos one_le_tcpGraphConst
  have hsm2 : ContDiff ℝ 2 Φ := hsm.of_le (by simp)
  have hpoint := circle_tangent_model_rank_two_and_hausdorffEDist_le P.toLocalChartFamilyWithEdgeFamilyOn hΛ hΛ200 hj j rfl Φ hsm2 hown
    (fun a => (hb a).2) hΓ hΓ1 hsg hsgΓ hC hsgC heg hegΓ (fun y hy hyη => (hTG y hy hyη).1) hp hηp
  exact hpoint.2

private theorem tcp06_explicit_point_aux_normal_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    (Γ sg eg : ℝ) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    (p : X) (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) :
    ∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q =
      globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p →
      stageNormalClauses P eg ((fderiv ℝ Φ (circleCoord
          P.toLocalChartFamilyWithEdgeFamilyOn
        j.1 ((Set.Finite.mem_toFinset _).mp j.2) p)) : ℝ² →L[ℝ]
            BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)).range j.1 q := by
  intro q hq
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hp8 : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p‖ ≤ 8 :=
    le_trans hηp (by norm_num)
  obtain ⟨hqb, hηq⟩ := eq_coord_of_globalBlockMap_eq P.toLocalChartFamilyWithEdgeFamilyOn hj j rfl hp hp8 hq
  have hq8 : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj q‖ ≤ 8 := by rw [hηq]; exact hp8
  have hTlow := norm_le_fderiv_of_left_inverse P.toLocalChartFamilyWithEdgeFamilyOn hj j rfl Φ
    (hsm.differentiable (by simp)) hown (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p)
  have hlow := exists_unit_vector_coord_deriv_le P.toLocalChartFamilyWithEdgeFamilyOn hβ hj hqb
  have hup := norm_mvfderiv_coord_le P.toLocalChartFamilyWithEdgeFamilyOn hj hqb
  have hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) q v -
        fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p)
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj) q v)‖ ≤
        eg * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner q v v) := by
    intro v
    rw [← hηq]
    exact (hTG q hqb hq8).2 v
  have hde : γ + β 2 + eg ≤ 1 / 5 := by linarith only [hγβ, heg1]
  have heC : eg ≤ tcpGraphConst := by linarith only [heg1, one_le_tcpGraphConst]
  rw [stageNormalClauses]
  with_reducible_and_instances
    exact rank_block (κ := BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (C := tcpGraphConst)
      (d := γ + β 2) (e := eg) g q (ρ j.1)⁻¹
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj)
      (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
      (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 hj p)) hTlow
      ((fun a => (hb a).1) _) hlow hup hD hde heC

private theorem tcp06_explicit_point_aux_scale_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    (Γ sg eg : ℝ) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    (p : X) (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) (x : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hpx : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p = x) :
      LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
          ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ≤
        LinearMap.ker ((blockMarkerCLM (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
          (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) :
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ)  := by
  intro w hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
  rw [LinearMap.mem_ker]
  exact hscale _ u

private theorem tcp06_explicit_point_aux_marker_BAUGP
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    (Γ sg eg : ℝ) (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    (p : X) (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) (x : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hpx : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p = x) :
      ∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x →
        ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
          ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) < ρ q / 5 →
          LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
              ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
                  BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ≤
            LinearMap.ker ((blockMarkerCLM (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero =>
                ℝ²)
              (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) :
                  BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  subst hpx
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  intro q hq a ha
  have hfm := eq_coord_of_globalBlockMap_eq P.toLocalChartFamilyWithEdgeFamilyOn hj j rfl hp
    (le_trans hηp (by norm_num)) hq
  have hsc := scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ j.1) (mem_ball.mp hfm.1) hΛ200
  have hrj := hρ j.1
  have hsa : ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 := by
    linarith only [ha, hsc.2, hrj]
  intro w hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
  rw [LinearMap.mem_ker]
  exact hprune a hsa _ u

theorem first_stage_plane_of_explicit_graph
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (hΛ200 : Λ * 200 ≤ 1 / 4) (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset)
    (Φ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))
    (hsm : ContDiff ℝ ∞ Φ) (hown : ∀ a, Φ a (.inl j) = WithLp.toLp 2 (a, 1))
    (hb : ∀ a, ‖fderiv ℝ Φ a‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ tcpGraphConst)
    (hTG : stageGraphComparison P eg Φ
      (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2)) j.1)
    (hprune : ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) ≤ ρ j.1 / 2 → ∀ u v,
      blockMarkerCLM (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) (fderiv ℝ Φ u v) = 0)
    (hscale : ∀ u v,
      blockMarkerCLM (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) (fderiv ℝ Φ u v) = 0)
    {p : X} (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 ((Set.Finite.mem_toFinset _).mp j.2) p‖ ≤
      7) {x : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)}
    (hpx : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p = x) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
        ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
            BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) = 2 ∧
      hausdorffEDist (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero ''
          circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8 ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ))
        ((AffineSubspace.mk' x (LinearMap.range (fderiv ℝ Φ (circleCoord
            P.toLocalChartFamilyWithEdgeFamilyOn
          j.1 ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) :
            Set (BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x) ∧
      (∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x →
        stageNormalClauses P eg (LinearMap.range (fderiv ℝ Φ (circleCoord
            P.toLocalChartFamilyWithEdgeFamilyOn
          j.1 ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) j.1 q) ∧
      LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
          ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ≤
        LinearMap.ker ((blockMarkerCLM (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
          (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) :
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ) ∧
      ∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x →
        ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
          ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) < ρ q / 5 →
          LinearMap.range (fderiv ℝ Φ (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1
              ((Set.Finite.mem_toFinset _).mp j.2) p) : ℝ² →ₗ[ℝ]
                  BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ≤
            LinearMap.ker ((blockMarkerCLM (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero =>
                ℝ²)
              (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) :
                  BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
              BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  refine ⟨tcp06_explicit_point_aux_finrank_BAUGP P hΛ hΛ200 hβ hγβ Γ sg eg hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hsm hown hb hTG hprune hscale p hp hηp x hpx,
    tcp06_explicit_point_aux_hausdorff_BAUGP P hΛ hΛ200 hβ hγβ Γ sg eg hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hsm hown hb hTG hprune hscale p hp hηp x hpx,
    (fun q hq => tcp06_explicit_point_aux_normal_BAUGP P hΛ hΛ200 hβ hγβ Γ sg eg hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hsm hown hb hTG hprune hscale p hp hηp q (hq.trans hpx.symm)),
    tcp06_explicit_point_aux_scale_BAUGP P hΛ hΛ200 hβ hγβ Γ sg eg hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hsm hown hb hTG hprune hscale p hp hηp x hpx,
    tcp06_explicit_point_aux_marker_BAUGP P hΛ hΛ200 hβ hγβ Γ sg eg hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ j Φ hsm hown hb hTG hprune hscale p hp hηp x hpx⟩

open Classical in
theorem first_stage_planes_of_table
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hΛ200 : Λ * 200 ≤ 1 / 4)
    (hβ : β 2 ≤ 1 / 10000000) (hγβ : γ + β 2 ≤ 1 / 10)
    {Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100)
    (hTab :
    ∀ i (hi : i ∈ P.circle.centres),
      ∃ (Ac : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ²)
        (cc : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ²)
        (A1 : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ)
        (c1 : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ),
        (∀ a, ‖fderiv ℝ (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
              (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) (listedEdgeTags
                  P.toLocalChartFamilyWithEdgeFamilyOn i)
              Ac cc A1 c1 Bτ cτ) a‖ ≤ tcpGraphConst ∧
          ‖fderiv ℝ (fderiv ℝ (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
              (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) (listedEdgeTags
                  P.toLocalChartFamilyWithEdgeFamilyOn i)
              Ac cc A1 c1 Bτ cτ)) a‖ ≤ tcpGraphConst) ∧
        ∀ x ∈ ball i (200 * ρ i), ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x‖ ≤ 8 →
          ‖(ρ i)⁻¹ • globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x -
              (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
              (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) (listedEdgeTags
                  P.toLocalChartFamilyWithEdgeFamilyOn i)
              Ac cc A1 c1 Bτ cτ) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x w -
                fderiv ℝ (blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i
              (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero i) (listedEdgeTags
                  P.toLocalChartFamilyWithEdgeFamilyOn i)
              Ac cc A1 c1 Bτ cτ) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi x)
                  (mvfderiv 𝓘(ℝ, E3) (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i hi) x w)‖ ≤
              eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    Nonempty (FirstStagePlaneFamily P Γ sg eg) := by
  have hm : ∀ a : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset, a.1 ∈ P.circle.centres :=
    fun a => (Set.Finite.mem_toFinset _).mp a.2
  choose Acf ccf A1f c1f Bτf cτf hspec using
    (fun a : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset => hTab a.1 (hm a))
  let model : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset → ℝ² →
      BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) :=
    fun a => blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1
      (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1)
      (listedEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn a.1)
      (Acf a) (ccf a) (A1f a) (c1f a) (Bτf a) (cτf a)
  have hpr := fun a : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset =>
    pruned_graph_properties P hΔ hΛ hsmall hΛ200 a (model a)
      (contDiff_blockModelGraph _ _ _ _ _ _ _ _ _ _ _)
      (fun u => blockModelGraph_own_apply _ _ _ _ _ _ _ _ _ _ _ a rfl u)
      (hspec a).1
      (hspec a).2
      (fun u h => tcpModelGraph_fderiv_scale_block _ _ _ _ _ _ _ _ _ _ _ u h)
  have hpt : ∀ x : stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      ∃ (p : X) (j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset),
        p ∈ ball j.1 (200 * ρ j.1) ∧ ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn j.1 (hm j) p‖ ≤ 7 ∧
        projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero
            0) p =
          x.1 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := x.2
    have hp' : p ∈ circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 7 := hp
    obtain ⟨j, hpj, hηj⟩ := hp'
    exact ⟨p, j, hpj, hηj, hpx⟩
  choose pre ref hpre using hpt
  have hrp : ∀ x : stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0, ∃ q : X,
      q ∈ stageEnlargement P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 ∧
        projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero
            0) q =
          x.1 := fun x => x.2
  choose rpre hrpre using hrp
  let D : StagePlaneData X (BlockSpace
      (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ℝ²
      P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset
      (stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
      (stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) :=
    ⟨rpre, pre, ref, model,
      fun a => blockRestrict (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
        (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ a.1)),
      fun a => circleCoord P.toLocalChartFamilyWithEdgeFamilyOn a.1 (hm a)⟩
  have hDpl : ∀ x (hx : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0),
      D.plane x = LinearMap.range (fderiv ℝ
        (blockRestrict (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
          (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ (ref ⟨x, hx⟩).1)) ∘
          model (ref ⟨x, hx⟩))
        (circleCoord P.toLocalChartFamilyWithEdgeFamilyOn (ref ⟨x, hx⟩).1 (hm (ref ⟨x, hx⟩)) (pre ⟨x, hx⟩))
            :
          ℝ² →ₗ[ℝ] BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) := fun x hx
              => D.plane_of_mem hx
  have hFx : ∀ x (hx : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0),
      globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (pre ⟨x, hx⟩) = x := fun x hx => by
    rw [← projectedGlobalMap_univ P.toLocalChartFamilyWithEdgeFamilyOn P.zero]
    exact (hpre ⟨x, hx⟩).2.2
  have hpoint := fun x (hx : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) =>
    first_stage_plane_of_explicit_graph P hΛ hΛ200 hβ hγβ hΓ hΓ1 hsg hsgΓ hsgC heg heg1
      hegΓ (ref ⟨x, hx⟩) _ (hpr (ref ⟨x, hx⟩)).1 (hpr (ref ⟨x, hx⟩)).2.1
      (hpr (ref ⟨x, hx⟩)).2.2.1 (hpr (ref ⟨x, hx⟩)).2.2.2.1 (hpr (ref ⟨x, hx⟩)).2.2.2.2.1
      (hpr (ref ⟨x, hx⟩)).2.2.2.2.2 (hpre ⟨x, hx⟩).1 (hpre ⟨x, hx⟩).2.1 (hFx x hx)
  have hdim : ∀ x ∈ globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero '' circleCoreSet
      P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      7,
      Module.finrank ℝ (D.plane x) = 2 := by
    intro x hx
    have hxS : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 := by
      rw [first_stage_cloud_zero]
      exact hx
    rw [hDpl x hxS]
    exact (hpoint x hxS).1
  have hcs : ∀ x ∈ globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero '' circleCoreSet
      P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      7,
      hausdorffEDist (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero ''
          circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8 ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ))
        ((AffineSubspace.mk' x (D.plane x) : Set (BlockSpace
            (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) ∩
          ball x (scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * scaleRadius (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) sg x) := by
    intro x hx
    have hxS : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 := by
      rw [first_stage_cloud_zero]
      exact hx
    rw [hDpl x hxS]
    exact (hpoint x hxS).2.1
  have hconv := first_stage_comparison_transfer P.toLocalChartFamilyWithEdgeFamilyOn P.zero D.plane hsg.le hdim hcs
  refine ⟨{ toStagePlaneData := D
            Ac := fun a => Acf a
            cc := fun a => ccf a
            scalarBlockLinearMap := fun a => A1f a
            c1 := fun a => c1f a
            Bτ := fun a => Bτf a
            cτ := fun a => cτf a
            model_eq := fun _ => rfl
            prune_eq := fun _ => rfl
            coord_eq := fun _ => rfl
            model_bounds := fun a => (hpr a).2.2.1
            model_tg := fun a => (hpr a).2.2.2.1
            rpre_spec := hrpre
            pre_spec := hpre
            dimension := hconv.1
            cloudy := hconv.2
            normal := fun x hx q hq => ?_
            scale_zero := fun x hx => ?_
            small_pp := fun x hx q hq a ha => ?_ }⟩
  · change stageNormalClauses P eg (D.plane x) (D.ref ⟨x, hx⟩).1 q
    rw [hDpl x hx]
    exact (hpoint x hx).2.2.1 q hq
  · change D.plane x ≤ _
    rw [hDpl x hx]
    exact (hpoint x hx).2.2.2.1
  · have hq' : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x := by
      rw [← projectedGlobalMap_univ P.toLocalChartFamilyWithEdgeFamilyOn P.zero]
      exact hq
    change D.plane x ≤ _
    rw [hDpl x hx]
    exact (hpoint x hx).2.2.2.2 q hq' a ha

theorem exists_circle_stage_planes {ν Γ sg eg : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hsgC : sg < Γ ^ 3 / (100 * tcpGraphConst)) (heg : 0 < eg)
    (heg1 : eg < 1 / 100) (hegΓ : eg < Γ * sg / 100) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θ : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧
    θ < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
          vs ζ Λz U₁ U₂ Ue₁ Ue₂),
      0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
      0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
      b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
      ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
      1000 * tcpGraphConst * Δ * Λ < eg →
      Nonempty (FirstStagePlaneFamily P Γ sg eg) := by
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θ, hη₂, hγ₀, hηc, hθ, hθ1, hrow⟩ :=
    exists_blockModelGraph_approximation_parameters heg heg1 hν hν1
  refine ⟨σ, hσ, hσ1, min η₂ (1 / 10000000), min γ₀ (1 / 20), ηc, θ, lt_min hη₂ (by norm_num),
    lt_min hγ₀ (by norm_num), hηc, hθ, hθ1, fun Δ hΔ => ?_⟩
  obtain ⟨η₁, hη₁, h⟩ := hrow Δ hΔ
  refine ⟨η₁, hη₁, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁
      U₂ Ue₁ Ue₂ P
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28 h29 h30 h31
  have hTCP := h P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    (h16.trans (min_le_left _ _)) (h17.trans (min_le_left _ _)) h18
    (h19.trans (min_le_left _ _)) h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  have hnum := firstCloud_numbers hΔ h1 h4 (h17.trans (min_le_right _ _))
    (h16.trans (min_le_right _ _))
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith only [h4, h']
  exact first_stage_planes_of_table P hΔ1 h1 hsmall hnum.1 (h16.trans (min_le_right _ _))
      hnum.2
    hΓ hΓ1 hsg hsgΓ hsgC heg heg1 hegΓ hTCP

end C14

end DifferentialGeometry.Geometry.Collapse
