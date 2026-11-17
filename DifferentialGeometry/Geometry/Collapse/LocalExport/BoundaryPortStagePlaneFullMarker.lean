module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortModelMarkerPlanes
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStagePlaneTypes
public import DifferentialGeometry.Geometry.Fibration.StagePlaneFullMarker
public import DifferentialGeometry.Geometry.Metric.BlockMap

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

local instance instMetricNC14_PLNm_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNm_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNm_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section Generic

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

end Generic

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem FirstStagePlaneFamily.pre_plateau
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂} {Γ sg eg : ℝ} (A : FirstStagePlaneFamily P Γ sg eg) (hΔ : 1 ≤ Δ)
            (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {εc σ : ℝ}
    (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (i : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1)) (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i.1
        ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7)
    {x y : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)}
    (hpx : projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn
        P.zero 0) p =
      x)
    (hy : y ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
    (hmeet : (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
      ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty) :
    P.circle.cutoff i.1 (A.pre ⟨y, hy⟩) = 1 ∧ A.pre ⟨y, hy⟩ ∈ ball i.1 (200 * ρ i.1) ∧
      ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i.1 ((Set.Finite.mem_toFinset _).mp i.2)
          (A.pre ⟨y, hy⟩)‖ < 351 / 49 := by
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hri := hρ i.1
  have hmemt : ∀ t : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero,
      t ∈ stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 := fun t => Finset.mem_univ t
  have hp8 : p ∈ circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8 := ⟨i, hpi, by
    change ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i.1 ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 8
    linarith⟩
  have hxT : x ∈ stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 := ⟨p, hp8, hpx⟩
  have hyT := cloud_subset_enlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ0.le 0 hy
  have hsel := A.toStagePlaneData.rsel_spec x₀ _ fun z => (A.rpre_spec z).2
  have hselm : ∀ z ∈ stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      A.rsel x₀ z ∈ circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8 := fun z hz => by
    rw [A.toStagePlaneData.rsel_of_mem x₀ hz]
    exact (A.rpre_spec ⟨z, hz⟩).1
  have hrx := hsel x hxT
  have hry := hsel y hyT
  have hcutp : P.circle.cutoff i.1 p = 1 :=
    cutoff_eq_one_of_coord_le P.toLocalChartFamilyWithEdgeFamilyOn P.zero i hpi
      (le_trans hηp (by norm_num))
  have hfullx : markerValue P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i)
      (projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
        (A.rsel x₀ x)) = ρ i.1 := by
    rw [hrx, ← hpx, marker_projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (hmemt _)]
    change ρ i.1 * P.circle.cutoff i.1 p = ρ i.1
    rw [hcutp, mul_one]
  have hmeet' : (closedBall (projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) (A.rsel x₀ y))
        (80 * εc⁻¹ * (σ * ρ (A.rsel x₀ y))) ∩
      ball (projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn
          P.zero 0)
        (A.rsel x₀ x)) (8 * εc⁻¹ * (σ * ρ (A.rsel x₀ x)))).Nonempty := by
    rw [hrx, hry]
    exact hmeet
  have hFD := dist_lt_of_fullMarker_and_meet P.toLocalChartFamilyWithEdgeFamilyOn P.zero hΔ hΛ hsmall
    (fun j : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset =>
      (.inl j : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn))
    (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) (fun _ => hmemt _)
    (fun j => {q | q ∈ ball j.1 (200 * ρ j.1) ∧
      ‖blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl j) q‖ ≤ 8})
    (fun j q hq => hq.1)
    (fun j q hq => cutoff_eq_one_of_coord_le P.toLocalChartFamilyWithEdgeFamilyOn
      P.zero j hq.1 hq.2)
    (circleCoreSet P.toLocalChartFamilyWithEdgeFamilyOn P.zero 8) (fun q hq => hq) hε hσ hσε (hselm x hxT)
    (hselm y hyT) i hfullx hmeet'
  rw [hrx, hry] at hFD
  obtain ⟨-, -, hqy⟩ := A.pre_spec ⟨y, hy⟩
  have hblk := dist_block_le_dist_blockRestrict P.toLocalChartFamilyWithEdgeFamilyOn P.zero (hmemt (.inl i))
    (A.pre ⟨y, hy⟩) p
  rw [hqy, hpx] at hblk
  have hblk' : dist (WithLp.toLp 2 ((ρ i.1 * P.circle.cutoff i.1 (A.pre ⟨y, hy⟩)) •
      blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i) (A.pre ⟨y, hy⟩),
      ρ i.1 * P.circle.cutoff i.1 (A.pre ⟨y, hy⟩)))
      (WithLp.toLp 2 ((ρ i.1 * 1) • blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i) p, ρ i.1 *
          1)) <
        ρ i.1 / 50 := by
    rw [← hcutp]
    exact lt_of_le_of_lt hblk hFD
  obtain ⟨hζ, hv⟩ := fv_of_block_dist hri le_rfl
    (by rw [mul_one]; exact hηp) hblk'
  have hcutq_ne : P.circle.cutoff i.1 (A.pre ⟨y, hy⟩) ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hdom := mem_marker_ball_of_markerCutoff_ne_zero P.toLocalChartFamilyWithEdgeFamilyOn hΔ0 (.inl i) (A.pre ⟨y, hy⟩)
      hcutq_ne
  have hv8 : ‖blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i) (A.pre ⟨y, hy⟩)‖ ≤ 8 := by linarith
  have hcutq : P.circle.cutoff i.1 (A.pre ⟨y, hy⟩) = 1 :=
    cutoff_eq_one_of_coord_le P.toLocalChartFamilyWithEdgeFamilyOn P.zero i hdom
      hv8
  exact ⟨hcutq, hdom, lt_of_lt_of_eq hv (mul_one _)⟩

open Classical in
theorem FirstStagePlaneFamily.full_marker
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂} {Γ sg eg : ℝ} (A : FirstStagePlaneFamily P Γ sg eg) (hΔ : 1 ≤ Δ)
            (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ : ℝ}
    (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (i : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1)) (hηp : ‖circleCoord P.toLocalChartFamilyWithEdgeFamilyOn i.1
        ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7)
    {x y : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)}
    (hpx : projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn
        P.zero 0) p =
      x)
    (hy : y ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
    (hmeet : (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
      ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty) :
    markerValue P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i) y = ρ i.1 ∧
      A.plane y ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
        (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i)) :
            BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  have hri := hρ i.1
  have hmemt : ∀ t : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero,
      t ∈ stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 := fun t => Finset.mem_univ t
  obtain ⟨hcutq, hdom, hv⟩ := A.pre_plateau hΔ hΛ hLΛ hε hσ hσε x₀ i hpi hηp hpx hy hmeet
  set q := A.pre ⟨y, hy⟩ with hqdef
  set a := A.ref ⟨y, hy⟩ with hadef
  obtain ⟨hqa, hηq, hqy⟩ := A.pre_spec ⟨y, hy⟩
  have hqy' : projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) q =
      y := hqy
  refine ⟨?_, ?_⟩
  · rw [← hqy', marker_projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (hmemt _)]
    change ρ i.1 * P.circle.cutoff i.1 q = ρ i.1
    rw [hcutq, mul_one]
  have hra := hρ a.1
  have hC : Λ * 200 ≤ 1 / 200 := by nlinarith
  have hratio := ratio_ge_of_common_point P.lipschitz_scale hΛ hra hri (mem_ball.mp hqa)
    (mem_ball.mp hdom) hC hC
  have hnum := plateau_numbers le_rfl (s := ρ i.1 / ρ a.1)
    (by rw [le_div_iff₀ hra]; linarith) heg0 heg
  have hTG := (A.model_tg a q hqa (by linarith)).1
  rw [A.toStagePlaneData.plane_of_mem hy]
  rintro _ ⟨h, rfl⟩
  rw [LinearMap.mem_ker]
  have hdiff : DifferentiableAt ℝ (A.model a) (A.coord a q) := by
    rw [A.model_eq a]
    exact ((contDiff_blockModelGraph _ _ _ _ _ _ _ _ _ _ _).differentiable (by simp)) _
  change blockMarkerCLM _ (fderiv ℝ (A.prune a ∘ A.model a) (A.coord a q) h) = 0
  rw [fderiv_comp _ (A.prune a).differentiableAt hdiff, (A.prune a).fderiv,
    ContinuousLinearMap.comp_apply, A.prune_eq a, blockMarkerCLM_apply, blockRestrict_apply]
  split_ifs with hkeep
  swap
  · rfl
  rw [← blockMarkerCLM_apply, A.model_eq a]
  refine tcpModelGraph_fderiv_marker_block P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1 _ _ (A.Ac a) (A.cc a)
    (A.scalarBlockLinearMap a) (A.c1 a) (A.Bτ a) (A.cτ a) i (A.coord a q) (fun hlist hia => ?_) h
  have hyt : globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q (.inl i) =
      WithLp.toLp 2 ((ρ i.1 * 1) • blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inl i) q, ρ i.1 *
          1) := by
    rw [← hcutq]
    rfl
  have hmt : (A.prune a ∘ A.model a) (A.coord a q) (.inl i) =
      scaledCutoffBlock (ρ i.1 / ρ a.1) (circleCutoffBump : ℝ² → ℝ)
        (A.Ac a (.inl i) (A.coord a q) + A.cc a (.inl i)) := by
    change A.prune a (A.model a (A.coord a q)) (.inl i) = _
    have hkeep' : (.inl i : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) ∈
        firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ a.1) := hkeep
    rw [A.prune_eq a, blockRestrict_apply, ite_eq_left hkeep', A.model_eq a]
    change modelComponent P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1
      (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1) (listedEdgeTags
          P.toLocalChartFamilyWithEdgeFamilyOn a.1)
      (A.Ac a) (A.cc a) (A.scalarBlockLinearMap a) (A.c1 a) (A.Bτ a) (A.cτ a) (.inl i) (A.coord a q) = _
    simp only [modelComponent, hia, hlist, ite_true, ite_false]
  have hcl := norm_sub_block_of_fullBlock_eq (.inl i) hTG hyt
  rw [hmt] at hcl
  exact scaledCutoffBlock_arg_lt_of_close (by positivity) hnum.1 hv.le hcl
    (by simpa using hnum.2)

end C14

end DifferentialGeometry.Geometry.Collapse
