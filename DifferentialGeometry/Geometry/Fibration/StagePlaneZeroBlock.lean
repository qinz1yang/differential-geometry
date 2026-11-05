module

public import DifferentialGeometry.Geometry.Fibration.StagePlaneTypes
public import DifferentialGeometry.Geometry.Fibration.ZeroBlockIsolation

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

local instance instMetricNC14_PLNz {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNz {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNz {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem zero_chain (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) {p q : X}
    {x y : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)}
    (hpx : cgpProjMap L Z (gafStageTags L Z st) p = x) (hx : x ∈ gafCloud L Z st)
    (hy : y ∈ gafCloud L Z st) (hqy : cgpProjMap L Z (gafStageTags L Z st) q = y)
    (hmeet : (closedBall y (80 * εc⁻¹ * (σ * ρ (sel y))) ∩
      ball x (8 * εc⁻¹ * (σ * ρ (sel x)))).Nonempty) :
    27 / 125 * ρ p ≤ ρ q := by
  classical
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hεi : 0 < εc⁻¹ := inv_pos.mpr hε
  have hrx := hρ (sel x)
  have hry := hρ (sel y)
  have h1 := mem_closedBall.mp hz1
  have h2 := mem_ball.mp hz2
  have hσ : 0 < σ := by
    by_contra h
    push Not at h
    have h3 : σ * ρ (sel x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hrx.le
    have h4 : 8 * εc⁻¹ * (σ * ρ (sel x)) ≤ 0 := by nlinarith
    linarith [dist_nonneg (x := z) (y := x)]
  have hd : dist y x ≤ 88 * εc⁻¹ * max (σ * ρ (sel y)) (σ * ρ (sel x)) := by
    have h3 : dist y x ≤ dist z y + dist z x := dist_triangle_left y x z
    have hm1 : σ * ρ (sel y) ≤ max (σ * ρ (sel y)) (σ * ρ (sel x)) := le_max_left _ _
    have hm2 : σ * ρ (sel x) ≤ max (σ * ρ (sel y)) (σ * ρ (sel x)) := le_max_right _ _
    nlinarith
  have hΔ0 : (0 : ℝ) ≤ Δ := by linarith
  have hxT := gafCloud_subset_enlarged L Z hΔ0 st hx
  have hyT := gafCloud_subset_enlarged L Z hΔ0 st hy
  have hLs : 88 * εc⁻¹ * σ ≤ 1 / 5 := by
    have : εc⁻¹ * σ ≤ 1 / 10000 := by
      rw [inv_mul_le_iff₀ hε]
      linarith
    nlinarith
  have hmcb := (gafCloud_mcb L Z hΔ hΛ hsmall st sel hsel hσ.le (by positivity) hLs x hxT y
    hyT hd).1
  have h5 : 3 / 5 * ρ (sel x) ≤ ρ (sel y) := by
    have h6 : σ * (3 / 5 * ρ (sel x)) ≤ σ * ρ (sel y) := by
      have : σ * ρ (sel x) / (5 / 3) = σ * (3 / 5 * ρ (sel x)) := by ring
      linarith
    exact le_of_mul_le_mul_left h6 hσ
  have h7 := gafCloud_preimage_ratio L Z hΔ hΛ hsmall st sel hsel x hx p
    (by rw [gafStageQ_starProjection_globalMap]; exact hpx)
  have hsel' : ∀ w ∈ gafCloudEnlarged L Z st,
      cgpProjMap L Z (gafStageTags L Z st) (Function.update sel y q w) = w := by
    intro w hw
    by_cases hwy : w = y
    · subst hwy
      rw [Function.update_self]
      exact hqy
    · rw [Function.update_of_ne hwy]
      exact hsel w hw
  have h8 := gafCloud_preimage_ratio L Z hΔ hΛ hsmall st (Function.update sel y q) hsel' y hy
    (sel y) (by rw [gafStageQ_starProjection_globalMap]; exact hsel y hyT)
  rw [Function.update_self] at h8
  nlinarith

end Generic

section R

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNR_PLNz
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNR_PLNz
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCR_PLNz
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem zero_meet_absurd
    (P : LocalChartAtlasWithResidual X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr) {k : X}
    (hk : k ∈ P.zero.centres) {a z : X} {Cr : ℝ}
    (hz : z ∈ tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)))
    (hza : dist z a < Cr * ρ a) (hC : Λ * Cr ≤ 1 / 4)
    (hρa : 80 / 3 * ((P.zero.zero k hk).radius / T) < ρ a) : False := by
  have h1 := zero_cutoff_scale_bound P hT he hεr hk hz
  have h2 := (scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ a) hza hC).1
  have h3 : 20 * (P.zero.zero k hk).radius / T = 20 * ((P.zero.zero k hk).radius / T) := by ring
  linarith

end R

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

open Classical in
theorem FirstStagePlanes.zero_block
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x y :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 0)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p)
    (hy : y ∈ gafCloud P.toLocalChartFamily P.zero 0)
    (hmeet : (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
      ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty) :
    blockProjCLM (V
        := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) y = 0 ∧
      A.plane y ≤ LinearMap.ker ((blockProjCLM (V
          := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have hR := (P.zero.zero k.1 hk).radius_pos
  have hRT : 0 < (P.zero.zero k.1 hk).radius / T := div_pos hR hT
  set q := A.pre ⟨y, hy⟩ with hqdef
  set a := A.ref ⟨y, hy⟩ with hadef
  obtain ⟨hqa, -, hqy⟩ := A.pre_spec ⟨y, hy⟩
  have hqy' : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
      q = y := hqy
  have hsel := A.toStagePlaneData.rsel_spec x₀ _ fun z => (A.rpre_spec z).2
  have hchain := zero_chain P.toLocalChartFamily P.zero hΔ hΛ hsmall 0 (A.rsel x₀) hsel hε
    hσε hpx hx hy hqy' hmeet
  have hρp' : 200 * ((P.zero.zero k.1 hk).radius / T) < ρ p := by
    have : 200 * (P.zero.zero k.1 hk).radius / T = 200 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hρp, this]
  have hρq : 20 * (P.zero.zero k.1 hk).radius / T < ρ q := by
    have : 20 * (P.zero.zero k.1 hk).radius / T = 20 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hchain, hρp', hRT, this]
  have hsa := scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ a.1) (mem_ball.mp hqa)
    (by nlinarith only [hLΛ, hΔ, hΛ] : Λ * (200) ≤ 1 / 4)
  have hρa : 80 / 3 * ((P.zero.zero k.1 hk).radius / T) < ρ a.1 := by
    linarith only [hchain, hρp', hRT, hsa.2]
  refine ⟨?_, ?_⟩
  · have hz := original_zero_block P.toLocalChartAtlasWithResidual hT he hεr k hρq
    rw [blockProjCLM_apply, ← hqy']
    change blockRestrict _ (cgpGlobalMap P.toLocalChartFamily P.zero q) _ = 0
    rw [blockRestrict_apply]
    split_ifs
    · exact hz
    · rfl
  have habs : (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∉
      tcpListedTags P.toLocalChartFamily P.zero a.1 := by
    intro h
    obtain ⟨z, hz, hza⟩ := (mem_tcpListedTags (i := a.1)).mp h
    exact zero_meet_absurd P.toLocalChartAtlasWithResidual hΛ hT he hεr hk hz (mem_ball.mp hza)
      (by nlinarith only [hLΛ, hΔ, hΛ]) hρa
  rw [A.toStagePlaneData.plane_of_mem hy]
  refine stagePlane_le_ker_proj A.model A.prune A.coord a q _ ?_
    (Eventually.of_forall fun u => ?_)
  · refine (A.prune a).differentiableAt.comp _ ?_
    rw [A.model_eq a]
    exact ((contDiff_tcpModelGraph _ _ _ _ _ _ _ _ _ _ _).differentiable (by simp)) _
  · beta_reduce
    rw [A.prune_eq a, A.model_eq a, Function.comp_apply, blockRestrict_apply]
    split_ifs
    · change tcpModelComponent P.toLocalChartFamily P.zero a.1
        (tcpListedTags P.toLocalChartFamily P.zero a.1) (tcpListedEdges P.toLocalChartFamily a.1)
        (A.Ac a) (A.cc a) (A.scalarLinearCoefficient a) (A.c1 a) (A.Bτ a) (A.cτ a) (.inr (.inr (.inr (.inl k)))) u = 0
      simp only [tcpModelComponent, habs, ite_false]
      rfl
    · rfl

open Classical in
theorem EdgeStagePlanes.zero_block
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x y :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p)
    (hy : y ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (hmeet : (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
      ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty) :
    blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inr (.inr (.inl k)))) y = 0 ∧
      A.plane y ≤ LinearMap.ker ((blockProjCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have hR := (P.zero.zero k.1 hk).radius_pos
  have hRT : 0 < (P.zero.zero k.1 hk).radius / T := div_pos hR hT
  set q := A.pre ⟨y, hy⟩ with hqdef
  set a := A.ref ⟨y, hy⟩ with hadef
  obtain ⟨hqa, -, -, hqy⟩ := A.pre_spec ⟨y, hy⟩
  have hsel := A.toStagePlaneData.rsel_spec x₀ _ fun z => (A.rpre_spec z).2
  have hchain := zero_chain P.toLocalChartFamily P.zero hΔ hΛ hsmall 1 (A.rsel x₀) hsel hε hσε
    hpx hx hy hqy hmeet
  have hρp' : 200 * ((P.zero.zero k.1 hk).radius / T) < ρ p := by
    have : 200 * (P.zero.zero k.1 hk).radius / T = 200 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hρp, this]
  have hρq : 20 * (P.zero.zero k.1 hk).radius / T < ρ q := by
    have : 20 * (P.zero.zero k.1 hk).radius / T = 20 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hchain, hρp', hRT, this]
  have hsa := scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ a.1) (mem_ball.mp hqa)
    (by nlinarith only [hLΛ] : Λ * (100 * Δ) ≤ 1 / 4)
  have hρa : 80 / 3 * ((P.zero.zero k.1 hk).radius / T) < ρ a.1 := by
    linarith only [hchain, hρp', hRT, hsa.2]
  refine ⟨?_, ?_⟩
  · have hz := original_zero_block P.toLocalChartAtlasWithResidual hT he hεr k hρq
    have hqy' : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        q = y := hqy
    rw [blockProjCLM_apply, ← hqy']
    change blockRestrict _ (cgpGlobalMap P.toLocalChartFamily P.zero q) _ = 0
    rw [blockRestrict_apply]
    split_ifs
    · exact hz
    · rfl
  have habs : k.1 ∉ zeroMeetingList P.zero a.1 (20 * Δ) := by
    rintro ⟨hk', z, hz, hza⟩
    exact zero_meet_absurd P.toLocalChartAtlasWithResidual hΛ hT he hεr hk' hz (mem_ball.mp hza)
      (by nlinarith only [hLΛ, hΔ, hΛ]) hρa
  rw [A.toStagePlaneData.plane_of_mem hy]
  refine stagePlane_le_ker_proj A.model A.prune A.coord a q _ ?_
    (Eventually.of_forall fun u => ?_)
  · rw [A.prune_eq a, A.model_eq a]
    exact ((ContinuousLinearMap.id ℝ _).contDiff.comp
      (contDiff_egpModelGraph _ _ _ _ _)).differentiable (by simp) _
  · rw [A.prune_eq a, A.model_eq a]
    change egpModelComponent P.toLocalChartFamily P.zero a.1 (A.sgn a) (A.trans a)
      (.inr (.inr (.inr (.inl k)))) u = 0
    simp only [egpModelComponent, habs, ite_false]
    rfl

open Classical in
theorem SlimStagePlanes.zero_block
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hT : 0 < T) (he : e < 1 / 10) (hεr : 0 ≤ 1 + εr)
    {εc σ : ℝ} (hε : 0 < εc) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (k : P.zero.finite_centres.toFinset) {p : X} {x y :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2)
    (hρp : 200 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / T < ρ p)
    (hy : y ∈ gafCloud P.toLocalChartFamily P.zero 2)
    (hmeet : (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
      ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty) :
    blockProjCLM (V
        := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) y = 0 ∧
      A.plane y ≤ LinearMap.ker ((blockProjCLM (V
          := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inr (.inl k)))) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
              (ℝ² × ℝ)) :
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                      (ℝ² × ℝ)) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have hR := (P.zero.zero k.1 hk).radius_pos
  have hRT : 0 < (P.zero.zero k.1 hk).radius / T := div_pos hR hT
  set q := A.pre ⟨y, hy⟩ with hqdef
  set a := A.ref ⟨y, hy⟩ with hadef
  obtain ⟨hqa, -, hqy⟩ := A.pre_spec ⟨y, hy⟩
  have hqy' : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
      q = y := hqy
  have hsel := A.toStagePlaneData.rsel_spec x₀ _ fun z => (A.rpre_spec z).2
  have hchain := zero_chain P.toLocalChartFamily P.zero hΔ hΛ hsmall 2 (A.rsel x₀) hsel hε
    hσε hpx hx hy hqy' hmeet
  have hρp' : 200 * ((P.zero.zero k.1 hk).radius / T) < ρ p := by
    have : 200 * (P.zero.zero k.1 hk).radius / T = 200 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hρp, this]
  have hρq : 20 * (P.zero.zero k.1 hk).radius / T < ρ q := by
    have : 20 * (P.zero.zero k.1 hk).radius / T = 20 * ((P.zero.zero k.1 hk).radius / T) := by
      ring
    linarith only [hchain, hρp', hRT, this]
  have hsa := scale_mem_of_dist_lt P.lipschitz_scale hΛ (hρ a.1) (mem_ball.mp hqa)
    (by nlinarith only [hLΛ] : Λ * (10 ^ 6 * Δ) ≤ 1 / 4)
  have hρa : 80 / 3 * ((P.zero.zero k.1 hk).radius / T) < ρ a.1 := by
    linarith only [hchain, hρp', hRT, hsa.2]
  refine ⟨?_, ?_⟩
  · have hz := original_zero_block P.toLocalChartAtlasWithResidual hT he hεr k hρq
    rw [blockProjCLM_apply, ← hqy']
    change blockRestrict _ (cgpGlobalMap P.toLocalChartFamily P.zero q) _ = 0
    rw [blockRestrict_apply]
    split_ifs
    · exact hz
    · rfl
  have habs : ¬ sgpZeroMeets P.zero (Δ := Δ) (ρ := ρ) a.1 k.1
      ((Set.Finite.mem_toFinset _).mp k.2) := by
    rintro ⟨z, hz, hza⟩
    exact zero_meet_absurd P.toLocalChartAtlasWithResidual hΛ hT he hεr hk hz (mem_ball.mp hza)
      (by nlinarith only [hLΛ, hΔ, hΛ]) hρa
  rw [A.toStagePlaneData.plane_of_mem hy]
  refine stagePlane_le_ker_proj A.model A.prune A.coord a q _ ?_
    (Eventually.of_forall fun u => ?_)
  · rw [A.prune_eq a, A.model_eq a]
    exact ((ContinuousLinearMap.id ℝ _).contDiff.comp
      (contDiff_sgpFullGraph _ _ _ _ _ _ _)).differentiable (by simp) _
  · rw [A.prune_eq a, A.model_eq a]
    change sgpZeroModelBlock P.toLocalChartFamily P.zero a (A.zsgn a) (A.ztrans a) k u = 0
    unfold sgpZeroModelBlock
    rw [ite_eq_right habs]

open Classical in
theorem FirstStagePlanes.small_block_zero
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg)
    (a : P.toLocalChartFamily.circle.finite_centres.toFinset)
        (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ ρ a.1 / 2) (u : ℝ²) :
    (A.prune a ∘ A.model a) u (cgpMarkerTag P.toLocalChartFamily P.zero c) = 0 := by
  rw [Function.comp_apply, A.prune_eq a, blockRestrict_apply,
    ite_eq_right (firstKeep_marker P.toLocalChartFamily P.zero c hc)]

theorem FirstStagePlanes.small_block_plane
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
        (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 0)
    (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ ρ (A.ref ⟨x, hx⟩).1 / 2) :
    A.plane x ≤ LinearMap.ker ((blockProjCLM (V
        := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero c) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
                (ℝ² × ℝ)) :
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                        (ℝ² × ℝ)) := by
  rw [A.toStagePlaneData.plane_of_mem hx]
  refine stagePlane_le_ker_proj A.model A.prune A.coord _ _ _ ?_
    (Eventually.of_forall fun u => A.small_block_zero _ c hc u)
  refine (A.prune _).differentiableAt.comp _ ?_
  rw [A.model_eq]
  exact ((contDiff_tcpModelGraph _ _ _ _ _ _ _ _ _ _ _).differentiable (by simp)) _

theorem EdgeStagePlanes.small_block_zero
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes P Γ sg eg) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (a : P.toLocalChartFamily.edge.finite_centres.toFinset)
        (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ 99 / 100 * ρ a.1) (u : ℝ) :
    (A.prune a ∘ A.model a) u (cgpMarkerTag P.toLocalChartFamily P.zero c) = 0 := by
  classical
  have hra := hρ a.1
  rw [Function.comp_apply, A.prune_eq a, A.model_eq a]
  rcases c with j | j | j
  · rfl
  · have hS : j.1 ∉ egpSlimList P.toLocalChartFamily a.1 := by
      intro hS
      have h1 := egpSlimList_ratio P.toLocalChartFamily hΔ hΛ hLΛ hS
      change ρ j.1 ≤ 99 / 100 * ρ a.1 at hc
      linarith
    change egpModelComponent P.toLocalChartFamily P.zero a.1 (A.sgn a) (A.trans a)
      (.inr (.inl j)) u = 0
    simp only [egpModelComponent, hS, ite_false]
    rfl
  · have hja : j.1 ≠ a.1 := by
      intro hja
      change ρ j.1 ≤ 99 / 100 * ρ a.1 at hc
      rw [hja] at hc
      linarith
    have hS : j.1 ∉ egpEdgeList P.toLocalChartFamily a.1 := by
      intro hS
      have h1 := egpEdgeList_ratio P.toLocalChartFamily hΔ hΛ hLΛ hS
      change ρ j.1 ≤ 99 / 100 * ρ a.1 at hc
      linarith
    change egpModelComponent P.toLocalChartFamily P.zero a.1 (A.sgn a) (A.trans a)
      (.inr (.inr (.inl j))) u = 0
    simp only [egpModelComponent, hja, hS, ite_false]
    rfl

theorem EdgeStagePlanes.small_block_plane
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes P Γ sg eg) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
        (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ 99 / 100 * ρ (A.ref ⟨x, hx⟩).1) :
    A.plane x ≤ LinearMap.ker ((blockProjCLM (V
        := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero c) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
                (ℝ² × ℝ)) :
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                        (ℝ² × ℝ)) := by
  rw [A.toStagePlaneData.plane_of_mem hx]
  refine stagePlane_le_ker_proj A.model A.prune A.coord _ _ _ ?_
    (Eventually.of_forall fun u => A.small_block_zero hΔ hΛ hLΛ _ c hc u)
  refine (A.prune _).differentiableAt.comp _ ?_
  rw [A.model_eq]
  exact ((contDiff_egpModelGraph _ _ _ _ _).differentiable (by simp)) _

theorem SlimStagePlanes.small_block_zero
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes P Γ sg eg) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (a : P.toLocalChartFamily.slim.finite_centres.toFinset)
        (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ 99 / 100 * ρ a.1) (u : ℝ) :
    (A.prune a ∘ A.model a) u (cgpMarkerTag P.toLocalChartFamily P.zero c) = 0 := by
  classical
  have hra := hρ a.1
  rw [Function.comp_apply, A.prune_eq a, A.model_eq a]
  rcases c with j | j | j
  · rfl
  · have hja : j ≠ a := by
      rintro rfl
      change ρ j.1 ≤ 99 / 100 * ρ j.1 at hc
      linarith
    have hS : j.1 ∉ sgpSlimList P.slim a.1 := by
      intro hS
      have h1 := (sgpSlimList_bounds P.toLocalChartFamily hΔ hΛ hLΛ hS).2.1
      have h2 := (lt_div_iff₀ hra).mp h1
      change ρ j.1 ≤ 99 / 100 * ρ a.1 at hc
      linarith
    change sgpSlimModelBlock P.toLocalChartFamily a (A.sgn a) (A.trans a) j u = 0
    unfold sgpSlimModelBlock
    rw [ite_eq_right hja, ite_eq_right hS]
  · rfl

theorem SlimStagePlanes.small_block_plane
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes P Γ sg eg) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
        (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2)
    (c : RetainedMarkerIndex P.toLocalChartFamily)
    (hc : ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ 99 / 100 * ρ (A.ref ⟨x, hx⟩).1) :
    A.plane x ≤ LinearMap.ker ((blockProjCLM (V
        := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero c) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] WithLp 2
                (ℝ² × ℝ)) :
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] WithLp 2
                        (ℝ² × ℝ)) := by
  rw [A.toStagePlaneData.plane_of_mem hx]
  refine stagePlane_le_ker_proj A.model A.prune A.coord _ _ _ ?_
    (Eventually.of_forall fun u => A.small_block_zero hΔ hΛ hLΛ _ c hc u)
  refine (A.prune _).differentiableAt.comp _ ?_
  rw [A.model_eq]
  exact ((contDiff_sgpFullGraph _ _ _ _ _ _ _).differentiable (by simp)) _

end C14

end DifferentialGeometry.Geometry.Collapse
