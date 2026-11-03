module

public import DifferentialGeometry.Geometry.Fibration.StageChainWitness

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a}

theorem cgpMarkerDomain_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (a : RetainedMarkerIndex L) : cgpMarkerDomain L a ≤ 1000000 * Δ := by
  rcases a with j | j | j
  · change (200 : ℝ) ≤ 1000000 * Δ
    linarith
  · exact le_rfl
  · change 100 * Δ ≤ 1000000 * Δ
    linarith

theorem cgpMarker_domain_scale
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (a : RetainedMarkerIndex L) :
    ∀ q ∈ closedBall (cgpMarkerCentre L a) (cgpMarkerDomain L a * ρ (cgpMarkerCentre L a)),
      3 * ρ (cgpMarkerCentre L a) / 4 ≤ ρ q ∧ ρ q ≤ 5 * ρ (cgpMarkerCentre L a) / 4 := by
  intro q hq
  have hsmall' : ((Real.toNNReal Λ : NNReal) : ℝ) * cgpMarkerDomain L a ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact (mul_le_mul_of_nonneg_left (cgpMarkerDomain_le L hΔ a) hΛ).trans hsmall
  exact scale_bounds_on_closedBall L.lipschitz_scale (hρ _) hsmall' hq

theorem tsupport_cgpMarkerCutoff_subset
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (a : RetainedMarkerIndex L) :
    tsupport (cgpMarkerCutoff L a) ⊆
      closedBall (cgpMarkerCentre L a) (cgpMarkerDomain L a * ρ (cgpMarkerCentre L a)) := by
  refine (closure_mono fun p hp => cgpMarkerCutoff_ne_zero L hΔ a p hp).trans ?_
  exact closure_ball_subset_closedBall

theorem gafCloudEnlarged_two_preimages
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3) :
    ∀ x ∈ gafCloudEnlarged L Z st, ∀ q q' : X,
      cgpProjMap L Z (gafStageTags L Z st) q = x → cgpProjMap L Z (gafStageTags L Z st) q' = x →
      3 / 5 * ρ q ≤ ρ q' ∧ ρ q' ≤ 5 / 3 * ρ q := by
  classical
  intro x hx q q' hq hq'
  have : Nonempty X := ⟨q⟩
  let sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X := fun y =>
    if y = x then q else Classical.epsilon (fun p => cgpProjMap L Z (gafStageTags L Z st) p = y)
  have hsel : ∀ y ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel y) = y := by
    intro y hy
    by_cases hyx : y = x
    · simp only [sel, hyx, ↓reduceIte]
      exact hq
    · simp only [sel, hyx, ↓reduceIte]
      obtain ⟨p, -, hp⟩ := hy
      exact Classical.epsilon_spec (p := fun p => cgpProjMap L Z (gafStageTags L Z st) p = y)
        ⟨p, hp⟩
  have hselx : sel x = q := by simp only [sel, ↓reduceIte]
  have h := gafCloudEnlarged_preimage_ratio L Z hΔ hΛ hsmall st sel hsel x hx q'
    (by rw [gafStageQ_starProjection_globalMap]; exact hq')
  rw [hselx] at h
  have hq0 := hρ q
  have hq'0 := hρ q'
  constructor <;> nlinarith [h.1, h.2]

theorem support_scale_comparison
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) :
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ∀ q ∈ closedBall (cgpMarkerCentre P.toLocalChartFamily a)
        (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a)),
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ q ∧
        ρ q ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      tsupport (cgpMarkerCutoff P.toLocalChartFamily a) ⊆
        closedBall (cgpMarkerCentre P.toLocalChartFamily a)
          (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a))) ∧
    (∀ a p, 0 < cgpMarker P.toLocalChartFamily P.zero a
        (cgpGlobalMap P.toLocalChartFamily P.zero p) →
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ p ∧
        ρ p ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ p ∈ cgpRetainedCloud P.toLocalChartFamily, ∃ a,
      cgpMarker P.toLocalChartFamily P.zero a (cgpGlobalMap P.toLocalChartFamily P.zero p) =
        ρ (cgpMarkerCentre P.toLocalChartFamily a)) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      ∃ a : RetainedMarkerIndex P.toLocalChartFamily,
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) x =
          ρ (cgpMarkerCentre P.toLocalChartFamily a)) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st, ∀ q q' : X,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q = x →
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q' =
        x →
      3 / 5 * ρ q ≤ ρ q' ∧ ρ q' ≤ 5 / 3 * ρ q) ∧
    (∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p ∈ cgpRetainedCloud P.toLocalChartFamily,
      ∀ q ∈ cgpRetainedCloud P.toLocalChartFamily,
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (cgpGlobalMap P.toLocalChartFamily P.zero q) + sg * ρ p)) ∧
    (∀ (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X),
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
          (sel x) = x) →
      ∀ sg L' : ℝ, 0 ≤ sg → 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      ∀ y ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        dist y x ≤ L' * max (sg * ρ (sel y)) (sg * ρ (sel x)) →
        sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel y) ∧ sg * ρ (sel y) ≤ (5 / 3) * (sg * ρ (sel x)))
      ∧
    ∀ p q : X, |ρ p - ρ q| ≤ dist (cgpGlobalMap P.toLocalChartFamily P.zero p)
      (cgpGlobalMap P.toLocalChartFamily P.zero q) := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hAS, hfull, hrad⟩ := retained_cloud_marker_radius_bounds P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall
  have h07 := retained_cloud_radius_comparison P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall (L' := 0) (sg := 0)
    le_rfl le_rfl (by norm_num)
  refine ⟨fun a => cgpMarker_domain_scale P.toLocalChartFamily hΔ hΛ hsmall a,
    fun a => tsupport_cgpMarkerCutoff_subset P.toLocalChartFamily hΔ0 a, hAS, hfull,
    fun st => ?_, fun st => gafCloudEnlarged_two_preimages P.toLocalChartFamily P.zero hΔ hΛ
      hsmall st, hrad,
    fun st sel hsel sg L' hsg hL' hLsg => gafCloud_mcb P.toLocalChartFamily P.zero hΔ hΛ hsmall
      st sel hsel hsg hL' hLsg, h07.2.2.1⟩
  fin_cases st
  · exact gafCloudEnlarged_fullMarker_zero P
  · exact gafCloudEnlarged_fullMarker_one P.toLocalChartFamily P.zero hΔ hΛ hsmall
  · exact gafCloudEnlarged_fullMarker_two P.toLocalChartFamily P.zero hΔ hΛ hsmall

end DifferentialGeometry.Geometry.Collapse
