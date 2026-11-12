module

public import DifferentialGeometry.Analysis.InnerProductSpace.RankOneSaturation
public import DifferentialGeometry.Geometry.Fibration.SlimGraphApprox
public import DifferentialGeometry.Geometry.Fibration.SlimRankTiers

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

section ModelReference

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem fderiv_sgpFullGraph_own (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (a z : ℝ) :
    fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc) a z (.inr (.inl i)) =
      sgpBlockEmbed (WithLp.toLp 2 (z, (0 : ℝ))) := by
  have hfd := fderiv_orthogonalBlocks_apply_component (sgpFullTag L Z i sgn c zsgn zc) (a := a)
    (fun t => (contDiff_sgpFullTag L Z i sgn c zsgn zc t).differentiable (by simp) _) z
    (.inr (.inl i))
  change fderiv ℝ (orthogonalBlocks (sgpFullTag L Z i sgn c zsgn zc)) a z (.inr (.inl i)) = _
  rw [hfd]
  have hmodel : sgpFullTag L Z i sgn c zsgn zc (.inr (.inl i)) =
      fun y => sgpBlockEmbed (WithLp.toLp 2 (y, (1 : ℝ))) := by
    funext y
    simp [sgpFullTag, sgpSlimModelBlock, sgpBlockEmbed_apply]
  have hG : DifferentiableAt ℝ (fun y : ℝ => (WithLp.toLp 2 (y, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) a :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.differentiableAt).comp a
      (differentiableAt_id.prodMk (differentiableAt_const _))
  rw [hmodel, fderiv_isometry_comp_apply sgpBlockEmbed hG z, fderiv_ownScalar_apply]

theorem model_reference (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1)
    (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hs0 : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) (a : ℝ) :
    (∀ z : ℝ, ‖z‖ ≤ ‖fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc) a z‖) ∧
      ‖fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc) a‖ ≤ sgpGraphBound := by
  refine ⟨fun z => ?_, (full_model_bounds L Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hs0
    huniq a).1⟩
  refine le_trans ?_ (PiLp.norm_apply_le _ (.inr (.inl i)))
  rw [fderiv_sgpFullGraph_own, LinearIsometry.norm_map, WithLp.prod_norm_eq_of_L2]
  change ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2)
  rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)]

end ModelReference

section Row

local instance instMetricNRVZ_SGP5 {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNRVZ_SGP5 {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCRVZ_SGP5 {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem scaled_form {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) (q : X) (c : ℝ) :
    (∀ v w : TangentSpace 𝓘(ℝ, E3) q, (c ^ 2 • g.inner q) v w = c ^ 2 * g.inner q v w) ∧
    (∀ v w : TangentSpace 𝓘(ℝ, E3) q, (c ^ 2 • g.inner q) v w = (c ^ 2 • g.inner q) w v) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E3) q, 0 ≤ (c ^ 2 • g.inner q) v v := by
  have happ : ∀ v w : TangentSpace 𝓘(ℝ, E3) q,
      (c ^ 2 • g.inner q) v w = c ^ 2 * g.inner q v w := by
    intro v w
    rw [smul_apply, smul_apply, smul_eq_mul]
  refine ⟨happ, fun v w => by rw [happ, happ, g.symm q v w], fun v => ?_⟩
  rw [happ]
  refine mul_nonneg (sq_nonneg c) ?_
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact (g.pos q v hv).le

theorem rank_metric {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) (q : X) (c : ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → ℝ) (F : X → H)
    (T : ℝ →L[ℝ] H) (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C e : ℝ} (hTC : ‖T‖ ≤ C)
    (hlow : ∃ w : TangentSpace 𝓘(ℝ, E3) q,
      c ^ 2 * g.inner q w w = 1 ∧ 9 / 10 < mvfderiv 𝓘(ℝ, E3) f q w)
    (hup : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      |mvfderiv 𝓘(ℝ, E3) f q v| ≤ 2 * Real.sqrt (c ^ 2 * g.inner q v v))
    (hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖c • mvfderiv 𝓘(ℝ, E3) F q v - T (mvfderiv 𝓘(ℝ, E3) f q v)‖ ≤
        e * Real.sqrt (c ^ 2 * g.inner q v v))
    (he : e < 2 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp (c • mvfderiv 𝓘(ℝ, E3) F q)
    Function.Surjective P ∧
      (∀ v, ‖c • mvfderiv 𝓘(ℝ, E3) F q v - (P v : H)‖ ≤ e * Real.sqrt (c ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, P k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt (c ^ 2 * g.inner q v v) ≤ ‖P v‖) ∧
      ∀ v, ‖P v‖ ≤ 3 * C * Real.sqrt (c ^ 2 * g.inner q v v) := by
  intro P
  obtain ⟨hBapp, hBs, hBp⟩ := scaled_form g q c
  have hlow' : ∃ w, (c ^ 2 • g.inner q) w w = 1 ∧ 9 / 10 < mvfderiv 𝓘(ℝ, E3) f q w := by
    obtain ⟨w, hw1, hw⟩ := hlow
    exact ⟨w, by rw [hBapp]; exact hw1, hw⟩
  have hup' : ∀ v, |mvfderiv 𝓘(ℝ, E3) f q v| ≤ 2 * Real.sqrt ((c ^ 2 • g.inner q) v v) := by
    intro v
    rw [hBapp]
    exact hup v
  have hD' : ∀ v, ‖(c • mvfderiv 𝓘(ℝ, E3) F q) v - T (mvfderiv 𝓘(ℝ, E3) f q v)‖ ≤
      e * Real.sqrt ((c ^ 2 • g.inner q) v v) := by
    intro v
    rw [hBapp, smul_apply]
    exact hD v
  obtain ⟨k1, k2, k3, k4⟩ := surjective_orthogonalProjection_comp_of_close (c ^ 2 • g.inner q) hBs hBp T hT hTC
    (mvfderiv 𝓘(ℝ, E3) f q) hlow' hup' (c • mvfderiv 𝓘(ℝ, E3) F q) hD' he heC
  refine ⟨k1, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · have h := k2 v
    rw [hBapp, smul_apply] at h
    exact h
  · have h := k3 v (fun k hk => by rw [hBapp, hv k hk, mul_zero])
    rw [hBapp] at h
    exact h
  · have h := k4 v
    rw [hBapp] at h
    exact h

private theorem sgp05_row_radius_eq (Δ r : ℝ) :
    95 / 100 * (1000000 * Δ) * r = 950000 * Δ * r := by
  ring

private theorem sgp05_row_scalar_bounds {θ eg C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (heg1 : eg < 1 / 100) (hG : 4000 ≤ C) :
    θ ^ 2 / 10 ^ 6 < 1 / 100 ∧ eg < 2 / 5 ∧ eg ≤ C := by
  refine ⟨?_, heg1.trans (by norm_num),
    heg1.le.trans ((by norm_num : (1 / 100 : ℝ) ≤ 4000).trans hG)⟩
  have hsq : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [hsq]

private theorem sgp05_rank_at_preimage_SGP5 {Δ eg : ℝ} (hΔ : 1 ≤ Δ)
    (he25 : eg < 2 / 5) (heC : eg ≤ sgpGraphBound)
    (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    (hσs : 0 < σs) (hσ1 : σs < 1 / 100)
    (hβref : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (1 / 2 / 100))
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hSG : ∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤
              8 * 10 ^ 5 * Δ →
            ‖(ρ i.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
              sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc
                ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
                fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
                  ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)
                  (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1
                    ((Set.Finite.mem_toFinset _).mp i.2)).coord x w)‖ ≤
                eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w)) :
    ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
              7 * (10 ^ 5 * Δ) →
            ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
              cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
            let Tx := fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
              ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
            let Pq := Tx.range.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
            Function.Surjective Pq ∧
            (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
              eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
            (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
              1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
            ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have h78 : 7 * (10 ^ 5 * Δ) ≤ 8 * 10 ^ 5 * Δ := by
    rw [mul_assoc 8]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by norm_num) hΔ0.le)
  intro p hp hηp q hpq Tx Pq
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hηp8 : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
      8 * 10 ^ 5 * Δ := hηp.trans h78
  have hfm := slim_cutoff_and_coord_eq_of_cgpProjMap_eq P.toLocalChartFamily P.zero i hp hηp8 hpq
  obtain ⟨hcut, hηq⟩ := hfm
  have hqts : q ∈ tsupport (P.slim.cutoff i.1) := by
    apply subset_tsupport
    rw [Function.mem_support, hcut]
    exact one_ne_zero
  have hfc := slim_row P.toLocalChartFamily hΔ0 hi
  obtain ⟨h1, h2, h3, -⟩ := hfc
  have hqL : q ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) := h3 (h2 (h1 hqts))
  have hqD : q ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1) := by
    rw [sgp05_row_radius_eq]
    exact h2 (h1 hqts)
  have hηq8 : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q| ≤
      8 * 10 ^ 5 * Δ := by rw [hηq]; exact hηp8
  have hSGq := (hSG q hqL hηq8).2
  have hrb := slim_reference_bounds P.slim hΔ hσs hσ1 hβref hi hqD
  obtain ⟨hlow, hup⟩ := hrb
  have hs01 := slim_comparison_list P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT hσs.le hσ1.le hi
  obtain ⟨-, -, -, huniq, hzero01, -⟩ := hs01
  have hs0 : ∀ k (hk : k ∈ P.zero.centres),
      sgpZeroMeets P.zero (Δ := Δ) (ρ := ρ) i.1 k hk → 1 ≤ (P.zero.zero k hk).radius / ρ i.1 :=
    fun k hk hm => (one_le_div_twenty hΔ hT).trans (hzero01 k hk hm).1
  have hmr := model_reference P.toLocalChartFamily P.zero hΔ hΛ hLΛ i sgn c
    zsgn zc hsgn hzsgn hs0 huniq ((P.slim.centre i.1 hi).coord p)
  obtain ⟨hTlow, hTC⟩ := hmr
  have hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
      fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
        ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
        (mvfderiv 𝓘(ℝ, E3)
          (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q v)‖ ≤
      eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) := by
    intro v
    rw [← hηq]
    exact hSGq v
  have hrk := rank_metric g q (ρ i.1)⁻¹
    (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord
    (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
    Tx hTlow hTC hlow hup hD he25 heC
  exact hrk

theorem slim_rank {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (heg : 0 < eg)
    (heg1 : eg < 1 / 100) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartAtlasWithSlimValueAndZeroShell X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset, ∃ sgn c zsgn zc : X → ℝ,
          (∀ j, |sgn j| ≤ 1) ∧ (∀ k, |zsgn k| ≤ 1) ∧
          (∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤
              8 * 10 ^ 5 * Δ →
            ‖(ρ i.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
              sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc
                ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
                fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
                  ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)
                  (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1
                    ((Set.Finite.mem_toFinset _).mp i.2)).coord x w)‖ ≤
                eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w)) ∧
          ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
              7 * (10 ^ 5 * Δ) →
            ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
              cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
            let Tx := fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
              ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
            let Pq := Tx.range.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
            Function.Surjective Pq ∧
            (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
              eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
            (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
              1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
            ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) := by
  obtain ⟨θ, hθ, hθ1, Lc, η₀, hLc, hη₀, hrow⟩ := slim_model_approximation hΔ hβ₂ hβ₂1 heg heg1
  have hG := four_le_sgpGraphBound
  obtain ⟨hθ2, he25, heC⟩ := sgp05_row_scalar_bounds hθ hθ1 heg1 hG
  refine ⟨θ, hθ, hθ1, Lc, min η₀ (min (1 / (1000 * (1000000 * Δ))) (1 / 2 / 100)), hLc,
    lt_min hη₀ (lt_min (by positivity) (by norm_num)), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr i
  have hrowP := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz P hβ2 (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ he hT
    hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  have hrowi := hrowP i
  obtain ⟨sgn, c, zsgn, zc, hsgn, hzsgn, hSG⟩ := hrowi
  refine ⟨sgn, c, zsgn, zc, hsgn, hzsgn, hSG, ?_⟩
  exact sgp05_rank_at_preimage_SGP5 hΔ he25 heC X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz P hΛ hLΛ he hT hσs (hσθ.trans hθ2)
    (hβ1.trans (min_le_right _ _)) i sgn c zsgn zc hsgn hzsgn hSG

end Row

end DifferentialGeometry.Geometry.Collapse
