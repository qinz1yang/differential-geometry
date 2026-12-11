module

public import DifferentialGeometry.Analysis.InnerProductSpace.RankOneSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeCloud
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraph

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section EdgeGraphFull

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open Classical in
theorem edgeGraph_full {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edge.centres,
          ∃ sgn c : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ContDiff ℝ ∞ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) ∧
            (∀ a, ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a‖ ≤
                egpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)) a‖ ≤
                egpGraphConst) ∧
            (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a v‖) ∧
            (∀ a, DifferentialGeometry.Geometry.Metric.blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
              (egpModelGraph P.toLocalChartFamily P.zero i sgn c a) =
                egpModelGraph P.toLocalChartFamily P.zero i sgn c a) ∧
            ∀ x ∈ ball i (100 * Δ * ρ i), |P.edge.coord i x| ≤ 8 * Δ →
              cgpHeight P.toLocalChartFamily x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
                egpModelGraph P.toLocalChartFamily P.zero i sgn c (P.edge.coord i x)‖ < eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
                  fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ < eg := by
  obtain ⟨Lc, η₀, hLc, hη₀, h6⟩ := exists_edge_graph_comparison hΔ hβ₂ hβ₂1 heg heg1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨sgn, c, hsgn, hEG⟩ := h6 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz P.toLocalChartAtlasWithSlimValueAndZeroShell hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs
    he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨hsm, -, hQ, hbd⟩ := edgeGraph_model P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ hμ hτ he hT hi sgn c
    hsgn
  exact ⟨sgn, c, hsgn, hsm, hbd,
    fun a v => egpModelGraph_lower_bound P.toLocalChartFamily P.zero hi sgn c a v, hQ, hEG⟩

end EdgeGraphFull

theorem one_le_egpGraphConst : 1 ≤ egpGraphConst := by
  have h1 := edgeSlimListCountBound_pos
  have h2 := one_le_egpProfileConst
  unfold egpGraphConst
  nlinarith

theorem sigma_small {eg σ : ℝ} (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hσ : σ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8) : σ < 1 / 20 := by
  have hC := one_le_egpGraphConst
  have hx0 : 0 < eg / (20 * egpGraphConst) := by positivity
  have hx1 : eg / (20 * egpGraphConst) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hx2 : (eg / (20 * egpGraphConst)) ^ 2 < 1 := by nlinarith
  linarith

section Point

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem rank_point
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (hΔ : 1 ≤ Δ) (hσ : σc < 1 / 20) (hbL : b ≤ 1 / (1000 * (1000000 * Δ))) {eg Cd : ℝ}
    (heg1 : eg < 1 / 100) (hCd : 1 ≤ Cd) {i : X} (hi : i ∈ L.edge.centres)
    (Φ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) (hΦC : ∀ a, ‖fderiv ℝ Φ a‖ ≤ Cd)
    (hΦlow : ∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ Φ a v‖)
    (hEG : ∀ x ∈ ball i (100 * Δ * ρ i), |L.edge.coord i x| ≤ 8 * Δ →
      cgpHeight L x ≤ 8 * Δ → ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) x w -
          fderiv ℝ Φ (L.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w)‖ < eg)
    {p : X} (hp : p ∈ ball i (100 * Δ * ρ i)) (hηp : |L.edge.coord i p| ≤ 8 * Δ)
    (htp : cgpHeight L p ≤ 8 * Δ) {q : X}
    (hpq : cgpProjMap L Z (cgpEdgeProjectionTags L Z) q = cgpProjMap L Z (cgpEdgeProjectionTags L Z) p) :
    L.edge.coord i q = L.edge.coord i p ∧
      (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w -
          (LinearMap.range (fderiv ℝ Φ (L.edge.coord i p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))).starProjection
            ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w)‖ < eg) ∧
      (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
        ‖(LinearMap.range (fderiv ℝ Φ (L.edge.coord i p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))).starProjection
            ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w)‖ ≤ 3 * Cd) ∧
      (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
        1 / 2 ≤ ‖(LinearMap.range (fderiv ℝ Φ (L.edge.coord i p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))).starProjection
            ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w₀)‖) ∧
      ∀ k ∈ LinearMap.range (fderiv ℝ Φ (L.edge.coord i p) :
          ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)),
        ∃ w : TangentSpace 𝓘(ℝ, E3) q,
          (LinearMap.range (fderiv ℝ Φ (L.edge.coord i p) :
            ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))).starProjection
            ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w) = k := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  let j : L.edge.finite_centres.toFinset := ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  have hcutp : L.edge.cutoff j.1 p = 1 := L.edge.cutoff_eq_one_of_le hΔ0 hi hp hηp htp
  have hex := exact_coordinate L Z j hcutp hpq
  obtain ⟨hcutq, hηq⟩ := hex
  have hle := L.edge.le_of_cutoff_eq_one hΔ0 hcutq
  obtain ⟨-, hq100, hηq8, htq⟩ := hle
  have hEGq := hEG q hq100 hηq8 htq
  change L.edge.coord i q = L.edge.coord i p at hηq
  simp only [hηq] at hEGq
  have href := reference_bounds_wide L.edge hΔ hσ hbL hi hq100
  obtain ⟨⟨w₀, hw₀, hw₀η⟩, hup⟩ := href
  let Tq : ℝ →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) :=
    fderiv ℝ Φ (L.edge.coord i p)
  have hT : ∀ z : ℝ, |z| ≤ ‖Tq z‖ := fun z => by
    have := hΦlow (L.edge.coord i p) z
    rwa [Real.norm_eq_abs] at this
  have hTC : ‖Tq‖ ≤ Cd := hΦC _
  have hunit : ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
      |mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) q w| ≤ 2 := fun w hw => by
    have h := hup w
    rw [hw, Real.sqrt_one, mul_one] at h
    exact h
  have hrk := fun w (hw : (ρ i)⁻¹ ^ 2 * g.inner q w w = 1) =>
    starProjection_range_bounds_of_rank_one Tq hT hTC (hEGq w hw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hηq
  · intro w hw
    with_reducible exact (hrk w hw).1
  · intro w hw
    obtain ⟨-, -, -, h4⟩ := hrk w hw
    have h2 := hunit w hw
    have h5 : Cd * |mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) q w| ≤ Cd * 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · refine ⟨w₀, hw₀, ?_⟩
    obtain ⟨-, -, h3, -⟩ := hrk w₀ hw₀
    have h6 := le_abs_self (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) q w₀)
    linarith
  · obtain ⟨-, -, h3, -⟩ := hrk w₀ hw₀
    have h6 := le_abs_self (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) q w₀)
    refine rank_one_starProjection_surjective (w₀ := w₀) Tq
      (fun w : TangentSpace 𝓘(ℝ, E3) q =>
        (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w) ?_ ?_
    · intro c w
      simp only [map_smul]
      exact smul_comm _ _ _
    · intro h0
      rw [h0, norm_zero] at h3
      linarith

theorem units
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : X) {q : X}
    (v : TangentSpace 𝓘(ℝ, E3) q) (hv : g.inner q v v = 1) :
    (ρ i)⁻¹ ^ 2 * g.inner q (ρ i • v) (ρ i • v) = 1 ∧
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q (ρ i • v) =
        mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q v := by
  have hri := (hρ i).ne'
  refine ⟨?_, ?_⟩
  · rw [SmoothRiemannianMetric.metric_inner_smul_self, hv, mul_one, ← mul_pow, inv_mul_cancel₀ hri, one_pow]
  · rw [map_smul, smul_smul, inv_mul_cancel₀ hri, one_smul]

end Point

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open Classical in
theorem edge_cloud_rank {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edge.centres,
          ∃ sgn c : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ContDiff ℝ ∞ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) ∧
            (∀ a, ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a‖ ≤
                egpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)) a‖ ≤
                egpGraphConst) ∧
            (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a v‖) ∧
            (∀ a, DifferentialGeometry.Geometry.Metric.blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
              (egpModelGraph P.toLocalChartFamily P.zero i sgn c a) =
                egpModelGraph P.toLocalChartFamily P.zero i sgn c a) ∧
            (∀ x ∈ ball i (100 * Δ * ρ i), |P.edge.coord i x| ≤ 8 * Δ →
              cgpHeight P.toLocalChartFamily x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
                egpModelGraph P.toLocalChartFamily P.zero i sgn c (P.edge.coord i x)‖ < eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
                  fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ < eg) ∧
            ∀ p ∈ ball i (100 * Δ * ρ i), |P.edge.coord i p| ≤ 8 * Δ →
              cgpHeight P.toLocalChartFamily p ≤ 8 * Δ → ∀ q : X,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q =
                cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p →
              P.edge.coord i q = P.edge.coord i p ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
                  (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
              (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
                1 / 2 ≤ ‖(LinearMap.range (fderiv ℝ
                    (egpModelGraph P.toLocalChartFamily P.zero i sgn c) (P.edge.coord i p) :
                    ℝ →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
                    ).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                      (cgpProjMap P.toLocalChartFamily P.zero
                        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
              ∀ k ∈ LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                  (P.edge.coord i p) : ℝ →ₗ[ℝ]
                    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                ∃ w : TangentSpace 𝓘(ℝ, E3) q,
                  (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k := by
  obtain ⟨Lc, η₀, hLc, hη₀, h6⟩ := edgeGraph_full hΔ hβ₂ hβ₂1 heg heg1
  have hC1 := one_le_egpGraphConst
  have hL0 : (0 : ℝ) < 1 / (1000 * (1000000 * Δ)) := by
    have : (0 : ℝ) < Δ := by linarith
    positivity
  refine ⟨Lc, min η₀ (1 / (1000 * (1000000 * Δ))), hLc, lt_min hη₀ hL0, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  have hσ := sigma_small heg heg1 hσc
  have hbL : b ≤ 1 / (1000 * (1000000 * Δ)) := hb.trans (min_le_right _ _)
  have h6P := h6 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ hμ hτ hσc hμΔ
    hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have h6i := h6P i hi
  obtain ⟨sgn, c, hsgn, hsm, hbd, hlow, hQ, hEG⟩ := h6i
  refine ⟨sgn, c, hsgn, hsm, hbd, hlow, hQ, hEG, ?_⟩
  intro p hp hηp htp q hpq
  exact rank_point P.toLocalChartFamily P.zero hΔ hσ hbL heg1 hC1 hi _
    (fun a => (hbd a).1) hlow (fun x hx hη ht => (hEG x hx hη ht).2) hp hηp htp hpq

end DifferentialGeometry.Geometry.Collapse
