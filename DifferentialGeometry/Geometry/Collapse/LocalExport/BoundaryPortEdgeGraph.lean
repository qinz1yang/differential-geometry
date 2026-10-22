import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeGraphPoint
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeZeroComparison
import DifferentialGeometry.Geometry.Fibration.ActualEdgeGraph

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local instance instMetricN_BPEg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_BPEg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_BPEg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem egp06_row_BAUGP {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
            V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edgeB.centres,
          ∃ sgn c : CGPTag_BAUGP P.toLocalPacketsOnB P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ∀ x ∈ ball i (100 * Δ * ρ i), |P.edgeB.coord_BAUGA i x| ≤ 8 * Δ →
              cgpHeight_BAUGP P.toLocalPacketsOnB x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                  (cgpQ2Tags_BPE P.toLocalPacketsOnB P.zero) x -
                egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c (P.edgeB.coord_BAUGA i x)‖ <
                    eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                    (cgpQ2Tags_BPE P.toLocalPacketsOnB P.zero)) x w -
                  fderiv ℝ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c)
                    (P.edgeB.coord_BAUGA i x) (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord_BAUGA i) x w)‖ <
                        eg := by
  have hC := egpGraphConst_pos_KC4
  have hθ0 : 0 < eg / (20 * egpGraphConst) := by positivity
  have hC1 : 1 ≤ egpGraphConst := by
    have h1 := egp02ListBound_pos_KC4
    have h2 := one_le_egpProfileConst
    unfold egpGraphConst
    have h3 : 2 ≤ egp02ListBound + 2 := by linarith
    have h4 : 2 ≤ egpProfileConst + 1 := by linarith
    nlinarith
  have hθ1 : eg / (20 * egpGraphConst) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨Lc, η₀, hLc, hη₀, h4⟩ := egp04_row_RVZ_BAUGP hΔ hβ₂ hβ₂1 hθ0 hθ1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁
      U₂ Ue₁ Ue₂ P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨hE4, hS4, hZ4⟩ := h4 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ
          hζL hεr i hi
  choose! aE haE using hE4
  choose! aS haS using hS4
  choose! aZ haZ using hZ4
  refine ⟨egpTagSign_KC4_BAUGP P.toLocalPacketsOnB P.zero aS aE aZ,
    egpTagShift_KC4_BAUGP P.toLocalPacketsOnB P.zero i,
    abs_egpTagSign_le_KC4_BAUGP P.toLocalPacketsOnB P.zero aS aE aZ, ?_⟩
  intro x hx hη ht
  have hσc1 : σc ≤ 1 := by
    have h2 : (eg / (20 * egpGraphConst)) ^ 2 < 1 := by
      have := mul_lt_mul'' hθ1 hθ1 hθ0.le hθ0.le
      rw [one_mul] at this
      rwa [sq]
    linarith
  obtain ⟨hv, hd⟩ := egp06_point_KC4_BAUGP P hΛ hΔ hLΛ hμ hτ he hT hσc1 hθ0
    hθ1.le hi aS aE aZ haE haS haZ hx hη ht
  have hfin : (egp02ListBound + 2) *
      (4 * (50 * (egpProfileConst + 1)) * (eg / (20 * egpGraphConst))) < eg := by
    have hN := egp02ListBound_pos_KC4
    have hP := one_le_egpProfileConst
    have hN2 : egp02ListBound + 2 ≠ 0 := by linarith
    have hP1 : egpProfileConst + 1 ≠ 0 := by linarith
    have he : (egp02ListBound + 2) *
        (4 * (50 * (egpProfileConst + 1)) * (eg / (20 * egpGraphConst))) = eg / 100 := by
      unfold egpGraphConst
      field_simp
      ring
    rw [he]
    linarith
  exact ⟨hv.trans_lt hfin, fun w hw => (hd w hw).trans_lt hfin⟩

open Classical in
theorem egp06_full_C14_BAUGP {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
            V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edgeB.centres,
          ∃ sgn c : CGPTag_BAUGP P.toLocalPacketsOnB P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ContDiff ℝ ∞ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c) ∧
            (∀ a, ‖fderiv ℝ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c) a‖ ≤
                egpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c)) a‖ ≤
                egpGraphConst) ∧
            (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c) a
                v‖) ∧
            (∀ a, blockRestrict (cgpQ2Tags_BPE P.toLocalPacketsOnB P.zero)
              (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c a) =
                egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c a) ∧
            ∀ x ∈ ball i (100 * Δ * ρ i), |P.edgeB.coord_BAUGA i x| ≤ 8 * Δ →
              cgpHeight_BAUGP P.toLocalPacketsOnB x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                  (cgpQ2Tags_BPE P.toLocalPacketsOnB P.zero) x -
                egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c (P.edgeB.coord_BAUGA i x)‖ <
                    eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                    (cgpQ2Tags_BPE P.toLocalPacketsOnB P.zero)) x w -
                  fderiv ℝ (egpModelGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c)
                    (P.edgeB.coord_BAUGA i x) (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord_BAUGA i) x w)‖ <
                        eg := by
  obtain ⟨Lc, η₀, hLc, hη₀, h6⟩ := egp06_row_BAUGP hΔ hβ₂ hβ₂1 heg heg1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁
      U₂ Ue₁ Ue₂ P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨sgn, c, hsgn, hEG⟩ := h6 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs
    he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨hsm, -, hQ, hbd⟩ := egp06_model_BAUGP P hΛ hΔ hLΛ hμ hτ he hT hi sgn c
    hsgn
  exact ⟨sgn, c, hsgn, hsm, hbd,
    fun a v => egpModelGraph_lower_bound_BAUGP P.toLocalPacketsOnB P.zero hi sgn c a v, hQ, hEG⟩

end DifferentialGeometry.Geometry.Collapse
