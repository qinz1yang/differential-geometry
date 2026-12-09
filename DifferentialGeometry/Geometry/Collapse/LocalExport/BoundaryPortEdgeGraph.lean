module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeGraphPoint
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeZeroComparison
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeGraph

@[expose] public section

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

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instMetricSpaceNBoundaryEdgeGraph {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instChartedSpaceNBoundaryEdgeGraph {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.instMetricSpaceCBoundaryEdgeGraph {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem edge_graph_comparison {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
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
          ∃ sgn c : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ∀ x ∈ ball i (100 * Δ * ρ i), |P.edgeB.coord i x| ≤ 8 * Δ →
              edgeHeight P.toLocalChartFamilyWithEdgeFamilyOn x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
                  (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x -
                edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c (P.edgeB.coord i x)‖ <
                    eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
                    (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)) x w -
                  fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c)
                    (P.edgeB.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w)‖ <
                        eg := by
  have hC := edgeGraphBound_pos
  have hθ0 : 0 < eg / (20 * egpGraphConst) := by positivity
  have hC1 : 1 ≤ egpGraphConst := by
    have h1 := edgeSlimListCountBound_pos
    have h2 := one_le_egpProfileConst
    unfold egpGraphConst
    have h3 : 2 ≤ edgeSlimListCountBound + 2 := by linarith
    have h4 : 2 ≤ egpProfileConst + 1 := by linarith
    nlinarith
  have hθ1 : eg / (20 * egpGraphConst) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨Lc, η₀, hLc, hη₀, h4⟩ := block_comparison hΔ hβ₂ hβ₂1 hθ0 hθ1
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
  refine ⟨edgeModelBlockSign P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ,
    edgeModelBlockShift P.toLocalChartFamilyWithEdgeFamilyOn P.zero i,
    abs_edgeModelBlockSign_le_one P.toLocalChartFamilyWithEdgeFamilyOn P.zero aS aE aZ, ?_⟩
  intro x hx hη ht
  have hσc1 : σc ≤ 1 := by
    have h2 : (eg / (20 * egpGraphConst)) ^ 2 < 1 := by
      have := mul_lt_mul'' hθ1 hθ1 hθ0.le hθ0.le
      rw [one_mul] at this
      rwa [sq]
    linarith
  obtain ⟨hv, hd⟩ := edge_model_comparison P hΛ hΔ hLΛ hμ hτ he hT hσc1 hθ0
    hθ1.le hi aS aE aZ haE haS haZ hx hη ht
  have hfin : (edgeSlimListCountBound + 2) *
      (4 * (50 * (egpProfileConst + 1)) * (eg / (20 * egpGraphConst))) < eg := by
    have hN := edgeSlimListCountBound_pos
    have hP := one_le_egpProfileConst
    have hN2 : edgeSlimListCountBound + 2 ≠ 0 := by linarith
    have hP1 : egpProfileConst + 1 ≠ 0 := by linarith
    have he : (edgeSlimListCountBound + 2) *
        (4 * (50 * (egpProfileConst + 1)) * (eg / (20 * egpGraphConst))) = eg / 100 := by
      unfold egpGraphConst
      field_simp
      ring
    rw [he]
    linarith
  exact ⟨hv.trans_lt hfin, fun w hw => (hd w hw).trans_lt hfin⟩

open Classical in
theorem edge_graph_model {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (heg : 0 < eg) (heg1 : eg < 1 / 100) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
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
          ∃ sgn c : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ContDiff ℝ ∞ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c) ∧
            (∀ a, ‖fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c) a‖ ≤
                egpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c)) a‖ ≤
                egpGraphConst) ∧
            (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c) a
                v‖) ∧
            (∀ a, blockRestrict (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)
              (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c a) =
                edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c a) ∧
            ∀ x ∈ ball i (100 * Δ * ρ i), |P.edgeB.coord i x| ≤ 8 * Δ →
              edgeHeight P.toLocalChartFamilyWithEdgeFamilyOn x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
                  (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x -
                edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c (P.edgeB.coord i x)‖ <
                    eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (Collapse.projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero
                    (zeroSlimEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero)) x w -
                  fderiv ℝ (edgeModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero i sgn c)
                    (P.edgeB.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w)‖ <
                        eg := by
  obtain ⟨Lc, η₀, hLc, hη₀, h6⟩ := edge_graph_comparison hΔ hβ₂ hβ₂1 heg heg1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁
      U₂ Ue₁ Ue₂ P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨sgn, c, hsgn, hEG⟩ := h6 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs
    he hT hTz hζ0 hζθ hζL hεr i hi
  obtain ⟨hsm, -, hQ, hbd⟩ := edge_model_bounds P hΛ hΔ hLΛ hμ hτ he hT hi sgn c
    hsgn
  exact ⟨sgn, c, hsgn, hsm, hbd,
    fun a v => edgeModelGraph_fderiv_norm_lower_bound P.toLocalChartFamilyWithEdgeFamilyOn P.zero hi sgn c a v, hQ, hEG⟩

end DifferentialGeometry.Geometry.Collapse
