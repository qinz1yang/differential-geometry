module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.EdgeZeroComparisonApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_slim_raw_alignment_parameters {Δ β₂ δr E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hδr : 0 < δr) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.slim.centres,
          (∀ j ∈ sgpSlimList P.slim i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
              |ρ j / ρ i * sgpRaw P.slim j x - a * sgpRaw P.slim i x -
                ρ j / ρ i * sgpRaw P.slim j i| < E) ∧
          (∀ x, ρ i / ρ i * sgpRaw P.slim i x - 1 * sgpRaw P.slim i x -
            ρ i / ρ i * sgpRaw P.slim i i = 0) ∧
          (∀ k (hk : k ∈ P.zero.centres),
            (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
              ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
            ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
              |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * sgpRaw P.slim i x| < E) ∧
          ∀ j (hj : j ∈ P.slim.centres), (j = i ∨ j ∈ sgpSlimList P.slim i) →
            letI := (P.slim.centre j hj).instZ
            100 * (1000000 * Δ) ≤ (β 1)⁻¹ ∧
              (∀ x ∈ ball j (100 * (1000000 * Δ) * ρ j),
                ∀ x' ∈ ball j (100 * (1000000 * Δ) * ρ j),
                |dist (sgpSplitMap (P.slim.centre j hj) x) (sgpSplitMap (P.slim.centre j hj) x') -
                  (ρ j)⁻¹ * dist x x'| ≤ δr) ∧
              ∀ y, dist y (sgpSplitMap (P.slim.centre j hj) j) < 20 * (1000000 * Δ) →
                ∃ x ∈ ball j (21 * (1000000 * Δ) * ρ j),
                  dist y (sgpSplitMap (P.slim.centre j hj) x) < δr := by
  obtain ⟨L₁, η₁, hL₁, hη₁, h1⟩ := slim_raw_alignment hΔ hβ₂ hβ₂1 hE
  obtain ⟨L₂, η₂, hL₂, hη₂, h2⟩ := zero_alignment_supplier hΔ hβ₂ hβ₂1 hE
  refine ⟨max L₁ L₂, min (min η₁ η₂) (min (1 / (1000 * (1000000 * Δ))) (δr / 100)),
    lt_max_of_lt_left hL₁, lt_min (lt_min hη₁ hη₂) (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hβ2 hβ1 hLmax hΛ hLΛ he hT i hi
  have hβ₁ : β 1 ≤ η₁ := hβ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ₂' : β 1 ≤ η₂ := hβ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβc : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100) := hβ1.trans (min_le_right _ _)
  refine ⟨h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax P.toLocalChartFamilyQ hβ2 hβ₁
      ((le_max_left _ _).trans hLmax) hΛ hLΛ i hi,
    sgpRaw_self_identity P.slim i,
    h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz
      P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell hβ2 hβ₂' ((le_max_right _ _).trans hLmax) hΛ
      hLΛ he hT i hi,
    fun j hj _ => sgpSplitMap_reference_tests P.slim hΔ hβc hj⟩

theorem exists_edge_raw_alignment_parameters {Δ β₂ δr E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hδr : 0 < δr) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → ∀ i ∈ P.edge.centres,
          (∀ j ∈ egpEdgeList P.toLocalChartFamily i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * egpRaw P.edge j x - a * egpRaw P.edge i x -
                ρ j / ρ i * egpRaw P.edge j i| < E) ∧
          (∀ j ∈ egpSlimList P.toLocalChartFamily i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * sgpRaw P.slim j x - a * egpRaw P.edge i x -
                ρ j / ρ i * sgpRaw P.slim j i| < E) ∧
          (∀ k (hk : k ∈ P.zero.centres),
            (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
              ((P.zero.zero k hk).radial y)) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (600 * Δ * ρ i),
              |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * egpRaw P.edge i x| < E) ∧
          (∀ x, ρ i / ρ i * egpRaw P.edge i x - 1 * egpRaw P.edge i x -
            ρ i / ρ i * egpRaw P.edge i i = 0) ∧
          (∀ j ∈ P.edge.centres, (j = i ∨ j ∈ egpEdgeList P.toLocalChartFamily i) →
            ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
              ∃ q : Y, ∃ f : @KleinerLottApprox X (WithLp 2 (ℝ × Y))
                  (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j (WithLp.toLp 2 ((0 : ℝ), q)) b,
                let u := @KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _
                  _ _ _ f
                (∀ x, (u x).fst = egpRaw P.edge j x) ∧ 100 * (1000000 * Δ) ≤ b⁻¹ ∧
                  (∀ x ∈ ball j (100 * (1000000 * Δ) * ρ j),
                    ∀ x' ∈ ball j (100 * (1000000 * Δ) * ρ j),
                    |dist (u x) (u x') - (ρ j)⁻¹ * dist x x'| ≤ δr) ∧
                  ∀ y, dist y (u j) < 20 * (1000000 * Δ) →
                    ∃ x ∈ ball j (21 * (1000000 * Δ) * ρ j), dist y (u x) < δr) ∧
          ∀ j (hj : j ∈ egpSlimList P.toLocalChartFamily i),
            letI := (P.slim.centre j hj.1).instZ
            100 * (1000000 * Δ) ≤ (β 1)⁻¹ ∧
              (∀ x ∈ ball j (100 * (1000000 * Δ) * ρ j),
                ∀ x' ∈ ball j (100 * (1000000 * Δ) * ρ j),
                |dist (sgpSplitMap (P.slim.centre j hj.1) x)
                    (sgpSplitMap (P.slim.centre j hj.1) x') - (ρ j)⁻¹ * dist x x'| ≤ δr) ∧
              ∀ y, dist y (sgpSplitMap (P.slim.centre j hj.1) j) < 20 * (1000000 * Δ) →
                ∃ x ∈ ball j (21 * (1000000 * Δ) * ρ j),
                  dist y (sgpSplitMap (P.slim.centre j hj.1) x) < δr := by
  obtain ⟨L₁, η₁, hL₁, hη₁, h1⟩ := full_row hΔ hβ₂ hβ₂1 hE
  refine ⟨L₁, min η₁ (min (1 / (1000 * (1000000 * Δ))) (δr / 100)), hL₁,
    lt_min hη₁ (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ he hT i hi
  have hbc : b ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100) := hb.trans (min_le_right _ _)
  have hβc : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100) := hβ1.trans (min_le_right _ _)
  obtain ⟨hE', hS', hZ'⟩ := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
    ζ Λz P.toLocalChartAtlasWithSlimValueAndZeroShell.toLocalChartAtlasWithZeroShell (hb.trans (min_le_left _ _)) hs
    (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ hμ hτ he hT i hi
  exact ⟨hE', hS', hZ', rawAlignment_self P.edge i, fun j hj _ => reference_tests P.edge hΔ hbc hj,
    fun j hj => sgpSplitMap_reference_tests P.slim hΔ hβc hj.1⟩

theorem sgpRaw_lipschitz_with_error {Δ β₂ δr E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hδr : 0 < δr) (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
        (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.slim.centres, ∀ x ∈ ball i (100 * (1000000 * Δ) * ρ i),
          ∀ x' ∈ ball i (100 * (1000000 * Δ) * ρ i),
            |sgpRaw P.slim i x - sgpRaw P.slim i x'| ≤ (ρ i)⁻¹ * dist x x' + δr := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_slim_raw_alignment_parameters hΔ hβ₂ hβ₂1 hδr hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM P
    hβ2 hβ1 hLmax hΛ hLΛ he hT i hi x hx x' hx'
  obtain ⟨-, -, -, hcov⟩ := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz oM P hβ2 hβ1 hLmax hΛ hLΛ he hT i hi
  let _ := (P.slim.centre i hi).instZ
  obtain ⟨-, hdist, -⟩ := hcov i hi (Or.inl rfl)
  have hd := hdist x hx x' hx'
  have hfst := WithLp.dist_fst_le (sgpSplitMap (P.slim.centre i hi) x)
    (sgpSplitMap (P.slim.centre i hi) x')
  rw [Real.dist_eq] at hfst
  rw [sgpRaw_of_mem P.slim hi, sgpRaw_of_mem P.slim hi]
  linarith [(abs_le.mp hd).2]

end DifferentialGeometry.Geometry.Collapse
