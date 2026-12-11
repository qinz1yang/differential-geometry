module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem edgeB_value_of_meet {θ ν Δ : ℝ} (hθ : 0 < θ) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        vs U₁ U₂ Ue₁ Ue₂),
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → b < 1 / 1000000 →
      s < 1 / 1000000 → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 → μ * Δ < θ / 100 →
      ∀ (i : X) (hi : i ∈ F.edgeB.centres) (j : X) (hj : j ∈ F.edgeB.centres),
      (closedBall j (15 * Δ * ρ j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * F.edgeB.coordOfMem j hj x -
          (a * F.edgeB.coordOfMem i hi x + ρ j / ρ i * F.edgeB.coordOfMem j hj i)| < θ := by
  set H : ℝ := 20 * Δ with hH
  have hH0 : 0 < H := by rw [hH]; linarith only [hΔ]
  set τ' : ℝ := min (θ / 200) (1 / (2 * (H + 1))) with hτdef
  have hτ : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτθ : τ' ≤ θ / 200 := min_le_left _ _
  have hτH : τ' ≤ 1 / (2 * (H + 1)) := min_le_right _ _
  have hτ1 : τ' < 1 := by
    have : 1 / (2 * (H + 1)) < 1 := by
      rw [div_lt_one (by linarith only [hH0])]
      linarith only [hH0]
    exact lt_of_le_of_lt hτH this
  have ha : 20 * τ' ≤ H + 1 := by linarith only [hτ1, hH, hΔ]
  have ha2 : 2 * (H + 1) ≤ τ'⁻¹ := by
    rw [le_inv_comm₀ (by linarith only [hH0]) hτ]
    rwa [one_div] at hτH
  obtain ⟨σ, hσ, hσ1, hk⟩ := exists_sign_raw_alignment_real_complete hτ hτ1 hν
    (by linarith only [hν1]) ha ha2
  obtain ⟨η, hη, hk⟩ := hk (36 * Δ) (by positivity)
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    U₁ U₂ Ue₁ Ue₂ F hσL hbη h3b hbH hb6 hs6 hΛ hLΛ hμ i hi j hj hm
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := hρ i
  have hrj := hρ j
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hLΛ' : 1000000 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / 100000 := by rwa [hc]
  obtain ⟨hs1, hs2, hdij, hsub⟩ :=
    DifferentialGeometry.Geometry.Metric.edge_comparison_list_edge_bounds F.lipschitz_scale hri hrj hΔ hLΛ' hm
  have hiU : i ∈ U₁ := F.edgeB_domain i hi (mem_ball_self (by positivity))
  have hsec := F.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hσL i hiU
  have hno : ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i 2 ν :=
    @DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_two_of_isEdgePoint.{0, 0, 0} X
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i Δ b s ν (F.edgeB.strong i hi) hb6 hs6 hν1
  obtain ⟨Yj, mYj, qj, fj, hcj0, hvalj⟩ := F.edgeB.exists_split hj
  obtain ⟨Yi, mYi, qi, fi, hci0, hvali⟩ := F.edgeB.exists_split hi
  obtain ⟨a, ha, hlin⟩ := hk X g hmetric ρ hρ i j hsec hno (by linarith) (by linarith)
    hdij.le Yj Yi qj qi hbη h3b hbH fj fi
  refine ⟨a, ha, fun x hx => ?_⟩
  have habs : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hsj : 0 < ρ j / ρ i := div_pos hrj hri
  have hμΔ0 : 0 ≤ μ * Δ := by
    have := hvali i (by rw [dist_self]; positivity)
    linarith only [this, abs_nonneg (F.edgeB.coordOfMem i hi i - (@KleinerLottApprox.toFun X _
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ _ _ fi i).fst)]
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hxj : dist x j < 100 * Δ * ρ j := by
    have h := mem_ball.mp (hsub hx)
    nlinarith only [h, mul_pos hΔ0 hrj]
  have hij : dist i j < 100 * Δ * ρ j := by
    have h := mem_ball.mp (hsub (mem_ball_self (by positivity : 0 < 20 * Δ * ρ i)))
    nlinarith only [h, mul_pos hΔ0 hrj]
  have hxi100 : dist x i < 100 * Δ * ρ i := by
    nlinarith only [hxi, mul_pos hΔ0 hri]
  have hmain := hlin x (by simpa only [hH] using hx)
  set c := ρ j / ρ i with hcdef
  set φx := (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _
    fj x).fst
  set φi := (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ _ _ _
    fj i).fst
  set ψx := (@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ _ _
    fi x).fst
  set ux := F.edgeB.coordOfMem j hj x
  set ui := F.edgeB.coordOfMem j hj i
  set vx := F.edgeB.coordOfMem i hi x
  have e1 : |ux - φx| < μ * Δ := hvalj x hxj
  have e2 : |ui - φi| < μ * Δ := hvalj i hij
  have e3 : |vx - ψx| < μ * Δ := hvali x hxi100
  have hc2 : c < 101 / 100 := hs2
  have hsplit : c * ux - (a * vx + c * ui) =
      (c * φx - a * ψx - c * φi) + c * (ux - φx) - a * (vx - ψx) - c * (ui - φi) := by ring
  have b1 : |c * (ux - φx)| ≤ 101 / 100 * (μ * Δ) := by
    rw [abs_mul, abs_of_pos hsj]
    exact mul_le_mul hc2.le e1.le (abs_nonneg _) (by norm_num)
  have b2 : |c * (ui - φi)| ≤ 101 / 100 * (μ * Δ) := by
    rw [abs_mul, abs_of_pos hsj]
    exact mul_le_mul hc2.le e2.le (abs_nonneg _) (by norm_num)
  have b3 : |a * (vx - ψx)| < μ * Δ := by rw [abs_mul, habs, one_mul]; exact e3
  rw [hsplit]
  calc |(c * φx - a * ψx - c * φi) + c * (ux - φx) - a * (vx - ψx) - c * (ui - φi)|
      ≤ |c * φx - a * ψx - c * φi| + |c * (ux - φx)| + |a * (vx - ψx)| +
          |c * (ui - φi)| := by
        have t1 := abs_sub (c * φx - a * ψx - c * φi + c * (ux - φx) - a * (vx - ψx))
          (c * (ui - φi))
        have t2 := abs_sub (c * φx - a * ψx - c * φi + c * (ux - φx)) (a * (vx - ψx))
        have t3 := abs_add_le (c * φx - a * ψx - c * φi) (c * (ux - φx))
        linarith only [t1, t2, t3]
    _ < 50 * τ' + 101 / 100 * (μ * Δ) + μ * Δ + 101 / 100 * (μ * Δ) := by
      linarith only [hmain, b1, b2, b3]
    _ ≤ θ := by linarith only [hτθ, hμ, hθ]

theorem edgeB_value {θ ν Δ : ℝ} (hθ : 0 < θ) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        vs U₁ U₂ Ue₁ Ue₂),
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → b < 1 / 1000000 →
      s < 1 / 1000000 → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
      μ * Δ < θ / 100 →
      ∀ (i : X) (hi : i ∈ F.edgeB.centres) (j : X) (hj : j ∈ F.edgeB.centres),
      (tsupport (F.edgeB.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * F.edgeB.coordOfMem j hj x -
          (a * F.edgeB.coordOfMem i hi x + ρ j / ρ i * F.edgeB.coordOfMem j hj i)| < θ := by
  obtain ⟨σ, hσ, hσ1, η, hη, h⟩ := edgeB_value_of_meet hθ hν hν1 hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    U₁ U₂ Ue₁ Ue₂ F hσL hbη h3b hbH hb6 hs6 hΛ hLΛ hμ1 hτ hμ i hi j hj hm
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hLΛ]
  obtain ⟨hsupp, -, -⟩ := F.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ1 hτ hΔΛ hj
  obtain ⟨y, hy1, hy2⟩ := hm
  have hm' : (closedBall j (15 * Δ * ρ j) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
    refine ⟨y, _root_.Metric.closedBall_subset_closedBall ?_ (hsupp hy1), hy2⟩
    nlinarith only [mul_pos hΔ0 (hρ j)]
  exact h F hσL hbη h3b hbH hb6 hs6 hΛ hLΛ hμ i hi j hj hm'

theorem edgeB_value_of_localChartsWithZeroCores {θ ν Δ : ℝ} (hθ : 0 < θ) (hν : 0 < ν)
    (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM),
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → b < 1 / 1000000 →
      s < 1 / 1000000 → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
      μ * Δ < θ / 100 →
      ∀ (i : X) (hi : i ∈ F.edgeB.centres) (j : X) (hj : j ∈ F.edgeB.centres),
      (tsupport (F.edgeB.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
        |ρ j / ρ i * F.edgeB.coordOfMem j hj x -
          (a * F.edgeB.coordOfMem i hi x + ρ j / ρ i * F.edgeB.coordOfMem j hj i)| < θ := by
  obtain ⟨σ, hσ, hσ1, η, hη, h⟩ := edgeB_value hθ hν hν1 hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    U₁ U₂ Ue₁ Ue₂ oM F
  exact h F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn

end DifferentialGeometry.Geometry.Collapse
