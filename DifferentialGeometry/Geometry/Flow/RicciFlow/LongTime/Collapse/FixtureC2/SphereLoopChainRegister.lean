import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Fibration.StageCloudTestsReordered
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopChainRegister
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopChartFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopSlimCentre

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87
attribute [local instance] instMetricNC14_FXC2 instChartedNC14_FXC2 instMetricCC14_FXC2

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_sphere_loop_local_chart_family_with_slim_centre {σs vs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100)
    (hvs : 0 < vs) {β₂ η₁ η₀₁ η₀₂ : ℝ} (hβ₂1 : β₂ < 1 / 10) (hη₁ : 0 < η₁)
    (hη₀₁ : 0 < η₀₁) (hη₀₂ : 0 < η₀₂)
    {Lam σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ} (hbs : b + s ≤ 1 / 100) :
    ∃ (R : ℝ) (hR : 0 < R) (ℓ : LoopLen) (β : ℕ → ℝ)
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
        (fun _ => R) (fun _ => hR) Lam β 1200 σs 5 σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz),
      β 1 ≤ η₁ ∧ β 1 ≤ η₀₁ ∧ β 1 ≤ η₀₂ ∧ β 2 = β₂ ∧ β 3 = 3 / 100 ∧
        ∃ j ∈ P.slim.centres, j ∈ gafStageCore P.toLocalChartFamily P.zero 2 := by
  obtain ⟨D0, hD00, hD0⟩ := exists_sphereDiam
  have hR : 0 < 200 * (D0 + 1) := by positivity
  have hR1 : 1 ≤ 200 * (D0 + 1) := by linarith
  let z₀ : S2 := slimSpherePole
  have hΔ : (1 : ℝ) ≤ 1200 := by norm_num
  have hK : 5 ≤ 5 := le_rfl
  let β0 := slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK
  have hβ0pos : 0 < β0 := slimBeta0_pos hR z₀ hΔ hσs hσs1 hvs hK
  let b1 : ℝ := min (min (β0 / 2) (1 / 200)) (min η₁ (min η₀₁ η₀₂))
  have hb1 : 0 < b1 :=
    lt_min (lt_min (half_pos hβ0pos) (by norm_num)) (lt_min hη₁ (lt_min hη₀₁ hη₀₂))
  let β : ℕ → ℝ := fun n => if n = 1 then b1 else if n = 2 then β₂ else 3 / 100
  have hβ1 : β 1 = b1 := by simp [β]
  have hβ2e : β 2 = β₂ := by simp [β]
  have hβ3e : β 3 = 3 / 100 := by simp [β]
  let N : ℕ := ⌈8 / b1⌉₊ + 1
  let ℓ : LoopLen := ⟨N * (1200 * (200 * (D0 + 1))), by positivity⟩
  have hN : ℓ.1 = N * (1200 * (200 * (D0 + 1))) := rfl
  have hb1' : b1 ≤ 1 / 200 := (min_le_left _ _).trans (min_le_right _ _)
  have hD0R : D0 / (200 * (D0 + 1)) ≤ 1 / 200 := by
    rw [div_le_div_iff₀ hR (by norm_num)]
    nlinarith
  have hβ1pos : 0 < β 1 := by rw [hβ1]; exact hb1
  have hβ1lt : β 1 < 1 := by rw [hβ1]; linarith
  have hβ2 : β 2 ≤ 3 / 20 := by rw [hβ2e]; linarith
  have hβ3 : β 3 ≤ 3 / 20 := by rw [hβ3e]; norm_num
  have hthin : β 1 / 2 + D0 / (200 * (D0 + 1)) ≤ 1 / 100 := by
    rw [hβ1]
    linarith
  have hℓ : 8 * (200 * (D0 + 1)) / β 1 ≤ ℓ.1 := by
    rw [hN, hβ1]
    have h1 : 8 / b1 ≤ (N : ℝ) := by
      have := Nat.le_ceil (8 / b1)
      have h2 : (⌈8 / b1⌉₊ : ℝ) ≤ N := by
        change (⌈8 / b1⌉₊ : ℝ) ≤ ((⌈8 / b1⌉₊ + 1 : ℕ) : ℝ)
        push_cast
        linarith
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc 8 * (200 * (D0 + 1)) / b1 = (200 * (D0 + 1)) * (8 / b1) := by ring
      _ ≤ (200 * (D0 + 1)) * N := mul_le_mul_of_nonneg_left h1 hR.le
      _ ≤ N * (1200 * (200 * (D0 + 1))) := by nlinarith
  have hΔR : 2 * D0 ≤ 1200 * (200 * (D0 + 1)) := by nlinarith
  have hβ0lt : β 1 < β0 := by
    rw [hβ1]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hβ0pos)
  have hN1 : 0 < N := Nat.succ_pos _
  let P := sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections (Lam := Lam) (σc := σc) (μ := μ) (b' := b') (s' := s') (ε := ε)
    (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr) (e := e)
    (T := T) (V := V) (ζ := ζ) (Λz := Λz) ℓ hR hD0 hβ1pos hβ1lt hβ2 hβ3 hthin hℓ hΔ hσs hσs1
    hvs hK hR1 hD00 z₀ hN hΔR hβ0lt hbs
  have hj : loopCentre ℓ z₀ (1200 * (200 * (D0 + 1))) (⟨0, hN1⟩ : Fin N) ∈ P.slim.centres :=
    ⟨⟨0, hN1⟩, rfl⟩
  refine ⟨200 * (D0 + 1), hR, ℓ, β, P, ?_, ?_, ?_, hβ2e, hβ3e,
    ⟨_, hj, (gafCloud_two_nonempty _ _ hj (by norm_num)).1⟩⟩
  · rw [hβ1]; exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [hβ1]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [hβ1]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

end DifferentialGeometry.Geometry.Collapse
