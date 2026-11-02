import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRechart
import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChartValueTolerance
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.SlimChartValueTolerance

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Data

variable {R : ℝ} (hR : 0 < R) (z₀ : S2)

variable {Δ σs vs : ℝ} {K : ℕ}

def slimBeta0 (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
    (hK : 5 ≤ K) : ℝ :=
  Classical.choose (exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1 hvs K hK
    (slimVol_pos hR z₀) (slimA K R))

theorem slimBeta0_pos (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
    (hK : 5 ≤ K) : 0 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK :=
  (Classical.choose_spec (exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1 hvs K hK
    (slimVol_pos hR z₀) (slimA K R))).1

end Data

theorem exists_slimCentre_loop {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs)
    (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs) (hK : 5 ≤ K) {R : ℝ} (hR : 0 < R) (hR1 : 1 ≤ R)
    (z₀ : S2) (ℓ : LoopLen) (hℓ2 : 2 * R ≤ ℓ.1) (j : LoopC ℓ) (a : ℝ)
    (hja : j = loopDiffeo ℓ (loopCoverS ℓ.1 a (z₀, 0))) {β : ℕ → ℝ} (hβ1 : 0 < β 1)
    (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)
    (hJ : ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox (LoopC ℓ) (WithLp 2 (ℝ × Z))
        ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
        j (WithLp.toLp 2 ((0 : ℝ), z))
        (β 1))) :
    ∃ S : SlimCentre (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
        (fun _ => R) (fun _ => hR) (β 1) Δ σs K
        j,
      (let P := S.zeroLevelChart
      letI := S.instZ
      let hMc : CompleteSpace (LoopC ℓ) := complete_of_compact
      letI := (loop ℓ).rescale ((fun _ : LoopC ℓ => R)
        j)⁻¹
        (inv_pos.mpr hR)
      letI := radialScaledBundle (loopMetric3 ℓ) ((fun _ : LoopC ℓ => R)
        j)⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : LoopC ℓ => TangentSpace 𝓘(ℝ, E3) x) :=
        radialScaledContinuous (loopMetric3 ℓ) ((fun _ : LoopC ℓ => R)
          j)⁻¹ (inv_pos.mpr hR)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) (LoopC ℓ) :=
        radialScaledManifold (m := loop ℓ) (loopMetric3 ℓ)
          (loopMetric3_riemannianEDist_eq_dist ℓ) ((fun _ : LoopC ℓ => R)
            j)⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace (LoopC ℓ) :=
        ((loop ℓ).rescale_completeSpace_iff ((fun _ : LoopC ℓ => R)
          j)⁻¹ (inv_pos.mpr hR)).mpr hMc
      P.cutoff = P.toSlimChart.formulaCutoff) ∧
      ∀ x ∈ ball j (10 ^ 6 * Δ * R),
        |S.coord x - (letI := S.instZ
          @KleinerLottApprox.toFun (LoopC ℓ) (WithLp 2 (ℝ × S.Z))
            ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
            j _ (β 1) S.split x).fst| < vs := by
  have hspec := (Classical.choose_spec (exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1
    hvs K hK (slimVol_pos hR z₀) (slimA K R))).2
  obtain ⟨o⟩ := loopOrientation ℓ
  refine hspec (β 1) hβ1 hβ0 (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) o
    (fun _ => R) (fun _ => hR) j
    (4 * (β 1)⁻¹ + 5) (by linarith only) hJ ?_ ?_
  · intro x _
    refine (loopMetric3_sectional ℓ x).mono ?_
    exact neg_nonpos.mpr (sq_nonneg _)
  · refine ⟨slimVol_pos hR z₀, ?_, ?_, ?_⟩
    · change slimVol hR z₀ ≤ (ballVolume (normalizedCenterMetric (loopMetric3 ℓ) R hR)
        j 1).toReal
      have hfin : ballVolume (normalizedCenterMetric (loopMetric3 ℓ) R hR)
          j 1 ≠ ⊤ := by
        rw [ballVolume_normalizedCenterMetric]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (loopVolume_lt_top ℓ _).ne
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ballVolume_normalizedCenterMetric]
      have hw := (Classical.choose_spec (exists_loopMetric3_volume hR z₀)).2 ℓ a hℓ2
      have h1 : ENNReal.ofReal (slimVol hR z₀) = ENNReal.ofReal R⁻¹ ^ 3 *
          ENNReal.ofReal (Classical.choose (exists_loopMetric3_volume hR z₀)) := by
        rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le), ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hR.le) 3)]
        congr 1
        unfold slimVol
        rw [div_eq_mul_inv, ← inv_pow, mul_comm]
      rw [h1, hja]
      exact mul_le_mul_of_nonneg_left hw zero_le
    · intro y _
      change SectionalBoundedBelowAt (normalizedCenterMetric (loopMetric3 ℓ) R hR) y _
      unfold normalizedCenterMetric
      refine (sectionalBoundedBelowAt_scaleMetric_iff _).mpr
        ((loopMetric3_sectional ℓ y).mono ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
        (inv_nonneg.mpr (sq_nonneg _))
    · intro R' _ _ k hk y _
      change curvatureDerivativeNorm (normalizedCenterMetric (loopMetric3 ℓ) R hR) k y ≤
        slimA K R R'
      rw [normalizedCenterMetric_derivative, curvatureDerivativeNorm_eq_curvDerivNorm]
      have hA := Classical.choose_spec (exists_loopMetric3_curvature_bounds K) ℓ k hk y
      have hA' : curvDerivNorm k (loopMetric3 ℓ) y ≤ slimCurvA K :=
        hA.trans (le_max_right _ _)
      have hA0 : 0 ≤ slimCurvA K := le_max_left _ _
      calc R ^ (k + 2) * curvDerivNorm k (loopMetric3 ℓ) y ≤ R ^ (k + 2) * slimCurvA K :=
            mul_le_mul_of_nonneg_left hA' (pow_nonneg hR.le _)
        _ ≤ R ^ (K + 2) * slimCurvA K :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (Nat.add_le_add_right hk 2)) hA0

end DifferentialGeometry.Geometry.Collapse
