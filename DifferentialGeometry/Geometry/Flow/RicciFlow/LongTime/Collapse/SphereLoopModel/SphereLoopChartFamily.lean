module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopSlimCentre
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.SlimChartValueTolerance
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopFamily

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Data

variable {R : ℝ} (hR : 0 < R) (z₀ : S2)

variable {Δ σs vs : ℝ} {K : ℕ}

def slimBeta0 (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
    (hK : 5 ≤ K) : ℝ :=
  Classical.choose (LocalExport.exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1 hvs K hK
    (slimVol_pos hR z₀) (slimA K R))

theorem slimBeta0_pos (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
    (hK : 5 ≤ K) : 0 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK :=
  (Classical.choose_spec (LocalExport.exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1 hvs K hK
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
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (((fun _ : LoopC ℓ => R)
          j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (loopMetric3 ℓ)).toContinuousRiemannianMetric)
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
  have hspec := (Classical.choose_spec (LocalExport.exists_slimCentre_with_formula_threshold_vs hΔ hσs hσs1
    hvs K hK (slimVol_pos hR z₀) (slimA K R))).2
  obtain ⟨o⟩ := loopOrientation ℓ
  refine hspec (β 1) hβ1 hβ0 (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) o
    (fun _ => R) (fun _ => hR) j
    (4 * (β 1)⁻¹ + 5) (by linarith only) hJ ?_ ?_
  · intro x _
    refine (loopMetric3_sectional ℓ x).mono ?_
    exact neg_nonpos.mpr (sq_nonneg _)
  · refine ⟨slimVol_pos hR z₀, ?_, ?_, ?_⟩
    · change slimVol hR z₀ ≤ (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (loopMetric3 ℓ) R hR)
        j 1).toReal
      have hfin : DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric (loopMetric3 ℓ) R hR)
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
      refine (SectionalBoundedBelowAt.scaleMetric_iff _).mpr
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

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel

end

end

section

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Families

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)

variable {Δ σc μ b s b' s' ε γc βc : ℝ}

variable {δ εr e T V : ℝ}

section SlimFam

variable {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK in
def loopSlim :
    SlimFamily (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) (fun _ => R)
      (fun _ => hR) β Δ σs K where
  centres := loopCentres ℓ z₀ (Δ * R) N
  finite_centres := loopCentres_finite ℓ z₀ (Δ * R) N
  centres_subset := by
    rintro j ⟨k, rfl⟩
    refine ⟨?_, loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ _⟩
    rw [loopStratum_one_eq_univ ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ]
    exact mem_univ _
  disjoint_centres := by
    intro j hj j' hj' hne
    obtain ⟨k, rfl⟩ := hj
    obtain ⟨k', rfl⟩ := hj'
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    have hfar := loopCentres_far ℓ z₀ (loop_sp_pos hR hΔ) hN k k' hkk
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hx1 : dist x (loopCentre ℓ z₀ (Δ * R) k) < Δ * R / 3 := mem_ball.mp hx
    have hx2 : dist x (loopCentre ℓ z₀ (Δ * R) k') < Δ * R / 3 := mem_ball.mp hx'
    have h1 := dist_triangle (loopCentre ℓ z₀ (Δ * R) k) x
      (loopCentre ℓ z₀ (Δ * R) k')
    rw [dist_comm (loopCentre ℓ z₀ (Δ * R) k) x] at h1
    have := loop_sp_pos hR hΔ
    linarith
  covers := fun p _ _ => by
    obtain ⟨k, hk⟩ := loopCentres_cover ℓ z₀ (loop_sp_pos hR hΔ) hN hD00 hD0 p
    refine ⟨loopCentre ℓ z₀ (Δ * R) k, ⟨k, rfl⟩, fun x hx => ?_⟩
    have hx1 : dist x p < Δ * R := mem_ball.mp hx
    rw [mem_ball]
    have h1 := dist_triangle x p (loopCentre ℓ z₀ (Δ * R) k)
    change dist x (loopCentre ℓ z₀ (Δ * R) k) < 2 * (Δ * R)
    have := loop_sp_pos hR hΔ
    linarith
  centre := fun j hj => Classical.choose (exists_slimCentre_loop hΔ hσs hσs1 hvs hK hR hR1
    z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))
  multiplicity := fun x =>
    (loopCentres_ncard_le ℓ z₀ (loop_sp_pos hR hΔ) hN x).trans
      slim_multiplicity_const_ge

end SlimFam

end Families

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel

end

end

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Packets

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)
  {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)
  {Lam σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ} (hbs : b + s ≤ 1 / 100)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def loopFamilyE :
    LocalChartFamilyE (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ where
  contMDiff_scale := contMDiff_const
  lipschitz_scale := (LipschitzWith.const R).weaken zero_le
  circle := loopCircle ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ
  slim := loopSlim ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1 hvs hK hR1 hD00 z₀ hN hΔR
    hβ0
  edge := loopEdge ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ hbs
  exhaustion := fun x => by
    obtain ⟨k, hk⟩ := loopCentres_cover ℓ z₀ (loop_sp_pos hR hΔ) hN hD00 hD0 x
    refine Or.inr (Or.inr (Or.inl ⟨loopCentre ℓ z₀ (Δ * R) k, ⟨k, rfl⟩, ?_⟩))
    rw [mem_ball]
    have := loop_sp_pos hR hΔ
    linarith
  circle_cutoff_eq := fun j hj => absurd hj (notMem_empty j)
  slim_cutoff_eq := fun j hj => (Classical.choose_spec (exists_slimCentre_loop hΔ hσs hσs1
    hvs hK hR hR1 z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))).1
  sectional_buffer := fun _ _ _ _ y _ =>
    (loopMetric3_sectional ℓ y).mono (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
  edge_coarse := fun j hj => absurd hj (notMem_empty j)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz where
  toLocalChartFamilyE := loopFamilyE ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1 hvs hK
    hR1 hD00 z₀ hN hΔR hβ0 hbs
  circleAdapted := fun j hj => absurd hj (notMem_empty j)
  N := fun _ => LoopC ℓ
  C := fun _ => PUnit.{1}
  instMetricN := fun _ => loop ℓ
  instChartedN := fun _ => inferInstance
  instMetricC := fun _ => inferInstance
  o := fun _ => PUnit.unit
  zero := loopZero ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ
  edgeDisk := fun j hj => absurd hj (notMem_empty j)
  circle_residual := fun j hj => absurd hj (notMem_empty j)
  zero_local_comparison := fun c hc => absurd hc (notMem_empty c)
  slim_value := fun j hj => (Classical.choose_spec (exists_slimCentre_loop hΔ hσs hσs1
    hvs hK hR hR1 z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))).2
  zero_shell_split := fun c hc => absurd hc (notMem_empty c)
  zero_adapted := fun c hc => absurd hc (notMem_empty c)
  zero_curvature := fun c hc => absurd hc (notMem_empty c)
  edge_section := fun j hj => absurd hj (notMem_empty j)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def loopChartFamilyWithWeakEdgeDensity :
    LocalChartFamilyWithWeakEdgeDensity (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz where
  toLocalChartFamilyWithZeroCurvatureAndEdgeSections := sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1
    hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs
  weak_edge_density := fun p _ hns =>
    absurd (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ p) hns

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC ℓ) 3)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def sphereLoopChartFamilyWithZeroSublevelTypes :
    LocalChartFamilyWithZeroSublevelTypes (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz oM where
  toLocalChartFamilyWithWeakEdgeDensity := loopChartFamilyWithWeakEdgeDensity ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1
    hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

end Packets

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.SphereLoopModel
