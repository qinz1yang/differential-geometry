module

public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Analysis.LinearAlgebra.Basic
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDual
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Geodesic.MinimizingArm
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHeightBudget
public import DifferentialGeometry.Geometry.Metric.Comparison.RiemannianLipschitzDerivative

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem circle_differential_of_split {θ ν : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {U₁ U₂ : Set X}
      (F : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        U₁ U₂),
      3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → σ⁻¹ ≤ Lmax → γ ≤ θ ^ 2 / 10000000 →
      β 2 ≤ θ ^ 2 / 10000000 →
      ∀ (j : X) (hj : j ∈ F.circle.centres) (Tm : Type) [MetricSpace Tm] (t₀ : Tm) {ε₁ : ℝ},
      ε₁ ≤ η →
      ∀ φ : @KleinerLottApprox X (WithLp 2 (ℝ × Tm)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
          (WithLp.toLp 2 (0, t₀)) ε₁,
      ∀ U : X → ℝ, (∀ y, (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)))
          _ _ _ _ φ y).fst = U y) →
      ∀ {δN : ℝ}, 0 ≤ δN → δN ≤ θ ^ 2 / 10000000 → ρ j ≤ θ ^ 2 / 10000000000 →
      (∀ x, dist x j < 10 * ρ j → ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3) U x u| ≤ (1 + δN) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u)) →
      (let hMc : CompleteSpace X := ‹CompleteSpace X›;
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric);
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc;
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g;
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR;
        ∀ x ∈ ball j 10, ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 500 → |mvfderiv 𝓘(ℝ, E3) U x w -
            (U (intrinsicGeodesic gR hnR x w ℓ) - U x) / ℓ| ≤ ρ j * ℓ) →
      ∃ A : ℝ² →L[ℝ] EuclideanSpace ℝ (Fin 1),
        A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _ ∧
        (∀ y, dist y j < 10 * ρ j →
          ‖EuclideanSpace.single 0 (U y) -
            A ((let c := F.circle.chart j hj;
                letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord y) -
              (let c := F.circle.chart j hj;
                letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord j))‖ < θ) ∧
        ∀ x, dist x j < 10 * ρ j → ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3) U x u -
            A (mvfderiv 𝓘(ℝ, E3) (let c := F.circle.chart j hj;
                letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord) x u) 0| ≤
            θ' * Real.sqrt
              ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨σ, hσ, hσ1, hpair⟩ := pair_complete (E₀ := θ ^ 2 / 10000000)
    (by positivity) hν hν1 (j := 1) le_rfl one_le_two
  obtain ⟨η, hη, hpair⟩ := hpair 0 le_rfl
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X mX instC instM hXc instS g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁ U₂
    F hν3 hβ3 hβ2 hσL hγθ hβθ j hj Tm _ t₀ ε₁ hε₁ φ U hU δN hδN0 hδN hρθ hnorm htay
  have hρj := hρ j
  have hjU : j ∈ U₁ := (F.circle.centres_subset hj).1
  let Ad := F.circleAdapted j hj
  let _ := Ad.instY
  obtain ⟨φ', hφ'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split φ
  have hsec := F.sectional hσ (by linarith only [hσ1]) hσL hjU
  have hno := F.circle.no_three hj hν3 hβ3
  have hr1 : ρ j / ρ j = 1 := div_self hρj.ne'
  obtain ⟨A, hA, hal⟩ := hpair X g hmetric j j (ρ j) (ρ j) hρj hρj (by rw [hr1]; norm_num)
    (by rw [hr1]; norm_num) (by rw [dist_self, zero_mul]) hsec hno Tm Ad.Y t₀ Ad.a hε₁ hβ2 φ'
    Ad.split
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  have hφj : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
      φ j).fst = 0 := by
    rw [@KleinerLottApprox.basepoint X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _ φ]
    rfl
  have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
    ext i
    simp
  have hraw : ∀ y, dist y j < 1000 * ρ j →
      |U y - A (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
        Ad.split y).fst 0| < θ ^ 2 / 10000000 := by
    intro y hy
    have hmain := hal y hy
    rw [hr1, one_smul, one_smul, hφ' y, hφ' j, hφj, hs0, sub_zero, hU y,
      DifferentialGeometry.Analysis.norm_single_sub] at hmain
    exact hmain
  have hcj : (let c := F.circle.chart j hj;
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj); c.coord j) = 0 := by
    let c := F.circle.chart j hj
    have hc := F.circle.chart_center j hj
    let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)
    have h0 := c.coord_center
    rw [hc] at h0
    exact h0
  have hθ2 : θ ^ 2 < θ := by nlinarith only [hθ, hθ1]
  have hγpos : 0 < γ := by
    have h := Ad.adapted j (by
      change (ρ j)⁻¹ * dist j j < 200
      rw [dist_self, mul_zero]
      norm_num)
    exact lt_of_le_of_lt (norm_nonneg _) h
  refine ⟨A, hA, fun y hy => ?_, fun x hx => ?_⟩
  · have hyR : y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200 := by
      change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toDist y j < 200
      rw [MetricSpace.rescale_dist, inv_mul_lt_iff₀ hρj]
      linarith only [hy, hρj]
    have had : ‖(let c := F.circle.chart j hj;
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj); c.coord y) -
        (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
          Ad.split y).fst‖ < γ := Ad.adapted y hyR
    rw [hcj, sub_zero]
    set ψy := (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
      Ad.split y).fst
    set cy := (let c := F.circle.chart j hj;
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj); c.coord y)
    have h1 : ‖EuclideanSpace.single 0 (U y) - A ψy‖ < θ ^ 2 / 10000000 := by
      rw [DifferentialGeometry.Analysis.norm_single_sub]
      exact hraw y (by linarith only [hy, hρj])
    have h2 : ‖A (ψy - cy)‖ ≤ ‖ψy - cy‖ := by
      calc ‖A (ψy - cy)‖ ≤ ‖A‖ * ‖ψy - cy‖ := A.le_opNorm _
        _ ≤ 1 * ‖ψy - cy‖ := mul_le_mul_of_nonneg_right hAn (norm_nonneg _)
        _ = ‖ψy - cy‖ := one_mul _
    have h3 : ‖ψy - cy‖ < γ := by rw [norm_sub_rev]; exact had
    have hsplit : EuclideanSpace.single 0 (U y) - A cy =
        (EuclideanSpace.single 0 (U y) - A ψy) + A (ψy - cy) := by
      rw [map_sub]
      abel
    calc ‖EuclideanSpace.single 0 (U y) - A cy‖
        = ‖(EuclideanSpace.single 0 (U y) - A ψy) + A (ψy - cy)‖ := by rw [hsplit]
      _ ≤ ‖EuclideanSpace.single 0 (U y) - A ψy‖ + ‖A (ψy - cy)‖ := norm_add_le _ _
      _ < θ ^ 2 / 10000000 + γ := add_lt_add h1 (lt_of_le_of_lt h2 h3)
      _ ≤ θ := by linarith only [hγθ, hθ2, hθ]
  · let c := F.circle.chart j hj
    have hc := F.circle.chart_center j hj
    let cc : X → ℝ² := (letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj); c.coord)
    have hxR : x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 10 := by
      change (ρ j)⁻¹ * dist x j < 10
      rw [inv_mul_lt_iff₀ hρj]
      simpa only [mul_comm] using hx
    have hraw' : ∀ y, @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toDist y j < 411 →
        |U y - A (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
          Ad.split y).fst 0| < θ ^ 2 / 10000000 := by
      intro y hy
      change (ρ j)⁻¹ * dist y j < 411 at hy
      rw [inv_mul_lt_iff₀ hρj] at hy
      exact hraw y (by linarith only [hy, hρj])
    have hnU' : ∀ y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 10,
        ∀ u : TangentSpace 𝓘(ℝ, E3) y, |mvfderiv 𝓘(ℝ, E3) U y u| ≤ (1 + δN) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner y u u) := by
      intro y hy u
      change (ρ j)⁻¹ * dist y j < 10 at hy
      rw [inv_mul_lt_iff₀ hρj] at hy
      exact hnorm y (by simpa only [mul_comm] using hy) u
    have hlip : ∀ y ∈ ball j (200 * ρ j), ∀ z ∈ ball j (200 * ρ j),
        ‖cc y - cc z‖ ≤ (1 + γ) * ((ρ j)⁻¹ * dist y z) := by
      intro y hy z hz
      have hL := Ad.lipschitz
      have hyR : y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200 := by
        change (ρ j)⁻¹ * dist y j < 200
        rw [inv_mul_lt_iff₀ hρj]
        rw [mem_ball] at hy
        simpa only [mul_comm] using hy
      have hzR : z ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200 := by
        change (ρ j)⁻¹ * dist z j < 200
        rw [inv_mul_lt_iff₀ hρj]
        rw [mem_ball] at hz
        simpa only [mul_comm] using hz
      have h := @LipschitzOnWith.dist_le_mul X ℝ² (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace
        _ _ _ _ hL y hyR z hzR
      rw [Real.coe_toNNReal _ (by linarith only [hγpos])] at h
      rw [dist_eq_norm] at h
      exact h
    have hnc' : ∀ y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 10,
        ∀ u : TangentSpace 𝓘(ℝ, E3) y, ‖mvfderiv 𝓘(ℝ, E3) cc y u‖ ≤ (1 + γ) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner y u u) := by
      intro y hy u
      change (ρ j)⁻¹ * dist y j < 10 at hy
      rw [inv_mul_lt_iff₀ hρj] at hy
      have hyb : y ∈ ball j (200 * ρ j) := mem_ball.mpr (by linarith only [hy, hρj])
      have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) cc y := by
        have hcm : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ cc
            (@ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200) := by
          let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)
          have h := c.contMDiffOn_coord
          rw [hc] at h
          exact h
        have hopen : IsOpen (@ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace
            j 200) := @isOpen_ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200
        have hyR : y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j 200 := by
          change (ρ j)⁻¹ * dist y j < 200
          rw [inv_mul_lt_iff₀ hρj]
          linarith only [hy, hρj]
        exact ((hcm.contMDiffAt (hopen.mem_nhds hyR)).mdifferentiableAt (by simp))
      exact DifferentialGeometry.norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hyb hdiff
        (by linarith only [hγpos]) hρj hlip u
    have htest := Ad.test
    let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hρj)
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    exact @differential_normalized_circle E3 _ _ _ _ E3 _ 𝓘(ℝ, E3) _ X
      (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) instC instM instS
      (radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hρj))
      (radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hρj))
      ((mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hρj)).mpr hXc)
      (Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).toContinuousRiemannianMetric))
      gR hnR Ad.Y Ad.instY j Ad.a (β 2) Ad.split A hA cc U θ γ (θ ^ 2 / 10000000) δN (ρ j) hθ hθ1
      hγpos.le (by positivity) hδN0 hρj.le hγθ le_rfl hβθ hδN hρθ hraw' htest hnc' hnU'
      (fun y hy w hw ℓ hℓ hℓ' => htay y hy w hw ℓ hℓ (by linarith only [hℓ'])) x hxR

end DifferentialGeometry.Geometry.Collapse
