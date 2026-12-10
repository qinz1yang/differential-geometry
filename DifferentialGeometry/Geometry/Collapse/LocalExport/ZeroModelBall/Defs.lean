module

public import DifferentialGeometry.Analysis.Calculus.AnnularCutoff
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure ZeroModelBall (g : SmoothRiemannianMetric I M) {ι : Type} (N C : ι → Type)
    [∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H (N b)] [mC : ∀ b, MetricSpace (C b)]
    (o : ∀ b, C b) (δ ε e : ℝ) where
  center : M
  radius : ℝ
  radius_pos : 0 < radius
  model : ι
  coneMap : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (C model) (mM.rescale radius⁻¹ (inv_pos.mpr radius_pos))
    (mC model) center (o model) δ
  radial : M → ℝ
  radial_spec :
    letI := mM.rescale radius⁻¹ (inv_pos.mpr radius_pos)
    let gR := scaleMetric (radius⁻¹ ^ 2) (pow_pos (inv_pos.mpr radius_pos) 2) g
    LipschitzWith (Real.toNNReal (1 + ε)) radial ∧
      (∃ O : Set M, IsOpen O ∧ {x : M | 3 / 40 ≤ dist x center ∧ dist x center ≤ 11} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ radial O) ∧
      (∀ x, |radial x - Metric.infDist x {center}| < e) ∧
      (∀ x, x ∉ {x : M | 1 / 20 < dist x center ∧ dist x center < 20} →
        radial x = Metric.infDist x {center}) ∧
      (∀ x y, |(radial x - Metric.infDist x {center}) -
          (radial y - Metric.infDist y {center})| ≤ ε * dist x y) ∧
      (∀ x, 0 ≤ radial x) ∧ radial center = 0 ∧
      (∀ q ∈ {x : M | 1 / 10 ≤ dist x center ∧ dist x center ≤ 10},
        1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR radial q) (gradFun gR radial q)) ∧
          Real.sqrt (gR.inner q (gradFun gR radial q) (gradFun gR radial q)) ≤ 1 + ε) ∧
      (∀ x, radial x ∈ Icc (1 / 5 : ℝ) 2 →
        1 / 5 - e < dist x center ∧ dist x center < 2 + e) ∧
      radial ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M | 1 / 10 ≤ dist x center ∧ dist x center ≤ 10} ∧
      (∃ O' : Set M, IsOpen O' ∧ radial ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ radial O' ∧ ∀ q ∈ O', gradFun gR radial q ≠ 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (radial x)) ∧
        (∀ x, annularCutoff cutoffProfile (radial x) ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, radial x ∈ Icc (3 / 10 : ℝ) (4 / 5) →
          annularCutoff cutoffProfile (radial x) = 1) ∧
        tsupport (fun x => annularCutoff cutoffProfile (radial x)) ⊆
          {x : M | 1 / 5 - e < dist x center ∧ dist x center < 9 / 10 + e} ∧
        ∀ q, Real.sqrt (gR.inner q
          (gradFun gR (fun x => annularCutoff cutoffProfile (radial x)) q)
          (gradFun gR (fun x => annularCutoff cutoffProfile (radial x)) q)) ≤ L * (1 + ε)
  modelChart : (ρ' : ℝ) → ρ' ∈ Icc (1 / 5 : ℝ) 2 → PartialDiffeomorph I I M (N model) ∞
  modelChart_source : ∀ ρ' (h : ρ' ∈ Icc (1 / 5 : ℝ) 2),
    (modelChart ρ' h).source = ball center (ρ' * radius)
  modelChart_target : ∀ ρ' (h : ρ' ∈ Icc (1 / 5 : ℝ) 2), (modelChart ρ' h).target = univ

structure ZeroModelFamily (g : SmoothRiemannianMetric I M) (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p)
    (β : ℕ → ℝ) {ι : Type} (N C : ι → Type) [∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H (N b)]
    [∀ b, MetricSpace (C b)] (o : ∀ b, C b) (δ ε e T V : ℝ) where
  centres : Set M
  finite_centres : centres.Finite
  zero : (i : M) → i ∈ centres → ZeroModelBall I M g N C o δ ε e
  zero_center : ∀ i (hi : i ∈ centres), (zero i hi).center = i
  radius_mem : ∀ i (hi : i ∈ centres),
    T * ρ i ≤ (zero i hi).radius ∧ (zero i hi).radius ≤ V * ρ i
  disjoint : ∀ i (hi : i ∈ centres) j (hj : j ∈ centres), i ≠ j →
    Disjoint (ball i (zero i hi).radius) (ball j (zero j hj).radius)
  meets_stratum : ∀ i (hi : i ∈ centres),
    (ball i (zero i hi).radius ∩ scaledSplittingStratum.{0, 0} ρ hρ β 0).Nonempty
  covers_stratum : scaledSplittingStratum.{0, 0} ρ hρ β 0 ⊆
    ⋃ i, ⋃ (hi : i ∈ centres), ball i ((zero i hi).radius / 10)
  one_end : ∀ i (hi : i ∈ centres), ∀ K : Set (N (zero i hi).model), IsCompact K →
    ∀ a₁ a₂ : N (zero i hi).model,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₁) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₂) →
      connectedComponentIn Kᶜ a₁ = connectedComponentIn Kᶜ a₂

end Data

end DifferentialGeometry.Geometry.Collapse
