module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.DeTurckLieFirstOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ZeroOrderTameBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.FirstOrderBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.CoefficientTameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.UniformConnectionDifferenceDerivativeCoefficient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.TailFirstOrderBounds

public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Path

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_uniform_component_bounds
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (C : ConvexJetConstants)
    (hC : HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  exact Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound_of_segment_bounds (I := I) (M := M) hDim g gBase
    hδ₀_nonneg hδ₀_lt C.secondOrder C.thirdOrder hC.secondOrder_nonneg hC.thirdOrder_nonneg
    hpath2 hpath3

private theorem remainderZeroOrder_norm_le_of_sq_le
    (a b : ℝ) (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith only [hb, hab]

private theorem remainderZeroOrder_sqrt_bound
    (r d t : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (Real.sqrt (4 * (4 * r ^ 2 + d ^ 2 + t ^ 2))) ^ 2 ≤
      (4 * (r + d + t)) ^ 2 := by
  have hinside : 0 ≤ 4 * (4 * r ^ 2 + d ^ 2 + t ^ 2) := by
    positivity
  rw [Real.sq_sqrt hinside]
  nlinarith only [sq_nonneg r, sq_nonneg d, sq_nonneg t,
    mul_nonneg hr hd, mul_nonneg hr ht, mul_nonneg hd ht]

set_option backward.isDefEq.respectTransparency true in
theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
            (∑ i ∈ Finset.range 2,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
                (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase
                  T T' hδ hδ' s)‖ ^ 2) ≤
              (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := exists_convex_jets (I := I) (M := M) gBase hΛ
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    linearizedRicciConnectionDifferenceOrder0CoeffField_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bd0, Bd1, hBd0, hBd1, hdla⟩ :=
    exists_uniform_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bt0, Bt1, hBt0, hBt1, htail⟩ :=
    Remainder.tail_h1_uniform (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  let R0 : ℝ → ℝ := fun R => Br0 (C.secondOrder * R)
  let R1 : ℝ → ℝ := fun R => Br1 (C.secondOrder * R) * C.thirdOrder
  let D0 : ℝ → ℝ := fun R => Bd0 (C.secondOrder * R)
  let D1 : ℝ → ℝ := fun R => Bd1 (C.secondOrder * R) * C.thirdOrder
  let T0 : ℝ → ℝ := fun R => Bt0 (C.secondOrder * R)
  let T1 : ℝ → ℝ := fun R => Bt1 (C.secondOrder * R) * C.thirdOrder
  let B0 : ℝ → ℝ := fun R => 4 * (R0 R + D0 R + T0 R)
  let B1 : ℝ → ℝ := fun R => 4 * (R1 R + D1 R + T1 R)
  have hCR : ∀ R : ℝ, 0 ≤ R → 0 ≤ C.secondOrder * R := fun R hR =>
    mul_nonneg hC.secondOrder_nonneg hR
  have hR0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R0 R := fun R hR =>
    hBr0 (C.secondOrder * R) (hCR R hR)
  have hR1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R1 R := fun R hR =>
    mul_nonneg (hBr1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hD0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D0 R := fun R hR =>
    hBd0 (C.secondOrder * R) (hCR R hR)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := fun R hR =>
    mul_nonneg (hBd1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hT0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T0 R := fun R hR =>
    hBt0 (C.secondOrder * R) (hCR R hR)
  have hT1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T1 R := fun R hR =>
    mul_nonneg (hBt1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  refine ⟨B0, B1, fun R hR => mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hR0 R hR) (hD0 R hR)) (hT0 R hR)),
    fun R hR => mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hR1 R hR) (hD1 R hR)) (hT1 R hR)), ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3' s hs
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hlow : 0 ≤ C.secondOrder * R := mul_nonneg hC.secondOrder_nonneg hR
  have hhigh : 0 ≤ C.thirdOrder * A := mul_nonneg hC.thirdOrder_nonneg hA
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.secondOrder * R) ^ 2 := by
    simpa only [P] using hpath2 T T' R hR hT2 hT2' s hs
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.thirdOrder * A) ^ 2 := by
    simpa only [P] using hpath3 T T' A hA hT3 hT3' s hs
  have hsingle : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ^ 2 ≤
      ∑ j ∈ Finset.range 4,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact Finset.single_le_sum
      (f := fun j : ℕ => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem
  have htopSq : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ^ 2 ≤
      (C.thirdOrder * A) ^ 2 := hsingle.trans hP3
  have htop : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ C.thirdOrder * A :=
    remainderZeroOrder_norm_le_of_sq_le _ _ hhigh htopSq
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  let RB : ℝ := R0 R + R1 R * A
  let DB : ℝ := D0 R + D1 R * A
  let TB : ℝ := T0 R + T1 R * A
  have hRB : 0 ≤ RB := add_nonneg (hR0 R hR) (mul_nonneg (hR1 R hR) hA)
  have hDB : 0 ≤ DB := add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
  have hTB : 0 ≤ TB := add_nonneg (hT0 R hR) (mul_nonneg (hT1 R hR) hA)
  have hRicRaw := hric g hEq hjet1 hjet2 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hRic : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g g₁)‖ ^ 2) ≤ RB ^ 2 := by
    simpa only [RB, R0, R1, mul_assoc] using hRicRaw
  have hDlaRaw := hdla g hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hDla : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤
      DB ^ 2 := by
    simpa only [DB, D0, D1, mul_assoc] using hDlaRaw
  have hTailRaw := htail g hEq hjet g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hTail : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g₁ gBase +
          lieCorrectionZeroField (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤ TB ^ 2 := by
    simpa only [TB, T0, T1, mul_assoc] using hTailRaw
  have hraw := RicciLinearization.ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_component_bounds (I := I) (M := M) g gBase T T' hδ hδ'
    s RB DB TB (by simpa only [g₁] using hRic)
    (by simpa only [g₁] using hDla) (by simpa only [g₁] using hTail)
  have hbound : (Real.sqrt (4 * (4 * RB ^ 2 + DB ^ 2 + TB ^ 2))) ^ 2 ≤
      (4 * (RB + DB + TB)) ^ 2 :=
    remainderZeroOrder_sqrt_bound RB DB TB hRB hDB hTB
  have hfactor : 4 * (RB + DB + TB) = B0 R + B1 R * A := by
    dsimp only [RB, DB, TB, B0, B1]
    ring
  exact hraw.trans (hbound.trans_eq (by rw [hfactor]))

theorem ricciDeTurckRemainderZeroOrderPathIntegral_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T T'
                hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderZeroOrderCoefficient_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hBA : 0 ≤ B0 R + B1 R * A :=
    add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hA)
  have hpath := Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M) g 2 2 1
    (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀)) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g gBase T T' hδ hδ')
    (hcoeff g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3')
  simpa only [Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderZeroOrderPathIntegral] using hpath

theorem ricciDeTurckRemainderFirstOrderCoefficient_h2_bound_of_uniform_component_bounds
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (C : ConvexJetConstants)
    (hC : HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 3 2 i
              (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  exact ricciDeTurckRemainderFirstOrderCoefficient_h2_tame_bound_of_segment_bounds (I := I) (M := M) hDim g gBase
    hδ₀_nonneg hδ₀_lt C.secondOrder C.thirdOrder hC.secondOrder_nonneg hC.thirdOrder_nonneg
    hpath2 hpath3

theorem ricciDeTurckRemainderFirstOrderCoefficient_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
            (∑ i ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 3 2 i
                (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
                  T T' hδ hδ' s)‖ ^ 2) ≤
              (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := exists_convex_jets (I := I) (M := M) gBase hΛ
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.exists_uniform_linearizedRicciConnectionDifferenceOrder1CoeffField_jet_two_tame_bound (IU := I) (MU := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bl0, Bl1, hBl0, hBl1, hlie⟩ :=
    deTurckLieFirstOrder_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  let R0 : ℝ → ℝ := fun R => Br0 (C.secondOrder * R)
  let R1 : ℝ → ℝ := fun R => Br1 (C.secondOrder * R) * C.thirdOrder
  let L0 : ℝ → ℝ := fun R => Bl0 (C.secondOrder * R)
  let L1 : ℝ → ℝ := fun R => Bl1 (C.secondOrder * R) * C.thirdOrder
  let B0 : ℝ → ℝ := fun R => 4 * R0 R + 2 * L0 R
  let B1 : ℝ → ℝ := fun R => 4 * R1 R + 2 * L1 R
  have hCR : ∀ R : ℝ, 0 ≤ R → 0 ≤ C.secondOrder * R := fun R hR =>
    mul_nonneg hC.secondOrder_nonneg hR
  have hR0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R0 R := fun R hR =>
    hBr0 (C.secondOrder * R) (hCR R hR)
  have hR1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R1 R := fun R hR =>
    mul_nonneg (hBr1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hL0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ L0 R := fun R hR =>
    hBl0 (C.secondOrder * R) (hCR R hR)
  have hL1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ L1 R := fun R hR =>
    mul_nonneg (hBl1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  refine ⟨B0, B1, fun R hR => add_nonneg
      (mul_nonneg (by norm_num) (hR0 R hR))
      (mul_nonneg (by norm_num) (hL0 R hR)),
    fun R hR => add_nonneg
      (mul_nonneg (by norm_num) (hR1 R hR))
      (mul_nonneg (by norm_num) (hL1 R hR)), ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3' s hs
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hlow : 0 ≤ C.secondOrder * R := mul_nonneg hC.secondOrder_nonneg hR
  have hhigh : 0 ≤ C.thirdOrder * A := mul_nonneg hC.thirdOrder_nonneg hA
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.secondOrder * R) ^ 2 := by
    simpa only [P] using hpath2 T T' R hR hT2 hT2' s hs
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.thirdOrder * A) ^ 2 := by
    simpa only [P] using hpath3 T T' A hA hT3 hT3' s hs
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  let RB : ℝ := R0 R + R1 R * A
  let LB : ℝ := L0 R + L1 R * A
  have hRB : 0 ≤ RB := add_nonneg (hR0 R hR) (mul_nonneg (hR1 R hR) hA)
  have hLB : 0 ≤ LB := add_nonneg (hL0 R hR) (mul_nonneg (hL1 R hR) hA)
  have hRicRaw := hric g hEq hjet1 hjet2 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 hP3
  have hRic : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 2 i
        (linearizedRicciConnectionDifferenceOrder1CoeffField
          (I := I) (M := M) g g₁)‖ ^ 2) ≤ RB ^ 2 := by
    simpa only [RB, R0, R1, mul_assoc] using hRicRaw
  have hLieRaw := hlie g hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 hP3
  have hLie : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 2 i
        (RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤
      LB ^ 2 := by
    simpa only [LB, L0, L1, mul_assoc] using hLieRaw
  have hraw := RicciLinearization.rhs_one_coefficient_sobolev_two_bound (I := I) (M := M) g gBase T T' hδ hδ'
    s RB LB (by simpa only [g₁] using hRic) (by simpa only [g₁] using hLie)
  have hinside : 0 ≤ 2 * (4 * RB ^ 2 + LB ^ 2) := by positivity
  have hbound : (Real.sqrt (2 * (4 * RB ^ 2 + LB ^ 2))) ^ 2 ≤
      (4 * RB + 2 * LB) ^ 2 := by
    rw [Real.sq_sqrt hinside]
    nlinarith [sq_nonneg RB, sq_nonneg LB, mul_nonneg hRB hLB]
  have hfactor : 4 * RB + 2 * LB = B0 R + B1 R * A := by
    dsimp only [RB, LB, B0, B1]
    ring
  exact hraw.trans (hbound.trans_eq (by rw [hfactor]))

theorem ricciDeTurckRemainderFirstOrderPathIntegral_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 3 2 i
              (Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g gBase T T'
                hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderFirstOrderCoefficient_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hBA : 0 ≤ B0 R + B1 R * A :=
    add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hA)
  have hpath := Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M) g 3 2 2
    (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀)) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gBase T T' hδ hδ')
    (hcoeff g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3')
  simpa only [Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderFirstOrderPathIntegral] using hpath

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Path

end
