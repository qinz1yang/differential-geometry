module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.Uniform
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.TraceRadiusFreeBounds
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PureTraceDifference

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_ricciConnectionDifferenceLowOrder_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨B0, B1, hB0, hB1, hB⟩ := exists_uniform_lowJetGrid_h2_tame_bound
    (I := I) (M := M) hDim gBase hΛ (r := 0) (s := 3) C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  have hsingle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact (Finset.single_le_sum
      (f := fun j : ℕ => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem).trans hP3
  have htop : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A := by
    nlinarith [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P)]
  refine hB g₀ hEq hjet1 hjet2 P (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)
    R A hR hA hP2 htop ?_
  intro i hi x
  rw [Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x

theorem exists_uniform_metricSharpDifference_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := sharpFlat_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_lowJetGrid_h2_bound
    (I := I) (M := M) hDim gBase hΛ (r := 1) (s := 1) C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  refine hB g₀ hEq hjet1 hjet2 P (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁)
    R hR hP ?_
  intro i hi x
  have hraw :
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
        C i * Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P i x := by
    simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
      hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x
  have hgrid_nn : ∀ k : ℕ,
      0 ≤ Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k x := by
    intro k
    unfold Parabolic.RicciLinearization.lowJetGrid
    exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ =>
      Finset.prod_nonneg fun m _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀
          0 (2 + e m) x _
  have himem : i ∈ Finset.range (i + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self i)
  have hsingle : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P i x ≤
      ∑ k ∈ Finset.range (i + 1),
        Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k x :=
    Finset.single_le_sum (fun k _ => hgrid_nn k) himem
  exact hraw.trans (mul_le_mul_of_nonneg_left hsingle (hC i))

theorem exists_uniform_deTurckLieTrace_h2_bound
    (p : ℕ) (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (σ : Equiv.Perm (Fin (p + 2))) (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := trace_grid_uniform (I := I) (M := M) p hδ₀
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_lowJetGrid_h2_bound
    (I := I) (M := M) hDim gBase hΛ (r := p + 2) (s := p) C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound σ R hR hP
  refine hB g₀ hEq hjet1 hjet2 P
    (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ) R hR hP ?_
  intro i hi x
  simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound σ i x

theorem exists_uniform_deTurckLieTraceTwo_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (σ : Equiv.Perm (Fin 4)) (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := trace_grid_uniform (I := I) (M := M) 2 hδ₀
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_lowJetGrid_h2_bound
    (I := I) (M := M) hDim gBase hΛ (r := 2 + 2) (s := 2) C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound σ R hR hP
  refine hB g₀ hEq hjet1 hjet2 P
    (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ) R hR hP ?_
  intro i hi x
  simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound σ i x

theorem linearizedRicciConnectionDifferenceOrder0CoeffField_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    exists_uniform_deTurckLieTraceTwo_h2_bound (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Ck, hCk, hkerPt⟩ :=
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.ricci0_ker_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨Bk0, Bk1, hBk0, hBk1, hker⟩ :=
    exists_uniform_jetGrid_h1_tame_bound (I := I) (M := M) hDim gBase hΛ0
      (r := 2) (s := 4) Ck hCk
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk0 R
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk1 R
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk0 R hR), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk1 R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hkernel : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)‖ ^ 2) ≤
      (Bk0 R + Bk1 R * A) ^ 2 := by
    refine hker g₀ hEq hjet1 hjet2 P
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
      R A hR hA hP2 htop ?_
    intro i hi x
    simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
      hkerPt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x
  let pureF : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
  let R1 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgPerm0231
  let R2 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgPerm0321
  let R3 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgumentDoubleTransposition
  have hcomb : ricciCometricFourTraceCoefficient (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    simpa only [pureF, R1, R2, R3] using
      ricciCometricFourTraceCoefficient_eq_reindex_combination
        (I := I) (M := M) g₀ g₁
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4)) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF ρ)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro ρ i
    rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
  have hpure : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) ≤
      (Bt R) ^ 2 := by
    have ht := htrace g₀ hEq hjet1 hjet2 g₁ P htie
      hδ_le hδ_nonneg hbound (Equiv.refl (Fin 4)) R hR hP2
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2
              (Equiv.refl (Fin 4)))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [reindexedPureTrace, Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots
          (I := I) (M := M),
          Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
        dsimp only [pureF]
        rw [pure_eq (I := I) (M := M) g₀ g₁]
      _ ≤ (Bt R) ^ 2 := ht
  have hcastNorm : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ≤
      2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro i
    rw [hcomb, iteratedCovGrad_smul,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs,
      show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    have h1 := norm_add_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2)
    have h2 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)
    have h3 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2 -
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3)
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0231 i,
      show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0321 i] at h1
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgumentDoubleTransposition i] at h3
    linarith [norm_nonneg
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)]
  have hcast : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
      (2 * Bt R) ^ 2 := by
    have hsq : ∀ i : ℕ,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
        4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 := by
      intro i
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcastNorm i) 2
      nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
      _ = 4 * (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (Bt R) ^ 2 :=
        mul_le_mul_of_nonneg_left hpure (by norm_num)
      _ = (2 * Bt R) ^ 2 := by ring
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
    (I := I) (M := M) g₀ g₁]
  have hout := happ g₀ hEq hjet1 hjet2
    (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
    (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
    (2 * Bt R) (Bk0 R + Bk1 R * A)
    (mul_nonneg (by norm_num) (hBt R hR))
    (add_nonneg (hBk0 R hR) (mul_nonneg (hBk1 R hR) hA))
    hcast hkernel
  have hsquare := pow_le_pow_left₀
    (norm_nonneg
      (⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)⟩ :
          Tensor.Variational.SmoothCcTensorH1 g₀ 2 2)) hout 2
  rw [h1_norm_sq_jet (I := I) (M := M) g₀ 2 2
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
      (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))] at hsquare
  have houtJet : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
          (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))‖ ^ 2) ≤
      (Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A)) ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hfactor :
      Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact houtJet

end DifferentialGeometry.Analysis.Spectral

end
