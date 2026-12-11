module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.Basic
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.VectorFieldBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.DeTurckLieSecondOrderCoefficientJetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.InteriorProductJetBound
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient

public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature (chartRiemannTensor)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
private theorem lieSecondOrder_jet_le
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) := by
  let fr : ℝ := Module.finrank ℝ E
  have hper : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)‖ ^ 2 ≤
        fr ^ 2 *
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
    intro q
    let F : M → ℝ := fun x => fr ^ 2 *
      riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)).toSection x)
    have hF : MeasureTheory.Integrable F
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [F]
      exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 1 (2 + q)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g))).const_mul _
    have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU))
      F hF (fun x => by
        simpa only [F, fr] using
          deTurckLieCovariantDerivativeSecondOrderCoefficient_sub_l2 (I := I) (M := M) g gT gU q x)
    have hint : (∫ x,
        riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    dsimp only [F] at hsq
    rw [MeasureTheory.integral_const_mul, hint] at hsq
    exact hsq
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 3, fr ^ 2 *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hper q
    _ = fr ^ 2 * ∑ q ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
      rw [Finset.mul_sum]

theorem exists_deTurckLieSecondOrder_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ 1 / 3) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ 1 / 3) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hconn⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_connectionSecondOrder_difference_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let fr : ℝ := Module.finrank ℝ E
  let B0 : ℝ → ℝ := fun R => fr * C0 R
  let B1 : ℝ → ℝ := fun R => fr * C1 R
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨B0, B1, fun R hR => mul_nonneg hfr (hC0 R hR),
    fun R hR => mul_nonneg hfr (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  let X : ℝ := C0 R * D3 + C1 R * D2 + C1 R * A * D2
  have hC :
      covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤ X ^ 2 := by
    simpa only [X] using
      hconn gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) := by
            simpa only [fr] using
              lieSecondOrder_jet_le (I := I) (M := M) g gT gU
    _ ≤ fr ^ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hC (sq_nonneg fr)
    _ = (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
      simp only [B0, B1, X]
      ring

theorem deTurck_lie_term_two_coefficient_sobolev_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT) ≤
        (B R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    exists_deTurckLieSecondOrder_pairing_h2_bound (I := I) (M := M) hDim g
  let H2 : ℝ := Real.sqrt 2
  let B : ℝ → ℝ := fun R =>
    H2 * (B0 0 + B1 0 + B1 0 * R)
  have hH2 : 0 ≤ H2 := Real.sqrt_nonneg _
  have hH2sq : H2 ^ 2 = (2 : ℝ) := by
    simpa only [H2] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hB00 : 0 ≤ B0 0 := hB0 0 (by norm_num)
  have hB10 : 0 ≤ B1 0 := hB1 0 (by norm_num)
  have jet_zero_lip : ∀ {r s m : ℕ},
      covariantJetNormSq (I := I) (M := M) g m
        (0 : SmoothCcTensor g r s) = 0 := by
    intro r s m
    unfold covariantJetNormSq
    apply Finset.sum_eq_zero
    intro q hq
    rw [ipjb_iteratedCovGrad_zero, norm_zero, zero_pow (by norm_num)]
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hH2
      (add_nonneg (add_nonneg hB00 hB10) (mul_nonneg hB10 hR))
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let J2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 T
  let D2 : ℝ := Real.sqrt J2
  let X : ℝ := B0 0 * A + B1 0 * D2 + B1 0 * A * D2
  let L : ℝ := (B0 0 + B1 0 + B1 0 * R) * A
  have hJ2 : 0 ≤ J2 :=
    covariantJetNormSq_nonneg (I := I) (M := M) g T
  have hD2 : 0 ≤ D2 := Real.sqrt_nonneg _
  have hD2sq : D2 ^ 2 = J2 := by
    simpa only [D2] using Real.sq_sqrt hJ2
  have hJ23 : J2 ≤ covariantJetNormSq (I := I) (M := M) g 3 T := by
    simpa only [J2] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) T
  have hD2A : D2 ≤ A := by
    nlinarith only [hD2sq, hJ23, hT3, hD2, hA]
  have hD2R : D2 ≤ R := by
    have : J2 ≤ R ^ 2 := by simpa only [J2] using hT2
    nlinarith only [hD2sq, this, hD2, hR]
  have hZsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g
          (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hZtie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  have hdiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤ X ^ 2 := by
    simpa only [X] using
      hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hZsymm hTtie hZtie
        hδ_le hδ0 hδT hδ_le hδ0 hδZ
        0 A D2 A (by norm_num) hA hD2 hA
        (by rw [jet_zero_lip]; norm_num)
        hT3
        (by
          rw [sub_zero]
          change J2 ≤ D2 ^ 2
          rw [hD2sq])
        (by simpa only [sub_zero] using hT3)
  have hbase :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) = 0 := by
    apply le_antisymm
    · calc
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤
          (Module.finrank ℝ E : ℝ) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2
              (ConnectionDifference.connectionDifferenceSection (I := I) g g) :=
          covariantJetNormSq_two_deTurckLieCovariantDerivativeSecondOrderCoefficient_le (I := I) (M := M) g g
        _ = 0 := by
          rw [ConnectionDifference.connectionDifferenceSection_self, jet_zero_lip, mul_zero]
    · exact covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hX0 : 0 ≤ X := by
    exact add_nonneg
      (add_nonneg (mul_nonneg hB00 hA) (mul_nonneg hB10 hD2))
      (mul_nonneg (mul_nonneg hB10 hA) hD2)
  have hXL : X ≤ L := by
    simp only [X, L]
    have hmid : B1 0 * D2 ≤ B1 0 * A :=
      mul_le_mul_of_nonneg_left hD2A hB10
    have hlast : B1 0 * A * D2 ≤ B1 0 * A * R :=
      mul_le_mul_of_nonneg_left hD2R (mul_nonneg hB10 hA)
    nlinarith only [hmid, hlast]
  have hsplit :
      deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT =
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
        deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g := by
    module
  rw [hsplit]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        ((deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g) +
        covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g)) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * (X ^ 2 + 0) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiff (le_of_eq hbase))
        (by norm_num)
    _ ≤ 2 * L ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_zero] using pow_le_pow_left₀ hX0 hXL 2)
        (by norm_num)
    _ = (B R * A) ^ 2 := by
      simp only [B, L]
      rw [← hH2sq]
      ring

theorem exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT) ≤
        (B R * A) ^ 2 := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 3
  obtain ⟨Cr, hCr, hrevB⟩ :=
    DifferentialGeometry.Analysis.Sobolev.reverse_slot_sobolev_two_bound (I := I) (M := M) g
  obtain ⟨Bs, hBs, hwSelf⟩ :=
    exists_deTurckLieSelfTerm_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g
  let Hc : ℝ := Real.sqrt C
  let B : ℝ → ℝ := fun R =>
    Hc * Cr * (1 + R) * Bs R
  have hHc : 0 ≤ Hc := Real.sqrt_nonneg _
  have hHcSq : Hc ^ 2 = C := by
    simpa only [Hc] using Real.sq_sqrt hC
  refine ⟨B, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hHc hCr) (by linarith))
      (hBs R hR)
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let RF : SmoothCcTensor g 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) gT g)
  let CD : SmoothCcTensor g 0 3 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT)
  have hRF0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 RF :=
    covariantJetNormSq_nonneg (I := I) (M := M) g RF
  have hCD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 CD :=
    covariantJetNormSq_nonneg (I := I) (M := M) g CD
  have hRF :
      covariantJetNormSq (I := I) (M := M) g 2 RF ≤
        (Cr * (1 + R)) ^ 2 := by
    simpa only [RF] using hrevB gT T hT hTtie R hR hT2
  have hCD :
      covariantJetNormSq (I := I) (M := M) g 2 CD ≤
        (Bs R * A) ^ 2 := by
    rw [covariantJetNormSq_domDomCongrSection]
    simpa only [TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.metricLoweredConnectionDifference_eq_connectionDifferenceLoweredCc] using
      hwSelf gT T hT hTtie hδ_le hδ0 hδT hδZ
        R A hR hA hT2 hT3
  have hraw := happ RF CD
  change covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT) ≤
    C * covariantJetNormSq (I := I) (M := M) g 2 RF *
      covariantJetNormSq (I := I) (M := M) g 2 CD at hraw
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 RF *
        covariantJetNormSq (I := I) (M := M) g 2 CD := hraw
    _ ≤ C * (Cr * (1 + R)) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 CD :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRF hC) hCD0
    _ ≤ C * (Cr * (1 + R)) ^ 2 * (Bs R * A) ^ 2 :=
      mul_le_mul_of_nonneg_left hCD
        (mul_nonneg hC (sq_nonneg _))
    _ = (B R * A) ^ 2 := by
      simp only [B]
      rw [← hHcSq]
      ring

theorem exists_bilinearSlotInsertionCoefficient_deTurckLieConnectionDifferenceDerivativeConnTermPt_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT)) ≤
        (((Module.finrank ℝ E : ℝ)) * B R * A) ^ 2 := by
  obtain ⟨Bs, hBs, hwSelf⟩ :=
    exists_deTurckLieSelfTerm_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g
  refine ⟨Bs, hBs, ?_⟩
  intro gT T hT hTtie δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  have hbase : bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) =
      ConnectionDifference.connectionDifferenceSection (I := I) gT g :=
    (connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero
      (I := I) (M := M) g gT).symm
  have hw := hwSelf gT T hT hTtie hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3
  have h0 : covariantJetNormSq (I := I) (M := M) g 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT)) ≤
      (Bs R * A) ^ 2 := by
    rw [hbase, connectionSecondOrder_covariantJetNormSq_two_bound (I := I) (M := M) g gT]
    exact hw
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT)) :=
      DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_bilinearSlotInsertionCoefficient_two_le (I := I) (M := M) g _
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (Bs R * A) ^ 2 :=
      mul_le_mul_of_nonneg_left h0
        (pow_nonneg (Nat.cast_nonneg _) 2)
    _ = (((Module.finrank ℝ E : ℝ)) * Bs R * A) ^ 2 := by ring

end DifferentialGeometry.Analysis.Spectral

end
