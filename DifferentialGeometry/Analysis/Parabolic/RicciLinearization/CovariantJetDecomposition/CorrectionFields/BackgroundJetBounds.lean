module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.TameEnvelope
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.EndomorphismTermBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.InsertionDifferenceWindow
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Action.SelfBounds

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem covariantJetNormSq_le_of_perOrder_bound (g : SmoothRiemannianMetric I M) {r c : ℕ}
    (X : SmoothCcTensor g r c) (i : ℕ) (A B : ℕ → ℝ) {u v : ℝ}
    (hstep : ∀ q ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g r c q X‖ ^ 2 ≤ (A q + B q * u) * v) :
    covariantJetNormSq (I := I) (M := M) g i X ≤
      ((∑ q ∈ Finset.range (i + 1), A q) +
        (∑ q ∈ Finset.range (i + 1), B q) * u) * v := by
  unfold covariantJetNormSq
  refine le_trans (Finset.sum_le_sum hstep) (le_of_eq ?_)
  have hterm : ∀ q : ℕ, (A q + B q * u) * v = A q * v + B q * (u * v) :=
    fun q => by ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem covariantJetNormSq_le_of_jet_le (g : SmoothRiemannianMetric I M) {r c : ℕ}
    (X : SmoothCcTensor g r c) (i : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ q, 0 ≤ A q) (hB : ∀ q, 0 ≤ B q)
    (P T : SmoothCcTensor g 0 2)
    (hPk : ∀ k : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k P‖ ^ 2 ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ ^ 2)
    (hX : ∀ q : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g r c q X‖ ^ 2 ≤
      (A q + B q * ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2) *
        (1 + ∑ j ∈ Finset.range (q + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2)) :
    covariantJetNormSq (I := I) (M := M) g i X ≤
      ((∑ q ∈ Finset.range (i + 1), A q) +
        (∑ q ∈ Finset.range (i + 1), B q) *
          ∑ j ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  refine covariantJetNormSq_le_of_perOrder_bound (I := I) (M := M) g X i A B (fun q hq => ?_)
  have hqi : q ≤ i := by have := Finset.mem_range.mp hq; omega
  refine le_trans (hX q) ?_
  have hHP_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hHT_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hH3 : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2) ≤
      ∑ j ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 :=
    Finset.sum_le_sum (fun j _ => hPk (1 + j))
  have hbud : (1 + ∑ j ∈ Finset.range (q + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤
      1 + ∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
    have h1 : (∑ j ∈ Finset.range (q + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤
        ∑ j ∈ Finset.range (q + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => hPk j)
    have h2 : (∑ j ∈ Finset.range (q + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    linarith
  have hbud_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (q + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 := by
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.range (q + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  refine mul_le_mul (by nlinarith [hB q]) hbud hbud_nn ?_
  nlinarith [hA q, hB q, hHT_nn]

theorem lieBackgroundJet
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K0 K2 : ℕ → ℝ, (∀ i, 0 ≤ K0 i) ∧ (∀ i, 0 ≤ K2 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (v w : TangentSpace I x),
          ccTensorBilin (I := I) g T x v w =
            ccTensorBilin (I := I) g T x w v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1)
        (_hP0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          ((convexPerturbation (I := I) g T 0 s).toSection x) ≤ 1)
        (i : ℕ),
        covariantJetNormSq (I := I) (M := M) g i
            ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g_bg -
              deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδg hδZ
                lieDecompositionQ lieDecompositionEps s) +
              (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g
                  (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g_bg -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g
                  (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g)) ≤
          (K0 i + K2 i * ∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) *
            (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Ac, Bc, hAc_nn, hBc_nn, hcov⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_deTurckLieAction_jet_bound (I := I) (M := M) hDim g hδ₀
  obtain ⟨Ca, hCa_nn, hCa⟩ := PalatiniDecomposition.palatiniCovDerivTermDiff_pointwise_gridWindow (I := I) (M := M) g g_bg hδ₀
  obtain ⟨Cb, hCb_nn, hCb⟩ := PalatiniDecomposition.palatiniEndoTermDiff_pointwise_gridWindow (I := I) (M := M) g g_bg hδ₀
  obtain ⟨Kint, hKint_nn, hint⟩ :=
    antidiagonalTupleGridWindow_bound_to_covariant_jet_bound (I := I) (M := M) g (Λ₀ := 1) zero_le_one
  set Aa : ℕ → ℝ := fun q => Ca q * ∑ k ∈ Finset.range (q + 2), Kint k with hAa_def
  set Ab : ℕ → ℝ := fun q => Cb q * ∑ k ∈ Finset.range (q + 2), Kint k with hAb_def
  have hAa_nn : ∀ q, 0 ≤ Aa q := fun q =>
    mul_nonneg (hCa_nn q) (Finset.sum_nonneg fun k _ => hKint_nn k)
  have hAb_nn : ∀ q, 0 ≤ Ab q := fun q =>
    mul_nonneg (hCb_nn q) (Finset.sum_nonneg fun k _ => hKint_nn k)
  refine ⟨fun i => 4 * (∑ q ∈ Finset.range (i + 1), Ac q) +
      4 * (∑ q ∈ Finset.range (i + 1), Aa q) +
      2 * (∑ q ∈ Finset.range (i + 1), Ab q),
    fun i => 4 * (∑ q ∈ Finset.range (i + 1), Bc q),
    fun i => by
      have h1 : 0 ≤ ∑ q ∈ Finset.range (i + 1), Ac q :=
        Finset.sum_nonneg fun q _ => hAc_nn q
      have h2 : 0 ≤ ∑ q ∈ Finset.range (i + 1), Aa q :=
        Finset.sum_nonneg fun q _ => hAa_nn q
      have h3 : 0 ≤ ∑ q ∈ Finset.range (i + 1), Ab q :=
        Finset.sum_nonneg fun q _ => hAb_nn q
      linarith,
    fun i => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun q _ => hBc_nn q), ?_⟩
  intro T hT δ hδ_le hδ0 hδg hδZ s hs hP0 i
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδg hδZ s with hgm_def
  set P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T 0 s with hP_def
  have hPeq : P = s • T := by
    rw [hP_def, convexPerturbation, smul_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain (lt_of_le_of_lt hδ_le hδ₀)
      (lt_of_le_of_lt hδ_le hδ₀) hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w + ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    rw [hgm_def, hP_def]
    exact metricPerturbationPath_inner_of_mem (I := I) g T 0 hδg hδZ hsmem y v w
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδg hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rw [hP_def]
    rwa [heq] at hraw
  have hPk : ∀ k : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k P‖ ^ 2 ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ ^ 2 := by
    intro k
    rw [hPeq, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul
      (I := I) (M := M) g 0 2 k s T, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖, hsq]
  have hP0' : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (P.toSection x) ≤ (1 : ℝ) ^ 2 := by
    intro x
    simpa only [one_pow, hP_def] using hP0 x
  let Xc : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g -
      deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδg hδZ lieDecompositionQ lieDecompositionEps s
  let Xa : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g
  let Xb : SmoothCcTensor g 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g
  have hcovL : covariantJetNormSq (I := I) (M := M) g i Xc ≤
      ((∑ q ∈ Finset.range (i + 1), Ac q) +
          (∑ q ∈ Finset.range (i + 1), Bc q) *
            ∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    apply covariantJetNormSq_le_of_jet_le (I := I) (M := M) g Xc i Ac Bc hAc_nn hBc_nn P T hPk
    intro q
    simpa only [Xc, gm] using
      hcov T hT hδ_le hδ0 hδg hδZ hs hP0 q
  have haStep : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 q Xa‖ ^ 2 ≤
        (Aa q + 0 * ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2) *
          (1 + ∑ j ∈ Finset.range (q + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
    intro q
    have hpt := hCa gm P htie hδ_le hδ0 hδP q
    have hraw := hint P hP0' 2 2 q 2
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g)
      (Ca q) (hCa_nn q) hpt
    have hxa : Xa =
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g := rfl
    rw [hxa]
    simpa only [hAa_def, zero_mul, add_zero] using hraw
  have hbStep : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 q Xb‖ ^ 2 ≤
        (Ab q + 0 * ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2) *
          (1 + ∑ j ∈ Finset.range (q + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
    intro q
    have hpt := hCb gm P htie hδ_le hδ0 hδP q
    have hraw := hint P hP0' 2 2 q 2
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g)
      (Cb q) (hCb_nn q) hpt
    have hxb : Xb =
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g := rfl
    rw [hxb]
    simpa only [hAb_def, zero_mul, add_zero] using hraw
  have haL : covariantJetNormSq (I := I) (M := M) g i Xa ≤
      (∑ q ∈ Finset.range (i + 1), Aa q) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    simpa only [Finset.sum_const_zero, zero_mul, add_zero] using
      (covariantJetNormSq_le_of_jet_le (I := I) (M := M) g Xa i Aa (fun _ => 0) hAa_nn
        (fun _ => le_rfl) P T hPk haStep)
  have hbL : covariantJetNormSq (I := I) (M := M) g i Xb ≤
      (∑ q ∈ Finset.range (i + 1), Ab q) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    simpa only [Finset.sum_const_zero, zero_mul, add_zero] using
      (covariantJetNormSq_le_of_jet_le (I := I) (M := M) g Xb i Ab (fun _ => 0) hAb_nn
        (fun _ => le_rfl) P T hPk hbStep)
  have hrw :
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g_bg -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδg hδZ lieDecompositionQ lieDecompositionEps s) +
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) =
      (Xc + Xa) + Xb := by
    dsimp only [Xc, Xa, Xb]
    abel
  rw [hrw]
  have j1 := covariantJetNormSq_add_le (I := I) (M := M) g i Xc Xa
  have j2 := covariantJetNormSq_add_le (I := I) (M := M) g i (Xc + Xa) Xb
  have hfin :
      ((4 * (∑ q ∈ Finset.range (i + 1), Ac q) +
          4 * (∑ q ∈ Finset.range (i + 1), Aa q) +
          2 * (∑ q ∈ Finset.range (i + 1), Ab q)) +
        (4 * (∑ q ∈ Finset.range (i + 1), Bc q)) *
          ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) =
      4 * (((∑ q ∈ Finset.range (i + 1), Ac q) +
          (∑ q ∈ Finset.range (i + 1), Bc q) *
            ∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
      4 * ((∑ q ∈ Finset.range (i + 1), Aa q) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) +
      2 * ((∑ q ∈ Finset.range (i + 1), Ab q) *
        (1 + ∑ j ∈ Finset.range (i + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) := by
    ring
  rw [hfin]
  linarith [j1, j2, hcovL, haL, hbL]

theorem insBackgroundJet
    (g g_bg : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K0 : ℕ → ℝ, (∀ i, 0 ≤ K0 i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1)
        (_hP0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          ((convexPerturbation (I := I) g T 0 s).toSection x) ≤ 1)
        (i : ℕ),
        covariantJetNormSq (I := I) (M := M) g i
            (lieCorrectionZeroInsertion (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g_bg -
              lieCorrectionZeroInsertion (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g) ≤
          K0 i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := TensorHilbert.LieCorrection.ZeroOrder.lieCorrectionZeroInsDiffAntidiagonalTupleGridWindow (I := I) (M := M) g g_bg hδ₀
  obtain ⟨Kint, hKint_nn, hint⟩ :=
    antidiagonalTupleGridWindow_bound_to_covariant_jet_bound (I := I) (M := M) g (Λ₀ := 1) zero_le_one
  set A : ℕ → ℝ := fun q =>
    C q * ∑ k ∈ Finset.range (q + 2), Kint k with hA_def
  have hA_nn : ∀ q, 0 ≤ A q := fun q =>
    mul_nonneg (hC_nn q) (Finset.sum_nonneg fun k _ => hKint_nn k)
  refine ⟨fun i => ∑ q ∈ Finset.range (i + 1), A q,
    fun i => Finset.sum_nonneg (fun q _ => hA_nn q), ?_⟩
  intro T δ hδ_le hδ0 hδg hδZ s hs hP0 i
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδg hδZ s with hgm_def
  set P : SmoothCcTensor g 0 2 :=
    convexPerturbation (I := I) g T 0 s with hP_def
  have hPeq : P = s • T := by
    rw [hP_def, convexPerturbation, smul_zero, zero_add]
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain (lt_of_le_of_lt hδ_le hδ₀)
      (lt_of_le_of_lt hδ_le hδ₀) hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w + ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    rw [hgm_def, hP_def]
    exact metricPerturbationPath_inner_of_mem (I := I) g T 0 hδg hδZ hsmem y v w
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδg hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rw [hP_def]
    rwa [heq] at hraw
  have hPk : ∀ k : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k P‖ ^ 2 ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ ^ 2 := by
    intro k
    rw [hPeq, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul
      (I := I) (M := M) g 0 2 k s T,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖, hsq]
  have hP0' : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (P.toSection x) ≤ (1 : ℝ) ^ 2 := by
    intro x
    simpa only [one_pow, hP_def] using hP0 x
  let X : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
      lieCorrectionZeroInsertion (I := I) (M := M) g gm g
  have hstep : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 q X‖ ^ 2 ≤
        (A q + 0 * ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) P‖ ^ 2) *
          (1 + ∑ j ∈ Finset.range (q + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) := by
    intro q
    have hpt := hC gm P htie hδ_le hδ0 hδP q
    have hraw := hint P hP0' 2 2 q 2 X (C q) (hC_nn q) hpt
    simpa only [hA_def, zero_mul, add_zero] using hraw
  simpa only [X, Finset.sum_const_zero, zero_mul, add_zero] using
    (covariantJetNormSq_le_of_jet_le (I := I) (M := M) g X i A (fun _ => 0) hA_nn
      (fun _ => le_rfl) P T hPk hstep)





end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields

end
