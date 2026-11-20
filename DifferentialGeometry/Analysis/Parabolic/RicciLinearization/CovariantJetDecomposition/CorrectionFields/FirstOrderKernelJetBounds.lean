module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.BackgroundJetBounds

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem firstOrderKernel_jet_bound_background
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Kk : ℕ → ℝ, (∀ i, 0 ≤ Kk i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq (I := I) (M := M) g i
            (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g_bg T
              (0 : SmoothCcTensor g 0 2) hδg hδZ s) ≤
          Kk i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  have h30 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h31 : (1 / 3 : ℝ) < 1 := by norm_num
  have hΛ₀0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (1 / 3) :=
    mul_nonneg (Nat.cast_nonneg _) h30
  obtain ⟨Kw, hKw_nn, hw⟩ := low1AntidiagonalTupleGridWindowBackground (I := I) (M := M) g g_bg h31
  obtain ⟨Kint, hKint_nn, hint⟩ := antidiagonalTupleGridWindow_bound_to_covariant_jet_bound (I := I) (M := M) g hΛ₀0
  refine ⟨fun i => ∑ q ∈ Finset.range (i + 1),
      Kw q * (∑ k ∈ Finset.range (q + 2), Kint k),
    fun i => Finset.sum_nonneg (fun q _ => mul_nonneg (hKw_nn q)
      (Finset.sum_nonneg (fun k _ => hKint_nn k))), ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le h31
  have hTsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * (1 / 3)) ^ 2 := by
    intro x
    have h := riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g h30 T hδ_le hδ0 hδg x
    have hsT : ccTensor02Symm (I := I) (M := M) g T = T := by
      simpa only [ccTensor02Symm] using
        ccTensor02Symm_eq_self (I := I) (M := M) g T hT
    rwa [hsT] at h
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hP : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (convexPerturbation (I := I) g T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδg hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith only [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    rwa [heq] at hraw
  have htie : ∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath (I := I) g T 0 hδg hδZ s).inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g
          (convexPerturbation (I := I) g T 0 s) x u v :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδg hδZ hsmem y v w
  have hcz : convexPerturbation (I := I) g T 0 s = s • T := by
    simp [convexPerturbation]
  have hPsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
      ((convexPerturbation (I := I) g T 0 s).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) * (1 / 3)) ^ 2 := by
    intro x
    rw [hcz, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    nlinarith [hTsup x, riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 2 x (T.toSection x), hs2]
  have hPjet : ∀ n : ℕ, covariantJetNormSq (I := I) (M := M) g n
      (convexPerturbation (I := I) g T 0 s) ≤
        covariantJetNormSq (I := I) (M := M) g n T := by
    intro n
    rw [hcz, covariantJetNormSq_smul]
    nlinarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := n) g T, hs2]
  have heq : ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g_bg T
        (0 : SmoothCcTensor g 0 2) hδg hδZ s =
      (-2 : ℝ) • linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδg hδZ s) +
        deTurckLieFirstOrderCoeff (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδg hδZ s) g_bg := rfl
  have hq : ∀ q : ℕ, ‖iteratedCovGrad (I := I) g 3 2 q
        (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g_bg T
          (0 : SmoothCcTensor g 0 2) hδg hδZ s)‖ ^ 2 ≤
      Kw q * (∑ k ∈ Finset.range (q + 2), Kint k) *
        (1 + ∑ j ∈ Finset.range (q + 2),
          ‖iteratedCovGrad (I := I) g 0 2 j
            (convexPerturbation (I := I) g T 0 s)‖ ^ 2) := by
    intro q
    refine hint (convexPerturbation (I := I) g T 0 s) hPsup 3 2 q 2 _ (Kw q)
      (hKw_nn q) ?_
    intro x
    rw [heq]
    exact hw (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
      (convexPerturbation (I := I) g T 0 s) htie hδ_le hδ0 hP hPsup q x
  have hPS : ∀ q : ℕ, q ≤ i →
      (∑ j ∈ Finset.range (q + 2), ‖iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T 0 s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 := by
    intro q hqi
    have h1 : (∑ j ∈ Finset.range (q + 2), ‖iteratedCovGrad (I := I) g 0 2 j
          (convexPerturbation (I := I) g T 0 s)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (q + 2), ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
      hPjet (q + 1)
    refine h1.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  have hS_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold covariantJetNormSq
  calc ∑ q ∈ Finset.range (i + 1), ‖iteratedCovGrad (I := I) g 3 2 q
          (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g_bg T
            (0 : SmoothCcTensor g 0 2) hδg hδZ s)‖ ^ 2
      ≤ ∑ q ∈ Finset.range (i + 1),
          Kw q * (∑ k ∈ Finset.range (q + 2), Kint k) *
            (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
        refine Finset.sum_le_sum (fun q hqm => ?_)
        refine (hq q).trans ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hKw_nn q) (Finset.sum_nonneg (fun k _ => hKint_nn k)))
        have := hPS q (by have := Finset.mem_range.mp hqm; omega)
        linarith only [this]
    _ = (∑ q ∈ Finset.range (i + 1),
          Kw q * (∑ k ∈ Finset.range (q + 2), Kint k)) *
          (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
        rw [Finset.sum_mul]

theorem firstOrderKernel_jet_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kk : ℕ → ℝ, (∀ i, 0 ≤ Kk i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq (I := I) (M := M) g i
            (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T
              (0 : SmoothCcTensor g 0 2) hδg hδZ s) ≤
          Kk i * (1 + ∑ j ∈ Finset.range (i + 2),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :=
  firstOrderKernel_jet_bound_background (I := I) (M := M) g g

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
