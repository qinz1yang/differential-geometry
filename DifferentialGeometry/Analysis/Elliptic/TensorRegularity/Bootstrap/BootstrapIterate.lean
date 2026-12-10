module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.IteratedRegularityBootstrap

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section Headline

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

local notation "dimE" => Module.finrank ℝ E

omit [I.Boundaryless] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
private lemma chain_step_le
    {S S' BFp BFp' L : ℝ≥0∞} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hBF_mono : BFp ≤ BFp')
    (hlow : S ≤ ENNReal.ofReal c * (BFp + L))
    (hstep : S' ≤ ENNReal.ofReal a * (BFp' + S)) :
    S' ≤ ENNReal.ofReal (a * (1 + c)) * (BFp' + L) := by
  have hlow' : S ≤ ENNReal.ofReal c * (BFp' + L) :=
    hlow.trans (mul_le_mul_of_nonneg_left (add_le_add hBF_mono (le_refl L))
      (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal c from zero_le))
  have hsum : BFp' + S ≤ (1 + ENNReal.ofReal c) * (BFp' + L) := by
    rw [add_mul, one_mul]
    exact add_le_add (le_add_right (le_refl BFp')) hlow'
  refine hstep.trans ?_
  refine (mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal a from zero_le)).trans (le_of_eq ?_)
  rw [← mul_assoc,
    show (1 : ℝ≥0∞) + ENNReal.ofReal c = ENNReal.ofReal (1 + c) from by
      rw [ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 from zero_le_one) hc, ENNReal.ofReal_one],
    ← ENNReal.ofReal_mul ha]

theorem tensorComponent_aPriori_estimate
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (k : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {Ω'' : Set EuclN} (hΩ''_open : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω''))
    (hΩ''_target : Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (hK_Ω'' : K ⊆ Ω'') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T F : SmoothCcTensor g r s),
      tsupport T.toFun ⊆ (chartAt H α).source →
      tsupport F.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      (∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) ⊆ K) →
      (∀ v : SmoothCcTensor g r s,
        ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) →
      iteratedWeakSobolevNorm (d := dimE) (2 * k + 2) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) Ω'' ≤
        ENNReal.ofReal C *
          ((∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (2 * k) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) Ω'') +
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) 1 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'') := by
  classical
  let normSum (U : SmoothCcTensor g r s) (n : ℕ) : ℝ≥0∞ :=
    ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) n 2
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s U α P) Ω''
  suffices h_tuple : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T F : SmoothCcTensor g r s),
      tsupport T.toFun ⊆ (chartAt H α).source →
      tsupport F.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      (∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) ⊆ K) →
      (∀ v : SmoothCcTensor g r s,
        ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) →
      normSum T (2 * k + 2) ≤
        ENNReal.ofReal C * (normSum F (2 * k) + normSum T 1) by
    obtain ⟨C, hC_nn, hC⟩ := h_tuple
    refine ⟨C, hC_nn, fun T F hT_support hF_support hT_K hF_K hweak => ?_⟩
    exact (Finset.single_le_sum
      (f := fun P : DirichletForm.CovChartMetricGramInv.CompIdx E r s => iteratedWeakSobolevNorm (d := dimE) (2 * k + 2) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ P₀)).trans
        (hC T F hT_support hF_support hT_K hF_K hweak)
  induction k with
  | zero =>
      obtain ⟨C, hC_nn, hC⟩ :=
        tensorComponent_aPriori_succ_sum (I := I) (M := M) g r s α hK hK_target
          0 hΩ''_open hΩ''_compact_closure hΩ''_target hK_Ω''
      refine ⟨C, hC_nn, fun T F hT_support hF_support hT_K hF_K hweak => ?_⟩
      exact hC T F hT_support hF_support hT_K hF_K hweak
  | succ k ih =>
      obtain ⟨Ck, hCk_nn, hCk⟩ := ih
      obtain ⟨A, hA_nn, hA⟩ :=
        tensorComponent_aPriori_succ_sum (I := I) (M := M) g r s α hK hK_target
          (2 * k + 1) hΩ''_open hΩ''_compact_closure hΩ''_target hK_Ω''
      obtain ⟨B, hB_nn, hB⟩ :=
        tensorComponent_aPriori_succ_sum (I := I) (M := M) g r s α hK hK_target
          (2 * k + 2) hΩ''_open hΩ''_compact_closure hΩ''_target hK_Ω''
      have hAC_nn : 0 ≤ A * (1 + Ck) :=
        mul_nonneg hA_nn (add_nonneg zero_le_one hCk_nn)
      refine ⟨B * (1 + A * (1 + Ck)),
        mul_nonneg hB_nn (add_nonneg zero_le_one hAC_nn),
        fun T F hT_support hF_support hT_K hF_K hweak => ?_⟩
      set L : ℝ≥0∞ := ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) 1 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' with hL_def
      have h_ih : normSum T (2 * k + 2) ≤
          ENNReal.ofReal Ck * (normSum F (2 * k) + L) :=
        hCk T F hT_support hF_support hT_K hF_K hweak
      have h_step1 : normSum T (2 * k + 1 + 2) ≤
          ENNReal.ofReal A * (normSum F (2 * k + 1) + normSum T (2 * k + 2)) :=
        hA T F hT_support hF_support hT_K hF_K hweak
      have h_step2 : normSum T (2 * k + 2 + 2) ≤
          ENNReal.ofReal B * (normSum F (2 * k + 2) + normSum T (2 * k + 1 + 2)) :=
        hB T F hT_support hF_support hT_K hF_K hweak
      have hF01 : normSum F (2 * k) ≤ normSum F (2 * k + 1) :=
        Finset.sum_le_sum (fun _Q _ =>
          wkpNorm_mono_order (d := dimE) (Nat.le_succ (2 * k)) _ _)
      have hF12 : normSum F (2 * k + 1) ≤ normSum F (2 * k + 2) :=
        Finset.sum_le_sum (fun _Q _ =>
          wkpNorm_mono_order (d := dimE) (Nat.le_succ (2 * k + 1)) _ _)
      have h_23 : normSum T (2 * k + 1 + 2) ≤
          ENNReal.ofReal (A * (1 + Ck)) * (normSum F (2 * k + 1) + L) :=
        chain_step_le hA_nn hCk_nn hF01 h_ih h_step1
      have h_24 : normSum T (2 * k + 2 + 2) ≤
          ENNReal.ofReal (B * (1 + A * (1 + Ck))) * (normSum F (2 * k + 2) + L) :=
        chain_step_le hB_nn hAC_nn hF12 h_23 h_step2
      simpa only [Nat.mul_succ] using h_24

theorem tensorComponent_aPriori_estimate_all
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (k : ℕ)
    {Ω'' : Set EuclN} (hΩ''_open : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω''))
    (hΩ''_target : Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (hK_Ω'' : K ⊆ Ω'') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (T F : SmoothCcTensor g r s),
      tsupport T.toFun ⊆ (chartAt H α).source →
      tsupport F.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      (∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) ⊆ K) →
      (∀ v : SmoothCcTensor g r s,
        ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) →
      iteratedWeakSobolevNorm (d := dimE) (2 * k + 2) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) Ω'' ≤
        ENNReal.ofReal C *
          ((∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (2 * k) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) Ω'') +
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) 1 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'') := by
  classical
  have h_per : ∀ P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T F : SmoothCcTensor g r s),
        tsupport T.toFun ⊆ (chartAt H α).source →
        tsupport F.toFun ⊆ (chartAt H α).source →
        (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
        (∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) ⊆ K) →
        (∀ v : SmoothCcTensor g r s,
          ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
            Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) →
        iteratedWeakSobolevNorm (d := dimE) (2 * k + 2) 2
            (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) Ω'' ≤
          ENNReal.ofReal C *
            ((∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
                iteratedWeakSobolevNorm (d := dimE) (2 * k) 2
                  (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) Ω'') +
              ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
                iteratedWeakSobolevNorm (d := dimE) 1 2
                  (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'') :=
    fun P₀ => tensorComponent_aPriori_estimate (I := I) (M := M) g r s α hK
      hK_target k P₀ hΩ''_open hΩ''_compact_closure hΩ''_target hK_Ω''
  choose Cf hCf_nn hCf using h_per
  have hCI_ne : (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s)).Nonempty :=
    ⟨Classical.arbitrary (DirichletForm.CovChartMetricGramInv.CompIdx E r s), Finset.mem_univ _⟩
  refine ⟨(Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s)).sup' hCI_ne Cf, ?_, ?_⟩
  · exact le_trans (hCf_nn (Classical.arbitrary (DirichletForm.CovChartMetricGramInv.CompIdx E r s)))
      (Finset.le_sup' Cf (Finset.mem_univ _))
  · intro P₀ T F hT_support hF_support hT_K hF_K hweak
    refine (hCf P₀ T F hT_support hF_support hT_K hF_K hweak).trans ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Finset.le_sup' Cf (Finset.mem_univ P₀)))
      (zero_le)

end Headline




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap

end
