module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.ArbitraryOrderSobolevBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SmoothRepresentativeSecondOrderSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainResults

section

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)

private noncomputable def perChartCompConstant
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) : ℝ :=
  Classical.choose
    (EigenvectorWeakSolution.Component.eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))

omit [CompleteSpace E] in
private lemma perChartCompConstant_nonneg
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    0 ≤ perChartCompConstant (I := I) (M := M) g r s k α Idx Jdx :=
  (Classical.choose_spec
    (EigenvectorWeakSolution.Component.eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))).1

omit [CompleteSpace E] in
private lemma perChartCompConstant_bound
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α (Idx, Jdx))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal
          (perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ :=
  (Classical.choose_spec
    (EigenvectorWeakSolution.Component.eigenvector_chartComponent_wkpNorm_arbitrary (I := I) (M := M)
      g r s (2 * k) α (Idx, Jdx))).2 i

private noncomputable def aggregateConstant : ℝ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        perChartCompConstant (I := I) (M := M) g r s k α Idx Jdx

omit [CompleteSpace E] in
private lemma aggregateConstant_nonneg :
    0 ≤ aggregateConstant (I := I) (M := M) g r s k := by
  classical
  unfold aggregateConstant
  refine Finset.sum_nonneg fun α _ => ?_
  refine Finset.sum_nonneg fun Idx _ => ?_
  refine Finset.sum_nonneg fun Jdx _ => ?_
  exact perChartCompConstant_nonneg
    (I := I) (M := M) g r s k α Idx Jdx

end


omit [CompleteSpace E] in
private lemma tensorChartComp_eigenvectorSmooth_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
        (tensorChartComp (I := I) (M := M) g r s
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal
          (perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
  have h_ae :
      tensorChartComp (I := I) (M := M) g r s
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) α Idx Jdx
        =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
      RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α
        (Idx, Jdx) :=
    eigenvectorSmooth_tensorChartComp_aeEq_chartComponentFun
      (I := I) (M := M) g r s i α Idx Jdx
  have h_eq :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (tensorChartComp (I := I) (M := M) g r s
            (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
            α Idx Jdx)
          (chartTargetEuclid (I := I) (M := M) α) =
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α (Idx, Jdx))
          (chartTargetEuclid (I := I) (M := M) α) :=
    wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae
  rw [h_eq]
  exact perChartCompConstant_bound
    (I := I) (M := M) g r s k α Idx Jdx i

omit [CompleteSpace E] in
private lemma chartTerm_eigenvectorSmooth_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) (α : M)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
            (tensorChartComp (I := I) (M := M) g r s
              (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
              α Idx Jdx)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal
          ((∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                perChartCompConstant (I := I) (M := M)
                  g r s k α Idx Jdx)
            * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec
            (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
  classical
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    le_trans zero_le_one
      (RightHandSide.Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i)
  have hμ_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    pow_nonneg hμ_inv_nn _
  have h_double_le :
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∀ _hIdx : Idx ∈ (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))),
        (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 * k) 2
              (tensorChartComp (I := I) (M := M) g r s
                (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
                α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α))
          ≤ (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ENNReal.ofReal
                (perChartCompConstant
                  (I := I) (M := M) g r s k α Idx Jdx *
                    (i.fst.val)⁻¹ ^ (2 * k + 1))) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖ := by
    intro Idx _hIdx
    refine le_trans (Finset.sum_le_sum (fun Jdx _ =>
      tensorChartComp_eigenvectorSmooth_wkpNorm_le
        (I := I) (M := M) g r s k α Idx Jdx i)) ?_
    rw [← Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum h_double_le) ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  have h_inner :
      ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∀ _hIdx : Idx ∈ (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))),
        (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            ENNReal.ofReal
              (perChartCompConstant (I := I) (M := M)
                  g r s k α Idx Jdx *
                (i.fst.val)⁻¹ ^ (2 * k + 1))) =
          ENNReal.ofReal
            ((∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              perChartCompConstant (I := I) (M := M)
                g r s k α Idx Jdx) *
              (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
    intro Idx _hIdx
    rw [Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun Jdx _ =>
      mul_nonneg (perChartCompConstant_nonneg
        (I := I) (M := M) g r s k α Idx Jdx) hμ_pow_nn)]
  rw [Finset.sum_congr rfl h_inner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun Idx _ =>
    mul_nonneg
      (Finset.sum_nonneg (fun Jdx _ =>
        perChartCompConstant_nonneg
          (I := I) (M := M) g r s k α Idx Jdx)) hμ_pow_nn)]
  have h_eq :
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx) *
            (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            perChartCompConstant (I := I) (M := M)
              g r s k α Idx Jdx) *
          (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    rw [Finset.sum_mul]
  rw [h_eq]

omit [CompleteSpace E] in
theorem eigenvectorSmooth_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
        wtwokTwoNorm (I := I) (M := M) g k
            (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  refine ⟨aggregateConstant (I := I) (M := M) g r s k,
    aggregateConstant_nonneg (I := I) (M := M) g r s k,
    fun i => ?_⟩
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    le_trans zero_le_one
      (RightHandSide.Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i)
  have hμ_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    pow_nonneg hμ_inv_nn _
  rw [DifferentialGeometry.Analysis.Sobolev.Tensor.wtwokTwoNorm_eq_finsum_chartAtlasPOU (I := I) (M := M) g k
    (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)]
  refine le_trans (Finset.sum_le_sum
    (fun α _hα => chartTerm_eigenvectorSmooth_le
      (I := I) (M := M) g r s k α i)) ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
    mul_nonneg
      (Finset.sum_nonneg (fun Idx _ =>
        Finset.sum_nonneg (fun Jdx _ =>
          perChartCompConstant_nonneg
            (I := I) (M := M) g r s k α Idx Jdx))) hμ_pow_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul]
  exact le_of_eq rfl

end MainResults




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

end



@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

open scoped Classical in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sum_basisVec_coeff_apply
    (σ : ℝ) (S : Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s))
    (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (j : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (∑ i ∈ S, T.coeff i •
        SobolevScale.tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := r) (s := s) σ i).coeff j =
      ∑ i ∈ S, (if j = i then T.coeff i else 0) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
        SobolevScale.TensorHs.add_coeff]
      simp only [SobolevScale.TensorHs.smul_coeff, SobolevScale.tensorHsBasisVec_coeff,
        mul_ite, mul_one, mul_zero]

end

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHs_eq_finset_sum_of_finite_support
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    T = ∑ i ∈ hT_fs.toFinset, T.coeff i •
      SobolevScale.tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := r) (s := s) σ i := by
  classical
  refine SobolevScale.TensorHs.ext ?_
  funext j
  rw [Regularity.sum_basisVec_coeff_apply
    (I := I) (M := M) g r s σ hT_fs.toFinset T j]
  by_cases hj_support : j ∈ Function.support T.coeff
  · have hj_mem : j ∈ hT_fs.toFinset := hT_fs.mem_toFinset.mpr hj_support
    have h_isolate :
        ∑ i ∈ hT_fs.toFinset, (if j = i then T.coeff i else 0) =
          (if j = j then T.coeff j else 0) := by
      refine Finset.sum_eq_single_of_mem j hj_mem ?_
      intro i _ hij
      simp [Ne.symm hij]
    rw [h_isolate]
    simp
  · have hzero : T.coeff j = 0 := by
      by_contra hne
      exact hj_support (Function.mem_support.mpr hne)
    have h_rhs_zero :
        ∑ i ∈ hT_fs.toFinset,
            (if j = i then T.coeff i else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _hi
      by_cases h : j = i
      · subst h; simp [hzero]
      · simp [h]
    rw [hzero, h_rhs_zero]

section

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

def smoothEigenvectorPartialSum
    (S : Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s))
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    SmoothCcTensor g r s :=
  ∑ i ∈ S, c i • SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i

omit [CompleteSpace E] in
private lemma smoothEigenvectorPartialSum_empty
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    smoothEigenvectorPartialSum (I := I) (M := M) g r s (∅ :
      Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)) c =
      (0 : SmoothCcTensor g r s) := by
  unfold smoothEigenvectorPartialSum; simp

open scoped Classical in
omit [CompleteSpace E] in
private lemma smoothEigenvectorPartialSum_insert
    {S : Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)}
    {j : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s} (hj : j ∉ S)
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    smoothEigenvectorPartialSum (I := I) (M := M) g r s (insert j S) c =
      c j • SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s j +
        smoothEigenvectorPartialSum (I := I) (M := M) g r s S c := by
  unfold smoothEigenvectorPartialSum; rw [Finset.sum_insert hj]

omit [CompleteSpace E] in
private lemma smoothEigenvectorPartialSum_memWtwokTwo
    (k : ℕ)
    (S : Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s))
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    MemWtwokTwo (I := I) (M := M) g k
      (smoothEigenvectorPartialSum (I := I) (M := M) g r s S c) := by
  classical
  induction S using Finset.induction with
  | empty =>
      rw [smoothEigenvectorPartialSum_empty (I := I) (M := M) g r s c]
      exact MemWtwokTwo_zero_section (I := I) (M := M) g k
  | insert j A hj ih =>
      rw [smoothEigenvectorPartialSum_insert (I := I) (M := M) g r s hj c]
      refine MemWtwokTwo_add (I := I) (M := M) g ?_ ih
      exact MemWtwokTwo_smul (I := I) (M := M) g (c j)
        (tensorEigenvector_memWtwokTwo (I := I) (M := M) g r s j k)

end

noncomputable def tensorHsSmoothRepr
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    SmoothCcTensor g r s :=
  Regularity.smoothEigenvectorPartialSum (I := I) (M := M) g r s
    hT_fs.toFinset T.coeff

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_eq
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    tensorHsSmoothRepr (I := I) (M := M) T hT_fs =
      ∑ i ∈ hT_fs.toFinset,
        T.coeff i •
          SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i := rfl

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_memWtwokTwo
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) (k : ℕ) :
    MemWtwokTwo (I := I) (M := M) g k
      (tensorHsSmoothRepr (I := I) (M := M) T hT_fs) :=
  Regularity.smoothEigenvectorPartialSum_memWtwokTwo
    (I := I) (M := M) g r s k hT_fs.toFinset T.coeff

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_toL2
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
    (hT_fs : (Function.support T.coeff).Finite) :
    (tensorHsSmoothRepr (I := I) (M := M) T hT_fs :
        Integration.L2.Hilbert.TensorL2 r s g) =
      SobolevScale.tensorHsToL2 (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) hσ T := by
  classical
  rw [tensorHsSmoothRepr_eq (I := I) (M := M) T hT_fs]
  conv_rhs => rw [tensorHs_eq_finset_sum_of_finite_support
    (I := I) (M := M) T hT_fs]
  rw [map_sum]
  refine Eq.symm ?_
  have h_coe :
      ((∑ i ∈ hT_fs.toFinset,
            T.coeff i • SmoothRepresentative.eigenvectorSmooth
              (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) =
      ∑ i ∈ hT_fs.toFinset,
        ((T.coeff i • SmoothRepresentative.eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) := by
    rw [show ((∑ i ∈ hT_fs.toFinset,
            T.coeff i • SmoothRepresentative.eigenvectorSmooth
              (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (∑ i ∈ hT_fs.toFinset,
            T.coeff i • SmoothRepresentative.eigenvectorSmooth
              (I := I) (M := M) g r s i) from
      (SmoothCcTensor.toL2_apply _).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact SmoothCcTensor.toL2_apply (g := g) (r := r) (s := s)
      (T.coeff i • SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
  rw [h_coe]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [map_smul]
  rw [SobolevScale.tensorHsToL2_tensorHsBasisVec (I := I) (M := M)
    (h_compact := tensorResolventL2_isCompactOperator
      (I := I) (M := M) g r s) hσ i]
  rw [Spectrum.tensorResolventHilbertEigenbasisSigma_apply
    (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i]
  have hcoe_smul :
      ((T.coeff i • SmoothRepresentative.eigenvectorSmooth
          (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
        Integration.L2.Hilbert.TensorL2 r s g) =
      T.coeff i • ((SmoothRepresentative.eigenvectorSmooth
          (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) := by
    have h1 :
        ((T.coeff i • SmoothRepresentative.eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (T.coeff i • SmoothRepresentative.eigenvectorSmooth
            (I := I) (M := M) g r s i) := by
      rw [SmoothCcTensor.toL2_apply]
    have h2 :
        ((SmoothRepresentative.eigenvectorSmooth
            (I := I) (M := M) g r s i : SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g) =
        SmoothCcTensor.toL2 (g := g) (r := r) (s := s)
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) := by
      rw [SmoothCcTensor.toL2_apply]
    rw [h1, h2, map_smul]
  rw [hcoe_smul]
  congr 1
  exact (SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g r s i).symm

section

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (k : ℕ)

omit [CompleteSpace E] in
private lemma summand_wtwokTwoNorm_le
    {C : ℝ}
    (hC_bound : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      wtwokTwoNorm (I := I) (M := M) g k
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
        ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    wtwokTwoNorm (I := I) (M := M) g k
        (c i • SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
      ≤ ENNReal.ofReal |c i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  have h_mem : MemWtwokTwo (I := I) (M := M) g k
      (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i) :=
    tensorEigenvector_memWtwokTwo (I := I) (M := M) g r s i k
  have h_smul := wtwokTwoNorm_smul (I := I) (M := M) g (c i) h_mem
  rw [h_smul]
  rw [Real.eNorm_eq_ofReal_abs]
  have h_vec_norm :
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ = 1 :=
    (Spectrum.tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s)).norm_eq_one i
  have h_bd : wtwokTwoNorm (I := I) (M := M) g k
        (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
      ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
    have h := hC_bound i
    rw [h_vec_norm, _root_.ENNReal.ofReal_one, mul_one] at h
    exact h
  exact mul_le_mul_of_nonneg_left h_bd (zero_le)

omit [CompleteSpace E] in
private lemma smoothEigenvectorPartialSum_wtwokTwoNorm_le_sum
    {C : ℝ}
    (hC_bound : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      wtwokTwoNorm (I := I) (M := M) g k
          (SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s i)
        ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec
                (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (S : Finset (ChartPartial.TensorEigenIdx (I := I) (M := M) g r s))
    (c : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → ℝ) :
    wtwokTwoNorm (I := I) (M := M) g k
        (smoothEigenvectorPartialSum (I := I) (M := M) g r s S c)
      ≤ ∑ i ∈ S, ENNReal.ofReal |c i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  classical
  induction S using Finset.induction with
  | empty =>
      rw [smoothEigenvectorPartialSum_empty (I := I) (M := M) g r s c,
        wtwokTwoNorm_zero_section (I := I) (M := M) g k, Finset.sum_empty]
  | insert j A hj ih =>
      rw [smoothEigenvectorPartialSum_insert (I := I) (M := M) g r s hj c]
      have h_mem_summand : MemWtwokTwo (I := I) (M := M) g k
          (c j • SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g r s j) :=
        MemWtwokTwo_smul (I := I) (M := M) g (c j)
          (tensorEigenvector_memWtwokTwo
            (I := I) (M := M) g r s j k)
      have h_mem_partial : MemWtwokTwo (I := I) (M := M) g k
          (smoothEigenvectorPartialSum (I := I) (M := M) g r s A c) :=
        smoothEigenvectorPartialSum_memWtwokTwo (I := I) (M := M) g r s k A c
      have h_tri := wtwokTwoNorm_add_le (I := I) (M := M) g
        h_mem_summand h_mem_partial
      refine le_trans h_tri ?_
      rw [Finset.sum_insert hj]
      have h_sumand_bd :=
        summand_wtwokTwoNorm_le (I := I) (M := M) g r s k
          hC_bound c j
      exact add_le_add h_sumand_bd ih

end

omit [CompleteSpace E] in
theorem tensorHsSmoothRepr_wtwokTwoNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {σ : ℝ} (T : SobolevScale.TensorHs (I := I) (M := M) g r s σ)
        (hT_fs : (Function.support T.coeff).Finite),
        wtwokTwoNorm (I := I) (M := M) g k
            (tensorHsSmoothRepr (I := I) (M := M) T hT_fs)
          ≤ ENNReal.ofReal C *
              ENNReal.ofReal (∑ i ∈ hT_fs.toFinset,
                |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1)) := by
  classical
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    eigenvectorSmooth_wtwokTwoNorm_le_uniform
      (I := I) (M := M) g r s k
  refine ⟨C, hC_nn, ?_⟩
  intro σ T hT_fs
  unfold tensorHsSmoothRepr
  refine le_trans
    (Regularity.smoothEigenvectorPartialSum_wtwokTwoNorm_le_sum
      (I := I) (M := M) g r s k hC_bound hT_fs.toFinset T.coeff)
    ?_
  have h_eigval_inv_one_le :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s, (1 : ℝ) ≤ (i.fst.val)⁻¹ :=
    fun i => RightHandSide.Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i
  have h_eigval_inv_nn :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s, (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    fun i => le_trans zero_le_one (h_eigval_inv_one_le i)
  have h_pow_nn :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    fun i => pow_nonneg (h_eigval_inv_nn i) _
  have h_C_pow_nn :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ C * (i.fst.val)⁻¹ ^ (2 * k + 1) :=
    fun i => mul_nonneg hC_nn (h_pow_nn i)
  have h_summand_eq :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        ENNReal.ofReal |T.coeff i| *
          ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        ENNReal.ofReal
          (|T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1))) := by
    intro i
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [Finset.sum_congr rfl (fun i _hi => h_summand_eq i)]
  have h_summand_nn :
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        (0 : ℝ) ≤ |T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) :=
    fun i => mul_nonneg (abs_nonneg _) (h_C_pow_nn i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _hi => h_summand_nn i)]
  have h_sum_eq :
      ∑ i ∈ hT_fs.toFinset,
          |T.coeff i| * (C * (i.fst.val)⁻¹ ^ (2 * k + 1)) =
        C * ∑ i ∈ hT_fs.toFinset,
          |T.coeff i| * (i.fst.val)⁻¹ ^ (2 * k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi; ring
  rw [h_sum_eq]
  rw [ENNReal.ofReal_mul hC_nn]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

end
