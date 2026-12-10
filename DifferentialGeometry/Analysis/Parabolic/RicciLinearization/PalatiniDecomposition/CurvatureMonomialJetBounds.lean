module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LieCovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.MultilinearIdentities
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_add3_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (x : M) (u v w : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (u + v + w) ≤
      3 * (riemannianFiberNormSq (I := I) (M := M) g r s x u +
        (riemannianFiberNormSq (I := I) (M := M) g r s x v +
          riemannianFiberNormSq (I := I) (M := M) g r s x w)) := by
  classical
  have h := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g r s x
    Finset.univ (![u, v, w])
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  rw [show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 0 = u from rfl,
    show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 1 = v from rfl] at h
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans h ?_
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from by norm_num]
  rw [show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 2 = w from rfl]
  nlinarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x u,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x v,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x w]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_unitValue_ccTensor02Symm_abs_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (y : M) (v w : TangentSpace I y) :
    |Tensor0SSpace.toModel (𝕜 := ℝ)
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) y) ![(v : E), (w : E)]| ≤
      δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by
  have hval : Tensor0SSpace.toModel (𝕜 := ℝ)
      (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) y) ![(v : E), (w : E)] =
      ccTensorBilinSymm (I := I) g₀ T y v w := by
    have h1 : ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) y =
        (1 / 2 : ℝ) • (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T y +
          ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) y) := by
      rw [show Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T = (1 / 2 : ℝ) •
          (T + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) from rfl]
      rw [ccTensorUnitValueSection_smul, ccTensorUnitValueSection_add]
    rw [h1, Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_add,
      smul_apply, add_apply,
      smul_eq_mul,
      toModel_ccTensorUnitValueSection_domDomCongrSection_swap (I := I) (M := M) g₀ T y v w]
    have h2 : ∀ (p q' : TangentSpace I y),
        Tensor0SSpace.toModel (𝕜 := ℝ)
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T y) ![(p : E), (q' : E)] =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T y p q' := by
      intro p q'
      have hb : Tensor0SSpace.toModel (𝕜 := ℝ)
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T y) =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T y := rfl
      rw [hb]
      exact CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T y p q'
    rw [h2 v w, h2 w v, ccTensorBilinSymm_apply]
  rw [hval]
  exact hδ y v w

private def curvatureDecompositionSlotPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  ((finSumFinEquiv (m := 4) (n := 2)).permCongr
    (Equiv.sumCongr σ (Equiv.refl (Fin 2)))).trans TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation

private lemma curvatureDecompositionSlotPerm_castAdd (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    curvatureDecompositionSlotPerm σ (Fin.castAdd 2 j) = (![1, 3, 4, 5] : Fin 4 → Fin 6) (σ j) := by
  have hpad : (finSumFinEquiv (m := 4) (n := 2)).permCongr
      (Equiv.sumCongr σ (Equiv.refl (Fin 2))) (Fin.castAdd 2 j) =
      Fin.castAdd 2 (σ j) := by
    rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  rw [curvatureDecompositionSlotPerm, Equiv.trans_apply, hpad]
  exact (by decide : ∀ k : Fin 4,
    TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation (Fin.castAdd 2 k) = (![1, 3, 4, 5] : Fin 4 → Fin 6) k) (σ j)

private lemma curvatureDecompositionSlotPerm_natAdd (σ : Equiv.Perm (Fin 4)) (k : Fin 2) :
    curvatureDecompositionSlotPerm σ (Fin.natAdd 4 k) = (![0, 2] : Fin 2 → Fin 6) k := by
  have hpad : (finSumFinEquiv (m := 4) (n := 2)).permCongr
      (Equiv.sumCongr σ (Equiv.refl (Fin 2))) (Fin.natAdd 4 k) =
      Fin.natAdd 4 k := by
    rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  rw [curvatureDecompositionSlotPerm, Equiv.trans_apply, hpad]
  exact (by decide : ∀ k' : Fin 2,
    TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation (Fin.natAdd 4 k') = (![0, 2] : Fin 2 → Fin 6) k') k

private lemma curvatureDecomposition_pairTrace_slotTuple {X : Type*}
    (a b : X) (v : Fin 2 → X) (k : Fin 4) :
    (Fin.cons a (Fin.cons b v) : Fin 4 → X) k =
      (Fin.cons a (Fin.cons a (Fin.cons b (Fin.cons b v))) : Fin 6 → X)
        ((![1, 3, 4, 5] : Fin 4 → Fin 6) k) := by
  fin_cases k <;> rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem curvatureDecompositionMonomialCoeffField_eq_pairTrace (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (σ : Equiv.Perm (Fin 4)) :
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S)
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4 S)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro G
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 6 I x from
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4 S)).toSection x) G with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel G
            (fun j : Fin 4 => w ((![1, 3, 4, 5] : Fin 4 → Fin 6) (σ j))) *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x ![w 0, w 2] := by
    intro w
    rw [hY_def]
    rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (curvatureDecompositionSlotPerm σ)
      ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4 S).toSection x) G]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.slotExtendIter_four_toModel (I := I) (M := M) g₀ S x G
      (fun i => w (curvatureDecompositionSlotPerm σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext j
      fin_cases j
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 0)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 1)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 2)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 3)
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · exact congrArg w (curvatureDecompositionSlotPerm_natAdd σ 0)
      · exact congrArg w (curvatureDecompositionSlotPerm_natAdd σ 1)
  rw [OperatorField.operatorFieldComposition_toSection]
  change Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialFrameTrace (I := I) (M := M)
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ
        (smoothOrthoFrame (I := I) g₁ x) x G) v =
    Tensor0SSpace.toModel
      (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x
        (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x Y)) v
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel (I := I) (M := M)
    (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ
    (smoothOrthoFrame (I := I) g₁ x) x G v]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (CometricDoubleTrace.cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x Y)) (fun j => (v j : E))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (CometricDoubleTrace.cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x b x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x b x)) v))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hYval, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext i
    exact curvatureDecomposition_pairTrace_slotTuple
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x a x))
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x b x)) v (σ i)
  · change Tensor0SSpace.toModel
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S x)
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x b x)] = _
    rfl

lemma antidiagonalTupleGridWindow_mono (b b' : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hbb : ∀ j, b j ≤ b' j) (w : ℕ) :
    Sobolev.antidiagonalTupleGridWindow b w ≤
      Sobolev.antidiagonalTupleGridWindow b' w := by
  rw [Sobolev.antidiagonalTupleGridWindow, Sobolev.antidiagonalTupleGridWindow]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Combinatorics.compositionGrid, Combinatorics.compositionGrid]
  refine Finset.sum_le_sum fun n _ => ?_
  refine Finset.sum_le_sum fun e _ => ?_
  exact Finset.prod_le_prod₀ (fun m _ => hb (e m)) (fun m _ => hbb (e m))

private theorem curvatureDecomposition_gridWindow_convolution_le
    (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l) (c : ℝ) (hc : 0 ≤ c)
    (k : ℕ → ℝ) (hk : ∀ l, 0 ≤ k l) (i i' : ℕ) (hi' : i' ≤ i) :
    (c * Sobolev.antidiagonalTupleGridWindow b (i' + 1)) *
        (∑ l ∈ Finset.range (i + 1 - i'),
          k l * Sobolev.antidiagonalTupleGridWindow b (l + 2)) ≤
      (c * ∑ l ∈ Finset.range (i + 1 - i'),
        k l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) *
          Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l < i + 1 - i' := Finset.mem_range.mp hl
  have hpair := Sobolev.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
  have hmono : Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤
      Sobolev.antidiagonalTupleGridWindow b (i + 2) :=
    Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
  calc c * Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
        (k l * Sobolev.antidiagonalTupleGridWindow b (l + 2))
      = (c * k l) * (Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
          Sobolev.antidiagonalTupleGridWindow b (l + 1 + 1)) :=
        mul_mul_mul_comm _ _ _ _
    _ ≤ (c * k l) * (Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) *
        Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1)) :=
      mul_le_mul_of_nonneg_left hpair (mul_nonneg hc (hk l))
    _ ≤ (c * k l) * (Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) *
        Sobolev.antidiagonalTupleGridWindow b (i + 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _))
        (mul_nonneg hc (hk l))
    _ = (c * (k l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1))) *
        Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
      simp only [mul_assoc]

private theorem curvatureDecomposition_fourfold_bound
    {f v₀ v₁ v₂ v₃ v₄ c w : ℝ} (hf : 0 ≤ f)
    (h4 : v₄ ≤ f * v₃) (h3 : v₃ ≤ f * v₂) (h2 : v₂ ≤ f * v₁)
    (h1 : v₁ ≤ f * v₀) (h0 : v₀ ≤ c * w) :
    v₄ ≤ (f * (f * (f * (f * c)))) * w := by
  have htower := le_trans h4
    (mul_le_mul_of_nonneg_left (le_trans h3
      (mul_le_mul_of_nonneg_left (le_trans h2
        (mul_le_mul_of_nonneg_left (le_trans h1
          (mul_le_mul_of_nonneg_left h0 hf)) hf)) hf)) hf)
  simpa only [mul_assoc] using htower

omit [I.Boundaryless] in
private theorem curvatureDecompositionMonomialCoeffField_pointwise_gridWindow
    (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (σ : Equiv.Perm (Fin 4)) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P S : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (_hboundS : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S)
          δ)
        (_hPS : ∀ (l : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l S).toSection x))
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
                (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
                  (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))
                (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
                  (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)) σ)).toSection x) ≤
          C i * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' S).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CS : ℕ → ℝ := fun l => if l = 0 then fr ^ 2 * δ₀ ^ 2 else 1 with hCS_def
  have hCS_nn : ∀ l, 0 ≤ CS l := by
    intro l
    rw [hCS_def]
    dsimp only
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact zero_le_one
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (fr * (fr * CS l)))) *
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
            (mul_nonneg hfr_nn (hCS_nn l)))))
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P S htie δ hδ_le hδ0 hboundP hboundS hPS i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' S).toSection x) with hb_def
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbPb : ∀ l', bP l' ≤ b l' := fun l' => hPS l' x
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hWtower : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) ≤
      (fr * (fr * (fr * (fr * CS l)))) *
        Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro l
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 4 6
        (curvatureDecompositionSlotPerm σ)
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))
        (fun y d => by
          rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h4 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (5 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 5 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 3
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 3 5
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 3 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (5 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 5 l
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 3
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 4
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 l
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 2
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 l
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 1
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 3
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 1 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 l
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 1
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S) l x
    have hbase : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) ≤
        CS l * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · subst hl0
        have hzero := riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ S hδ0
          hboundS x
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ hδ0 hδ_le 2
        have hone : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (0 + 2) :=
          Sobolev.one_le_antidiagonalTupleGridWindow b hb (by norm_num)
        have hCS0 : CS 0 = fr ^ 2 * δ₀ ^ 2 := by simp [hCS_def]
        have hstep : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 := by
          rw [CovariantGradient.iteratedCovGrad_zero]
          refine le_trans hzero ?_
          rw [hfr_def]
          exact mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)
        rw [hCS0]
        refine le_trans hstep ?_
        have hcs_nn : (0 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hcs_nn
      · have hsymm := Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ S l x
        have hsingle : b l ≤ Combinatorics.compositionGrid b l :=
          Sobolev.single_le_antidiagonalTupleGridPartialSum b hb l hl1
        have hgw : Combinatorics.compositionGrid b l ≤
            Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
          Sobolev.antidiagonalTupleGrid_le_window b hb (by omega)
        have hCSl : CS l = 1 := by
          rw [hCS_def]
          dsimp only
          rw [ite_eq_right (by omega)]
        rw [hCSl, one_mul]
        exact le_trans hsymm (le_trans hsingle hgw)
    exact curvatureDecomposition_fourfold_bound hfr_nn h4 h3 h2 h1 hbase
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)) σ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))))).toSection x) := by
    rw [curvatureDecompositionMonomialCoeffField_eq_pairTrace (I := I) (M := M) g₀ g₁
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S) σ]
  rw [hlift]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 4 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S))) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
                (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
                  (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (fr * (fr * CS l)))) *
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      exact mul_le_mul_of_nonneg_left
        (antidiagonalTupleGridWindow_mono bP b hbP hbPb (i' + 1)) (hCP_nn i')
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * (fr * (fr * CS l)))) *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
      Finset.sum_le_sum fun l _ => hWtower l
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 6 l
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (6 + l) x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CP i' *
        Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hCP_nn i')
        (Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    exact curvatureDecomposition_gridWindow_convolution_le b hb (CP i') (hCP_nn i')
      (fun l => fr * (fr * (fr * (fr * CS l))))
      (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
        (mul_nonneg hfr_nn (hCS_nn l))))) i i' (Nat.le_of_lt_succ hi')
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

omit [BoundarylessManifold I M] in
private theorem iteratedCovGrad_normSq_tameEnvelope_of_gridWindow_rank42
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Kg : ℕ → ℝ, (∀ k, 0 ≤ Kg k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ) (C : ℝ), 0 ≤ C → ∀ (V : SmoothCcTensor g₀ 4 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i V).toSection x) ≤
          C * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2)) →
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i V‖ ^ 2 ≤
          (C * ∑ k ∈ Finset.range (i + 2), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨Kg, hKg_nn, ?_⟩
  intro P hPball i C hC V hpt
  let F : ℕ → M → ℝ := fun k x =>
    Combinatorics.compositionGrid
      (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) k
  have hF_each : ∀ k, MeasureTheory.Integrable (F k)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    fun k => (hKg P hPball k).1
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ k ∈ Finset.range (i + 2), F k x)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum _
      (fun k hk => hF_each k)).const_mul C
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i V)
    (fun x => C * ∑ k ∈ Finset.range (i + 2), F k x)
    hF_int (fun x => hpt x)
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun k hk => hF_each k)]
  have hsum_le : ∑ k ∈ Finset.range (i + 2),
        (∫ x, F k x ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      (∑ k ∈ Finset.range (i + 2), Kg k) *
        (1 + ∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    refine le_trans (hKg P hPball k).2 ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKg_nn k)
    have hsub : ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hk
      omega
    exact add_le_add (le_refl (1 : ℝ)) hsub
  exact le_trans (mul_le_mul_of_nonneg_left hsum_le hC)
    (le_of_eq (mul_assoc _ _ _).symm)

theorem exists_curvatureDecompositionMonomialCoeffField_ccTensor02Symm_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (σ : Equiv.Perm (Fin 4)) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
              (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) σ)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ := curvatureDecompositionMonomialCoeffField_pointwise_gridWindow (I := I) (M := M)
    g₀ hδ₁_lt σ
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    exists_l2JetWindow_of_pointwise_gridWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0,
          ← add_mul, sub_add_cancel, one_mul]
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPS : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [show ((s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hs0 hs1 2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs2
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x))
    exact hKg T hball 4 2 i
      (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) σ)
      (C i) (hC_nn i)
      (fun x => hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) T htie hδ_le' hδ0 hδP hδ hPS i x)
  · let _ : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) σ)‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 4 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg hK_nn hwin_nn




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
