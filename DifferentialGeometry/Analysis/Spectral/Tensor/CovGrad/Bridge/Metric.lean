module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.SlotPermutation
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CovDerivPointwise

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise gramMatrixAt
  lowerAllUpperIndices lowerAllUpperIndices_apply separableFormAt tensorInnerPointwise
  tensorInnerPointwise_0s_eq_sum)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Bridge




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorRSSpace_toModel_apply
    (r s : ℕ) (x : M) (T : TensorRSSpace r s I x)
    (Dm : Tensor0SModel r ℝ E) :
    (show Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E from
        TensorRSSpace.toModel T) Dm =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T)
          (Tensor0SSpace.ofModel Dm)) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
lemma covGrad_toModel_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M)
    (Dm : Tensor0SModel r ℝ E) (v : Fin (s + 1) → E) :
    (TensorRSSpace.toModel
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x)) Dm v =
      (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x (v 0)))
        Dm (Matrix.vecTail v) := by
  change (show Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel (s + 1) ℝ E from
      TensorRSSpace.toModel
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x)) Dm v = _
  rw [tensorRSSpace_toModel_apply (I := I) r (s + 1) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x) Dm]
  rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g r s S x
        (Tensor0SSpace.ofModel Dm) v]
  rw [tensorRSSpace_toModel_apply (I := I) r s x
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x (v 0)) Dm]

private def diffSlot (r s : ℕ) : Fin (r + (s + 1)) :=
  ⟨r, by omega⟩

private lemma natAdd_zero_eq_diffSlot (r s : ℕ) :
    (Fin.natAdd r (0 : Fin (s + 1)) : Fin (r + (s + 1))) = diffSlot r s := by
  apply Fin.ext
  simp [diffSlot, Fin.natAdd]

private lemma diffSlot_succAbove_castAdd (r s : ℕ) (a : Fin r) :
    (diffSlot r s).succAbove (Fin.castAdd s a) = Fin.castAdd (s + 1) a := by
  apply Fin.ext
  have hcond : (Fin.castSucc (Fin.castAdd s a) : Fin (r + (s + 1)))
      < diffSlot r s := by
    rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_castAdd, diffSlot]
    exact a.isLt
  rw [Fin.succAbove, ite_eq_left hcond]
  simp only [Fin.val_castSucc, Fin.val_castAdd]

private lemma diffSlot_succAbove_natAdd (r s : ℕ) (a : Fin s) :
    (diffSlot r s).succAbove (Fin.natAdd r a) =
      Fin.natAdd r (Fin.succ a) := by
  apply Fin.ext
  have hcond : ¬ (Fin.castSucc (Fin.natAdd r a) : Fin (r + (s + 1)))
      < diffSlot r s := by
    rw [Fin.lt_def, not_lt]
    simp only [Fin.val_castSucc, Fin.val_natAdd, diffSlot]
    omega
  rw [Fin.succAbove, ite_eq_right hcond]
  simp only [Fin.val_succ, Fin.val_natAdd]
  omega

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma lower_covGrad_insertNth_basis
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M)
    (k : Fin (Module.finrank ℝ E))
    (i : Fin (r + s) → Fin (Module.finrank ℝ E)) :
    lowerAllUpperIndices (I := I) (M := M) g r (s + 1) x
        (TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x))
        (fun a : Fin (r + (s + 1)) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
          ((Fin.insertNth (diffSlot r s) k i : Fin (r + (s + 1)) →
            Fin (Module.finrank ℝ E)) a)) =
      lowerAllUpperIndices (I := I) (M := M) g r s x
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
        (fun a : Fin (r + s) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i a)) := by
  classical
  set I' : Fin (r + (s + 1)) → Fin (Module.finrank ℝ E) :=
    Fin.insertNth (diffSlot r s) k i with hI'
  rw [lowerAllUpperIndices_apply, lowerAllUpperIndices_apply]
  have hdir : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.natAdd r (0 : Fin (s + 1)))) =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    rw [natAdd_zero_eq_diffSlot, hI', Fin.insertNth_apply_same]
  have hupper : (fun a : Fin r =>
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.castAdd (s + 1) a))) =
      (fun a : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i (Fin.castAdd s a))) := by
    funext a
    show (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.castAdd (s + 1) a)) =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i (Fin.castAdd s a))
    rw [← diffSlot_succAbove_castAdd r s a, hI', Fin.insertNth_apply_succAbove]
  have hcov : Matrix.vecTail
        (fun j : Fin (s + 1) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.natAdd r j))) =
      (fun a : Fin s => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i (Fin.natAdd r a))) := by
    funext a
    change (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.natAdd r (Fin.succ a))) =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i (Fin.natAdd r a))
    rw [← diffSlot_succAbove_natAdd r s a, hI', Fin.insertNth_apply_succAbove]
  rw [covGrad_toModel_apply (I := I) (M := M) g r s S x
        (separableFormAt (I := I) (M := M) g x r
          (fun a : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.castAdd (s + 1) a))))
        (fun j : Fin (s + 1) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (I' (Fin.natAdd r j)))]
  rw [hdir, hupper, hcov]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (x : M) :
    Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x =
      tensorInnerPointwise (I := I) (M := M) g r (s + 1) x
        (TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x))
        (TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s T).toSection x)) := by
  classical
  set Ginv := (gramMatrixAt (I := I) (M := M) g x)⁻¹ with hGinv_def
  set lowS : Fin (Module.finrank ℝ E) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (r + s) => E) ℝ :=
    fun k => lowerAllUpperIndices (I := I) (M := M) g r s x
      (TensorRSSpace.toModel
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
    with hlowS_def
  set lowT : Fin (Module.finrank ℝ E) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (r + s) => E) ℝ :=
    fun l => lowerAllUpperIndices (I := I) (M := M) g r s x
      (TensorRSSpace.toModel
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))
    with hlowT_def
  set common : ℝ :=
    ∑ k : Fin (Module.finrank ℝ E),
      ∑ i : Fin (r + s) → Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ j : Fin (r + s) → Fin (Module.finrank ℝ E),
            Ginv k l *
              ((∏ a : Fin (r + s), Ginv (i a) (j a)) *
                (lowS k) (fun a => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i a)) *
                  (lowT l) (fun a => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (j a)))
    with hcommon_def
  have hLHS : Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x =
      common := by
    rw [Variational.tensorCovDerivPointwiseInner_def]
    have hexpand : ∀ k l : Fin (Module.finrank ℝ E),
        Ginv k l *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))) =
          ∑ i : Fin (r + s) → Fin (Module.finrank ℝ E),
            ∑ j : Fin (r + s) → Fin (Module.finrank ℝ E),
              Ginv k l *
                ((∏ a : Fin (r + s), Ginv (i a) (j a)) *
                  (lowS k) (fun a => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (i a)) *
                    (lowT l) (fun a => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (j a))) := by
      intro k l
      rw [show tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))) =
            covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (lowS k) (lowT l) from rfl]
      rw [tensorInnerPointwise_0s_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun l _ => hexpand k l))]
    rw [hcommon_def]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  have hRHS : tensorInnerPointwise (I := I) (M := M) g r (s + 1) x
        (TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x))
        (TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s T).toSection x)) = common := by
    rw [show tensorInnerPointwise (I := I) (M := M) g r (s + 1) x
            (TensorRSSpace.toModel
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x))
            (TensorRSSpace.toModel
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s T).toSection x)) =
          covariantTensorInnerPointwise (I := I) (M := M) (r + (s + 1)) g x
            (lowerAllUpperIndices (I := I) (M := M) g r (s + 1) x
              (TensorRSSpace.toModel
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x)))
            (lowerAllUpperIndices (I := I) (M := M) g r (s + 1) x
              (TensorRSSpace.toModel
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s T).toSection x)))
        from rfl]
    rw [tensorInnerPointwise_0s_eq_sum]
    have hreindex :
        ∀ (F : (Fin (r + (s + 1)) → Fin (Module.finrank ℝ E)) → ℝ),
          (∑ I' : Fin (r + (s + 1)) → Fin (Module.finrank ℝ E), F I') =
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ i : Fin (r + s) → Fin (Module.finrank ℝ E),
                F (Fin.insertNth (diffSlot r s) k i) := by
      intro F
      rw [show (∑ I' : Fin (r + (s + 1)) → Fin (Module.finrank ℝ E), F I') =
          ∑ ki : Fin (Module.finrank ℝ E) ×
              (Fin (r + s) → Fin (Module.finrank ℝ E)),
            F (Fin.insertNth (diffSlot r s) ki.1 ki.2) from
        (Equiv.sum_comp
          (Fin.insertNthEquiv (fun _ : Fin (r + (s + 1)) => Fin (Module.finrank ℝ E))
            (diffSlot r s)) F).symm]
      rw [Fintype.sum_prod_type]
    rw [hreindex]
    rw [hcommon_def]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hreindex]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show (∏ a : Fin (r + (s + 1)),
        (gramMatrixAt (I := I) (M := M) g x)⁻¹
          ((Fin.insertNth (diffSlot r s) k i : Fin (r + (s + 1)) →
            Fin (Module.finrank ℝ E)) a)
          ((Fin.insertNth (diffSlot r s) l j : Fin (r + (s + 1)) →
            Fin (Module.finrank ℝ E)) a)) =
      (gramMatrixAt (I := I) (M := M) g x)⁻¹ k l *
        ∏ a : Fin (r + s),
          (gramMatrixAt (I := I) (M := M) g x)⁻¹ (i a) (j a) from by
      rw [show (∏ a : Fin (r + (s + 1)),
          (gramMatrixAt (I := I) (M := M) g x)⁻¹
            ((Fin.insertNth (diffSlot r s) k i : Fin (r + (s + 1)) →
              Fin (Module.finrank ℝ E)) a)
            ((Fin.insertNth (diffSlot r s) l j : Fin (r + (s + 1)) →
              Fin (Module.finrank ℝ E)) a)) =
        (gramMatrixAt (I := I) (M := M) g x)⁻¹
          ((Fin.insertNth (diffSlot r s) k i : Fin (r + (s + 1)) →
            Fin (Module.finrank ℝ E)) (diffSlot r s))
          ((Fin.insertNth (diffSlot r s) l j : Fin (r + (s + 1)) →
            Fin (Module.finrank ℝ E)) (diffSlot r s)) *
          ∏ a : Fin (r + s),
            (gramMatrixAt (I := I) (M := M) g x)⁻¹
              ((Fin.insertNth (diffSlot r s) k i : Fin (r + (s + 1)) →
                Fin (Module.finrank ℝ E)) ((diffSlot r s).succAbove a))
              ((Fin.insertNth (diffSlot r s) l j : Fin (r + (s + 1)) →
                Fin (Module.finrank ℝ E)) ((diffSlot r s).succAbove a))
        from Fin.prod_univ_succAbove _ (diffSlot r s)]
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      congr 1
      refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]]
    rw [lower_covGrad_insertNth_basis (I := I) (M := M) g r s S x k i]
    rw [lower_covGrad_insertNth_basis (I := I) (M := M) g r s T x l j]
    rw [hlowS_def, hlowT_def]
    ring
  rw [hLHS, hRHS]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Bridge

end
