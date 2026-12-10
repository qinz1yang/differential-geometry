module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.JetTower
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantOrderFibreNormBounds
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Metric.Perturbation (metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (smoothCcTensorBilinForm ccTensorBilinSymm_smul ccTensorBilinSymm_zero_apply ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_toModel_eval (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) s x v D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) w) := by
  have h1 : Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) s x v D) =
      DifferentialGeometry.Geometry.TensorField.Algebra.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 (s + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (s + 1) x
        ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 2) x (S.toSection x) := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 (s + 1) x
    ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) e bse hnE hbse horth]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 0 (s + 2) x
    (S.toSection x) e bse hnE hbse horth]
  rw [show (∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
          ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J) ^ 2) =
      ∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2 from by
    refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
    rw [RaisedKoszul.fiberNormSqComponent_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s x S e K J]]
  rw [show (∑ K : Fin 0 → Fin n, ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2) (S.toSection x) n e K L) ^ 2) =
      ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2 from by
    rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
    · intro K' _ hK'
      exact absurd (Subsingleton.elim _ _) hK'
    · intro h0
      exact absurd (Finset.mem_univ _) h0]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
      (fun K : Fin 1 → Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2)
      (fun k0 : Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons k0 J)) ^ 2)
      (fun K => rfl)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 2) => Fin n))
      (fun pr : Fin n × (Fin (s + 1) → Fin n) =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons pr.1 pr.2)) ^ 2)
      (fun L : Fin (s + 2) → Fin n =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2)
      (fun pr => by simp only [Fin.consEquiv, Equiv.coe_fn_mk])]
  rw [Fintype.sum_prod_type]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem riemannianFiberNormSq_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        ((RicciDeTurck.domDomCongrSection (I := I) g₀ σ S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (S.toSection x) := by
  have h := RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ S 0 x
  simpa using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma iteratedCovGrad_cometricRaise_heq (g₀ : SmoothRiemannianMetric I M)
    (s : ℕ) (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((s + i) + 2)),
      HEq (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 (s + 1) i
            (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s W))
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ (s + i)
          (RicciDeTurck.domDomCongrSection (I := I) g₀ σ
            (castRankCc g₀ 0 (by omega : (s + 2) + i = (s + i) + 2)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (s + 2) i W)))) := by
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, ?_⟩
      simp only [CovariantGradient.iteratedCovGrad_zero]
      rw [RaisedKoszul.domDomCongrSection_refl_rk]
      exact HEq.rfl
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨σ', hσ'⟩ := RaisedKoszul.covGrad_domDomCongrSection_eq (I := I) (M := M) g₀ ((s + i) + 2) σ
        (castRankCc g₀ 0 (by omega : (s + 2) + i = (s + i) + 2)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (s + 2) i W))
      refine ⟨σ'.trans (Equiv.swap (0 : Fin ((s + i) + 2 + 1)) 1), ?_⟩
      rw [CovariantGradient.iteratedCovGrad_succ]
      refine HEq.trans (Calculus.CovariantDerivative.covGrad_heq_congr_db (I := I) (M := M) g₀ 1
        (by omega : (s + 1) + i = (s + i) + 1) hσ) ?_
      apply heq_of_eq
      rw [CovGrad.Metric.covGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (s + i)]
      rw [hσ']
      rw [RaisedKoszul.covGrad_castRankCc_eq]
      rw [← CovariantGradient.iteratedCovGrad_succ]
      rw [RaisedKoszul.domDomCongrSection_comp_rk]
      rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
lemma riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((s + 1) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 (s + 1) i
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((s + 2) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (s + 2) i W).toSection x) := by
  obtain ⟨σ, hσ⟩ := iteratedCovGrad_cometricRaise_heq (I := I) (M := M) g₀ s W i
  rw [Calculus.CovariantDerivative.riemannianFiberNormSq_toSection_heq_congr (I := I) (M := M) g₀ 1 (by omega : (s + 1) + i = (s + i) + 1) hσ x]
  rw [riemannianFiberNormSq_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (s + i) x]
  rw [riemannianFiberNormSq_domDomCongrSection_eq]
  rw [RaisedKoszul.riemannianFiberNormSq_castRankCc_rk]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma flatTermVec_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₀ kind x om v0 = 0 := by
  have hcd : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x = 0 := by
    rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_self]; rfl
  cases kind with
  | true =>
      simp only [flatTermVec, ite_true, hcd, zero_apply, neg_zero]
  | false =>
      simp only [flatTermVec, ite_eq_right (by decide : ¬ (false = true)), hcd]
      simp

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma flatTermFib_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) :
    flatTermFib (I := I) g₀ g₀ kind x = (0 : TensorRSSpace 1 2 I x) := by
  apply ContinuousLinearMap.ext
  intro om
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (0 : TensorRSSpace 1 2 I x)) om = (0 : Tensor0SSpace 2 I x) from rfl]
  rw [flatTermFib_apply]
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval (flatTermPairing (I := I) g₀ g₀ kind x om) YZ =
    Tensor0SSpace.eval 0 YZ
  rw [Tensor0SSpace.eval_eq, flatTermPairing_apply, flatTermVec_self_eq_zero, map_zero]
  rw [Tensor0SSpace.eval_zero, zero_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma flatTermCc_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (kind : Bool) :
    flatTermCc (I := I) g₀ g₀ kind = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [flatTermCc_toSection, flatTermFib_self_eq_zero]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covGrad_sharpFlatEndoCc_self_eq_zero (g₀ : SmoothRiemannianMetric I M) :
    CovariantGradient.covGrad (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₀) = 0 := by
  rw [covGrad_sharpFlatEndoCc_eq_terms (I := I) g₀ g₀]
  rw [flatTermCc_self_eq_zero, flatTermCc_self_eq_zero, add_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin_local (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2 S b
        ![tangentSpaceModelContinuousLinearEquiv (I := I) b u,
          tangentSpaceModelContinuousLinearEquiv (I := I) b w] =
      smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply (I := I) g₀ S b u w, ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) from rfl]
  rw [UnitModel.unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma omRecoverEndoCc_eq_idEndo_add_raise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    omRecoverEndoCc (I := I) g₀ g₁ =
      sharpFlatEndoCc (I := I) g₀ g₀ +
        DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) := by
  let S : SmoothCcTensor g₀ 0 2 := RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T
  change omRecoverEndoCc (I := I) g₀ g₁ =
    sharpFlatEndoCc (I := I) g₀ g₀ + DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 S
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  rw [SmoothCcTensor.toSection_add]
  change DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) =
    DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₀ x om) +
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 S).toSection x) om
  have hraise (w : TangentSpace I x) : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 S).toSection x) om) w =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w := by
    let v : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om
    let D : Tensor0SSpace 2 I x :=
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
        (UnitModel.unitTensor (I := I) (M := M) x)
    have hargs : Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) =
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
      funext k
      fin_cases k <;> rfl
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection,
      DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
    calc
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x v D
          (fun _ : Fin 1 => w) : ℝ) =
          Tensor0SSpace.toModel
            (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x v D)
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) :=
        (Tensor0SSpace.toModel_apply_tangent _ _).symm
      _ = Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)) :=
        interior_product_toModel_eval (I := I) (M := M) 1 x v D _
      _ = Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] :=
        congrArg (Tensor0SSpace.toModel D) hargs
      _ = ccTensorBilinSymm (I := I) g₀ T x v w := by
        change UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] = _
        rw [unitModel_eq_ccTensorBilin_local, RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm]
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [map_add, LinearMap.add_apply]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM, hraise, htie]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_idEndo_le (g₀ : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₀).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 := by
  have htie0 : ∀ (y : M) (v w : TangentSpace I y),
      g₀.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) y v w := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply, add_zero]
  have hbnd : metricCauchySchwarzBound (I := I) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) 0 := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply]
    simp
  have hb := riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one (I := I) g₀ (δ₀ := 0)
    (by norm_num : (0 : ℝ) < 1) g₀ (0 : SmoothCcTensor g₀ 0 2) htie0
    (le_refl (0 : ℝ)) (le_refl 0) hbnd x
  have hsimp : (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - (0 : ℝ))) ^ 2 =
      (Module.finrank ℝ E : ℝ) ^ 2 := by norm_num
  rw [hsimp] at hb
  exact hb

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_omRecoverEndoCc_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2) :
    ∀ i : ℕ, i ≤ a → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (omRecoverEndoCc (I := I) g₀ g₁)).toSection x) ≤
        2 * (Module.finrank ℝ E : ℝ) ^ 2 + 2 * R ^ 2 := by
  intro i hi x
  have hdecomp := omRecoverEndoCc_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie
  rw [hdecomp, iteratedCovGrad_add]
  rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀) +
        CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + i) x _ _) ?_
  have hraise : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) ≤ R ^ 2 := by
    have hiso := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M)
      g₀ 0
      (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) i x
    rw [hiso]
    exact RaisedKoszul.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ a T hTjet i (by omega) x
  have hid : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 := by
    match i, hi with
    | 0, _ =>
        rw [CovariantGradient.iteratedCovGrad_zero]
        exact riemannianFiberNormSq_idEndo_le (I := I) (M := M) g₀ x
    | (m + 1), _ =>
        have hzero : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
              (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) = 0 := by
          rw [← Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 1 m
            (sharpFlatEndoCc (I := I) g₀ g₀) x]
          rw [covGrad_sharpFlatEndoCc_self_eq_zero, iteratedCovGrad_zero_section]
          rw [show ((0 : SmoothCcTensor g₀ 1 (1 + 1 + m)).toSection x) =
              (0 : TensorRSSpace 1 (1 + 1 + m) I x) from by
            rw [SmoothCcTensor.toSection_zero]; rfl]
          exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ 1 (1 + 1 + m) x
        rw [hzero]
        positivity
  have hidnn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i (sharpFlatEndoCc (I := I) g₀ g₀)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + i) x _
  have hraisenn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + i) x _
  linarith [hid, hraise]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

end
