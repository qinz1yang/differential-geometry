module

public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_quarter_scale_bound {S R : ℝ}
    (hS : S ≤ 4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2) :
    (1 / 2 : ℝ) ^ 2 * S ≤ 10 * R ^ 2 := by
  nlinarith [hS]

private lemma real_split_triple_bound {S AB A B C R : ℝ}
    (h1 : S ≤ 2 * AB + 2 * C) (h2 : AB ≤ 2 * A + 2 * B)
    (hA : A ≤ R ^ 2) (hB : B ≤ R ^ 2) (hC : C ≤ R ^ 2) :
    S ≤ 4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2 := by
  linarith


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_smul' (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (k : ℕ) (hk : k ≤ a + 1) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
      R ^ 2 := by
  have hswap_inv : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k T).toSection x) :=
    RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) T k x
  set A := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k T with hA
  set B := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k
    (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) with hB
  have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) =
      (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [hA, hB]; exact RicciDeTurck.SectionDifference.iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g₀ T k
  have htoSec : ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k
        (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x : TensorRSSpace 0 (2 + k) I x) =
      (1 / 2 : ℝ) • (A.toSection x) + (1 / 2 : ℝ) • (B.toSection x) := by
    rw [hiter]
    rw [show (((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B).toSection x) =
        ((1 / 2 : ℝ) • A).toSection x + ((1 / 2 : ℝ) • B).toSection x from by
      rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add]; rfl]
    rw [show (((1 / 2 : ℝ) • A).toSection x) = (1 / 2 : ℝ) • (A.toSection x) from by
        rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul]; rfl,
      show (((1 / 2 : ℝ) • B).toSection x) = (1 / 2 : ℝ) • (B.toSection x) from by
        rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul]; rfl]
  rw [htoSec]
  have hRA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (A.toSection x) ≤ R ^ 2 :=
    hTjet k hk x
  have hRB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (B.toSection x) ≤ R ^ 2 := by
    rw [hswap_inv]; exact hTjet k hk x
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
          ((1 / 2 : ℝ) • (A.toSection x) + (1 / 2 : ℝ) • (B.toSection x))
      ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x ((1 / 2 : ℝ) • (A.toSection x)) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
            ((1 / 2 : ℝ) • (B.toSection x)) :=
        riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + k) x _ _
    _ = (1 / 2 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (A.toSection x) +
          (1 / 2 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (B.toSection x) := by
        rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.riemannianFiberNormSq_smul', DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.riemannianFiberNormSq_smul']; ring
    _ ≤ (1 / 2 : ℝ) * R ^ 2 + (1 / 2 : ℝ) * R ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hRA (by norm_num)
        · exact mul_le_mul_of_nonneg_left hRB (by norm_num)
    _ = R ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (σ : Equiv.Perm (Fin 3)) (i : ℕ) (hi : i ≤ a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (RicciDeTurck.domDomCongrSection (I := I) g₀ σ (ccTensor02SymmCovGrad3 (I := I) g₀ T))).toSection x) ≤
      R ^ 2 := by
  rw [RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ
    (ccTensor02SymmCovGrad3 (I := I) g₀ T) i x]
  have hcomm := Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 0 2 i
    (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) x
  have hbnd := riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ a T hTjet (i + 1) (by omega) x
  exact le_trans (le_of_eq hcomm) hbnd

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (i : ℕ) (hi : i ≤ a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      10 * R ^ 2 := by
  set W : SmoothCcTensor g₀ 0 3 := ccTensor02SymmCovGrad3 (I := I) g₀ T with hW
  set DA : SmoothCcTensor g₀ 0 3 :=
    RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g₀ 0 3 := RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3) W with hDB
  set DC : SmoothCcTensor g₀ 0 3 :=
    RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hkos : DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc, hDA, hDB, hDC, hW]
  have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T) =
      (1 / 2 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) := by
    rw [hkos, iteratedCovGrad_smul]
  have hsub : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) =
      CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DA + CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DB -
        CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DC := by
    rw [sub_eq_add_neg, sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_neg]
  have htoSec : ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ T)).toSection x :
        TensorRSSpace 0 (3 + i) I x) =
      (1 / 2 : ℝ) • ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) := by
    rw [hiter, hsub]
    simp only [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_sub,
      SmoothCcTensor.toSection_add, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
  set PA := (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x with hPA
  set PB := (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x with hPB
  set PC := (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x with hPC
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PA ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (Equiv.swap (0 : Fin 3) 2) i hi x
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PB ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (finRotate 3) i hi x
  have hbC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (Equiv.swap (1 : Fin 3) 2) i hi x
  rw [htoSec, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.riemannianFiberNormSq_smul']
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC := by
    have hh := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.riemannianFiberNormSq_smul' (I := I) (M := M) g₀ 0 (3 + i) x (-1 : ℝ) PC
    rw [neg_one_smul] at hh
    rw [hh]; norm_num
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC) ≤
      4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2 := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_split_triple_bound h1 h2 hbA hbB hbC
  exact real_quarter_scale_bound hsum




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul

end
