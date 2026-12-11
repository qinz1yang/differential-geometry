module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricFibreBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedCovariantTwoTensor
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.KoszulSecondCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.KoszulCovariantDerivative
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
public import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


local instance FibreBounds.tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

lemma eq_of_nonneg_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith only [ha, hb, h]

private lemma le_of_two_sq_le_two_mul {p K : ℝ} (hK : 0 ≤ K)
    (h : 2 * p ^ 2 ≤ 2 * K * p) : p ≤ K := by
  nlinarith only [hK, h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor03_component_eq_eval
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 3 I x) {n : ℕ} (e : Fin n → TangentSpace I x)
    (J : Fin 3 → Fin n) (K₀ : Fin 0 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 0 3 W n e K₀ J =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i : Fin 3 => e (J i)) := by
  classical
  unfold fiberNormSqComponent
  rw [show ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun l : Fin 0 => g₀.inner x (e (K₀ l))) : Tensor0SSpace 0 I x) =
      coframeS (I := I) (M := M) g₀ x 0 e K₀ from rfl]
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g₀ x e K₀]
  rfl

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem abs_tensor03_unit_eval_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 3 I x) (a b c : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    |Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons a (Fin.cons b ![c]))| ≤
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g₀.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g₀.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g₀.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let n : ℕ := Module.finrank ℝ (TangentSpace I x)
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g₀.inner x u v :=
    fun u v => rfl
  have hriemannianFiberNormSq : ∀ S : TensorRSSpace 0 3 I x,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin 3 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g₀ x 0 3 S n e K J := by
    intro S
    rfl
  set vec : Fin 3 → TangentSpace I x := ![a, b, c] with hvec_def
  set Bcmm : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I x) ℝ :=
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from W)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) with hBcmm_def
  set comp : (Fin 3 → Fin n) → ℝ :=
    fun J => Bcmm (fun i : Fin 3 => e (J i)) with hcomp_def
  have hBval : Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from W)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (Fin.cons a (Fin.cons b ![c])) = Bcmm vec := by
    rw [hBcmm_def]
    congr 1
  rw [hBval]
  have hcompsq : (∑ J : Fin 3 → Fin n, comp J ^ 2) =
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
    rw [← riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 3 x W]
    rw [hriemannianFiberNormSq W]
    rw [Fintype.sum_unique (fun K : Fin 0 → Fin n =>
      ∑ J : Fin 3 → Fin n,
        fiberNormSqSummand (I := I) (M := M) g₀ x 0 3 W n e K J)]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [fiberNormSqSummand_eq_component_sq,
      tensor03_component_eq_eval (I := I) (M := M) g₀ x W e J (default : Fin 0 → Fin n)]
    rw [hcomp_def, hBcmm_def]
    rfl
  have hop : ‖Bcmm‖ ^ 2 ≤
      ∑ J : Fin 3 → Fin n, |Bcmm (fun i => e (J i))| ^ 2 :=
    ContinuousMultilinearMap.opNorm_sq_le_sum_sq_basisEval e Bcmm
  have hBnorm_le : ‖Bcmm‖ ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := by
    have hsq : ‖Bcmm‖ ^ 2 ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
      calc
        ‖Bcmm‖ ^ 2 ≤ ∑ J : Fin 3 → Fin n, |Bcmm (fun i => e (J i))| ^ 2 := hop
        _ = ∑ J : Fin 3 → Fin n, comp J ^ 2 := by
          refine Finset.sum_congr rfl (fun J _ => ?_)
          rw [hcomp_def, sq_abs]
        _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := hcompsq
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
  have hvec_norm : ∀ i : Fin 3,
      ‖vec i‖ = Real.sqrt (g₀.inner x (vec i) (vec i)) := by
    intro i
    have hri : (inner ℝ (vec i) (vec i) : ℝ) = ‖vec i‖ ^ 2 :=
      real_inner_self_eq_norm_sq (vec i)
    rw [hinner_eq (vec i) (vec i)] at hri
    rw [show g₀.inner x (vec i) (vec i) = ‖vec i‖ ^ 2 from hri,
      Real.sqrt_sq (norm_nonneg _)]
  calc
    |Bcmm vec| = ‖Bcmm vec‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Bcmm‖ * ∏ i : Fin 3, ‖vec i‖ := Bcmm.le_opNorm vec
    _ ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          ∏ i : Fin 3, Real.sqrt (g₀.inner x (vec i) (vec i)) := by
        refine mul_le_mul hBnorm_le ?_ ?_ (norm_nonneg _)
        · gcongr with i _
          exact le_of_eq (hvec_norm i)
        · exact Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
    _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) := by
        rw [Fin.prod_univ_three]
        have h0 : vec 0 = a := rfl
        have h1 : vec 1 = b := rfl
        have h2 : vec 2 = c := rfl
        rw [h0, h1, h2]
        ring

private def covGrad3Eval
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  Tensor0SSpace.eval
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
    (Fin.cons (P x) (Fin.cons (Q x) ![R x]))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma covGrad3Eval_eq_metricDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covGrad3Eval (I := I) (M := M) g₀ T P Q R x =
      metricDiffCovDeriv (I := I) g₁ g₀
        (fun b => P b) (fun b => Q b) (fun b => R b) x := by
  have hbil : ∀ (b : M) (u w : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) b u w =
        g₁.inner b u w - g₀.inner b u w :=
    RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁ T hg₁
  rw [covGrad3Eval,
    covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub (I := I) (M := M) g₀ g₁ g₀
      (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) hbil P Q R x]
  have hzero : metricDiffCovDeriv (I := I) g₀ g₀
      (fun b => P b) (fun b => Q b) (fun b => R b) x = 0 := by
    unfold metricDiffCovDeriv; rw [sub_self]
  rw [hzero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connectionDifference_inner_eq_half_covGrad3Eval
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
        + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
        - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x := by
  rw [covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ X Y Z x,
    covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ Y X Z x,
    covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ Z X Y x]
  exact connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma abs_covGrad3Eval_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    |covGrad3Eval (I := I) (M := M) g₀ T P Q R x| ≤
      ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
        Real.sqrt (g₀.inner x (P x) (P x)) *
          Real.sqrt (g₀.inner x (Q x) (Q x)) *
            Real.sqrt (g₀.inner x (R x) (R x)) := by
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  exact abs_tensor03_unit_eval_le_fibreNorm_mul_sqrt (I := I) (M := M) g₀ x
    ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x)
    (P x) (Q x) (R x)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma norm_covGrad_ccTensor02Symm_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ≤
      ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := by
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  set Tsw : SmoothCcTensor g₀ 0 2 :=
    RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) T with hTsw_def
  have hsymm : RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T = (1 / 2 : ℝ) • (T + Tsw) := rfl
  have hcovGrad_eq : CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) =
      (1 / 2 : ℝ) • (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T +
        CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw) := by
    rw [hsymm, CovariantGradient.covGrad_smul, CovariantGradient.covGrad_add]
  have htoSec : ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x) =
      (1 / 2 : ℝ) • ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x +
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw).toSection x) := by
    rw [hcovGrad_eq]
    rfl
  have hsw_norm : ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ =
      ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := by
    have hfib := RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g₀ (s := 2) (Equiv.swap 0 1) T 1 x
    have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T =
        CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T := by
      rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
    have hiter_sw : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) T) =
        CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw := by
      rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero, hTsw_def]
    rw [hiter_sw, hiter] at hfib
    rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 3 x,
        riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 3 x] at hfib
    have hnn1 : (0 : ℝ) ≤ ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := norm_nonneg _
    have hnn2 : (0 : ℝ) ≤ ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := norm_nonneg _
    exact eq_of_nonneg_of_sq_eq_sq hnn1 hnn2 hfib
  rw [htoSec, norm_smul]
  have habs : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs]; norm_num
  rw [habs]
  have htri := norm_add_le
    ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)
    ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 Tsw).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)
  rw [hsw_norm] at htri
  nlinarith only [htri, norm_nonneg ((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
    DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifference_gFibreNorm_le_iteratedCovGrad
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ < 1 / 2) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) (v w : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  refine ⟨3, by norm_num, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x v w
  have hcoeff : 0 < 1 - δ := by linarith
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose with hX_def
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose with hY_def
  have hXx : X x = w := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose_spec
  have hYx : Y x = v := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose_spec
  set u : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w with hu_def
  have hu_eq : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x) = u := by
    rw [hXx, hYx]
  set θ : Tensor0SSpace 1 I x := RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
    with hθ_def
  have hu_sharp : u = inverseMetricSharpFib (I := I) g₁ x θ := by
    rw [← hu_eq, hθ_def]
    exact RicciDeTurck.SectionDifference.connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ X Y x
  set p : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x θ with hp_def
  have hθ_flat : θ = DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x p := by
    rw [hp_def, DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x θ]
  set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x p).choose with hZ_def
  have hZx : Z x = p := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x p).choose_spec
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  set Nw : ℝ := Real.sqrt (g₀.inner x w w) with hNw_def
  set Np : ℝ := Real.sqrt (g₀.inner x p p) with hNp_def
  set Gnorm : ℝ := ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hGnorm_def
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNw_nn : 0 ≤ Nw := Real.sqrt_nonneg _
  have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
  have hGnorm_nn : 0 ≤ Gnorm := norm_nonneg _
  have hpp_eq : g₀.inner x p p = g₁.inner x u (Z x) := by
    have h1 : g₀.inner x p p =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) θ p := by
      rw [hp_def, inverseMetricSharpFib_inner (I := I) g₀ x θ p]
    rw [h1, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) θ p = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) θ (Z x) from by
      rw [hZx]]
    rw [hθ_def]
    rw [RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x (Z x)]
    rw [hu_eq]
  have hkoszul : 2 * g₁.inner x u (Z x) =
      covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
        + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
        - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x := by
    have h := connectionDifference_inner_eq_half_covGrad3Eval (I := I) (M := M) g₀ g₁ T hg₁ X Y Z x
    rw [hu_eq] at h
    exact h
  have hbd1 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T X Y Z x
  have hbd2 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Y X Z x
  have hbd3 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Z X Y x
  rw [hXx, hYx, hZx, ← hGnorm_def, ← hNv_def, ← hNw_def, ← hNp_def] at hbd1 hbd2 hbd3
  have htriple : |2 * g₀.inner x p p| ≤ 3 * Gnorm * Nv * Nw * Np := by
    rw [hpp_eq, hkoszul]
    have hsum : |covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
          + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
          - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x| ≤
        |covGrad3Eval (I := I) (M := M) g₀ T X Y Z x|
          + |covGrad3Eval (I := I) (M := M) g₀ T Y X Z x|
          + |covGrad3Eval (I := I) (M := M) g₀ T Z X Y x| := by
      have ht1 := abs_sub (covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
          + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x)
        (covGrad3Eval (I := I) (M := M) g₀ T Z X Y x)
      have ht2 := abs_add_le (covGrad3Eval (I := I) (M := M) g₀ T X Y Z x)
        (covGrad3Eval (I := I) (M := M) g₀ T Y X Z x)
      linarith [ht1, ht2]
    refine hsum.trans ?_
    nlinarith only [hbd1, hbd2, hbd3, hGnorm_nn, hNv_nn, hNw_nn, hNp_nn]
  have hNp_le : Np ≤ (3 / 2) * Gnorm * Nv * Nw := by
    have hpp_nn : 0 ≤ g₀.inner x p p := metric_inner_self_nonneg (I := I) (M := M) g₀ x p
    have hNp_sq : Np ^ 2 = g₀.inner x p p := by
      rw [hNp_def, Real.sq_sqrt hpp_nn]
    have htriple' : 2 * g₀.inner x p p ≤ 3 * Gnorm * Nv * Nw * Np := by
      have := (abs_le.mp htriple).2
      linarith [this]
    have hK_nn : 0 ≤ (3 / 2) * Gnorm * Nv * Nw :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGnorm_nn) hNv_nn) hNw_nn
    apply le_of_two_sq_le_two_mul hK_nn
    calc
      2 * Np ^ 2 = 2 * g₀.inner x p p := by rw [hNp_sq]
      _ ≤ 3 * Gnorm * Nv * Nw * Np := htriple'
      _ = 2 * ((3 / 2) * Gnorm * Nv * Nw) * Np := by ring
  have hneumann : Real.sqrt (g₀.inner x u u) ≤ (1 / (1 - δ)) * Np := by
    have hsfib := norm_inverseMetricSharpFib_g0Flat_le
      (I := I) (M := M) g₀ g₁ (ccTensorBilinSymm (I := I) g₀ T) hg₁
      (by linarith : δ < 1) hδ0 hbound x p
    rw [← hNp_def] at hsfib
    have huu : g₀.inner x u u =
        g₀.inner x (inverseMetricSharpFib (I := I) g₁ x
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x p))
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x p)) := by
      rw [hu_sharp, ← hθ_flat]
    rw [huu]
    exact hsfib
  have hsymmnorm := norm_covGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T x
  rw [← hGnorm_def] at hsymmnorm
  have hiter_norm : ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ =
      ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := by
    have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T =
        CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T := by
      rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
    rw [hiter]
  rw [hiter_norm]
  set Gt : ℝ := ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hGt_def
  have hGt_nn : 0 ≤ Gt := norm_nonneg _
  have hGle : Gnorm ≤ Gt := hsymmnorm
  have hinv_le : 1 / (1 - δ) ≤ 2 := by
    rw [div_le_iff₀ hcoeff]; linarith
  have hstep : Real.sqrt (g₀.inner x u u) ≤ (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) := by
    refine hneumann.trans ?_
    have hinv_nn : 0 ≤ 1 / (1 - δ) := by positivity
    exact mul_le_mul_of_nonneg_left hNp_le hinv_nn
  refine hstep.trans ?_
  have hbase_nn : 0 ≤ (3 / 2) * Gnorm * Nv * Nw :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGnorm_nn) hNv_nn) hNw_nn
  have h1 : (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) ≤ 2 * ((3 / 2) * Gnorm * Nv * Nw) :=
    mul_le_mul_of_nonneg_right hinv_le hbase_nn
  refine h1.trans ?_
  have h2 : 2 * ((3 / 2) * Gnorm * Nv * Nw) = 3 * Gnorm * Nv * Nw := by ring
  rw [h2]
  have h3 : 3 * Gnorm * Nv * Nw ≤ 3 * Gt * Nv * Nw := by
    have hf : (3 : ℝ) * Gnorm ≤ 3 * Gt := by linarith
    have hf2 : 3 * Gnorm * Nv ≤ 3 * Gt * Nv :=
      mul_le_mul_of_nonneg_right hf hNv_nn
    exact mul_le_mul_of_nonneg_right hf2 hNw_nn
  exact h3

private lemma abs_add_sub_le_three_mul {a b c G nv nw np : ℝ}
    (ha : |a| ≤ G * nw * nv * np)
    (hb : |b| ≤ G * nv * nw * np)
    (hc : |c| ≤ G * np * nw * nv) :
    |a + b - c| ≤ 3 * G * nv * nw * np := by
  calc
    |a + b - c| ≤ |a + b| + |c| := abs_sub (a + b) c
    _ ≤ |a| + |b| + |c| := add_le_add (abs_add_le a b) (le_refl |c|)
    _ ≤ G * nw * nv * np + G * nv * nw * np + G * np * nw * nv :=
      add_le_add (add_le_add ha hb) hc
    _ = 3 * G * nv * nw * np := by ring

private lemma le_of_coercive_triple {δ N G nv nw : ℝ}
    (hδ : δ < 1) (hG : 0 ≤ G) (hnv : 0 ≤ nv) (hnw : 0 ≤ nw)
    (h : 2 * (1 - δ) * N ^ 2 ≤ 3 * G * nv * nw * N) :
    N ≤ (1 / (1 - δ)) * ((3 / 2) * G * nv * nw) := by
  have hc : 0 < 1 - δ := sub_pos.mpr hδ
  by_cases hN : N ≤ 0
  · refine hN.trans ?_
    exact mul_nonneg (div_nonneg (by norm_num) hc.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) hnv) hnw)
  · have hNpos : 0 < N := lt_of_not_ge hN
    have hlin : 2 * (1 - δ) * N ≤ 3 * G * nv * nw :=
      (mul_le_mul_iff_right₀ hNpos).mp (by
        simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using h)
    have hrhs : (1 / (1 - δ)) * ((3 / 2) * G * nv * nw) =
        (3 * G * nv * nw) / (2 * (1 - δ)) := by
      field_simp [ne_of_gt hc]
    rw [hrhs]
    apply (le_div_iff₀ (mul_pos (by norm_num) hc)).2
    simpa only [mul_comm] using hlin

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) (v w : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  have hceil0 : 0 < 1 - δ₀ := sub_pos.mpr hδ₀
  refine ⟨(1 / (1 - δ₀)) * (3 / 2), by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x v w
  have hcoeff : 0 < 1 - δ := sub_pos.mpr (lt_of_le_of_lt hδ hδ₀)
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose with hX_def
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose with hY_def
  have hXx : X x = w := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose_spec
  have hYx : Y x = v := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose_spec
  set u : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w with hu_def
  have hu_eq : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x) = u := by
    rw [hXx, hYx]
  set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x u).choose with hZ_def
  have hZx : Z x = u := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x u).choose_spec
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  set Nw : ℝ := Real.sqrt (g₀.inner x w w) with hNw_def
  set Nu : ℝ := Real.sqrt (g₀.inner x u u) with hNu_def
  set Gnorm : ℝ := ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hGnorm_def
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNw_nn : 0 ≤ Nw := Real.sqrt_nonneg _
  have hNu_nn : 0 ≤ Nu := Real.sqrt_nonneg _
  have hGnorm_nn : 0 ≤ Gnorm := norm_nonneg _
  have hkoszul : 2 * g₁.inner x u u =
      covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
        + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
        - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x := by
    have hk := connectionDifference_inner_eq_half_covGrad3Eval
      (I := I) (M := M) g₀ g₁ T hg₁ X Y Z x
    rw [hu_eq, hZx] at hk
    exact hk
  have hbd1 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T X Y Z x
  have hbd2 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Y X Z x
  have hbd3 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Z X Y x
  rw [hXx, hYx, hZx, ← hGnorm_def, ← hNv_def, ← hNw_def, ← hNu_def] at hbd1 hbd2 hbd3
  have htriple : |2 * g₁.inner x u u| ≤ 3 * Gnorm * Nv * Nw * Nu := by
    rw [hkoszul]
    exact abs_add_sub_le_three_mul hbd1 hbd2 hbd3
  have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
  have hNu_sq : Nu ^ 2 = g₀.inner x u u := Real.sq_sqrt huu_nn
  have hcoercive : (1 - δ) * Nu ^ 2 ≤ g₁.inner x u u := by
    have hgate := hbound x u u
    rw [← hNu_def] at hgate
    have hnegative : -(δ * Nu ^ 2) ≤ ccTensorBilinSymm (I := I) g₀ T x u u := by
      simpa only [mul_assoc, ← pow_two] using (abs_le.mp hgate).1
    rw [h x u u, ← hNu_sq]
    linarith only [hnegative]
  have hscaled : 2 * (1 - δ) * Nu ^ 2 ≤ 3 * Gnorm * Nv * Nw * Nu := by
    calc
      2 * (1 - δ) * Nu ^ 2 = 2 * ((1 - δ) * Nu ^ 2) := by ring
      _ ≤ 2 * g₁.inner x u u := mul_le_mul_of_nonneg_left hcoercive (by norm_num)
      _ ≤ 3 * Gnorm * Nv * Nw * Nu := (abs_le.mp htriple).2
  have hNu_le : Nu ≤ (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) :=
    le_of_coercive_triple (lt_of_le_of_lt hδ hδ₀) hGnorm_nn hNv_nn hNw_nn hscaled
  have hsymmnorm := norm_covGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T x
  rw [← hGnorm_def] at hsymmnorm
  have hiter_norm : ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ =
      ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ := by
    have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T =
        CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T := by
      rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
    rw [hiter]
  rw [hiter_norm]
  set Gt : ℝ := ‖((CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hGt_def
  have hGt_nn : 0 ≤ Gt := norm_nonneg _
  have hGle : Gnorm ≤ Gt := hsymmnorm
  have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]
    simpa only [one_mul] using sub_le_sub_left hδ 1
  have hstep : Real.sqrt (g₀.inner x u u) ≤
      (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) := hNu_le
  refine hstep.trans ?_
  have hbase_nn : 0 ≤ (3 / 2) * Gnorm * Nv * Nw :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGnorm_nn) hNv_nn) hNw_nn
  have h1 : (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) ≤
      (1 / (1 - δ₀)) * ((3 / 2) * Gnorm * Nv * Nw) :=
    mul_le_mul_of_nonneg_right hinv_le hbase_nn
  refine h1.trans ?_
  have hinv₀_nn : 0 ≤ 1 / (1 - δ₀) := by positivity
  have hGmul : (3 / 2) * Gnorm * Nv * Nw ≤ (3 / 2) * Gt * Nv * Nw := by
    have hf : (3 / 2 : ℝ) * Gnorm ≤ (3 / 2) * Gt :=
      mul_le_mul_of_nonneg_left hGle (by norm_num)
    have hf2 : (3 / 2) * Gnorm * Nv ≤ (3 / 2) * Gt * Nv :=
      mul_le_mul_of_nonneg_right hf hNv_nn
    exact mul_le_mul_of_nonneg_right hf2 hNw_nn
  have hcombine : (1 / (1 - δ₀)) * ((3 / 2) * Gnorm * Nv * Nw) ≤
      (1 / (1 - δ₀)) * ((3 / 2) * Gt * Nv * Nw) :=
    mul_le_mul_of_nonneg_left hGmul hinv₀_nn
  refine hcombine.trans ?_
  have hfinal : (1 / (1 - δ₀)) * ((3 / 2) * Gt * Nv * Nw) =
      (1 / (1 - δ₀)) * (3 / 2) * Gt * Nv * Nw := by ring
  rw [hfinal]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

end
