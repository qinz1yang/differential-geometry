module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.HessianBound
public import DifferentialGeometry.Geometry.Operator.Hessian.Energy
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.Gradient
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem normSqRS_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (r s : Nat)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I x) :
    0 <= normSqRS (I := I) (g := g) (x := x) r s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.normSqRS_identity_eq_componentL2SqRS
    (I := I) g x r s basis hinv A]
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.componentL2SqRS
  exact Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem cross_point_le
    (q k : SmoothRiemannianMetric I M) (Ce R : Real)
    (hEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn
      (I := I) Set.univ q k Ce)
    (hR0 : 0 <= R) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M)
    (hderiv : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm
      (I := I) 1 q k k x <= R) :
    normSq0S (I := I) k x 2 (leviHessSec (I := I) k f hf x) +
        normSq0S (I := I) k x 1 (duSec (I := I) f hf x) <=
      (2 * Ce ^ 2) *
          normSq0S (I := I) q x 2 (leviHessSec (I := I) q f hf x) +
        (2 * Ce ^ 2 *
            (((3 / 2 : Real) * (Real.sqrt (Ce ^ 3) * R)) ^ 2) + Ce) *
          normSq0S (I := I) q x 1 (duSec (I := I) f hf x) := by
  classical
  let A : Real := (3 / 2 : Real) * (Real.sqrt (Ce ^ 3) * R)
  let Kc : Real := A ^ 2
  let covQ := leviCivitaConnection (I := I) q
  let covK := leviCivitaConnection (I := I) k
  let HessQ := leviHessSec (I := I) q f hf x
  let HessK := leviHessSec (I := I) k f hf x
  let du := duSec (I := I) f hf x
  let Dt := TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) covQ covK x
  let B := DifferentialGeometry.Geometry.TensorField.bilinearCovectorComp (I := I)
    (CovariantDerivative.difference covQ covK x) du
  have hEq' :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm
      (I := I) hEq
  have hCe0 : 0 <= Ce := le_trans zero_le_one hEq.1
  have hA0 : 0 <= A := by
    dsimp only [A]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) hR0)
  have hDx :
      Real.sqrt (normSqRS (I := I) (g := q) (x := x) 1 2 Dt) <= A := by
    have hbase :=
      DifferentialGeometry.Geometry.Metric.Convergence.Curvature.lcDiff_norm_le
        (I := I) (K := Set.univ) k q hEq'
        (x := x) (Set.mem_univ x)
    have hinner :
        Real.sqrt (Ce ^ 3) *
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm
              (I := I) 1 q k k x <=
          Real.sqrt (Ce ^ 3) * R :=
      mul_le_mul_of_nonneg_left hderiv (Real.sqrt_nonneg _)
    have hmul :=
      mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : Real) <= 3 / 2)
    simpa only [Dt, covQ, covK, A] using hbase.trans hmul
  have hD0 : 0 <= normSqRS (I := I) (g := q) (x := x) 1 2 Dt :=
    normSqRS_nonneg (I := I) q x 1 2 Dt
  have hDsq : normSqRS (I := I) (g := q) (x := x) 1 2 Dt <= Kc := by
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hA0).2 hDx
    calc
      normSqRS (I := I) (g := q) (x := x) 1 2 Dt =
          (Real.sqrt (normSqRS (I := I) (g := q) (x := x) 1 2 Dt)) ^ 2 := by
        rw [Real.sq_sqrt hD0]
      _ <= A ^ 2 := hsquare
      _ = Kc := rfl
  have hdu0 : 0 <= normSq0S (I := I) q x 1 du :=
    normSq0S_nonneg (I := I) q x 1 du
  have hB0 : 0 <= normSq0S (I := I) q x 2 B :=
    normSq0S_nonneg (I := I) q x 2 B
  have hout0 :
      Real.sqrt (normSq0S (I := I) q x 2 B) <=
        Real.sqrt (normSqRS (I := I) (g := q) (x := x) 1 2 Dt) *
          Real.sqrt (normSq0S (I := I) q x 1 du) := by
    simpa only [B, Dt, covQ, covK] using
      connOut_norm_le (I := I) q covQ covK du
  have hout :
      normSq0S (I := I) q x 2 B <=
        normSqRS (I := I) (g := q) (x := x) 1 2 Dt *
          normSq0S (I := I) q x 1 du := by
    have hright : 0 <=
        Real.sqrt (normSqRS (I := I) (g := q) (x := x) 1 2 Dt) *
          Real.sqrt (normSq0S (I := I) q x 1 du) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hright).2 hout0
    calc
      normSq0S (I := I) q x 2 B =
          (Real.sqrt (normSq0S (I := I) q x 2 B)) ^ 2 := by
        rw [Real.sq_sqrt hB0]
      _ <= (Real.sqrt (normSqRS (I := I) (g := q) (x := x) 1 2 Dt) *
          Real.sqrt (normSq0S (I := I) q x 1 du)) ^ 2 := hsquare
      _ = normSqRS (I := I) (g := q) (x := x) 1 2 Dt *
          normSq0S (I := I) q x 1 du := by
        rw [mul_pow, Real.sq_sqrt hD0, Real.sq_sqrt hdu0]
  have hBout : normSq0S (I := I) q x 2 B <=
      Kc * normSq0S (I := I) q x 1 du :=
    hout.trans (mul_le_mul_of_nonneg_right hDsq hdu0)
  have hsub : HessQ - HessK = -B := by
    simpa only [HessQ, HessK, B, covQ, covK, leviHessSec] using
      hess_sub_conn (I := I) covQ covK
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) q)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) k)
        f hf x
  have hHess : HessK = HessQ + B := by
    have hEqAdd := eq_add_of_sub_eq hsub
    rw [hEqAdd]
    abel
  have hHq0 : 0 <= normSq0S (I := I) q x 2 HessQ :=
    normSq0S_nonneg (I := I) q x 2 HessQ
  have hHkq0 : 0 <= normSq0S (I := I) q x 2 HessK :=
    normSq0S_nonneg (I := I) q x 2 HessK
  have htri :
      Real.sqrt (normSq0S (I := I) q x 2 HessK) <=
        Real.sqrt (normSq0S (I := I) q x 2 HessQ) +
          Real.sqrt (normSq0S (I := I) q x 2 B) := by
    rw [hHess]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le
      (I := I) q x 2 HessQ B
  have htriSq : normSq0S (I := I) q x 2 HessK <=
      2 * normSq0S (I := I) q x 2 HessQ +
        2 * normSq0S (I := I) q x 2 B := by
    have hright : 0 <=
        Real.sqrt (normSq0S (I := I) q x 2 HessQ) +
          Real.sqrt (normSq0S (I := I) q x 2 B) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hright).2 htri
    calc
      normSq0S (I := I) q x 2 HessK =
          (Real.sqrt (normSq0S (I := I) q x 2 HessK)) ^ 2 := by
        rw [Real.sq_sqrt hHkq0]
      _ <= (Real.sqrt (normSq0S (I := I) q x 2 HessQ) +
          Real.sqrt (normSq0S (I := I) q x 2 B)) ^ 2 := hsquare
      _ <= 2 * normSq0S (I := I) q x 2 HessQ +
          2 * normSq0S (I := I) q x 2 B := by
        calc
          _ <= 2 * (Real.sqrt (normSq0S (I := I) q x 2 HessQ)) ^ 2 +
              2 * (Real.sqrt (normSq0S (I := I) q x 2 B)) ^ 2 :=
            sq_add_le_two_mul_sq_add_sq _ _
          _ = _ := by rw [Real.sq_sqrt hHq0, Real.sq_sqrt hB0]
  have hcompH := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_upper_le_of_equiv
    (I := I) q k x 2 hEq.1 (hEq.2 x (Set.mem_univ x)) HessK
  have hHbound : normSq0S (I := I) k x 2 HessK <=
      (2 * Ce ^ 2) * normSq0S (I := I) q x 2 HessQ +
        (2 * Ce ^ 2 * Kc) * normSq0S (I := I) q x 1 du := by
    calc
      normSq0S (I := I) k x 2 HessK <=
          Ce ^ 2 * normSq0S (I := I) q x 2 HessK := hcompH
      _ <= Ce ^ 2 * (2 * normSq0S (I := I) q x 2 HessQ +
          2 * normSq0S (I := I) q x 2 B) :=
        mul_le_mul_of_nonneg_left htriSq (pow_nonneg hCe0 2)
      _ <= Ce ^ 2 * (2 * normSq0S (I := I) q x 2 HessQ +
          2 * (Kc * normSq0S (I := I) q x 1 du)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hCe0 2)
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hBout (by norm_num))
      _ = (2 * Ce ^ 2) * normSq0S (I := I) q x 2 HessQ +
          (2 * Ce ^ 2 * Kc) * normSq0S (I := I) q x 1 du := by ring
  have hDbound : normSq0S (I := I) k x 1 du <=
      Ce * normSq0S (I := I) q x 1 du := by
    simpa using DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_upper_le_of_equiv
      (I := I) q k x 1 hEq.1 (hEq.2 x (Set.mem_univ x)) du
  have hsum := add_le_add hHbound hDbound
  calc
    normSq0S (I := I) k x 2 (leviHessSec (I := I) k f hf x) +
        normSq0S (I := I) k x 1 (duSec (I := I) f hf x) <=
      ((2 * Ce ^ 2) *
          normSq0S (I := I) q x 2 (leviHessSec (I := I) q f hf x) +
        (2 * Ce ^ 2 * (((3 / 2 : Real) *
          (Real.sqrt (Ce ^ 3) * R)) ^ 2)) *
          normSq0S (I := I) q x 1 (duSec (I := I) f hf x)) +
        Ce * normSq0S (I := I) q x 1 (duSec (I := I) f hf x) := by
      simpa only [HessK, HessQ, du, Kc, A] using hsum
    _ = (2 * Ce ^ 2) *
          normSq0S (I := I) q x 2 (leviHessSec (I := I) q f hf x) +
        (2 * Ce ^ 2 * (((3 / 2 : Real) *
            (Real.sqrt (Ce ^ 3) * R)) ^ 2) + Ce) *
          normSq0S (I := I) q x 1 (duSec (I := I) f hf x) := by ring

theorem cross_energy_le
    (q k : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        ∫ x, (normSq0S (I := I) k x 2
              (leviHessSec (I := I) k
                (reprScalar0 (I := I) (M := M) v hv)
                (reprScalar0_smooth (I := I) (M := M) v hv) x) +
            normSq0S (I := I) k x 1
              (duSec (I := I)
                (reprScalar0 (I := I) (M := M) v hv)
                (reprScalar0_smooth (I := I) (M := M) v hv) x))
            ∂(riemannianVolumeMeasure (I := I) (M := M) q) <=
          C * ‖v‖ ^ 2 := by
  obtain ⟨Ce, hEq⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_of_compact
      (I := I) q k
  obtain ⟨R, hR0, hR⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_bddOn
      (I := I) isCompact_univ 1 q k k
  obtain ⟨Ceq, hCeq, hgen⟩ :=
    DifferentialGeometry.Geometry.Operator.Hessian.exists_hessianEnergy_le_of_metricUniformlyEquivalent
      (I := I) (M := M) Ce R hEq.1 hR0
  obtain ⟨CH, hCH, hHess⟩ := hessSec_energy_le (I := I) (M := M) q
  let C : Real := Ceq * (CH + 1)
  have hC0 : 0 <= C := by
    dsimp only [C]
    exact mul_nonneg hCeq (by linarith)
  refine ⟨C, hC0, ?_⟩
  intro v hv
  let f : M -> Real := reprScalar0 (I := I) (M := M) v hv
  let hf : ContMDiff I 𝓘(Real, Real) ∞ f :=
    reprScalar0_smooth (I := I) (M := M) v hv
  let Hq : M -> Real := fun x =>
    normSq0S (I := I) q x 2 (leviHessSec (I := I) q f hf x)
  let Dq : M -> Real := fun x =>
    normSq0S (I := I) q x 1 (duSec (I := I) f hf x)
  have hHqEq : Hq = fun x => chartHessFrobeniusSq (I := I) q f x := by
    funext x
    exact hessSec_normSq (I := I) q hf x
  have hDqEq : Dq = fun x => normGradSqFun (I := I) q f x := by
    funext x
    simp only [Dq, duSec_apply, normSq0S_eq_inner,
      inner0S_differential1FormFun_pair_eq_grad_inner, normGradSqFun_def]
    rfl
  have hHqCont : Continuous Hq := by
    rw [hHqEq]
    exact chartHessFrobeniusSq_continuous (I := I) q hf
  have hDqCont : Continuous Dq := by
    rw [hDqEq]
    exact normGradSqFun_continuous (I := I) q hf
  have hHqInt : Integrable Hq
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q hHqCont
  have hDqInt : Integrable Dq
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q hDqCont
  have hH :
      (∫ x, Hq x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        CH * ‖v‖ ^ 2 := by
    simpa only [Hq, f, hf] using hHess v hv
  have hD :
      (∫ x, Dq x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        ‖v‖ ^ 2 := by
    simpa only [Dq, f, hf] using du_energy_le (I := I) (M := M) q v hv
  have henergy :
      (∫ x, Hq x + Dq x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        (CH + 1) * ‖v‖ ^ 2 := by
    rw [integral_add hHqInt hDqInt]
    nlinarith
  have hgen' := hgen q k hEq
    (fun x => hR 1 le_rfl x (Set.mem_univ x)) f hf
  have hgen'' :
      (∫ x, (normSq0S (I := I) k x 2
              (leviHessSec (I := I) k f hf x) +
            normSq0S (I := I) k x 1 (duSec (I := I) f hf x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        Ceq * ((CH + 1) * ‖v‖ ^ 2) :=
    hgen'.trans (mul_le_mul_of_nonneg_left henergy hCeq)
  calc
    (∫ x, (normSq0S (I := I) k x 2
            (leviHessSec (I := I) k
              (reprScalar0 (I := I) (M := M) v hv)
              (reprScalar0_smooth (I := I) (M := M) v hv) x) +
          normSq0S (I := I) k x 1
            (duSec (I := I)
              (reprScalar0 (I := I) (M := M) v hv)
              (reprScalar0_smooth (I := I) (M := M) v hv) x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) q)) =
        ∫ x, (normSq0S (I := I) k x 2
              (leviHessSec (I := I) k f hf x) +
            normSq0S (I := I) k x 1 (duSec (I := I) f hf x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
      rfl
    _ <= Ceq * ((CH + 1) * ‖v‖ ^ 2) := hgen''
    _ = C * ‖v‖ ^ 2 := by
      simp only [C]
      ring

end Spectral
end Analysis
end DifferentialGeometry

end
