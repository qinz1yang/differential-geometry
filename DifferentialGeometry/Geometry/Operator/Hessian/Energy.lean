module

public import DifferentialGeometry.Analysis.Integration.L2.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.LaplacianDifference
public import DifferentialGeometry.Analysis.Elliptic.Lichnerowicz
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Operator.Hessian



open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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
    (A : TensorField.TensorRSSpace r s I x) :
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

private theorem add_sq_le (a b : Real) :
    (a + b) ^ 2 <= 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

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
  let B := TensorField.bilinearCovectorComp (I := I)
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
            add_sq_le _ _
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

omit [BoundarylessManifold I M] in
theorem exists_hessianEnergy_le_of_metricUniformlyEquivalent
    (Ce R : Real) (hCe : 1 <= Ce) (hR : 0 <= R) :
    exists C : Real, 0 <= C ∧
      forall (q k : SmoothRiemannianMetric I M),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn
            (I := I) Set.univ q k Ce ->
          (forall x : M,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm
              (I := I) 1 q k k x <= R) ->
            forall (f : M -> Real)
              (hf : ContMDiff I 𝓘(Real, Real) ∞ f),
                ∫ x, (normSq0S (I := I) k x 2
                        (leviHessSec (I := I) k f hf x) +
                      normSq0S (I := I) k x 1
                        (duSec (I := I) f hf x))
                    ∂(riemannianVolumeMeasure (I := I) (M := M) q) <=
                  C * ∫ x, (normSq0S (I := I) q x 2
                        (leviHessSec (I := I) q f hf x) +
                      normSq0S (I := I) q x 1
                        (duSec (I := I) f hf x))
                    ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
  let A : Real := (3 / 2 : Real) * (Real.sqrt (Ce ^ 3) * R)
  let Kc : Real := A ^ 2
  let AH : Real := 2 * Ce ^ 2
  let AD : Real := 2 * Ce ^ 2 * Kc + Ce
  let C : Real := AH + AD
  have hA0 : 0 <= A := by
    dsimp only [A]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) hR)
  have hKc0 : 0 <= Kc := by
    dsimp only [Kc]
    exact sq_nonneg A
  have hAH0 : 0 <= AH := by
    dsimp only [AH]
    exact mul_nonneg (by norm_num) (sq_nonneg Ce)
  have hAD0 : 0 <= AD := by
    dsimp only [AD]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Ce)) hKc0)
      (le_trans zero_le_one hCe)
  have hC0 : 0 <= C := by
    dsimp only [C]
    exact add_nonneg hAH0 hAD0
  refine ⟨C, hC0, ?_⟩
  intro q k hEq hderiv f hf
  let Hk : M -> Real := fun x =>
    normSq0S (I := I) k x 2 (leviHessSec (I := I) k f hf x)
  let Hq : M -> Real := fun x =>
    normSq0S (I := I) q x 2 (leviHessSec (I := I) q f hf x)
  let Dk : M -> Real := fun x =>
    normSq0S (I := I) k x 1 (duSec (I := I) f hf x)
  let Dq : M -> Real := fun x =>
    normSq0S (I := I) q x 1 (duSec (I := I) f hf x)
  let lhs : M -> Real := fun x => Hk x + Dk x
  let rhs : M -> Real := fun x => C * (Hq x + Dq x)
  have hpoint : forall x : M, lhs x <= rhs x := by
    intro x
    have hbase := cross_point_le (I := I) (M := M) q k Ce R hEq hR hf x
      (hderiv x)
    have hHq0 : 0 <= Hq x := normSq0S_nonneg (I := I) q x 2 _
    have hDq0 : 0 <= Dq x := normSq0S_nonneg (I := I) q x 1 _
    have hAHC : AH <= C := by
      dsimp only [C]
      exact le_add_of_nonneg_right hAD0
    have hADC : AD <= C := by
      dsimp only [C]
      exact le_add_of_nonneg_left hAH0
    calc
      lhs x <= AH * Hq x + AD * Dq x := by
        simpa only [lhs, Hk, Hq, Dk, Dq, AH, AD, Kc, A] using hbase
      _ <= C * Hq x + C * Dq x :=
        add_le_add
          (mul_le_mul_of_nonneg_right hAHC hHq0)
          (mul_le_mul_of_nonneg_right hADC hDq0)
      _ = rhs x := by
        simp only [rhs]
        ring
  have hHkEq : Hk = fun x => chartHessFrobeniusSq (I := I) k f x := by
    funext x
    exact hessSec_normSq (I := I) k hf x
  have hHqEq : Hq = fun x => chartHessFrobeniusSq (I := I) q f x := by
    funext x
    exact hessSec_normSq (I := I) q hf x
  have hDkEq : Dk = fun x => normGradSqFun (I := I) k f x := by
    funext x
    simp only [Dk, duSec_apply, normSq0S_eq_inner,
      inner0S_differential1FormFun_pair_eq_grad_inner, normGradSqFun_def]
    rfl
  have hDqEq : Dq = fun x => normGradSqFun (I := I) q f x := by
    funext x
    simp only [Dq, duSec_apply, normSq0S_eq_inner,
      inner0S_differential1FormFun_pair_eq_grad_inner, normGradSqFun_def]
    rfl
  have hHkCont : Continuous Hk := by
    rw [hHkEq]
    exact chartHessFrobeniusSq_continuous (I := I) k hf
  have hHqCont : Continuous Hq := by
    rw [hHqEq]
    exact chartHessFrobeniusSq_continuous (I := I) q hf
  have hDkCont : Continuous Dk := by
    rw [hDkEq]
    exact normGradSqFun_continuous (I := I) k hf
  have hDqCont : Continuous Dq := by
    rw [hDqEq]
    exact normGradSqFun_continuous (I := I) q hf
  have hlhsCont : Continuous lhs := hHkCont.add hDkCont
  have hrhsCont : Continuous rhs :=
    continuous_const.mul (hHqCont.add hDqCont)
  have hlhsInt : Integrable lhs
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q hlhsCont
  have hrhsInt : Integrable rhs
      (riemannianVolumeMeasure (I := I) (M := M) q) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) q hrhsCont
  have hint :
      (∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) <=
        ∫ x, rhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q) :=
    integral_mono_ae hlhsInt hrhsInt (Filter.Eventually.of_forall hpoint)
  calc
    (∫ x, (normSq0S (I := I) k x 2
            (leviHessSec (I := I) k f hf x) +
          normSq0S (I := I) k x 1
            (duSec (I := I) f hf x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) q)) =
        ∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
      rfl
    _ <= ∫ x, rhs x ∂(riemannianVolumeMeasure (I := I) (M := M) q) := hint
    _ = C * ∫ x, (normSq0S (I := I) q x 2
            (leviHessSec (I := I) q f hf x) +
          normSq0S (I := I) q x 1
            (duSec (I := I) f hf x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
      simp only [rhs, Hq, Dq]
      rw [integral_const_mul]



end DifferentialGeometry.Geometry.Operator.Hessian

end
