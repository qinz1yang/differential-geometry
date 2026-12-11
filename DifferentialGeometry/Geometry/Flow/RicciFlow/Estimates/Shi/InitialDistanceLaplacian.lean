module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialDistanceCutoff
public import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M]

def InitialConnectionDifferenceBound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (B : Set M) (Cconn : Real) (Theta : Real → M → Real) : Prop :=
  ∀ t ∈ Set.Ioc (0 : Real) T, ∀ x ∈ B, ∀ u w : TangentSpace I x,
    Real.sqrt ((S.metric 0).inner x
        (CovariantDerivative.difference
          (leviCivitaConnection (I := I) (S.metric t))
          (leviCivitaConnection (I := I) (S.metric 0)) x u w)
        (CovariantDerivative.difference
          (leviCivitaConnection (I := I) (S.metric t))
          (leviCivitaConnection (I := I) (S.metric 0)) x u w)) ≤
      Cconn * Theta t x *
        Real.sqrt ((S.metric 0).inner x u u) *
        Real.sqrt ((S.metric 0).inner x w w)

def nablaRmTimeIntegral
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) : Real → M → Real :=
  fun t x => ∫ s in (0 : Real)..t,
    Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 1 s x)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRmTimeIntegral_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : Real} (ht : 0 ≤ t) (x : M) :
    0 ≤ nablaRmTimeIntegral (I := I) S t x :=
  intervalIntegral.integral_nonneg_of_forall ht
    (fun _ => Real.sqrt_nonneg _)

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem initialDistanceFlowLaplacianBoundOn_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T K Ksec r₁ Cconn : Real} {B : Set M}
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hreg : Set.Ioc 0 T ⊆ D.regular)
    (hcurv : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ B,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K)
    (hr₁ : 0 < r₁) (hCconn : 0 ≤ Cconn)
    {Theta : Real → M → Real}
    (hTheta : ∀ t ∈ Set.Ioc (0 : Real) T, ∀ y : M, 0 ≤ Theta t y)
    (hdiff : InitialConnectionDifferenceBound (I := I) S T B Cconn Theta)
    (p : M) :
    InitialDistanceFlowLaplacianBound (I := I) S T p B r₁ Ksec
      ((Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
        (2 / r₁ + Real.sqrt (-Ksec)))
      ((Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
        Cconn)
      Theta := by
  classical
  set dR : Real := (Module.finrank Real E : Real) with hdR
  set Lam : Real := dR ^ 2 * Real.sqrt K with hLam
  set Ugrad : Real := Real.exp (2 * Lam * T) with hUgradDef
  have hLam0 : 0 ≤ Lam := by rw [hLam, hdR]; positivity
  have hUgrad : 0 < Ugrad := by rw [hUgradDef]; exact Real.exp_pos _
  have hcurv0 : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ B,
      normSq0S (I := I) (S.metric s) y 4 (S.rm04 s y) ≤ K := by
    intro s hs y hy
    simpa only [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero,
      Nat.add_zero] using hcurv s hs y hy
  have hricQuad : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ B, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.metric s) y v v| ≤
        Lam * (S.metric s).inner y v v := by
    intro s hs y hy v
    rw [hLam, hdR]
    exact DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound
      (I := I) S y v (hcurv0 s hs y hy)
  have hpde := metricPDE_Icc (I := I) S hS hslab
    (fun _ h => hreg ⟨h.1, h.2.le⟩)
  have hequiv :=
    metric_equiv_Icc_on_of_abs_ricciTensor_le (I := I) (fun s => S.metric s) B hpde hricQuad
  have hcompare : ∀ s ∈ Set.Icc (0 : Real) T, ∀ y ∈ B,
      ∀ v : TangentSpace I y,
        (S.metric 0).inner y v v ≤
          Real.exp (2 * Lam * s) * (S.metric s).inner y v v := by
    intro s hs y hy v
    have hlo' : Real.exp (-(2 * Lam * s)) * (S.metric 0).inner y v v ≤
        (S.metric s).inner y v v := by
      simpa only [sub_zero] using (hequiv s hs y hy v).1
    have hmul := mul_le_mul_of_nonneg_left hlo' (Real.exp_pos (2 * Lam * s)).le
    calc
      (S.metric 0).inner y v v =
          Real.exp (2 * Lam * s) *
            (Real.exp (-(2 * Lam * s)) * (S.metric 0).inner y v v) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp (2 * Lam * s) * (S.metric s).inner y v v := hmul
  intro t ht x hxB rho U hU hxU hrhoOn hr₁rho _hvalue _hupper hgradEq hhess
  have htIcc : t ∈ Set.Icc (0 : Real) T := ⟨ht.1.le, ht.2⟩
  have hexp_le : Real.exp (2 * Lam * t) ≤ Ugrad := by
    rw [hUgradDef]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by linarith only [hLam0]))
  have hcomp : ∀ v : TangentSpace I x,
      (S.metric 0).inner x v v ≤
        Ugrad * (S.metric t).inner x v v := by
    intro v
    have hnn : 0 ≤ (S.metric t).inner x v v :=
      DifferentialGeometry.metric_inner_self_nonneg
        (I := I) (M := M) (S.metric t) x v
    refine (hcompare t htIcc x hxB v).trans ?_
    exact mul_le_mul_of_nonneg_right hexp_le hnn
  have hrhox : 0 < rho x := lt_of_lt_of_le hr₁ hr₁rho
  have hhess' : ∀ v : TangentSpace I x,
      hessFun (I := I) (S.metric 0) rho x v v ≤
        (2 / r₁ + Real.sqrt (-Ksec)) * (S.metric 0).inner x v v := by
    intro v
    have ha0 : 0 ≤ (S.metric 0).inner x v v :=
      DifferentialGeometry.metric_inner_self_nonneg
        (I := I) (M := M) (S.metric 0) x v
    have hstep : 2 / rho x ≤ 2 / r₁ :=
      div_le_div_of_nonneg_left (by norm_num) hr₁ hr₁rho
    refine (hhess v).trans (mul_le_mul_of_nonneg_right ?_ ha0)
    linarith
  have hCd : 0 ≤ Cconn * Theta t x :=
    mul_nonneg hCconn (hTheta t ht x)
  have hconn := hdiff t ht x hxB
  have hgradle :
      (S.metric 0).inner x
          (gradientFun (I := I) (S.metric 0) rho x)
          (gradientFun (I := I) (S.metric 0) rho x) ≤ 1 :=
    le_of_eq hgradEq
  have hcore := laplacian_le_of_metric_le_of_hessian_le_of_connectionDifference_le
    (I := I) (S.metric 0) (S.metric t) hU hxU hrhoOn
    (by positivity) hCd hcomp hgradle hhess' hconn
  have hlapeq :
      Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t rho x =
        laplacian (I := I) (leviCivitaConnection (I := I) (S.metric t))
          (S.metric t) rho x := rfl
  rw [hlapeq]
  refine hcore.trans (le_of_eq ?_)
  rw [hdR]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem initialDistanceFlowLaplacianBoundOn_of_solution_nablaRm
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T K Ksec r₁ Cconn : Real} {B : Set M}
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hreg : Set.Ioc 0 T ⊆ D.regular)
    (hcurv : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ B,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K)
    (hr₁ : 0 < r₁) (hCconn : 0 ≤ Cconn)
    (hdiff : InitialConnectionDifferenceBound (I := I) S T B Cconn
      (nablaRmTimeIntegral (I := I) S))
    (p : M) :
    InitialDistanceFlowLaplacianBound (I := I) S T p B r₁ Ksec
      ((Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
        (2 / r₁ + Real.sqrt (-Ksec)))
      ((Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
        Cconn)
      (nablaRmTimeIntegral (I := I) S) :=
  initialDistanceFlowLaplacianBoundOn_of_solution (I := I) S hS hslab hreg
    hcurv hr₁ hCconn
    (fun _ ht y => nablaRmTimeIntegral_nonneg (I := I) S ht.1.le y) hdiff p

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem initialDistanceFlowLaplacianBoundOn_of_solution_of_sectional_nonneg
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T K r₁ Cconn : Real} {B : Set M}
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hreg : Set.Ioc 0 T ⊆ D.regular)
    (hcurv : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ B,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s y ≤ K)
    (hr₁ : 0 < r₁) (hCconn : 0 ≤ Cconn)
    {Theta : Real → M → Real}
    (hTheta : ∀ t ∈ Set.Ioc (0 : Real) T, ∀ y : M, 0 ≤ Theta t y)
    (hdiff : InitialConnectionDifferenceBound (I := I) S T B Cconn Theta)
    (p : M) :
    InitialDistanceFlowLaplacianBound (I := I) S T p B r₁ 0
      (2 * (Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T)
        / r₁)
      ((Module.finrank Real E : Real) *
        Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
        Cconn)
      Theta := by
  have h := initialDistanceFlowLaplacianBoundOn_of_solution (I := I) S hS
    hslab hreg hcurv hr₁ hCconn (Ksec := 0) hTheta hdiff p
  have hconst :
      (Module.finrank Real E : Real) *
          Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T) *
          (2 / r₁ + Real.sqrt (-(0 : Real))) =
        2 * (Module.finrank Real E : Real) *
          Real.exp (2 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K) * T)
          / r₁ := by
    rw [neg_zero, Real.sqrt_zero]
    ring
  rwa [hconst] at h

end DifferentialGeometry.RicciFlow
