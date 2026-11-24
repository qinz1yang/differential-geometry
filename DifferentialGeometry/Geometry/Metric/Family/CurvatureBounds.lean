module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Curvature.Components.Lowering
public import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Sections.Connection
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Trace
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

theorem rm04_compContinuousLinearMap_isAlgCurvForm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    (ι : V x ≃L[ℝ] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (S.base.rm04 t x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
  change IsAlgCurvForm (fun a b c d => S.base.rm04 t x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

end Pullback

section Solution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [BoundarylessManifold I M] [T2Space M]

theorem ric_quad_le_of_solution
    {alpha omega : ℝ} {hαω : alpha < omega}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen alpha omega hαω)}
    {Rm04 : ℝ → Tensor04Section (I := I) (M := M)}
    (hRm : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (Rm04 t))
    {K' : ℝ}
    (hbound : ∀ t : ℝ, ∀ x : M, alpha ≤ t → t < omega →
      normSq0S (I := I) (S.base.metric t) x 4 ((Rm04 t) x) ≤ K') :
    ∀ t ∈ Set.Ico alpha omega, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (I := I) (S.base.metric t) x v v|
        ≤ ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K') * (S.base.metric t).inner x v v := by
  intro t ht x v
  have h := abs_ricci_le_of_normSq_rm_le (I := I) (S.base.metric t) x (Rm04 t) (hRm t ht)
    (hbound t x ht.1 ht.2) v
  rwa [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at h

end Solution

section SolutionQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_quadratic_form_bound_of_solution_curvature_bound
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {t C : Real} (x : M) (v : TangentSpace I x)
    (hcurv :
      normSq0S (I := I) (S.base.metric t) x 4
        (S.base.rm04 t x) ≤ C) :
    |ricciTensor (I := I) (S.base.metric t) x v v| ≤
      (Module.finrank Real E : Real) ^ 2 * Real.sqrt C *
        (S.base.metric t).inner x v v := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  have hric := abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (I := I) (M := M) (g := S.base.metric t) (x := x) v v
  have hvv : 0 ≤ (S.base.metric t).inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg (S.base.metric t) x v
  have hsqrt : Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
      (metricRm04At (I := I) (S.base.metric t) x)) ≤ Real.sqrt C := by
    apply Real.sqrt_le_sqrt
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hcurv
  calc
    |metricRicciAt (I := I) (M := M) (S.base.metric t) x
        (vec2 (I := I) v v)| ≤
        (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            Real.sqrt ((S.base.metric t).inner x v v) *
              Real.sqrt ((S.base.metric t).inner x v v) := hric
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            (Real.sqrt ((S.base.metric t).inner x v v) *
              Real.sqrt ((S.base.metric t).inner x v v)) := by ring
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
            (metricRm04At (I := I) (S.base.metric t) x)) *
            (S.base.metric t).inner x v v := by
      rw [Real.mul_self_sqrt hvv]
    _ ≤ (Module.finrank Real E : Real) ^ 2 * Real.sqrt C *
          (S.base.metric t).inner x v v := by
      apply mul_le_mul_of_nonneg_right _ hvv
      exact mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _)

end SolutionQuadratic

section UnitQuad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem ricci_unit_quad_le_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M) D)
    {t : Real} (x : M) (u : TangentSpace I x)
    (hu : (S.base.metric t).inner x u u = 1) :
    |S.ricciAt t x (vec2 (I := I) u u)|
      ≤ (Module.finrank Real (TangentSpace I x) : Real) ^ 2
          * Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) (S.base.metric t) x
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) (S.base.metric t) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hric : ricciTensorRealizesRm13Trace (I := I) (S.ricci t) (S.base.rm13 t) := by
    have h := (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).ricciRealizes
    change ricciTensorRealizesRm13Trace (I := I)
      (metricRicci (I := I) (M := M) (S.base.metric t))
      (metricRm13 (I := I) (M := M) (S.base.metric t)) at h
    simpa only [SolutionOn.ricci_eq, SolutionFamily.ricci, SolutionFamily.rm13] using h
  have hlower : Rm04LowersRm13At (I := I) (S.base.metric t) x
      (S.base.rm13 t x) (S.base.rm04 t x) := by
    have h := rm04LowersRm13At_of_realizes (I := I) (S.base.metric t)
      (metricCov (I := I) (M := M) (S.base.metric t))
      (metricRm13 (I := I) (M := M) (S.base.metric t))
      (metricRm04 (I := I) (M := M) (S.base.metric t))
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes x
    simpa [SolutionFamily.rm13, SolutionFamily.rm04] using h
  have hbridge : ∀ i j : Fin (Module.finrank Real (TangentSpace I x)),
      (S.ricci t) x (vec2 (I := I) (basis i) (basis j))
        = S.ricciAt t x (vec2 (I := I) (basis i) (basis j)) := by
    intro i j; simp
  have htrace : ∀ i j : Fin (Module.finrank Real (TangentSpace I x)),
      S.ricciAt t x (vec2 (I := I) (basis i) (basis j))
        = ∑ a, S.base.rm04 t x
            (vec4 (I := I) (basis a) (basis i) (basis j) (basis a)) := by
    intro i j
    have h := ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal (I := I)
      (S.base.metric t) basis (S.ricci t) (S.base.rm13 t) (S.base.rm04 t) hric hlower hON i j
    rw [hbridge i j] at h
    exact h
  exact ricci_unitQuad_le_of_trace (I := I) (S.base.metric t) basis hON hinv
    (S.ricciAt t x) (S.base.rm04 t x) htrace u hu

end UnitQuad

section CurvDerivNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sqrt_nablaRicci_le_of_curvDerivNorm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 1 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 3
      (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t)
        (S.ricci t) x))
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * B := by
  have htraceRic : CovariantDerivative.ricciSection (I := I) (M := M)
      (leviCivitaConnection (I := I) (S.base.metric t))
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) (S.base.metric t))
      = metricTraceCovariantFourField (I := I) (M := M) (S.base.metric t)
          (metricRm04 (I := I) (M := M) (S.base.metric t)) := by
    simpa [metricRm04, metricCov] using
      levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) (S.base.metric t)
  have hbase : totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t) (S.ricci t) x
      = iterCov (I := I) (S.base.metric t) 2
          (metricTraceCovariantFourField (I := I) (M := M) (S.base.metric t)
            (metricRm04 (I := I) (M := M) (S.base.metric t))) 1 x := by
    rw [← htraceRic]
    rfl
  have hstep : curvCovDeriv (I := I) (M := M) (S.base.metric t) 1
      = iterCov (I := I) (S.base.metric t) 4
          (metricRm04 (I := I) (M := M) (S.base.metric t)) 1 := by
    rw [curvCovDeriv_succ]
    rw [show curvCovDeriv (I := I) (M := M) (S.base.metric t) 0
        = metricRm04 (I := I) (M := M) (S.base.metric t) from rfl]
    exact curvStep_eq_covStep (I := I) (M := M) (S.base.metric t) 0
      (metricRm04 (I := I) (M := M) (S.base.metric t))
  have hbridge : normSq0S (I := I) (S.base.metric t) x (4 + 1)
      (iterCov (I := I) (S.base.metric t) 4
        (metricRm04 (I := I) (M := M) (S.base.metric t)) 1 x)
      = curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x := by
    rw [show curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x
        = normSq0S (I := I) (S.base.metric t) x (1 + 4)
            (curvCovDeriv (I := I) (M := M) (S.base.metric t) 1 x) from rfl]
    rw [hstep]
  have hiter := iterRic_normSq_le (I := I) (M := M) (S.base.metric t)
    (metricRm04 (I := I) (M := M) (S.base.metric t)) 1 x
  rw [← hbase] at hiter
  rw [hbridge] at hiter
  have hmain : normSq0S (I := I) (S.base.metric t) x 3
      (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t) (S.ricci t) x)
      ≤ (Module.finrank ℝ E : ℝ) ^ 5
          * curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x := by
    simpa only [show ((2 : ℕ) + 1) + 2 = 5 from rfl] using hiter
  calc Real.sqrt (normSq0S (I := I) (S.base.metric t) x 3
        (totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S.base.connection t) (S.ricci t) x))
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5
          * curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x) :=
        Real.sqrt_le_sqrt hmain
    _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5)
          * Real.sqrt (curvDerivNormSq (I := I) (M := M) 1 (S.base.metric t) x) := by
        rw [Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * B :=
        mul_le_mul_of_nonneg_left hjet (Real.sqrt_nonneg _)

theorem sqrt_riemannTensorNormSq_le_of_curvDerivNorm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (B : ℝ)
    (hjet : curvDerivNorm (I := I) (M := M) 0 (S.base.metric t) x ≤ B) :
    Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ B := by
  have h : curvDerivNorm (I := I) (M := M) 0 (S.base.metric t) x
      = Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) := rfl
  rwa [h] at hjet

end CurvDerivNorm

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem twoTensorQuadBound_of_solutions
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : Nat -> DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M) D)
    (K : Set M) (β ψ C : Real)
    (hcurv : forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ K ->
      normSq0S (I := I) ((S i).base.metric t) x 4 ((S i).base.rm04 t x) <= C) :
    DifferentialGeometry.CheegerGromovCompactness.TwoTensorQuadBoundOnWindow (I := I) K β ψ
      (fun i s => (S i).base.metric s) (fun i t x => (S i).ricciAt t x)
      ((Module.finrank Real E : Real) ^ 2 * Real.sqrt C) := by
  refine DifferentialGeometry.CheegerGromovCompactness.twoTensorQuadBound_of_unit_bound K β ψ
    ((Module.finrank Real E : Real) ^ 2 * Real.sqrt C)
    (fun i s => (S i).base.metric s) (fun i t x => (S i).ricciAt t x)
    (by positivity) ?_
  intro i t ht x hx u hu
  calc |(S i).ricciAt t x (vec2 (I := I) u u)|
      ≤ (Module.finrank Real (TangentSpace I x) : Real) ^ 2
          * Real.sqrt (normSq0S (I := I) ((S i).base.metric t) x 4 ((S i).base.rm04 t x)) :=
        ricci_unit_quad_le_of_solution (S i) x u hu
    _ ≤ (Module.finrank Real E : Real) ^ 2 * Real.sqrt C := by
        have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
        rw [hfr]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hcurv i t ht x hx)) (by positivity)

end DifferentialGeometry.CheegerGromovCompactness

end
