module

public import DifferentialGeometry.Geometry.Comparison.Distance.Exhaustion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricFirstOrder
public import DifferentialGeometry.Geometry.Operator.MetricComparison
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank Real E)] [CompleteSpace E] [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
private theorem differential_normSq_eq_gradient_sq
    (g : SmoothRiemannianMetric I M) (f : M → Real) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 (differential1FormFun (I := I) f x) =
      g.inner x (gradientFun (I := I) g f x)
        (gradientFun (I := I) g f x) := by
  have hsharp :
      cotangentSharp (I := I) g x (differential1FormFun (I := I) f x) =
        gradientFun (I := I) g f x := by
    apply DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_injective (I := I) g x
    ext v
    change g.inner x
        (cotangentSharp (I := I) g x (differential1FormFun (I := I) f x)) v =
      g.inner x (gradientFun (I := I) g f x) v
    rw [cotangentSharp_inner, cotangentToDual_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g f x v
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_one_eq_cotangent, cotangentInner_eq_sharp,
    hsharp]

omit [NeZero (Module.finrank Real E)]
    [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] in
private theorem support_bounds_of_metric_first_order
    (g0 gt : SmoothRiemannianMetric I M)
    {Lambda C0 C1 : Real}
    (hLambda : 1 ≤ Lambda)
    (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1)
    (hequiv : MetricUniformEquivalentOn (I := I) Set.univ g0 gt Lambda)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gt g0 C1)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U)
    (hx : x ∈ U)
    (hgrad : g0.inner x (gradientFun (I := I) g0 f x)
        (gradientFun (I := I) g0 f x) ≤ C0)
    (hhess : ∀ v : TangentSpace I x,
      hessFun (I := I) g0 f x v v ≤ C0 * g0.inner x v v) :
    Real.sqrt (gt.inner x (gradientFun (I := I) gt f x)
        (gradientFun (I := I) gt f x)) ≤ Real.sqrt (Lambda * C0) ∧
      laplacian (I := I) (leviCivitaConnection (I := I) gt) gt f x ≤
        (Module.finrank Real E : Real) *
          (C0 * Lambda + Real.sqrt C0 *
            ((3 / 2 : Real) * Lambda ^ 3 * C1 * Lambda)) := by
  exact DifferentialGeometry.Geometry.Operator.gradient_sq_le_and_laplacian_le_of_metric_first_order
    (I := I) g0 gt hLambda hC0 hC1 hequiv hjet hU hf hx hgrad hhess

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_proper_exhaustion_with_gradient_laplacian_bound_on_slab
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {alphaMinus alpha b C : Real}
    (hbuffer : alphaMinus < alpha)
    (halphaB : alpha < b)
    (hslab : Set.Icc alphaMinus b ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus b, ∀ x : M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hsec : ∀ x : M, metricRm04At (I := I) (S.metric alpha) x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ∃ h : M → Real, Continuous h ∧ IsProperMap h ∧
      (∀ x, 1 ≤ h x) ∧
      ∃ Ch : Real, 1 ≤ Ch ∧ ∀ t ∈ Set.Icc alpha b, ∀ x : M,
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ hbar : M → Real,
          ContMDiffOn I 𝓘(Real, Real) ∞ hbar U ∧
          hbar x = h x ∧
          (∀ᶠ y in nhds x, h y ≤ hbar y) ∧
          Real.sqrt ((S.metric t).inner x
              (gradientFun (I := I) (S.metric t) hbar x)
              (gradientFun (I := I) (S.metric t) hbar x)) ≤ Ch * h x ∧
          laplacian (I := I) (leviCivitaConnection (I := I) (S.metric t))
              (S.metric t) hbar x ≤ Ch * h x := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hEmpty =>
      let _ : IsEmpty M := hEmpty
      let _ : CompactSpace M := ⟨by
        rw [show (Set.univ : Set M) = ∅ by
          ext x
          exact isEmptyElim x]
        exact isCompact_empty⟩
      refine ⟨fun _ ↦ 1, continuous_const, isProperMap_const 1, ?_, 1, le_rfl, ?_⟩
      · intro x
        exact isEmptyElim x
      · intro t ht x
        exact isEmptyElim x
  | inr hNonempty =>
      let _ : Nonempty M := hNonempty
      let K : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt C
      have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have hric : ∀ t ∈ Set.Icc alphaMinus b, ∀ x : M,
          ∀ v : TangentSpace I x,
            |ricciTensor (I := I) (S.metric t) x v v| ≤
              K * (S.metric t).inner x v v := by
        intro t ht x v
        exact DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound
          (I := I) S x v (hcurv t ht x)
      have hcompleteAlpha :
          RiemannianMetricComplete (I := I) (S.metric alpha) :=
        complete_of_ricBound (I := I) S hS hslab hreg hric hcomplete
          ⟨hbuffer.le, halphaB.le⟩
      obtain ⟨h, hcont, hproper, hh, C0, hC0, hsupport⟩ :=
        DifferentialGeometry.exists_proper_distance_exhaustion_with_hessian_bound
          (I := I) (S.metric alpha) hcompleteAlpha hsec
          (Classical.choice hNonempty)
      obtain ⟨Lambda, C1, hLambda, hC1, hequiv, hjet⟩ :=
        exists_uniform_metric_first_order_bound_on_slab
          (I := I) S hS hbuffer halphaB hslab hreg hcomplete hC hcurv
      let B : Real := (Module.finrank Real E : Real) *
        (C0 * Lambda + Real.sqrt C0 *
          ((3 / 2 : Real) * Lambda ^ 3 * C1 * Lambda))
      let Ch : Real := max 1 (max (Real.sqrt (Lambda * C0)) B)
      have hB0 : 0 ≤ B := by
        dsimp only [B]
        positivity
      have hCh : 1 ≤ Ch := le_max_left _ _
      have hCh0 : 0 ≤ Ch := le_trans zero_le_one hCh
      refine ⟨h, hcont, hproper, hh, Ch, hCh, ?_⟩
      intro t ht x
      obtain ⟨U, hU, hxU, hbar, hbarSmooth, hbarEq, hbarUpper,
          hbarGrad, hbarHess⟩ := hsupport x
      have htransfer := support_bounds_of_metric_first_order
        (I := I) (S.metric alpha) (S.metric t)
        hLambda (le_trans zero_le_one hC0) hC1 (hequiv t ht) (hjet t ht)
        hU hbarSmooth hxU hbarGrad hbarHess
      have hscale : Ch ≤ Ch * h x := by
        calc
          Ch = Ch * 1 := by ring
          _ ≤ Ch * h x := mul_le_mul_of_nonneg_left (hh x) hCh0
      have hgradCh : Real.sqrt (Lambda * C0) ≤ Ch :=
        (le_max_left (Real.sqrt (Lambda * C0)) B).trans
          (le_max_right 1 (max (Real.sqrt (Lambda * C0)) B))
      have hBCh : B ≤ Ch :=
        (le_max_right (Real.sqrt (Lambda * C0)) B).trans
          (le_max_right 1 (max (Real.sqrt (Lambda * C0)) B))
      refine ⟨U, hU, hxU, hbar, hbarSmooth, hbarEq, hbarUpper, ?_, ?_⟩
      · exact (htransfer.1.trans hgradCh).trans hscale
      · exact (htransfer.2.trans hBCh).trans hscale

end DifferentialGeometry.RicciFlow
