module

public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [IsManifold I ∞ M] in
theorem covariantDerivative_tsupport_subset
    (cov : CovariantDerivative I F V) (S : ContMDiffSection I F ∞ V) :
    closure {x : M | cov (fun y => S y) x ≠ 0} ⊆ closure {x : M | S x ≠ 0} := by
  apply (isClosed_closure (s := {x : M | S x ≠ 0})).closure_subset_iff.mpr
  intro x hx
  by_contra hxS
  apply hx
  have hcompl_closure : (closure {y : M | S y ≠ 0})ᶜ ∈ 𝓝 x :=
    (isClosed_closure (s := {y : M | S y ≠ 0})).isOpen_compl.mem_nhds hxS
  have hcompl : {y : M | S y ≠ 0}ᶜ ∈ 𝓝 x :=
    Filter.mem_of_superset hcompl_closure (by
      intro y hy hSy
      exact hy (subset_closure hSy))
  have hzero : ∀ᶠ y in 𝓝 x, S y = (0 : V y) := by
    filter_upwards [hcompl] with y hy
    exact not_not.mp hy
  have hSdiff : MDiffAt (T% fun y : M => S y) x :=
    S.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hzeroDiff : MDiffAt (T% fun y : M => (0 : V y)) x :=
    Bundle.mdifferentiableAt_zeroSection ℝ (fun y : M => V y)
  have hcovEq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (s := Set.univ) hSdiff hzeroDiff (Filter.univ_mem) hzero
  have hzeroCov : cov (fun y : M => (0 : V y)) x = 0 := congrFun cov.zero x
  rwa [hzeroCov] at hcovEq

theorem covariantDerivativeAlong_tsupport_subset
    (cov : CovariantDerivative I F V)
    (Vf : ContMDiffSection I E ∞ (TangentSpace I))
    (S : ContMDiffSection I F ∞ V) :
    closure {x : M | cov (fun y => S y) x (Vf x) ≠ 0} ⊆
      closure {x : M | S x ≠ 0} := by
  refine (closure_mono ?_).trans (covariantDerivative_tsupport_subset cov S)
  intro x hx hzero
  exact hx (by rw [hzero, zero_apply])

theorem covariantDerivativeAlong_hasCompactSupport
    (cov : CovariantDerivative I F V)
    (Vf : ContMDiffSection I E ∞ (TangentSpace I))
    (S : ContMDiffSection I F ∞ V)
    (hS : IsCompact (closure {x : M | S x ≠ 0})) :
    IsCompact (closure {x : M | cov (fun y => S y) x (Vf x) ≠ 0}) :=
  hS.of_isClosed_subset isClosed_closure
    (covariantDerivativeAlong_tsupport_subset cov Vf S)

variable [Module.Finite ℝ E] in
omit [VectorBundle ℝ F V] in
theorem covariantDerivativeAlong_gradient_tsupport_subset
    (cov : CovariantDerivative I F V)
    (S : ContMDiffSection I F ∞ V)
    (g : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; ℝ⟯) :
    closure {x : M | cov (fun y => S y) x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g (ζ : M → ℝ) x) ≠ 0} ⊆
      closure {x : M | (ζ : M → ℝ) x ≠ 0} := by
  apply (isClosed_closure (s := {x : M | (ζ : M → ℝ) x ≠ 0})).closure_subset_iff.mpr
  intro x hx
  by_contra hxζ
  apply hx
  have hgrad_zero : DifferentialGeometry.Geometry.Operator.gradFun (I := I) g
      (ζ : M → ℝ) x = (0 : TangentSpace I x) := by
    apply DifferentialGeometry.Geometry.Operator.gradFun_eq_zero_of_eventuallyEq_zero
    have hcompl_closure : (closure {y : M | (ζ : M → ℝ) y ≠ 0})ᶜ ∈ 𝓝 x :=
      (isClosed_closure (s := {y : M | (ζ : M → ℝ) y ≠ 0})).isOpen_compl.mem_nhds hxζ
    have hcompl : {y : M | (ζ : M → ℝ) y ≠ 0}ᶜ ∈ 𝓝 x :=
      Filter.mem_of_superset hcompl_closure (by
        intro y hy hζ
        exact hy (subset_closure hζ))
    filter_upwards [hcompl] with y hy
    exact not_not.mp hy
  rw [hgrad_zero, map_zero]

end DifferentialGeometry.Geometry.Connection
