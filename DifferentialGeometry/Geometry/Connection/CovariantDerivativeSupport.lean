module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

@[expose] public section

open Bundle Filter
open scoped Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem eq_zero_of_eventuallyEq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (nabla : CovariantDerivative I F V) {sigma : Π x, V x} {x : M}
    (h : ∀ᶠ y in 𝓝 x, sigma y = 0) (v : TangentSpace I x) :
    nabla.toFun sigma x v = 0 := by
  classical
  have hzero : MDiffAt (T% (0 : Π y, V y)) x := by
    change MDiffAt (Bundle.zeroSection F V) x
    exact Bundle.mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := F) (E := V) (x := x)
  have hT : (T% sigma) =ᶠ[𝓝 x] (T% (0 : Π y, V y)) := by
    filter_upwards [h] with y hy
    simp [hy]
  have hsigma : MDiffAt (T% sigma) x := hzero.congr_of_eventuallyEq hT
  have hcov :=
    nabla.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (s := Set.univ) hsigma hzero (Filter.univ_mem) h
  have h0 : nabla.toFun (0 : Π y, V y) x = 0 :=
    nabla.isCovariantDerivativeOnUniv.zero (x := x)
  change nabla.toFun sigma x v = (0 : V x)
  rw [hcov, h0]
  simp

end CovariantDerivative
