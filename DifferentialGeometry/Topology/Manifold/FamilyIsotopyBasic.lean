module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Topology.Manifold.InverseFunction
public import DifferentialGeometry.Topology.Manifold.Isotopy.GraphMap

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Filter
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isInvertible_of_injective {A : (ℝ × E) →L[ℝ] (ℝ × E)} (h : Function.Injective A) :
    A.IsInvertible := by
  have hs : Function.Surjective A := LinearMap.injective_iff_surjective.mp h
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [IsManifold I ∞ M] in
theorem mfderiv_slice {F : ℝ × N → M} {t : ℝ} {x : N}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I F (t, x)) :
    mfderiv I I (fun y => F (t, y)) x =
      (mfderiv (𝓘(ℝ, ℝ).prod I) I F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : (fun y => F (t, y)) = F ∘ (fun y : N => (t, y)) := rfl
  have hmd : MDifferentiableAt I (𝓘(ℝ, ℝ).prod I) (fun y : N => (t, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  rw [h1, mfderiv_comp x hF hmd, mfderiv_prod_right]
  rfl

theorem isLocalDiffeomorphAt_graphMap {F : ℝ × N → M} {J : Set ℝ} {U : Set N}
    (hJ : IsOpen J) (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    {p : ℝ × N} (hp : p ∈ J ×ˢ U) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F) p :=
  DifferentialGeometry.Topology.Manifold.Isotopy.isLocalDiffeomorphAt_graphMap hJ hU hF himm hp
end DifferentialGeometry.RicciFlow.LongTime
