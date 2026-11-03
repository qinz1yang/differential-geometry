module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

namespace Geometry

omit [IsManifold I 1 M] in
theorem exists_finite_order_pullback_metric
    (K s r : ℕ) [IsManifold I ((r + 1 : ℕ) : WithTop ℕ∞) M] (hrK : r ≤ K) (hrs : r + 1 ≤ s)
    (g : ContMDiffRiemannianMetric J (K : WithTop ℕ∞) F (TangentSpace J : N → Type _))
    (f : M → N) (hf : ContMDiff I J (s : WithTop ℕ∞) f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    let : IsManifold I 1 M := IsManifold.of_le (n := ((r + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    ∃ h : ContMDiffRiemannianMetric I (r : WithTop ℕ∞)
        E (TangentSpace I : M → Type _),
      ∀ (x : M) (v w : TangentSpace I x),
        h.inner x v w = g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (n := ((r + 1 : ℕ) : WithTop ℕ∞))
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
  exact ⟨Bundle.ContMDiffRiemannianMetric.pullback g f hf himm
      (by exact_mod_cast hrK) (by exact_mod_cast hrs), by
    intro x v w
    rw [Bundle.ContMDiffRiemannianMetric.pullback_inner]⟩

omit [IsManifold I 1 M] in
theorem exists_finite_order_pullback_metric_of_diffeomorph
    (K s r : ℕ) [IsManifold I ((r + 1 : ℕ) : WithTop ℕ∞) M]
    (hrK : r ≤ K) (hrs : r + 1 ≤ s)
    (g : ContMDiffRiemannianMetric J (K : WithTop ℕ∞) F (TangentSpace J : N → Type _))
    (f : Diffeomorph I J M N (s : WithTop ℕ∞)) :
    letI : IsManifold I 1 M := IsManifold.of_le (n := ((r + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    ∃ h : ContMDiffRiemannianMetric I (r : WithTop ℕ∞)
        E (TangentSpace I : M → Type _),
      ∀ (x : M) (v w : TangentSpace I x),
        h.inner x v w = g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  apply exists_finite_order_pullback_metric K s r hrK hrs g f f.contMDiff
  have hs : (s : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt ((Nat.succ_pos r).trans_le hrs)
  intro x
  exact (f.mfderivToContinuousLinearEquiv hs x).injective

end Geometry
end DifferentialGeometry
