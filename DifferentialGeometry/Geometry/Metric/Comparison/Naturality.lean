module

public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Metric.Pullback.CovariantDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

structure MetricComparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N]
    (h : ℝ → SmoothRiemannianMetric J N) (g : ℝ → SmoothRiemannianMetric I M)
    (F : N → M) (U : Set N) (times : Set ℝ) (order : ℕ) (eps : ℝ) where
  pullback : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2
  pullback_eq : ∀ s, ∀ y ∈ U, ∀ (v : Fin 2 → TangentSpace J y),
    pullback s y v = (g s).inner (F y)
      (mfderiv J I F y (v 0)) (mfderiv J I F y (v 1))
  jet : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2
  jet_zero : ∀ s y v,
    jet 0 s y v = pullback s y v - (h s).inner y (v 0) (v 1)
  jet_succ : ∀ b s, s ∈ times → ∀ y ∈ U, ∀ v,
    jet (b + 1) s y v = derivWithin (fun a => jet b a y v) times s
  equivalence : ∀ s ∈ times, ∀ y ∈ U, ∀ v : TangentSpace J y,
    (1 - eps) * (h s).inner y v v ≤ pullback s y (fun _ => v) ∧
      pullback s y (fun _ => v) ≤ (1 + eps) * (h s).inner y v v
  close : ∀ a b, a + 2 * b ≤ order → ∀ s ∈ times, ∀ y ∈ U,
    tensor02CovDerivNormWith (I := J) a (jet b s) (h s) (h s) y ≤ eps

namespace MetricComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

noncomputable def correction
    (T : N ≃ₘ⟮J, J⟯ N) (h : ℝ → SmoothRiemannianMetric J N) (s : ℝ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2 :=
  Geometry.Metric.Convergence.pullbackTensor02FieldCross T (metricTensorField (I := J) (h s)) -
    metricTensorField (I := J) (h s)

omit [SigmaCompactSpace N] in
theorem correction_apply
    (T : N ≃ₘ⟮J, J⟯ N) (h : ℝ → SmoothRiemannianMetric J N) (s : ℝ)
    (y : N) (v : Fin 2 → TangentSpace J y) :
    correction T h s y v =
      Geometry.Metric.Convergence.pullbackTensor02FieldCross T (metricTensorField (I := J) (h s)) y v -
        metricTensorField (I := J) (h s) y v := rfl

omit [SigmaCompactSpace N] in
theorem correction_eq_zero
    (T : N ≃ₘ⟮J, J⟯ N) (h : ℝ → SmoothRiemannianMetric J N)
    {s : ℝ} (hT : ∀ y : N, ∀ v w : TangentSpace J y,
      (h s).inner (T y) (mfderiv J J T y v) (mfderiv J J T y w) =
        (h s).inner y v w) :
    correction T h s = 0 := by
  refine DFunLike.ext _ _ ?_
  intro y
  refine DFunLike.ext _ _ ?_
  intro v
  rw [correction_apply, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, metricTensorField_apply,
    metricTensorField_apply, hT y (v 0) (v 1), sub_self]
  rfl

omit [SigmaCompactSpace N] in
theorem correction_apply_eq_zero
    (T : N ≃ₘ⟮J, J⟯ N) (h : ℝ → SmoothRiemannianMetric J N)
    {s : ℝ} (hT : ∀ y : N, ∀ v w : TangentSpace J y,
      (h s).inner (T y) (mfderiv J J T y v) (mfderiv J J T y w) =
        (h s).inner y v w)
    (y : N) (v : Fin 2 → TangentSpace J y) :
    correction T h s y v = 0 := by
  rw [correction_apply, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, metricTensorField_apply,
    metricTensorField_apply, hT y (v 0) (v 1), sub_self]

def compModelIsometry
    {h : ℝ → SmoothRiemannianMetric J N} {g : ℝ → SmoothRiemannianMetric I M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparison h g F U times order eps)
    (T : N ≃ₘ⟮J, J⟯ N)
    (hT : ∀ s ∈ times, ∀ y : N, ∀ v w : TangentSpace J y,
      (h s).inner (T y) (mfderiv J J T y v) (mfderiv J J T y w) =
        (h s).inner y v w)
    (hF : ∀ y ∈ T ⁻¹' U, MDifferentiableAt J I F (T y)) :
    MetricComparison h g (fun y => F (T y)) (T ⁻¹' U) times order eps := by
  let PB : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2 :=
    fun s => Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.pullback s)
  let JT : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2 :=
    fun b s => Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s) + correction T h s
  refine
    { pullback := PB
      pullback_eq := ?_
      jet := JT
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ }
  · intro s y hy v
    change Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.pullback s) y v = _
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, C.pullback_eq s (T y) hy
      (fun q => mfderiv J J T y (v q))]
    have hchain : ∀ j : Fin 2,
        mfderiv J I (fun z : N => F (T z)) y (v j) =
          mfderiv J I F (T y) (mfderiv J J T y (v j)) := by
      intro j
      exact mfderiv_comp_apply y (hF y hy) (T.mdifferentiable (by simp) y) (v j)
    rw [hchain 0, hchain 1]
  · intro s y v
    change (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet 0 s) + correction T h s) y v =
      Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.pullback s) y v -
        (h s).inner y (v 0) (v 1)
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
      Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, correction_apply,
      C.jet_zero s (T y) (fun q => mfderiv J J T y (v q)),
      Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, metricTensorField_apply, metricTensorField_apply]
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    ring
  · intro b s hs y hy v
    change (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet (b + 1) s) + correction T h s) y v = _
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
      Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply,
      C.jet_succ b s hs (T y) hy (fun q => mfderiv J J T y (v q)),
      correction_apply_eq_zero T h (hT s hs) y v, add_zero]
    have hcongr : ∀ a ∈ times,
        (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b a) + correction T h a) y v =
          Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b a) y v := by
      intro a ha
      rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
        correction_apply_eq_zero T h (hT a ha) y v, add_zero]
    have hs' : (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s) + correction T h s) y v =
        Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s) y v :=
      hcongr s hs
    refine (derivWithin_congr ?_ ?_).symm
    · intro a ha
      exact hcongr a ha
    · exact hs'
  · intro s hs y hy v
    obtain ⟨h1, h2⟩ := C.equivalence s hs (T y) hy (mfderiv J J T y v)
    rw [hT s hs y v v] at h1 h2
    change (1 - eps) * (h s).inner y v v ≤
        Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.pullback s) y (fun _ => v) ∧
      Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.pullback s) y (fun _ => v) ≤
        (1 + eps) * (h s).inner y v v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    exact ⟨h1, h2⟩
  · intro a b hab s hs y hy
    have hcorr : correction T h s = 0 := correction_eq_zero T h (hT s hs)
    change tensor02CovDerivNormWith a
      (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s) + correction T h s) (h s) (h s) y ≤ eps
    rw [hcorr, add_zero]
    have hδ : ∀ x ∈ (⊤ : Set N), ∀ v : Fin 2 → TangentSpace J x,
        Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s) x v =
          C.jet b s (T x) (fun q => mfderiv J J T x (v q)) := by
      intro x _ v
      rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    have hG : ∀ x ∈ (⊤ : Set N), ∀ v w : TangentSpace J x,
        (h s).inner x v w =
          (h s).inner (T x) (mfderiv J J T x v) (mfderiv J J T x w) := by
      intro x _ v w
      exact (hT s hs x v w).symm
    let Φ : PartialDiffeomorph J J N N ∞ :=
      { toPartialEquiv :=
          { toFun := T
            invFun := T.symm
            source := Set.univ
            target := Set.univ
            map_source' := fun _ _ => Set.mem_univ _
            map_target' := fun _ _ => Set.mem_univ _
            left_inv' := fun x _ => T.symm_apply_apply x
            right_inv' := fun x _ => T.apply_symm_apply x }
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := fun x _ => T.contMDiffWithinAt
        contMDiffOn_invFun := fun x _ => T.symm.contMDiffWithinAt }
    have hΦ : (Φ : N → N) = T := rfl
    have hV : (⊤ : Set N) ⊆ Φ.source := fun _ _ => Set.mem_univ _
    have hnorm := DifferentialGeometry.Geometry.Metric.Pullback.tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph
      (I := J) (Φ := Φ) (V := ⊤) hV
      (h s) (C.jet b s) (Geometry.Metric.Convergence.pullbackTensor02FieldCross T (C.jet b s)) (h s)
      hδ hG a y (Set.mem_univ y)
    rw [hΦ] at hnorm
    rw [hnorm]
    exact C.close a b hab s hs (T y) hy

end MetricComparison

end DifferentialGeometry
