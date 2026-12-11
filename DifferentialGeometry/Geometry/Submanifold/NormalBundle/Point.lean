module

public import DifferentialGeometry.Geometry.Bundle.Point
public import DifferentialGeometry.Geometry.Submanifold.NormalBundle.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.IsRiemannianIsometricImmersion

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {gN : SmoothRiemannianMetric IN N}
  {gM : SmoothRiemannianMetric I M} {iota : N → M}

omit [IsManifold IN ∞ N] in
theorem normalSpaceAt_eq_top_of_subsingleton [Subsingleton N]
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N) :
    Submanifold.normalSpaceAt IN gM iota x = ⊤ := by
  apply normalSpaceAt_eq_top_of_derivative_eq_zero
  have hi : iota = fun _ ↦ iota x :=
    funext fun y ↦ congrArg iota (Subsingleton.elim y x)
  exact (mfderiv_congr hi).trans mfderiv_const

def normalSpaceAtContinuousLinearEquivTangentSpace [Subsingleton N]
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N) :
    Submanifold.normalSpaceAt IN gM iota x ≃L[ℝ] TangentSpace I (iota x) :=
  (ContinuousLinearEquiv.ofEq _ _ (normalSpaceAt_eq_top_of_subsingleton x)).trans
    Submodule.topContEquiv

omit [IsManifold IN ∞ N] in
@[simp]
theorem normalSpaceAtContinuousLinearEquivTangentSpace_apply [Subsingleton N]
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N)
    (v : Submanifold.normalSpaceAt IN gM iota x) :
    normalSpaceAtContinuousLinearEquivTangentSpace x v = (v : TangentSpace I (iota x)) :=
  rfl

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x))]
  [FiberBundle F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]
  [VectorBundle ℝ F (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)]

def normalBundleDiffeomorphTangentSpaceAt [Subsingleton N] (x : N) :
    TotalSpace F (fun y ↦ Submanifold.normalSpaceAt IN gM iota y)
      ≃ₘ⟮IN.prod 𝓘(ℝ, F), 𝓘(ℝ, TangentSpace I (iota x))⟯ TangentSpace I (iota x) :=
  (vectorBundleFiberDiffeomorph (IB := IN) (F := F) x).symm.trans
    (normalSpaceAtContinuousLinearEquivTangentSpace x).toDiffeomorph

omit [IsManifold IN ∞ N] in
@[simp]
theorem normalBundleDiffeomorphTangentSpaceAt_mk [Subsingleton N]
    (x : N) (v : Submanifold.normalSpaceAt IN gM iota x) :
    normalBundleDiffeomorphTangentSpaceAt F x (TotalSpace.mk x v) =
      (v : TangentSpace I (iota x)) := by
  simp [normalBundleDiffeomorphTangentSpaceAt]

omit [IsManifold IN ∞ N] in
theorem normalBundleDiffeomorphTangentSpaceAt_symm_coe [Subsingleton N]
    (x : N) (v : Submanifold.normalSpaceAt IN gM iota x) :
    (normalBundleDiffeomorphTangentSpaceAt F x).symm (v : TangentSpace I (iota x)) =
      TotalSpace.mk x v := by
  apply (normalBundleDiffeomorphTangentSpaceAt F x).injective
  simp

omit [IsManifold IN ∞ N] in
@[simp]
theorem normalBundleDiffeomorphTangentSpaceAt_zeroSection [Subsingleton N] (x : N) :
    normalBundleDiffeomorphTangentSpaceAt F x
      (Bundle.zeroSection F (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x) = 0 :=
  normalBundleDiffeomorphTangentSpaceAt_mk F x 0

omit [IsManifold IN ∞ N] in
@[simp]
theorem normalBundleDiffeomorphTangentSpaceAt_symm_zero [Subsingleton N] (x : N) :
    (normalBundleDiffeomorphTangentSpaceAt F x).symm 0 =
      Bundle.zeroSection F (fun y ↦ Submanifold.normalSpaceAt IN gM iota y) x := by
  apply (normalBundleDiffeomorphTangentSpaceAt F x).injective
  simp

end DifferentialGeometry.Geometry.IsRiemannianIsometricImmersion
