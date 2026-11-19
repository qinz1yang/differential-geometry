module

public import DifferentialGeometry.Geometry.Operator.Laplacian.MaximumPrinciple

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem mfderiv_eq_zero_of_isLocalMin_of_boundaryless
    {f : M → Real} {x : M} (hmin : IsLocalMin f x) :
    mfderiv I (modelWithCornersSelf Real Real) f x = 0 := by
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  by_cases hf : MDifferentiableAt I (modelWithCornersSelf Real Real) f x
  · exact DifferentialGeometry.Geometry.Operator.mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint hmin hx hf
  · exact mfderiv_zero_of_not_mdifferentiableAt hf

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem mfderiv_eq_of_upper_barriers
    {f F G : M → Real} {x : M}
    (hf : MDifferentiableAt I (modelWithCornersSelf Real Real) f x)
    (hF : MDifferentiableAt I (modelWithCornersSelf Real Real) F x)
    (hG : MDifferentiableAt I (modelWithCornersSelf Real Real) G x)
    (hFup : f ≤ᶠ[nhds x] F) (hGup : f ≤ᶠ[nhds x] G)
    (hFx : F x = f x) (hGx : G x = f x) :
    mfderiv I (modelWithCornersSelf Real Real) F x =
      mfderiv I (modelWithCornersSelf Real Real) G x := by
  have hFmin : IsLocalMin (fun y => F y - f y) x := by
    change ∀ᶠ y in nhds x, F x - f x ≤ F y - f y
    filter_upwards [hFup] with y hy
    rw [hFx, sub_self]
    exact sub_nonneg.mpr hy
  have hGmin : IsLocalMin (fun y => G y - f y) x := by
    change ∀ᶠ y in nhds x, G x - f x ≤ G y - f y
    filter_upwards [hGup] with y hy
    rw [hGx, sub_self]
    exact sub_nonneg.mpr hy
  have hFzero := mfderiv_eq_zero_of_isLocalMin_of_boundaryless (I := I) hFmin
  have hGzero := mfderiv_eq_zero_of_isLocalMin_of_boundaryless (I := I) hGmin
  change mfderiv I (modelWithCornersSelf Real Real) (F - f) x = 0 at hFzero
  change mfderiv I (modelWithCornersSelf Real Real) (G - f) x = 0 at hGzero
  rw [mfderiv_sub hF hf] at hFzero
  rw [mfderiv_sub hG hf] at hGzero
  exact sub_eq_zero.mp hFzero |>.trans (sub_eq_zero.mp hGzero).symm

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem not_mdifferentiableAt_of_upper_barriers
    {f F G : M → Real} {x : M}
    (hF : MDifferentiableAt I (modelWithCornersSelf Real Real) F x)
    (hG : MDifferentiableAt I (modelWithCornersSelf Real Real) G x)
    (hFup : f ≤ᶠ[nhds x] F) (hGup : f ≤ᶠ[nhds x] G)
    (hFx : F x = f x) (hGx : G x = f x)
    (hne : mfderiv I (modelWithCornersSelf Real Real) F x ≠
      mfderiv I (modelWithCornersSelf Real Real) G x) :
    ¬ MDifferentiableAt I (modelWithCornersSelf Real Real) f x := by
  intro hf
  exact hne (mfderiv_eq_of_upper_barriers hf hF hG hFup hGup hFx hGx)

structure IsMinimizingBranch (g : SmoothRiemannianMetric I M) (F : M → Real) (y : M) where
  branch : M → Real
  differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y
  upper : F ≤ᶠ[nhds y] branch
  touch : branch y = F y
  velocity : TangentSpace I y
  mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
    LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)

namespace IsMinimizingBranch

variable {g : SmoothRiemannianMetric I M} {F : M → Real} {y : M}

omit [I.Boundaryless] in
@[simp] theorem branch_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).branch = branch := rfl

omit [I.Boundaryless] in
@[simp] theorem differentiableAt_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).differentiableAt =
      differentiableAt := rfl

omit [I.Boundaryless] in
@[simp] theorem upper_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).upper = upper := rfl

omit [I.Boundaryless] in
@[simp] theorem touch_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).touch = touch := rfl

omit [I.Boundaryless] in
@[simp] theorem velocity_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).velocity = velocity := rfl

omit [I.Boundaryless] in
@[simp] theorem mfderiv_branch_mk {branch : M → Real}
    {differentiableAt : MDifferentiableAt I (modelWithCornersSelf Real Real) branch y}
    {upper : F ≤ᶠ[nhds y] branch} {touch : branch y = F y}
    {velocity : TangentSpace I y}
    {mfderiv_branch : mfderiv I (modelWithCornersSelf Real Real) branch y =
      LinearMap.toContinuousLinearMap (Geometry.Operator.metricFlatMap g y velocity)} :
    (mk branch differentiableAt upper touch velocity mfderiv_branch).mfderiv_branch =
      mfderiv_branch := rfl

end IsMinimizingBranch

def IsMinimizingBranch.endpointVelocity {g : SmoothRiemannianMetric I M}
    {F : M → Real} {y : M} (h : IsMinimizingBranch g F y) : TangentSpace I y :=
  h.velocity

theorem not_differentiableAt_value_of_two_minimizing_branches
    {g : SmoothRiemannianMetric I M} {F : M → Real} {y : M}
    (hZ hW : IsMinimizingBranch g F y)
    (hne : hZ.endpointVelocity ≠ hW.endpointVelocity) :
    ¬ MDifferentiableAt I (modelWithCornersSelf Real Real) F y := by
  refine not_mdifferentiableAt_of_upper_barriers hZ.differentiableAt hW.differentiableAt
    hZ.upper hW.upper hZ.touch hW.touch ?_
  intro heq
  apply hne
  have hflat : Geometry.Operator.metricFlatMap g y hZ.velocity =
      Geometry.Operator.metricFlatMap g y hW.velocity := by
    ext v
    have h := congrArg (fun L : TangentSpace I y →L[Real] Real => L v) heq
    rw [hZ.mfderiv_branch, hW.mfderiv_branch] at h
    change (Geometry.Operator.metricFlatMap g y hZ.velocity) v =
      (Geometry.Operator.metricFlatMap g y hW.velocity) v at h
    exact h
  exact (Geometry.Operator.metricFlatMap g y).injective hflat

end DifferentialGeometry
