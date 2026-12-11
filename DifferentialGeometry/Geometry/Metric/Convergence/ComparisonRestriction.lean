module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

def restrictTimes {h : ℝ → SmoothRiemannianMetric J N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M} {U : Set N}
    {times times' : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps)
    (hsub : times' ⊆ times) (huniq : UniqueDiffOn ℝ times')
    (hdiff : ∀ b, ∀ s ∈ times', ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace J y,
      DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s) :
    MetricComparisonOn h g F U times' order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ b s hs y hy v := (C.jet_succ b s (hsub hs) y hy v).trans
    (derivWithin_subset hsub (huniq s hs) (hdiff b s hs y hy v)).symm
  equivalence s hs := C.equivalence s (hsub hs)
  close a b hab s hs := C.close a b hab s (hsub hs)

section

open Filter
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

def restrictTimeSingleton
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) {t : ℝ} (ht : t ∈ times)
    (heps : 0 ≤ eps) : MetricComparisonOn h g F U {t} order eps where
  pullback := C.pullback
  pullback_eq := C.pullback_eq
  jet := fun b s => if b = 0 then C.jet 0 s else 0
  jet_zero := by simpa using C.jet_zero
  jet_succ := by
    intro b s hs y _hy v
    have hst : s = t := hs
    subst s
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    change 0 = derivWithin _ {t} t
    symm
    apply derivWithin_zero_of_not_accPt
    rw [accPt_iff_clusterPt, inf_principal]
    simp [ClusterPt]
  equivalence := by
    intro s hs y hy v
    have hst : s = t := hs
    subst s
    exact C.equivalence t ht y hy v
  close := by
    intro a b hab s hs y hy
    have hst : s = t := hs
    subst s
    split_ifs with hb
    · subst b
      exact C.close a 0 hab t ht y hy
    · have hz : tensor02CovDerivNormWith (I := I) a 0 (h t) (h t) y = 0 := by
        rw [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
        simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
          DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
      exact hz.le.trans heps

def freezeTime
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U times order eps) {t : ℝ} (ht : t ∈ times)
    (heps : 0 ≤ eps) (T : Set ℝ) :
    MetricComparisonOn (fun _ => h t) (fun _ => g t) F U T order eps where
  pullback := fun _ => C.pullback t
  pullback_eq := fun _ => C.pullback_eq t
  jet := fun b _ => if b = 0 then C.jet 0 t else 0
  jet_zero := by
    intro s y v
    exact C.jet_zero t y v
  jet_succ := by
    intro b s _ y _ v
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    simp
  equivalence := fun _ _ => C.equivalence t ht
  close := by
    intro a b hab _ _ y hy
    split_ifs with hb
    · subst b
      exact C.close a 0 hab t ht y hy
    · have hz : tensor02CovDerivNormWith (I := I) a 0 (h t) (h t) y = 0 := by
        rw [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
        simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
          DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
      exact hz.le.trans heps

end

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn

end
