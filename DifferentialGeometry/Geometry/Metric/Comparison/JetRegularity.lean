module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contDiffOn_of_derivWithin_tower
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (f : ℕ → ℝ → V)
    (hzero : ContDiffOn ℝ ∞ (f 0) J)
    (hstep : ∀ b s, s ∈ J → f (b + 1) s = derivWithin (f b) J s)
    (q : ℕ) :
    ContDiffOn ℝ ∞ (f q) J := by
  intro s hs
  exact contDiffWithinAt_derivWithin_tower hJ hs (hzero s hs) hstep q

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff

section JetContDiffOn

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M]
  {h : ℝ → SmoothRiemannianMetric J N}
  {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
  {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}

omit [SigmaCompactSpace N] in
theorem MetricComparisonOn.jet_contDiffOn
    (C : MetricComparisonOn h g F U times order eps)
    (hJ : UniqueDiffOn ℝ times) (q : ℕ) (y : N)
    (v : Fin 2 → TangentSpace J y)
    (hzero : ContDiffOn ℝ ∞ (fun s => C.jet 0 s y v) times)
    (hjet : ∀ b s, s ∈ times →
      HasDerivWithinAt (fun r => C.jet b r y v) (C.jet (b + 1) s y v) times s) :
    ContDiffOn ℝ ∞ (fun s => C.jet q s y v) times := by
  apply DifferentialGeometry.Analysis.contDiffOn_of_derivWithin_tower hJ
    (fun b r => C.jet b r y v) hzero
  intro b s hs
  exact ((hjet b s hs).derivWithin (hJ s hs)).symm

end JetContDiffOn

section JetZeroEqMetricDifference

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

omit [T2Space P] [SigmaCompactSpace P] [SigmaCompactSpace N] in
theorem jet_zero_eq_metric_difference
    {h : ℝ → SmoothRiemannianMetric J N}
    {k : ℝ → SmoothRiemannianMetric ThreeSpaceModel P}
    {U : Set N} {times : Set ℝ} {order : ℕ} {alpha : ℝ}
    (Phi : N ≃ₘ⟮J, ThreeSpaceModel⟯ P)
    (c₁ : MetricComparisonOn h k (Phi : N → P) U times order alpha) (s : ℝ) :
    ∀ x ∈ U,
      (Tensor0SBundle.metricTensorField (I := J)
          (DifferentialGeometry.Diffeomorph.pullbackMetricCross (k s) Phi)
        - Tensor0SBundle.metricTensorField (I := J) (h s)) x = c₁.jet 0 s x := by
  intro x hx
  refine Tensor0SBundle.tensor0SSpace_ext (I := J) 2 x (fun v => ?_)
  have hpull := c₁.pullback_eq s x hx v
  have hjet := c₁.jet_zero s x v
  have hcross : (DifferentialGeometry.Diffeomorph.pullbackMetricCross (k s) Phi).inner x
      (v 0) (v 1) = (k s).inner (Phi x) (mfderiv J ThreeSpaceModel Phi x (v 0))
        (mfderiv J ThreeSpaceModel Phi x (v 1)) :=
    DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner (k s) Phi x (v 0) (v 1)
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SBundle.Tensor0SSpace.sub_apply,
    Tensor0SBundle.metricTensorField_apply]
  rw [hjet, hpull, hcross]

end JetZeroEqMetricDifference

end DifferentialGeometry.Geometry.Metric.Comparison
