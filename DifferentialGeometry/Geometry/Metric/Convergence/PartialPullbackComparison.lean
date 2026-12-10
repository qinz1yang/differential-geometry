module

public import DifferentialGeometry.Geometry.Metric.Convergence.BackgroundJetComparison
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorCovariantDerivative

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

omit [SigmaCompactSpace P] in
theorem tensor02CovDerivNormWith_le_of_partial_pullback_comparison
    {h : ℝ → SmoothRiemannianMetric J N} {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    (Phi : PartialDiffeomorph J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N P ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ Phi.source)
    {times : Set ℝ} {order : ℕ} {alpha : ℝ}
    (c : Neck.MetricComparisonOn h k Phi U times order alpha)
    (halpha : 0 < alpha) (hsmall : alpha ≤ backgroundJetSmallness E order)
    {s : ℝ} (hs : s ∈ times)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P) (n := ∞) 2)
    (B : TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hB : ∀ y ∈ (U : Set N), ∀ v : Fin 2 → TangentSpace J y,
      B y v = A (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)))
    {a : ℕ} (ha : a ≤ order) {y : N} (hy : y ∈ U) :
    tensor02CovDerivNormWith a B (h s) (h s) y ≤
      backgroundJetConstant E order * ∑ j ∈ Finset.range (a + 1),
        tensor02CovDerivNormWith j A (k s) (k s) (Phi y) := by
  let V : TopologicalSpace.Opens P := ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩
  let psi : Diffeomorph J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U V ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  let href : SmoothRiemannianMetric J U := (h s).restrictOpen U
  let kref : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel V := (k s).restrictOpen V
  let pulled : SmoothRiemannianMetric J U :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross kref psi
  let B' : TensorField.Coordinates.Field.Tensor0SField (I := J) (M := U) (n := ∞) 2 :=
    restrictOpen0S (I := J) 2 (V := U) B
  let A' : TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V) (n := ∞) 2 :=
    restrictOpen0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 2 (V := V) A
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen J U.isOpen)
  have hpull (z : U) (v w : TangentSpace J z) :
      pulled.inner z v w = (k s).inner (Phi z)
        (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi (z : N) v) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi (z : N) w) := by
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    change (k s).inner (Phi z) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel psi z v) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel psi z w) = _
    rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU z v,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU z w]
  have hmetric : metricTensorField (I := J) pulled - metricTensorField (I := J) href =
      restrictOpen0S (I := J) 2 (V := U) (c.jet 0 s) := by
    ext z v
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply,
      metricTensorField_apply]
    rw [hpull]
    change _ = c.jet 0 s (z : N) v
    have hp := c.pullback_eq s (z : N) z.property
      (show Fin 2 → TangentSpace J (z : N) from v)
    have hz := c.jet_zero s (z : N) (show Fin 2 → TangentSpace J (z : N) from v)
    exact (congrArg (fun q => q - (h s).inner (z : N) (v 0) (v 1)) hp.symm).trans hz.symm
  have hequiv : ∀ z ∈ (Set.univ : Set U), ∀ v : TangentSpace J z,
      (1 - alpha) * href.inner z v v ≤ pulled.inner z v v ∧
        pulled.inner z v v ≤ (1 + alpha) * href.inner z v v := by
    intro z _hz v
    rw [hpull]
    have hh := c.equivalence s hs (z : N) z.property (show TangentSpace J (z : N) from v)
    have hp := c.pullback_eq s (z : N) z.property
      (fun _ => (show TangentSpace J (z : N) from v))
    rw [hp] at hh
    exact hh
  have hjets : ∀ j ≤ order, ∀ z ∈ (Set.univ : Set U),
      tensor02CovDerivNormWith j
        (metricTensorField (I := J) pulled - metricTensorField (I := J) href)
        href href z ≤ alpha := by
    intro j hj z _hz
    rw [hmetric]
    rw [Convergence.tensor02CovDerivNormWith_restrictOpen0S U (h s) (h s) (c.jet 0 s) j z]
    exact c.close j 0 (by omega) s hs z z.property
  have hnatural (j : ℕ) (z : U) :
      tensor02CovDerivNormWith j B' pulled pulled z =
        tensor02CovDerivNormWith j A (k s) (k s) (Phi z) := by
    have hcompat : ∀ z : U, ∀ v : Fin 2 → TangentSpace J z,
        B' z v = A' (psi z) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel psi z (v q)) := by
      intro z v
      change B (z : N) v = A (Phi z) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel psi z (v q))
      refine (hB (z : N) z.property (show Fin 2 → TangentSpace J (z : N) from v)).trans ?_
      congr 1
      funext q
      exact (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo
        Phi hU z (v q)).symm
    rw [Convergence.tensor02CovDerivNormWith_pullbackCross kref kref psi B' A' hcompat j z]
    exact Convergence.tensor02CovDerivNormWith_restrictOpen0S V (k s) (k s) A j (psi z)
  have hbound := tensor02CovDerivNormWith_le_of_metric_close order halpha hsmall
    href pulled isOpen_univ hequiv hjets B' a ha (Set.mem_univ (⟨y, hy⟩ : U))
  rw [Convergence.tensor02CovDerivNormWith_restrictOpen0S U (h s) (h s) B a ⟨y, hy⟩] at hbound
  simpa only [hnatural] using hbound

end DifferentialGeometry.Geometry.Metric
