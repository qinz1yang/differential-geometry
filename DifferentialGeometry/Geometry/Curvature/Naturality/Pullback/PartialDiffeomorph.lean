module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature.Naturality.Pullback


variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

omit [I.Boundaryless] in
private theorem partialDiffeomorph_restriction_metric_eq_pullback
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) :
    g = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (h.restrictOpen ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩)
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact (hmet x v w).trans
    (congrArg₂ (fun v' w' => h.inner (Phi (x : M)) v' w')
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x v)
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x w)).symm

theorem metricScalarAt_eq_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) (x : U) :
    metricScalarAt g x = metricScalarAt h (Phi x) := by
  rw [partialDiffeomorph_restriction_metric_eq_pullback Phi U hU g h hmet,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric, metricScalarAt_localPull,
    ← localPullMetric_subtype_val h ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩,
    metricScalarAt_localPull]
  rfl

omit [I.Boundaryless] in
theorem curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) (x : U) (K : ℝ)
    (hbound : curvatureOperatorLowerBoundAt h (Phi x)
      (metricAlgebraicCurvatureTensorAt h (Phi x)) K) :
    curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x) K := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hrm (a b c d : TangentSpace I x) :
      metricRm04StandardAt g x a b c d =
        metricRm04StandardAt h (Phi x) (mfderiv I I Phi x a)
          (mfderiv I I Phi x b) (mfderiv I I Phi x c) (mfderiv I I Phi x d) := by
    rw [partialDiffeomorph_restriction_metric_eq_pullback Phi U hU g h hmet,
      metricRm04Standard_pullbackCross, metricRm04StandardAt_restrictOpen]
    simp only [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rw [mfderiv_subtype_val (I := I)
      (⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩ : TopologicalSpace.Opens N)]
    rfl
  intro n a v w
  have hb := hbound n a (fun i => mfderiv I I Phi x (v i))
    (fun i => mfderiv I I Phi x (w i))
  change 0 ≤ (∑ i, ∑ j, a i * a j * metricRm04StandardAt g x (v i) (w i) (w j) (v j)) + _
  simp_rw [hrm]
  change 0 ≤ (∑ i, ∑ j, a i * a j * metricRm04StandardAt h (Phi x)
    (mfderiv I I Phi x (v i)) (mfderiv I I Phi x (w i))
    (mfderiv I I Phi x (w j)) (mfderiv I I Phi x (v j))) + _ at hb
  simpa only [algebraicCurvatureIdentityQuadraticEval, hmet] using hb

end DifferentialGeometry.Geometry.Curvature.Naturality.Pullback

open Manifold

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem metricRm04StandardAt_eq_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x.val v w = h.inner (Phi x.val) (mfderiv I J (Phi : M → N) x.val v)
        (mfderiv I J (Phi : M → N) x.val w))
    (x : U) (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x.val a b c d =
      metricRm04StandardAt h (Phi x.val) (mfderiv I J Phi x.val a)
        (mfderiv I J Phi x.val b) (mfderiv I J Phi x.val c)
        (mfderiv I J Phi x.val d) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
  let V : TopologicalSpace.Opens N := ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩
  let Ψ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  have hmetric : g.restrictOpen U = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h.restrictOpen V) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
    exact (hmet y v w).trans
      (congrArg₂ (fun v' w' => h.inner (Phi y.val) v' w')
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y v)
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y w)).symm
  have hr := metricRm04StandardAt_restrictOpen g U x a b c d
  simp only [mfderiv_subtype_val_apply] at hr
  rw [← hr, hmetric, metricRm04Standard_pullbackCross,
    metricRm04StandardAt_restrictOpen]
  simp only [mfderiv_subtype_val_apply]
  change metricRm04StandardAt h (Phi x.val) (mfderiv I J Ψ x a)
    (mfderiv I J Ψ x b) (mfderiv I J Ψ x c) (mfderiv I J Ψ x d) = _
  rw [show mfderiv I J Ψ x a = mfderiv I J Phi x.val a from
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x a,
    show mfderiv I J Ψ x b = mfderiv I J Phi x.val b from
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x b,
    show mfderiv I J Ψ x c = mfderiv I J Phi x.val c from
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x c,
    show mfderiv I J Ψ x d = mfderiv I J Phi x.val d from
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x d]


end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
variable {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricScalarAt_eq_of_isometryOn
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) : metricScalarAt g (e z) = metricScalarAt h z := by
  let U : TopologicalSpace.Opens N := ⟨e.source, e.open_source⟩
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 U := IsManifold.of_le (n := ∞) (by decide)
  let : BoundarylessManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U :=
    DifferentialGeometry.Topology.Manifold.boundarylessManifold_of_forall_isInteriorPoint U
      (fun y _ => BoundarylessManifold.isInteriorPoint (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := y))
  have h1 := Naturality.Pullback.metricScalarAt_eq_of_partialDiffeomorph_restriction
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) e U (fun x hx => hx) (h.restrictOpen U) g
    (fun x v w => (hiso x x.2 v w).symm) ⟨z, hz⟩
  have h2 := DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) h U ⟨z, hz⟩
  exact h1.symm.trans h2

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature.Naturality.Pullback

open DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

theorem sectionalBoundedBelowAt_iff_of_isometricOnOpen (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hS : IsOpen S) (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {x : N} (hx : x ∈ S) {κ : ℝ} :
    SectionalBoundedBelowAt g₁ x κ ↔ SectionalBoundedBelowAt h₁ (Φ x) κ := by
  let S' : TopologicalSpace.Opens N := ⟨S, hS⟩
  have hrm := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction Φ S' hSs g₁ h₁
    (fun y v w => hiso y.val y.property v w) ⟨x, hx⟩
  have hloc : IsLocalDiffeomorphAt I J ∞ Φ x :=
    PartialDiffeomorph.isLocalDiffeomorphAt I J ∞ Φ (x := x) (hSs hx)
  let e := hloc.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J Φ x v := fun _ => rfl
  constructor
  · intro hs a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    simp only [he]
    rw [← hiso x hx v v, ← hiso x hx w w, ← hiso x hx v w, ← hrm v w w v]
    exact hs v w
  · intro hs v w
    rw [hiso x hx v v, hiso x hx w w, hiso x hx v w, hrm v w w v]
    exact hs _ _

end DifferentialGeometry.Geometry.Curvature.Naturality.Pullback
