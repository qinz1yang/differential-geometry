module

public import DifferentialGeometry.Geometry.Measure.LocalIsometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison.Distance
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private local instance measurableSpaceOpens (U : Opens M) : MeasurableSpace U := borel U
private local instance borelSpaceOpens (U : Opens M) : BorelSpace U := ⟨rfl⟩

theorem ballVolume_restrictOpen_of_closedBall_subset
    (g : SmoothRiemannianMetric I M) (U : Opens M) [SigmaCompactSpace U] (x : U)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : riemannianClosedBallOf g (x : M) R ⊆ U) :
    riemannianVolumeMeasure I U (g.restrictOpen U)
        (riemannianBallOf (g.restrictOpen U) x r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g (x : M) r) := by
  have hcompact : IsCompact (riemannianClosedBallOf g (x : M) R) :=
    (isClosed_riemannianClosedBallOf g (x : M) R).isCompact
  have hcpt : IsCompact (riemannianClosedBallOf
      (localPullMetric g (Subtype.val : U → M) (isLocalDiffeomorph_subtype_val U)) x R) :=
    isCompact_riemannianClosedBallOf_localPullMetric g (Subtype.val : U → M)
      (isLocalDiffeomorph_subtype_val U) Subtype.val_injective x R hcompact
      (fun y hy => ⟨⟨y, hsub hy⟩, rfl⟩)
  have himage := image_riemannianBallOf_localPullMetric g (Subtype.val : U → M)
    (isLocalDiffeomorph_subtype_val U) Subtype.val_injective x hr hrR hcpt
  have hmeas : MeasurableSet (riemannianBallOf (g.restrictOpen U) x r) :=
    (isOpen_lt (continuous_riemannianEDist _ x) continuous_const).measurableSet
  have hvol := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (g.restrictOpen U) g (Subtype.val : U → M) (isLocalDiffeomorph_subtype_val U)
    Subtype.val_injective (fun y v w => by
      simp only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]) hmeas
  simp only [localPullMetric_subtype_val] at himage
  rw [himage] at hvol
  exact hvol

end DifferentialGeometry.Geometry.Metric
