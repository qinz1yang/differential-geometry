module

public import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
public import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometry

public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Bundle
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Topology.Covering.UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem universalCover_deck_isometry_of_liftedMetric
    (g : SmoothRiemannianMetric I M) (a : FundamentalGroup M (default : M)) :
    let ĝ := liftedMetric (I := I) g
    let (x : UniversalCover M) : NormedAddCommGroup (TangentSpace I x) :=
      (ĝ.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
        (ĝ.toRiemannianMetric.continuousAt x) (ĝ.toRiemannianMetric.isVonNBounded x)
    let (x : UniversalCover M) : InnerProductSpace ℝ (TangentSpace I x) :=
      .ofCoreOfTopology (ĝ.toRiemannianMetric.toCore x)
        (ĝ.toRiemannianMetric.continuousAt x) (ĝ.toRiemannianMetric.isVonNBounded x)
    letI : RiemannianBundle (fun (x : UniversalCover M) ↦ TangentSpace I x) :=
      ⟨ĝ.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
      (fun (x : UniversalCover M) ↦ TangentSpace I x) :=
      ⟨ĝ.inner, ĝ.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : RegularSpace (UniversalCover M) := uc_regularSpace I
    letI : PseudoEMetricSpace (UniversalCover M) := PseudoEMetricSpace.ofRiemannianMetric I _
    Isometry (deckDiffeo (I := I) a : UniversalCover M → UniversalCover M) := by
  dsimp
  let ĝ := liftedMetric (I := I) g
  let Φ := deckDiffeo (I := I) a
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ĝ Φ = ĝ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    exact deck_inner (I := I) g a x v w
  intro x y
  have hd := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_edist (I := I) ĝ Φ x y
  rw [hmetric] at hd
  change riemannianEDistOf (I := I) ĝ (Φ x) (Φ y) =
    riemannianEDistOf (I := I) ĝ x y
  exact hd.symm

end DifferentialGeometry.Topology.Covering.UniversalCover
