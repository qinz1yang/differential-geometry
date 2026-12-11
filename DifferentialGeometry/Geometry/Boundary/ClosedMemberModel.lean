module

public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel.Defs
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormRestriction
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.Manifold.SmallTransport
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set MeasureTheory DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Integration.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary


universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [instance] ClosedModel.mX ClosedModel.cX ClosedModel.sX ClosedModel.kX

theorem nonempty_closedModel (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (h : ClosedMemberFacts W) :
    Nonempty (ClosedModel W g) := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty h.boundary_empty
  have := h.connected
  let cI : ChartedSpace E3 W.Carrier := interiorChartedSpace W.model ∞
  have sI : IsManifold 𝓘(ℝ, E3) ∞ W.Carrier := interiorIsManifold W.model ∞
  let S : SmallManifoldModel (I := 𝓘(ℝ, E3)) W.Carrier := smallManifoldModel
  let ψ : S.Carrier ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier :=
    S.diffeo.trans (interiorAtlasDiffeomorph W.model ∞).symm
  have kS : CompactSpace S.Carrier := ψ.toHomeomorph.symm.compactSpace
  have cS : ConnectedSpace S.Carrier := (ψ.toHomeomorph.connectedSpace_iff).mpr inferInstance
  let gX : SmoothRiemannianMetric 𝓘(ℝ, E3) S.Carrier := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ
  let mS : MetricSpace S.Carrier := inducedMetricSpace gX
  exact ⟨⟨S.Carrier, ψ, gX, rfl, inducedMetricSpace_hmetric gX⟩⟩

namespace ClosedModel

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  (M : ClosedModel W g)

private local instance measurableMember : MeasurableSpace W.Carrier := borel W.Carrier
private local instance borelMember : BorelSpace W.Carrier := ⟨rfl⟩
private local instance measurableModel : MeasurableSpace M.X := borel M.X
private local instance borelModel : BorelSpace M.X := ⟨rfl⟩

theorem edist_eq (a b : M.X) :
    riemannianEDistOf M.gX a b = riemannianEDistOf g (M.ψ a) (M.ψ b) := by
  rw [M.metric_eq]
  exact riemannianEDistOf_pullbackMetricCross g M.ψ a b

theorem inner_eq (x : M.X) (v w : TangentSpace 𝓘(ℝ, E3) x) :
    M.gX.inner x v w =
      g.inner (M.ψ x) (mfderiv 𝓘(ℝ, E3) W.model M.ψ x v) (mfderiv 𝓘(ℝ, E3) W.model M.ψ x w) := by
  rw [M.metric_eq]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g M.ψ x v w

theorem ball_eq_preimage (p : M.X) (r : ℝ) :
    riemannianBallOf M.gX p r = M.ψ ⁻¹' riemannianBallOf g (M.ψ p) r := by
  ext x
  change riemannianEDistOf M.gX p x < ENNReal.ofReal r ↔
    riemannianEDistOf g (M.ψ p) (M.ψ x) < ENNReal.ofReal r
  rw [M.edist_eq]

theorem ballVolume_eq (p : M.X) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume M.gX p r = DifferentialGeometry.Geometry.Measure.ballVolume g (M.ψ p) r := by
  rw [DifferentialGeometry.Geometry.Measure.ballVolume, M.metric_eq, riemannianVolumeMeasure_pullback_cross]
  rw [Measure.map_apply M.ψ.symm.continuous.measurable]
  · congr 1
    ext x
    change riemannianEDistOf (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g M.ψ) p (M.ψ.symm x) <
        ENNReal.ofReal r ↔ riemannianEDistOf g (M.ψ p) x < ENNReal.ofReal r
    rw [riemannianEDistOf_pullbackMetricCross, M.ψ.apply_symm_apply]
  · exact (isOpen_lt (Distance.continuous_riemannianEDist
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g M.ψ) p) continuous_const).measurableSet

theorem firstVolumeScale_eq (p : M.X) (w : ℝ) :
    Volume.firstVolumeScale M.gX p w = Volume.firstVolumeScale g (M.ψ p) w := by
  unfold Volume.firstVolumeScale
  simp only [M.ballVolume_eq]

theorem curvatureRadius_eq (p : M.X) :
    CurvatureRadius.curvatureRadius M.gX p = CurvatureRadius.curvatureRadius g (M.ψ p) := by
  have hback : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross M.gX M.ψ.symm = g := by
    rw [M.metric_eq, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, Diffeomorph.symm_trans_self,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun hb => ?_
    apply le_iSup_of_le r
    apply le_iSup_of_le hr
    have hbd : ∀ y ∈ riemannianBallOf g (M.ψ p) r,
        SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹) := by
      intro y hy
      have hyS : M.ψ.symm y ∈ riemannianBallOf M.gX p r := by
        rw [M.ball_eq_preimage]
        simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using hy
      have hbS := hb (M.ψ.symm y) hyS
      simpa only [hback, Diffeomorph.apply_symm_apply] using
        Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross M.gX M.ψ.symm y hbS
    exact le_iSup_of_le hbd le_rfl
  · refine iSup_le fun r => iSup_le fun hr => iSup_le fun hb => ?_
    apply le_iSup_of_le r
    apply le_iSup_of_le hr
    have hbd : ∀ y ∈ riemannianBallOf M.gX p r,
        SectionalBoundedBelowAt M.gX y (-(r ^ 2)⁻¹) := by
      intro y hy
      rw [M.metric_eq]
      apply Naturality.Pullback.sectionalBoundedBelowAt_pullbackMetricCross g M.ψ y
      exact hb (M.ψ y) ((M.ball_eq_preimage p r).le hy)
    exact le_iSup_of_le hbd le_rfl

theorem curvatureDerivativeNorm_eq (k : ℕ) (p : M.X) :
    curvatureDerivativeNorm M.gX k p = curvatureDerivativeNorm g k (M.ψ p) :=
  curvatureDerivativeNorm_of_injective_local_isometry M.gX g M.ψ M.ψ.isLocalDiffeomorph
    M.ψ.injective M.inner_eq k p

end ClosedModel

end DifferentialGeometry.Geometry.Boundary
