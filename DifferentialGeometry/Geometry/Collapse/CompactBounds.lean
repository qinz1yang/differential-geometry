module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeGrowth
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Collapse MeasureTheory DifferentialGeometry.Topology.ThreeManifold
open scoped Bundle ENNReal
namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
@[instance_reducible] private noncomputable def carrierPseudoEMetric (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) : PseudoEMetricSpace W.Carrier :=
  letI : Bundle.RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) :=
    ⟨g.toRiemannianMetric⟩
  letI : (x : W.Carrier) → InnerProductSpace ℝ (TangentSpace W.model x) := fun x =>
    InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : W.Carrier => TangentSpace W.model x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  PseudoEMetricSpace.ofRiemannianMetric W.model W.Carrier

theorem exists_radius_bound_of_volume_lower (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
    (w : ℝ) (hw : 0 < w) :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : W.Carrier) (r : ℝ), 0 < r →
      ENNReal.ofReal (w * r ^ 3) ≤ ballVolume g p r → r ≤ R := by
  let : MeasurableSpace W.Carrier := borel W.Carrier
  have : BorelSpace W.Carrier := ⟨rfl⟩
  let μ := Integral.Measure.riemannianVolumeMeasure W.model W.Carrier g
  have : IsFiniteMeasure μ := Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let hPseudo : PseudoEMetricSpace W.Carrier := carrierPseudoEMetric W g
  have hball (p : W.Carrier) (r : ℝ) : ballVolume g p r =
      μ (Metric.eball p (ENNReal.ofReal r)) := by
    change μ (riemannianBallOf g p r) = μ (Metric.eball p (ENNReal.ofReal r))
    congr 1
    ext y
    rw [riemannianBallOf, Metric.mem_eball, edist_comm]
    rfl
  obtain ⟨R, hR, hbound⟩ := MeasureTheory.exists_radius_bound_of_volume_lower μ hw
  refine ⟨R, hR, ?_⟩
  intro p r hr hvol
  exact hbound p r hr (by simpa only [hball p r] using hvol)

end DifferentialGeometry.Geometry.Collapse
