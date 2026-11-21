module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffGeometryReduction.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCutCapInstance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem retainedBoundary_iff_capRetained (b : E.transition.trace.tubes.Boundary) :
    E.RetainedBoundary b ↔ E.transition.trace.capRetained b :=
  (E.transition.trace.capRetained_iff_coreBoundarySphere_mem_retainedCore b).symm

theorem one_retained_side_iff_cap (α : E.transition.trace.tubes.Index) :
    (E.RetainedBoundary (α, true) ↔ ¬ E.RetainedBoundary (α, false)) ↔
      (E.transition.trace.capRetained (α, true) ↔
        E.transition.trace.capDiscarded (α, false)) := by
  rw [retainedBoundary_iff_capRetained, retainedBoundary_iff_capRetained,
    CutCapTopology.capDiscarded_iff_not_capRetained]

end MetricCutCapEvent

theorem canonicalNominalRadius_pos {ι : Type*} {s : ι → ℝ} (hpos : ∀ a, 0 < s a)
    (h : Nonempty ι) : 0 < canonicalNominalRadius s h :=
  Real.sqrt_pos.2 (inv_pos.2 (hpos _))

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem scale_const_of_scale_eq (α β : (H.event i).transition.trace.tubes.Index) :
    (G.neck α).scale = (G.neck β).scale :=
  scale_const_of_scale_eq_shape G.scale_eq α β

theorem nominalRadius_eq_canonical (α : (H.event i).transition.trace.tubes.Index) :
    G.nominalRadius ⟨α⟩ = canonicalNominalRadius (fun γ => (G.neck γ).scale) ⟨α⟩ :=
  (canonicalNominalRadius_eq_of_scale_eq_shape G.nominal_pos G.scale_eq ⟨α⟩).symm

end GeometricCutoffRecord

theorem tube_eq_of_abs_snd_le_two {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) (z : neckBuffer (G.delta α))
    (hz : |(z.1.2)| ≤ 2) :
    ∃ w : TubeDomain, (H.event i).transition.trace.tubes.tube α w = ((G.neck α).chart z).1 := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  exact ⟨(z.1.1, ⟨z.1.2, hz1, hz2⟩),
    G.tube_eq α (z.1.1, ⟨z.1.2, hz1, hz2⟩) z.2⟩

theorem pairwise_disjoint_chart_range_central {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    {α β : (H.event i).transition.trace.tubes.Index} (h : α ≠ β) :
    Disjoint (Set.range fun z : {z : neckBuffer (G.delta α) | |(z.1.2)| ≤ 2} =>
        (G.neck α).chart z)
      (Set.range fun z : {z : neckBuffer (G.delta β) | |(z.1.2)| ≤ 2} =>
        (G.neck β).chart z) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨z, rfl⟩ := hp
  obtain ⟨z', hz'⟩ := hq
  obtain ⟨w, hw⟩ := tube_eq_of_abs_snd_le_two G α z z.2
  obtain ⟨w', hw'⟩ := tube_eq_of_abs_snd_le_two G β z' z'.2
  refine Set.disjoint_left.mp ((H.event i).transition.trace.tubes.disjoint h) ⟨w, hw⟩ ?_
  exact ⟨w', hw'.trans (congrArg Subtype.val hz')⟩

theorem standardNeckCutCap_one_retained_side :
    (∀ z : Sphere 2, standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∈
        standardNeckCutCap.retainedCore) ↔
      ¬ (∀ z : Sphere 2,
        standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
          standardNeckCutCap.retainedCore) := by
  constructor
  · intro h
    exact absurd (h Topology.SphericalCapping.sphereNorth)
      (standardNeckCutCap_coreBoundarySphere_true_not_mem_retainedCore Topology.SphericalCapping.sphereNorth)
  · intro h
    exact absurd (fun z =>
      standardNeckCutCap_coreBoundarySphere_false_mem_retainedCore z) h

namespace GeometricCutoffGeometryFrontier

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

theorem nonempty_geometricCutoffGeometryFrontier_iff_nonempty_reduction :
    Nonempty (GeometricCutoffGeometryFrontier H i parameters) ↔
      Nonempty (GeometricCutoffFrontierReduction H i parameters) :=
  ⟨fun ⟨F⟩ => ⟨F.toReduction⟩, fun ⟨R⟩ => ⟨ofReduction R⟩⟩

theorem nonempty_geometricCutoffRecord_of_geometryFrontier
    (h : Nonempty (GeometricCutoffGeometryFrontier H i parameters)) :
    Nonempty (GeometricCutoffRecord H i parameters) :=
  h.map fun F => GeometricCutoffRecord.ofFrontier F.toFrontier

end GeometricCutoffGeometryFrontier

end DifferentialGeometry.RicciFlow.Surgery.Topology
