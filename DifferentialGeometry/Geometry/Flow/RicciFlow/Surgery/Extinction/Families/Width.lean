import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ComponentFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ClassWidth
import DifferentialGeometry.Analysis.Calculus.FaceLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.SurgeryWidthEvolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
namespace DifferentialGeometry.RicciFlow.Extinction.Families
open Surgery.Topology CurveShortening
section CanonicalSlab

universe v
variable {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    {D : RealTimeInterval} {a b : ℝ}

end CanonicalSlab

universe u

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem history_component_initial_width (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    Width.componentWidth (H.stage i.castSucc)
        ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) c hSC =
      Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC := by
  rw [H.event_initial]

theorem history_incoming_component_dini (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
      ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
        (Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.base.metric (t + h)) c hSC -
          Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.base.metric t) c hSC) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
            (H.event i).incoming.flow.base c t *
            Width.componentWidth (H.stage i.castSucc)
              ((H.event i).incoming.flow.base.metric t) c hSC + epsilon :=
  (incoming_component_smooth_width (H.event i).incoming c hSC).2.1

theorem rfs_smooth_width (H : ObservedHistory.{u}) :
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      let P := H.stage i.castSucc
      let G := (H.event i).incoming
      ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC)
          (Ico (H.time i.castSucc) (H.time i.succ)) ∧
        (∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
            (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
              Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
              -2 * Real.pi - componentHalfScalar P G.flow.base c t *
                Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ v ∈ Ioo t (H.time i.succ),
          0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
            2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
              Width.componentWidth P (G.flow.base.metric t) c hSC) ∧
    (∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      let P := H.stage (Fin.last H.eventCount)
      let G := H.finalSlab hfinal
      ContinuousOn (fun t => Width.componentWidth P (G.flow.base.metric t) c hSC)
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) ∧
        (∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ H.horizon →
            (Width.componentWidth P (G.flow.base.metric (t + h)) c hSC -
              Width.componentWidth P (G.flow.base.metric t) c hSC) / h ≤
              -2 * Real.pi - componentHalfScalar P G.flow.base c t *
                Width.componentWidth P (G.flow.base.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon, ∀ v ∈ Ioc t H.horizon,
          0 < 2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ∧
            2 * Real.pi * (∫ r in t..v, componentFactor P G.flow.base c t r) ≤
              Width.componentWidth P (G.flow.base.metric t) c hSC) ∧
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      Width.componentWidth (H.stage i.castSucc)
          ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) c hSC =
        Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC) ∧
    ∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      Width.componentWidth (H.stage (Fin.last H.eventCount))
          ((H.finalSlab hfinal).flow.base.metric (H.time (Fin.last H.eventCount))) c hSC =
        Width.componentWidth (H.stage (Fin.last H.eventCount))
          (H.initialMetric (Fin.last H.eventCount)) c hSC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c hSC
    exact incoming_component_smooth_width (H.event i).incoming c hSC
  · intro hfinal c hSC
    exact closed_component_smooth_width (H.finalSlab hfinal) c hSC
  · exact history_component_initial_width H
  · intro hfinal c hSC
    rw [H.final_initial]

end DifferentialGeometry.RicciFlow.Extinction.Families
