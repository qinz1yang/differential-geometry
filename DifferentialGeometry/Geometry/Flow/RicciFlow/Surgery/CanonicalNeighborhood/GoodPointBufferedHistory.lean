module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.ThreeManifold.EventData

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_good_point_buffered_bounds_for_incoming_slabs
    {kappa alpha theta : ℝ} (ha : 0 < alpha)
    (haSmall : alpha < 1 / 44) (htheta : 0 < theta) :
    ∃ Lmin Lmax : ℝ, 0 < Lmin ∧ Lmin < Lmax ∧ ∀ H : ℝ, 0 < H →
      ∃ epsStar C : ℝ, 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
        ∀ {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
          (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.Carrier) (x : P.Carrier) (t : ℝ),
          Perelman.CanonicalNeighborhood.OrientedWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) o epsStar kappa x t →
          Nonempty (Perelman.CanonicalNeighborhood.BufferedCanonical G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) alpha C H x t) ∧
          ∀ a b : Topology.ThreeManifold.MinimizingArm (G.flow.metric t) x, ∀ s v : ℝ,
            s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
            Real.sqrt (G.flow.scalar t x) * s ∈ Set.Icc Lmin Lmax →
            Real.sqrt (G.flow.scalar t x) * v ∈ Set.Icc Lmin Lmax →
            theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
              DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
            ∃ (neck : Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Set.Icc s a.length,
                a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Set.Icc v b.length,
                b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric t) y z ≤ C / Real.sqrt (G.flow.scalar t x)) := by
  obtain ⟨Lmin, Lmax, hLmin, hLmax, hmain⟩ :=
    Perelman.CanonicalNeighborhood.good_point_buffered_canonical ha haSmall htheta
  refine ⟨Lmin, Lmax, hLmin, hLmax, ?_⟩
  intro H hH
  obtain ⟨epsStar, C, heps, hepsAlpha, hC, hbody⟩ := hmain H hH
  refine ⟨epsStar, C, heps, hepsAlpha, hC, ?_⟩
  intro P a s G o x t hw
  have hreg : Ioo (t - (epsStar * G.flow.scalar t x)⁻¹) t ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
    simpa only [Analysis.TimeInterval.RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
      interior_mono hw.choose.window_mem
  exact hbody P.Carrier _ G.flow o x t G.equation hreg hw

end DifferentialGeometry.RicciFlow.Surgery.CanonicalNeighborhood
