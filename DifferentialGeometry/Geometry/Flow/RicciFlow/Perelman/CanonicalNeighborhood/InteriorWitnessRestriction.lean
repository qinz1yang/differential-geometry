module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessRestriction

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

def WindowedModelWitness.monoOfInteriorRegular
    (hS : IsSolutionOn S D) (hregular : interior D.carrier ⊆ D.regular)
    {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hde : delta ≤ eps) (he : eps < 1) :
    WindowedModelWitness eps kappa S D x t := by
  apply W.monoOfRegular hS hde he
  intro s hs
  apply hregular
  apply interior_mono W.window_mem
  rw [interior_Icc]
  have hl := div_lt_div_of_pos_right hs.1 W.scalar_pos
  have hr := div_neg_of_neg_of_pos hs.2 W.scalar_pos
  constructor
  · simpa only [parabolicTime, modelDepth, div_eq_mul_inv, mul_inv, neg_mul, sub_eq_add_neg]
      using add_lt_add_right hl t
  · change t + s / S.scalar t x < t
    linarith

theorem WindowedModelWitness.mono_strict_of_interior_regular
    (hS : IsSolutionOn S D) (hregular : interior D.carrier ⊆ D.regular)
    {delta eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hde : delta ≤ eps) (he : eps < 1)
    (hstrict : ∀ a b : ℕ, a + 2 * b ≤ modelOrder delta →
      ∀ s ∈ Set.Icc (-modelDepth delta) 0,
        ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
          W.model.basepoint (modelRadius delta),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (W.comparison.jet b s)
            (W.model.S.metric s) (W.model.S.metric s) y < delta) :
    ∀ a b : ℕ, a + 2 * b ≤ modelOrder eps →
      ∀ s ∈ Set.Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
          W.model.basepoint (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a
            ((W.monoOfInteriorRegular hS hregular hde he).comparison.jet b s)
            (W.model.S.metric s) (W.model.S.metric s) y < eps := by
  intro a b hab s hs y hy
  have ht : s ∈ Set.Icc (-modelDepth delta) 0 :=
    ⟨(neg_le_neg (modelDepth_anti W.eps_pos hde)).trans hs.1, hs.2⟩
  have hy' := riemannianClosedBallOf_mono (W.model.S.metric 0) W.model.basepoint
    (modelRadius_anti W.eps_pos hde) hy
  exact (hstrict a b (hab.trans (modelOrder_anti W.eps_pos hde)) s ht y hy').trans_le hde

theorem orientedWitness_mono_of_interior_regular
    (hS : IsSolutionOn S D) (hregular : interior D.carrier ⊆ D.regular)
    (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta ≤ eps) (he : eps < 1)
    {x : M} {t : ℝ} (hw : OrientedWitness S D o delta kappa x t) :
    OrientedWitness S D o eps kappa x t := by
  obtain ⟨W, oN, hO⟩ := hw
  exact ⟨W.monoOfInteriorRegular hS hregular hde he, oN, hO⟩

theorem orientedWitness_mono_closedOpen {a b : ℝ} {hab : a < b}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab)) (o : TangentOrientationSection M)
    {delta eps kappa : ℝ} (hde : delta ≤ eps) (he : eps < 1)
    {x : M} {t : ℝ} (hw : OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) o delta kappa x t) :
    OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) o eps kappa x t := by
  apply orientedWitness_mono_of_interior_regular hS ?_ o hde he hw
  change interior (Set.Ico a b) ⊆ Set.Ioo a b
  rw [interior_Ico]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
