import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileFull
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapRecordsCompat
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileHypotheses
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HAbs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HScaleExact
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventuallyLinkedCanonicalWindows
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hasLinkedCanonicalWindows_of_linkedWindows (Hp : AnalyticSurgeryProfile F δ) (h : linkedWindows Hp) : LongTime.hasLinkedCanonicalWindows Hp := h

theorem hasUniformScalarTimeDerivativeBound_of_supply (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) (h : profileTimeDerivativeSupply Hp Ctime) :
    LongTime.hasUniformScalarTimeDerivativeBound Hp Ctime := h

theorem allOrderCanonicalCollarWitnesses_of_collarWindowSupply (Hp : AnalyticSurgeryProfile F δ) (h : profileCollarWindowSupply Hp) : LongTime.hasAllOrderCanonicalCollarWitnesses Hp := h

theorem explicitConeToleranceBound_of_coneEpsilonSupply (Hp : AnalyticSurgeryProfile F δ) (h : profileConeEpsilonSupply Hp) : LongTime.hasExplicitConeToleranceBound Hp := h

theorem lateLinkedRecords_of_supply (Hp : AnalyticSurgeryProfile F δ) (h : profileLateLinkedRecordsSupply Hp) :
    LongTime.hasEventuallyLinkedCanonicalWindows Hp := h

theorem hasLateCanonicalNeighbourhoods_of_largerBallSupply (Hp : AnalyticSurgeryProfile F δ) (h : profileLargerBallCanonicalLateSupply Hp) : LongTime.hasLateCanonicalNeighbourhoods Hp := h

theorem compatibleUpgradedCapRecords_of_supply (Hp : AnalyticSurgeryProfile F δ)
    (h : CompatibleUpgradedCapRecords Hp) : LongTime.compatibleUpgradedCapRecords Hp := h

theorem strongCanonicalWitnesses_of_supply (Hp : AnalyticSurgeryProfile F δ) (h : StrongCanonical Hp) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : SolutionOn (I := ThreeModel) (M := U)
              (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
            IsSolutionOn S ∧ S.base.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time) := h

theorem modelConstraints_of_profile (Hp : AnalyticSurgeryProfile F δ) (h : hprof Hp εProf.{u}) :
    Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius := h

theorem epsilonBound_of_coneEpsilonSupply (Hp : AnalyticSurgeryProfile F δ) (h : profileConeEpsilonSupply Hp) :
    13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) :=
  heps_of_coneEpsilon h

theorem frontierCollarClause_of_fullSupply (Hp : AnalyticSurgeryProfile F δ) (h : RFCaFull Hp) :
    ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      StandardCap.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
      4 ≤ pp.modelOrder →
      ∀ (i : Fin (LongTime.sliceHistory F s).eventCount)
        (R : GeometricCutoffRecord (LongTime.sliceHistory F s).toHistory i pp),
        (∀ b, LongTime.linkedCanonicalWindow_O2 (R.static b)) →
        ∀ y ∈ frontier (range ((LongTime.sliceHistory F s).toHistory.event i).oldOutput),
          ∃ (b : ((LongTime.sliceHistory F s).toHistory.event i).RetainedBoundaryIndex)
            (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
              (R.static b).inclusion ((R.static b).witness.retained c) = y := h

theorem capWindowClause_of_profile (Hp : AnalyticSurgeryProfile F δ) :
    ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (LongTime.sliceHistory F s).eventCount,
          T₀ - θ ≤ (LongTime.sliceHistory F s).time i.succ →
          GeometricCutoffRecord (LongTime.sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (LongTime.sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (LongTime.sliceHistory F s).time j.succ)
        (b : ((LongTime.sliceHistory F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z) :=
  capWindowClause Hp

end DifferentialGeometry.RicciFlow.LongTime
