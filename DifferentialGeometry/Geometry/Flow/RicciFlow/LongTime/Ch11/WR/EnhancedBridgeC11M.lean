import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CapRecordsCompat_S58
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.EnhancedProfileHypotheses
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.G3bTracedRegion_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HAbs_S105
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HScaleExact_S119
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HScale_S108
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroP5Linked_O13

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

theorem p1_O2_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P1_C11E Hp) : LongTime.P1_O2 Hp := h

theorem p2_O2_of_C11M (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) (h : P2_C11E Hp Ctime) :
    LongTime.P2_O2 Hp Ctime := h

theorem p3_O2_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P3_C11E Hp) : LongTime.P3_O2 Hp := h

theorem p4_O2_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P4_C11E Hp) : LongTime.P4_O2 Hp := h

theorem p5_O13_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P5Linked_C11E Hp) :
    LongTime.P5Linked_O13 Hp := h

theorem p6_S23_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P6_C11E Hp) : LongTime.P6_S23 Hp := h

theorem compat_S58_of_C11M (Hp : AnalyticSurgeryProfile F δ)
    (h : CompatibleUpgradedCapRecords_C11E Hp) : LongTime.CompatibleUpgradedCapRecords_S58 Hp := h

theorem hStrong_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : StrongCanonicalV1_C11F Hp) :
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

theorem hprof_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : hprof_C11E Hp εProf_C11E.{u}) :
    Hp.parameters.modelAccuracy ≤ (LongTime.hscale_of_prof_S119.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius := h

theorem heps_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : P4_C11E Hp) :
    13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) :=
  heps_of_coneEpsilon_C11F h

theorem hRFCa_of_C11M (Hp : AnalyticSurgeryProfile F δ) (h : RFCaFull_C11F Hp) :
    ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      StandardCap.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
      4 ≤ pp.modelOrder →
      ∀ (i : Fin (LongTime.sliceHistoryR_O3 F s).eventCount)
        (R : GeometricCutoffRecord (LongTime.sliceHistoryR_O3 F s).toHistory i pp),
        (∀ b, LongTime.linkedCanonicalWindow_O2 (R.static b)) →
        ∀ y ∈ frontier (range ((LongTime.sliceHistoryR_O3 F s).toHistory.event i).oldOutput),
          ∃ (b : ((LongTime.sliceHistoryR_O3 F s).toHistory.event i).RetainedBoundaryIndex)
            (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
              (R.static b).inclusion ((R.static b).witness.retained c) = y := h

theorem hCapWin_of_C11M (Hp : AnalyticSurgeryProfile F δ) :
    ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (LongTime.sliceHistoryR_O3 F s).eventCount,
          T₀ - θ ≤ (LongTime.sliceHistoryR_O3 F s).time i.succ →
          GeometricCutoffRecord (LongTime.sliceHistoryR_O3 F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (LongTime.sliceHistoryR_O3 F s).eventCount)
        (hj : T₀ - θ ≤ (LongTime.sliceHistoryR_O3 F s).time j.succ)
        (b : ((LongTime.sliceHistoryR_O3 F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z) :=
  capWindowClause_C11F Hp

end DifferentialGeometry.RicciFlow.LongTime
