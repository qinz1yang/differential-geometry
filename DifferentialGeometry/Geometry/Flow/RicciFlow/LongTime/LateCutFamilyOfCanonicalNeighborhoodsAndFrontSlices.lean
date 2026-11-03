module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InnerParabolicRmBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapKcapMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowCurvatureDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoresBranchPersist
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileK
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HBirthReduce
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HDdPatch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceApproximationFamilyOfUniformThickness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionVolumeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceScalarRatioBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmoothFlowFamilyWithEinsteinDefectFromEarlierTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HLowMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapScaleShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalHyperbolicPresentationFromWeakNoncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalHyperbolicStability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HfamWrap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HnegDefect
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SingleModelPatch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HvolW
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kcore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionFromSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TowerParabolicSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionScaleRelaxation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedHyperbolicOnFixedBalls
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutFamilyOfBufferedCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroPointwiseK
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardParabolicSeedScaledTraceRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickSeedBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionPinchedSeed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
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

local instance LateCutFamilyOfCanonicalNeighborhoodsAndFrontSlices.instSigmaCompactSpaceSubtypeCarrierMemOpensTerminalRegularOpen {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

theorem exists_lateCutFamily_of_canonical_neighborhoods_and_front_slices {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (Hp : AnalyticSurgeryProfile F δ)
    (hP1 : hasLinkedCanonicalWindows Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (hP4 : hasExplicitConeToleranceBound Hp)
    (hP6 : hasLateCanonicalNeighbourhoods Hp) (hP5 : hasEventuallyLinkedCanonicalWindows Hp)
    (hcompat : compatibleUpgradedCapRecords Hp)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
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
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time))
    (hprof : Hp.parameters.modelAccuracy ≤ (hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64))
    (hloc :
      ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPtU Hp (hKcap Hp hdec hP3 hcompat Ctime hP2) A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∃ κ : ℝ, 0 < κ ∧ ∀ lam : ℝ, 1 < lam → ∀ r : ℝ, ρ < r → ∀ᶠ n in atTop,
          ∃ w : (s n).stage.Carrier,
            w ∈ riemannianBallOf (s n).metric (y n)
              (r / Real.sqrt (metricScalarAt (s n).metric (y n))) ∧
            metricScalarAt (s n).metric w = lam * metricScalarAt (s n).metric (y n) ∧
            ∃ hR : (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ < metricScalarAt (s n).metric w,
            ∃ W : SpatialCanonicalWitness (s n).metric Hp.epsilon Hp.C1 Hp.C2 w,
              W.capTubeHasNeckChart Hp.epsilon ∧
              (W.alternative.requiresVolume → ∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
                ENNReal.ofReal (κ * b ^ 3) ≤
                  riemannianVolumeMeasure ThreeModel (s n).stage.Carrier
                    (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric)
                    (riemannianBallOf
                      (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric) w b)) ∧
              ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
                ∃ (U : TopologicalSpace.Opens (s n).stage.Carrier) (hxU : w ∈ U)
                  (S : SolutionOn (I := ThreeModel) (M := U)
                    (RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
                  IsSolutionOn S ∧ S.base.metric (s n).time = (s n).metric.restrictOpen U ∧
                  Nonempty (StrongNeck S Hp.epsilon ⟨w, hxU⟩ (s n).time)) →
      ∃ (κ : ℝ) (σ : ℕ → ℝ), (0 < κ) ∧
      (Tendsto (fun i => σ i *
        Real.sqrt ((sliceSlab F (s i)).flow.scalar (s i).time (y i))) atTop atTop) ∧
      (∀ i (w : ((sliceSlab F (s i)).restrictIncoming le_rfl
          (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen),
        riemannianEDistOf ((sliceSlab F (s i)).endpointTerminalLimitMetric
          ((sliceHistory F (s i)).stage
            (Fin.last (sliceHistory F (s i)).eventCount))).metric
          ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ w <
          ENNReal.ofReal (σ i) →
        ∀ b : ℝ, 0 < b → b ≤ σ i →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure ThreeModel
              ((sliceSlab F (s i)).restrictIncoming le_rfl
                (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen
              ((sliceSlab F (s i)).endpointTerminalLimitMetric
                ((sliceHistory F (s i)).stage
                  (Fin.last (sliceHistory F (s i)).eventCount))).metric
              (riemannianBallOf ((sliceSlab F (s i)).endpointTerminalLimitMetric
                ((sliceHistory F (s i)).stage
                  (Fin.last (sliceHistory F (s i)).eventCount))).metric w b)))
    (hU : ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
      ∃ B c C₀ b₀ T₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ ℓ ∧ 1 ≤ C₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₀ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (x : (N.stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ b₀ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon) (hau : a ≤ u)
        (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x),
        (u : ℝ) - r ^ 2 ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            ∃ A' : BackwardPointTrace N (N.activeStage a) (N.activeStage v)
                (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') →
        (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) →
        ∀ y : (N.stageAt a).Carrier,
        y ∈ riemannianBallOf (N.stageMetric (N.activeStage a) a)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) (r / 2) →
        (∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
          (a' : ℝ) = a - ℓ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r) ∧
            ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
              ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          (∃ K'' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              ∃ A' : BackwardPointTrace N (N.activeStage ae) (N.activeStage v)
                  (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K'') ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2))
    (hFront : ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tf εFr : ℝ), 0 < εFr ∧
      ∀ s : RegularSlice F.observation, Tf ≤ s.time → ∀ T₀ : ℝ, Tf ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εFr → 4 ≤ pp.modelOrder →
        (∀ i hi b, linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ),
        ∀ y ∈ frontier (range ((sliceHistory F s).toHistory.event j).oldOutput),
          ∃ (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : standardCapWindow pp.modelRadius),
            ((records j hj).static b).window x = y ∧ ‖x.val‖ < Dcap - 1 + 1)
    (hCapWin : ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
        (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z))
    (hsurv : ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∀ (θ Dcap C0 : ℝ), 0 < θ → 0 < C0 →
      StandardCap.transitionEnd + 3 < Dcap → ∀ K : ℝ, 0 < K →
      ∃ (bH TH θH εH : ℝ), 0 < bH ∧ 0 < θH ∧ 0 < εH ∧
      ∀ s : RegularSlice F.observation, TH ≤ s.time → ∀ T₀ : ℝ, TH ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εH → 4 ≤ pp.modelOrder →
        (∀ i hi b, linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ bH * Real.sqrt s.time →
        (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
          ρ < Λ * (Hp.records n i).nominalRadius h) →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
        (∀ x ∈ riemannianBallOf s.metric p (2 * ρ), metricScalarAt s.metric x ≤ C0 / ρ ^ 2) →
        ∀ q ∈ riemannianBallOf s.metric p ρ,
          ¬ (∃ (j : Fin (sliceHistory F s).eventCount)
            (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
            (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
            (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
              (Fin.last (sliceHistory F s).eventCount) hl q)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : standardCapWindow pp.modelRadius),
            B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
              ‖x.val‖ < Dcap + 1 ∧
              s.time - (sliceHistory F s).time j.succ ≤
                θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ θ' : ℝ, 0 < θ' → θ' ≤ θH → ∀ τ : ℝ, 0 < τ → 9 * K * τ ≤ 1 →
          ∀ (j : Fin (sliceHistory F s).eventCount)
            (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
            (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
              (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : standardCapWindow pp.modelRadius), ‖x.val‖ < Dcap - 1 + 1 →
            ((records j hj).static b).window x ∈
              riemannianBallOf ((sliceHistory F s).toHistory.event j).outputMetric
                (B.point j.succ le_rfl (Fin.le_last _)) (20 * (θ' * ρ)) →
            metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
              (((records j hj).static b).window x) ≤ 9 * K / (θ' * ρ) ^ 2 →
            s.time - (sliceHistory F s).time j.succ < τ * (θ' * ρ) ^ 2 →
            ∃ yf ∈ riemannianBallOf s.metric p (2 * ρ),
              ∃ A : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) yf,
                A.point j.succ le_rfl (Fin.le_last _) = ((records j hj).static b).window x)
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            ckErr H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hthickWF : ∀ wstar : ℝ, 0 < wstar → ∀ H : FiniteVolumeHyperbolicModel.{u},
      ∃ (ε₀ R₀ T₀ : ℝ) (k₀ : ℕ), 0 < ε₀ ∧ ∃ hT₀ : 0 < T₀,
        ∀ (s : ℝ) (hs : T₀ ≤ s) (q : H.Carrier → (postStage F.observation s).Carrier) (R'' : ℝ),
          R₀ ≤ R'' →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
          (∀ k'' : ℕ, k'' ≤ k₀ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
            metricPullbackError H (postMetric F.observation s) s⁻¹ q k'' p < ε₀) →
          ∀ y ∈ riemannianBallOf H.metric H.basepoint (4 * R''), ∃ r : ℝ, 0 < r ∧
            curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le hT₀ hs))
              (postMetric F.observation s)) (q y) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le hT₀ hs)) (postMetric F.observation s)) (q y) r)
    (holdF : ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (H : FiniteVolumeHyperbolicModel.{u}), ∃ α : Fin old → ℝ → ℝ, (∀ i t, 0 < α i t) ∧
      (∀ i, Filter.Tendsto (α i) Filter.atTop (nhds 0)) ∧
      (∀ i t (hi : sold i ≤ t), ∃ U : TopologicalSpace.Opens (Hold i).Carrier,
        riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t hi) U ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => mold i t hi x) ∧
        ∀ k : ℕ, k ≤ ⌈(α i t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
          metricPullbackError (Hold i) (postMetric F.observation t) t⁻¹ (mold i t hi) k p < α i t) ∧
      ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧ ∃ T : ℝ,
        ∀ (i : Fin old) (t : ℝ) (hi : sold i ≤ t), T ≤ t →
        ∀ (q : H.Carrier → (postStage F.observation t).Carrier) (R'' : ℝ), R ≤ R'' →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        (∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
          metricPullbackError H (postMetric F.observation t) t⁻¹ q k'' p < ε) →
        ∀ z ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint ((α i t)⁻¹ / 2),
          mold i t hi z = q H.basepoint →
        ∃ e : H.Carrier ≃ (Hold i).Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
          ∀ p, localPullInner (Hold i).metric e p = H.metric.inner p)
    (hNewLimF : ∀ wstar : ℝ, 0 < wstar → ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (H : FiniteVolumeHyperbolicModel.{u}), ∀ (ξ : ℝ) (n' : ℕ), 0 < ξ → ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧
      ∀ (t : ℕ → ℝ), Filter.Tendsto t Filter.atTop Filter.atTop →
      ∀ (q : (m : ℕ) → H.Carrier → (postStage F.observation (t m)).Carrier),
      (∀ m, ∃ R'' : ℝ, R ≤ R'' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (q m) (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
        Set.InjOn (q m) (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
        ∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
          metricPullbackError H (postMetric F.observation (t m)) (t m)⁻¹ (q m) k'' p < ε) →
      (∀ (i : Fin old) (ρ : ℝ), ∃ M : ℕ, ∀ m, M ≤ m → ∀ hi : sold i ≤ t m,
        q m H.basepoint ∉ mold i (t m) hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' wstar ∧ PointedSmoothConverges S' H' ∧
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
          S'.point j ∉ sliceCast (S'.slices j) ''
            (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) ∧
        ∃ ψ : (m : ℕ) → H'.Carrier → (postStage F.observation (t (σ m))).Carrier,
          (∀ m, ψ m H'.basepoint = q (σ m) H.basepoint) ∧
          (∀ (δ r : ℝ) (m' : ℕ), 0 < δ → 0 < r → ∃ I : ℕ, ∀ m, I ≤ m →
            ∃ U : TopologicalSpace.Opens H'.Carrier,
              riemannianBallOf H'.metric H'.basepoint r ⊆ U ∧
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ψ m) U ∧
              IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => ψ m x) ∧
              ∀ k : ℕ, k ≤ m' → ∀ p ∈ riemannianBallOf H'.metric H'.basepoint r,
                metricPullbackError H' (postMetric F.observation (t (σ m))) (t (σ m))⁻¹ (ψ m) k p < δ) ∧
          ∃ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
            riemannianClosedBallOf H.metric H.basepoint ξ⁻¹ ⊆ U ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧
            IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) ∧
            ∀ k : ℕ, k ≤ n' + 1 → ∀ p ∈ riemannianClosedBallOf H.metric H.basepoint ξ⁻¹,
              ckErr H H'.metric 1 f k p < ξ / 3)
    (hMGL : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ∀ y ∈ riemannianBallOf H.metric x a, ENNReal.ofReal c ≤ ballVolume H.metric y 2)
    (hdriftG : ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (Rold : Fin old → ℝ),
      ∀ i' : Fin old, ∀ (hs : 0 < sold i') (K : ℕ) (α : ℝ → ℝ)
        (Ω : TopologicalSpace.Opens (ℝ × (Hold i').Carrier)),
      ((∀ t, sold i' ≤ t → 0 < α t) ∧ AntitoneOn α (Ici (sold i')) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : sold i' ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i' t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : sold i' ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => mold i' t ht x)) ∧
      (∀ t, sold i' ≤ t →
        riemannianBallOf (Hold i').metric (Hold i').basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : sold i' ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (Hold i').metric (Hold i').basepoint (2 * (α t)⁻¹),
          metricPullbackError (Hold i') (postMetric F.observation t) t⁻¹ (mold i' t ht) k p < α t) ∧
      (∀ t (_ht : sold i' ≤ t), ∀ x ∈ sourceSlice Ω t,
        Nonempty (PersistentModelPatch F (Hold i') (sold i') α (sourceSlice Ω) (mold i') t x))) →
      ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, ∀ (r t : ℝ) (hri : sold i' ≤ r) (hti : sold i' ≤ t),
        T0 ≤ r → ∀ (hrt : r ≤ t), t ≤ 2 * r →
        ∀ q' ∈ riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i'),
        ∀ (W : Set ℝ) (w : ∀ s : ℝ, s ∈ W → (postStage F.observation s).Carrier) (hW : Icc r t ⊆ W),
        (∀ s ∈ Icc r t, ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (y : (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b) (hrW : (r : ℝ) ∈ W),
            HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
              ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 y)
              (w r hrW)) →
        w t (hW ⟨hrt, le_rfl⟩) = mold i' t hti q' →
        riemannianEDistOf (scaleMetric r⁻¹ (inv_pos.mpr (hs.trans_le hri)) (postMetric F.observation r))
          (mold i' r hri q') (w r (hW ⟨le_rfl, hrt⟩)) < ENNReal.ofReal ε)
    : Nonempty (LateCutFamily F K slices) := by
  classical
  have hscale := (hscale_of_prof.{u}).choose_spec.2 Hp hprof
  have hKL82 := quarter_ball_scalar_and_volume_bound.{u}
  have hG2c := exists_traced_regions_of_seed_and_surgery_scale Hp hdec hP2 hscale (hSeed Hp) hU
  have hbirth := hbirth_of_hsurv Hp Ctime hP2 hsurv
  have hFE := exists_tracedRegion_and_ballVolume_lower_of_core Hp (hFEcore_of_trace Hp hFront (capBirthScaleBound_rescaled Hp hbirth) (hTrace Hp hP2 hCapWin (rm_bound_on_inner_parabolic_ball_of_scalar Hp)))
  have hTS := LongTime.isTracedRegion_of_seed_and_barrier Hp hFront (hshift_of_hbirth Hp hbirth)
  have hZT := isTracedRegion_of_pinched_seed Hp hdec Ctime hP2 hKL82 hFE hTS
  have hG2 := exists_smallParabolicCurvature_ball_of_pinching Hp hdec hKL82 (hpinchS Hp) (exists_uniform_traced_regions_without_scale_constraint Hp hG2c)
  have hKcap := LongTime.hKcap Hp hdec hP3 hcompat Ctime hP2
  have hKL70 := false_of_scalarRatio_tendsto_atTop Hp hKcap Ctime hP2 hP5 heps hloc
  have hcore := exists_metricScalarAt_bound_of_recentred_witness Hp (capPtU Hp hKcap) hStrong hKL70
  have hcap := hcap_U Hp hKcap
  have hKcan := hKcan_of_branchesA Hp (capPtU Hp hKcap) hcore hcap
  have hZ0 := micro_zero_order_doubled Hp (micro_low_scalar_point Hp) hKcan
  have hpt := pointwise_curvature_derivative_bound_of_cap_or_trace Hp hP5 Ctime hP2 hZ0
    (fun Ctime' hP2' => by
      obtain ⟨θ, hθ, h⟩ := pointwise_curvature_derivative_bound_of_capWindow_scalar_bound Hp hdec hP3 hcompat Ctime' hP2'
      refine ⟨θ, hθ, fun Dcap C0 hD hC0 K' => ?_⟩
      obtain ⟨B, T, hBT⟩ := h Dcap C0 hD hC0 K'
      exact ⟨B, T, fun s hs T₀ h1 h2 pp rec h3 h4 h5 h6 h7 h8 y ρ hρ hZ0' hcap k hk =>
        hBT s hs T₀ h1 h2 pp rec ⟨h3, h4, h5, h6, h7, h8⟩ y ρ hρ hZ0' hcap k hk⟩) hZT
  obtain ⟨b, T, A, hb, hphys⟩ :=
    hW1_of_enhanced_K F K δ Hp hdec hP1 Ctime hP2 hP3 hP4
      (macro_whole_ball_of_g2 Hp hdec hG2) (fun _ _ _ => microWholeBallK_of_pointwise Hp hpt K)
  have hW1 := exists_normalized_bound_of_physical F K b T A hb hphys
  have hW2 := w2_of_g2 Hp hdec hG2
  have hextract : ∀ hneg : EventuallyNegativeScalar F, ∀ w : ℝ,
      ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w :=
    fun hneg w => thickSequenceHasHyperbolicSubsequence_of_curvatureBounds Hp hdec hneg
      (seedHyperbolicOnFixedBallsSeq_of_lateCanonicalNeighbourhood_and_tracedRegions Hp hdec hneg hP6 hW2) hW2 K hW1 w
  have hW1' := hW1
  obtain ⟨b1, T1, C1, h1, h2, h3⟩ := hW1'
  obtain ⟨B, ⟨base⟩⟩ := exists_bufferedCores F (K + 4) hHG03
    (fun hn => no_thick_slice_points_of_not_negative Hp K hW1 hn)
    (exists_disjoint_model_family_cover_of_eventuallyNegativeScalar F (K + 4) Hp hdec hHG03
      (fun hneg => exists_single_model_patch_of_eventuallyNegativeScalar F (K + 4)
        (exists_smooth_flow_family_with_einsteinDefect_from_earlier_time Hp hdec hneg (seedHyperbolicOnFixedBallsSeq_of_lateCanonicalNeighbourhood_and_tracedRegions Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩
          (exists_local_hyperbolic_presentation_of_weak_noncollapsing Hp hdec hneg (seedHyperbolicOnFixedBallsSeq_of_lateCanonicalNeighbourhood_and_tracedRegions Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩ hprof) eventually_seed_trace_edist_le_add_drift)
        Hp hscale hdec (LongTime.hneg F)
        (exists_slice_approximation_family_of_uniform_thickness F hHG03 hHG06 hthickWF holdF hNewLimF))
      (fun wstar _hw count model start α Ω map hb Rold H S _hW Φ L hL =>
        hDd_of_patch F wstar 1 count model start map Rold H S Φ
          (fun i' => ⟨K + 4, α i', Ω i', hb.1 i', fun t ht => hb.2.1 i' t ht, hb.2.2.1 i',
            fun ε hε => hb.2.2.2.1 i' ε hε, fun t ht => hb.2.2.2.2.1 i' t ht,
            fun t ht => hb.2.2.2.2.2.1 i' t ht, fun t ht => hb.2.2.2.2.2.2.1 i' t ht,
            fun t ht k hk p hp => hb.2.2.2.2.2.2.2.1 i' t ht k hk p hp,
            fun t ht x hx => hb.2.2.2.2.2.2.2.2 i' t ht x hx⟩)
          (hdriftG count model start map Rold) L hL)
      hextract (exists_uniform_ballVolume_lower_of_hyperbolic_model_embedding F (K + 4))
      (hvolw F (K + 4) Hp (normalizedVolumeBounded Hp) hMGL))
  exact exists_lateCutFamily_of_bufferedCores F K hK δ hadm hdec slices htimes hnonempty B base

end DifferentialGeometry.RicciFlow.LongTime
