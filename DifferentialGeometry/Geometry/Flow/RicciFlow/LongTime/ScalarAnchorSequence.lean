import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarLocalization
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarVolume
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleGeneral
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Comparison.AmbientBufferComparison
import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
import DifferentialGeometry.Geometry.Exponential.Flat.TorusTypeApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSuppliesFromAstra
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformCrossing
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEndToEnd
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaRegionalCenter
import DifferentialGeometry.Analysis.Calculus.AdapterTrunc
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceDistortionTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceChainCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceChainBuffers
import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedPositive
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceScalarControlTimeWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedSecondLevel2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingDepthExtension2C
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.SlicePresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BcadSliceComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedSlabVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateSliceAnchorElimination
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LatePinchingClosure
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCanonicalScalarControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GlobalCanonicalScalarControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallCurvatureNormalizedPersistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventSlabCutoffSupplyContradiction
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaDataAlignment
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedBadSequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreDefinition
import DifferentialGeometry.Geometry.Geodesic.ScalarHighTail
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedVolumeBase
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StagePointedCompactness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PointedScalarEscape
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedPrefixSelection
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlicePinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedUniformTraceWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedScalarAnchor
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedScaleComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeScalarEscape
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesAlignment
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Wire
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CkErrCast
import DifferentialGeometry.Geometry.Hyperbolic.ThickPointDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HimproveEvent
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Hreg
import DifferentialGeometry.Geometry.Hyperbolic.IsotopyBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterThinAmbientTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PullbackFlowOnU
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.R3Sqrt
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RicciSurvivor
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBarrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeSmoothingPatch
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncationLevelCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialClosenessTimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryParabolicBallPrefixTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.RegularMinimizerBallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingAncientLimitSpatialAtClosedTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingNeckBandCylinderComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabGradientScalarControlOfPositiveMaximum
import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
import DifferentialGeometry.Geometry.Operator.Laplacian.Barrier
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HalfCollar
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CarrierSurgeryCutSpace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnchoredScalarEscape
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnchoredScalarEscapeWithModelBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformClassYoung
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceSliceTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceSliceTimeWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarHighTailGeodesic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem guard_scaleMetric_congr_NJ_C11SP
    {P : OrientedThreeStage.{u}} (g : P.Metric) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hcd : c = d) :
    scaleMetric c hc g = scaleMetric d hd g := by
  subst d
  rfl

theorem scalar_escape_anchor_subsequence_of_local_curvature_derivative_bounds
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (Rn : ClosedBirthConstants → ℝ) (mn : ClosedBirthConstants → ℕ)
    (hNJ :
      ∃ ε₀ : ClosedBirthConstants → ℝ, (∀ Γf, 0 < ε₀ Γf) ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          TimeDerivativeSupply F q.neckRadius Γf.Ctime →
          pBase.modelAccuracy ≤ ε₀ Γf → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → (Rn Γf ≤ pBase.modelRadius ∧ mn Γf ≤ pBase.modelOrder) →
          CanonicalLateTimeCore F ε C1 C2 Ctime →
        ∀ Afac : ℝ, 1 < Afac →
        ∃ (Haux : ℝ) (hHaux : 4 ≤ Haux),
          ∀ d0 Δ gamma : ℝ, 0 ≤ d0 → 0 < Δ → 0 < gamma → d0 + Δ + gamma ≤ Afac →
          ∀ chi : ℝ, ∀ hchi : 1 ≤ chi,
          ∀ Rad dAnchor : ℝ, 0 ≤ dAnchor →
            dAnchor + Rad / Real.sqrt (chi * Haux) ≤ d0 →
          ∀ idx : ℕ → ℕ,
          let H : ℕ → ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
          ∀ (time : ∀ i, Icc (0 : ℝ) (H i).horizon)
            (p anchor : ∀ i, ((H i).stageAt (time i)).Carrier) (r : ℕ → ℝ),
            (∀ i, 2 * r i ^ 2 < (time i : ℝ)) →
          ∀ hsmall : ∀ i, hasSmallParabolicCurvature (H i) (time i) (p i) (r i),
            (∀ i, ENNReal.ofReal (Afac⁻¹ * r i ^ 3) ≤
              ballVolume ((H i).stageMetric ((H i).activeStage (time i)) (time i)) (p i) (r i)) →
            (∀ i, r i < q.neckRadius (time i)) →
            Tendsto (fun i => (time i : ℝ)) atTop atTop →
          let stage : ℕ → OrientedThreeStage.{u} := fun i => (H i).stageAt (time i)
          let metric : ∀ i, (stage i).Metric :=
            fun i => (H i).stageMetric ((H i).activeStage (time i)) (time i)
          let Qbase : ℕ → ℝ := fun i => chi * (Haux * (r i ^ 2)⁻¹)
          let hQbase : ∀ i, 0 < Qbase i := fun i =>
            mul_pos (zero_lt_one.trans_le hchi)
              (mul_pos (by linarith only [hHaux]) (inv_pos.mpr (sq_pos_of_pos (hsmall i).1)))
          let Xall : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
            { obj := fun i =>
                { M := (stage i).Carrier
                  basepoint := anchor i
                  metric := scaleMetric (Qbase i) (hQbase i) (metric i) } };
            (∀ i, metricScalarAt (metric i) (anchor i) = Qbase i) →
            (∀ i, riemannianEDistOf (metric i) (p i) (anchor i) ≤
              ENNReal.ofReal (dAnchor * r i)) →
          ∀ R Rwide : ℝ, 0 < R → R < Rwide → Rwide ≤ Rad →
          ∀ B : ℝ, (∀ᶠ i in atTop, ∀ z : (stage i).Carrier,
              riemannianEDistOf (Xall.obj i).metric (anchor i) z < ENNReal.ofReal Rwide →
              metricScalarAt (metric i) z / Qbase i ≤ B) →
          ∀ k : ℕ, ∃ J : ℝ, 0 ≤ J ∧
            ∀ᶠ i in atTop, HasLocalCurvDerivBound (Xall.obj i) (Xall.obj i).basepoint R k J) :
    ∃ ε₀ : ClosedBirthConstants → ℝ, (∀ Γf, 0 < ε₀ Γf) ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        TimeDerivativeSupply F q.neckRadius Γf.Ctime →
        pBase.modelAccuracy ≤ ε₀ Γf → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → (Rn Γf ≤ pBase.modelRadius ∧ mn Γf ≤ pBase.modelOrder) →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ A : ℝ, 0 < A → ∃ Hbase : ℝ, 4 ≤ Hbase ∧
      ∀ idx : ℕ → ℕ,
      let H : ℕ → ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
        (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, r i < q.neckRadius (t i)) →
      ∃ N : ℕ,
        let φ : ℕ → ℕ := fun i => i + N
        StrictMono φ ∧ ∃ anchor : ∀ i, ((H (φ i)).stageAt (t (φ i))).Carrier,
        let stage : ℕ → OrientedThreeStage.{u} := fun i => (H (φ i)).stageAt (t (φ i))
        let metric : ∀ i, (stage i).Metric :=
          fun i => (H (φ i)).stageMetric ((H (φ i)).activeStage (t (φ i))) (t (φ i))
        ∃ (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i),
        (∀ i, Q i = Hbase * (r (φ i) ^ 2)⁻¹) ∧
        let Xall : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
          { obj := fun i =>
              { M := (stage i).Carrier
                basepoint := anchor i
                metric := scaleMetric (Q i) (hQ i) (metric i) } };
        (∀ i, metricScalarAt (metric i) (anchor i) = Q i) ∧
        (∀ i, riemannianEDistOf (metric i) (p (φ i)) (anchor i) ≤
          ENNReal.ofReal (A * r (φ i))) ∧
        (∀ i, ∃ (L : ℝ) (γ : ℝ → (stage i).Carrier) (s : ℝ),
          0 ≤ L ∧ L < A * r (φ i) ∧ γ 0 = p (φ i) ∧ γ L = x (φ i) ∧
          ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
          (∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
            riemannianEDistOf (metric i) (γ a) (γ b) = ENNReal.ofReal |a - b|) ∧
          s ∈ Ioo (0 : ℝ) L ∧ γ s = anchor i ∧
          (∀ v ∈ Icc (0 : ℝ) (L - s),
            γ (s + v) ∈ riemannianBallOf (metric i) (p (φ i)) (A * r (φ i)) ∧
              Q i ≤ metricScalarAt (metric i) (γ (s + v)))) ∧
        (∀ i, riemannianEDistOf (Xall.obj i).metric (anchor i) (x (φ i)) <
          ENNReal.ofReal (A * Real.sqrt Hbase)) ∧
        Tendsto (fun i => metricScalarAt (metric i) (x (φ i)) / Q i) atTop atTop ∧
        ∃ rho : ℝ, 0 < rho ∧ rho + 2 ≤ A * Real.sqrt Hbase + 3 ∧
          ∃ ind : ℕ → ℕ, StrictMono ind ∧ ∃ z : ∀ i, (stage (ind i)).Carrier,
          let X := Xall.subseq ind
          ∃ f : ℕ → ℕ, StrictMono f ∧
            ∃ rad : ℕ → ℝ, (∀ n, 0 < rad n ∧ rad n < rho) ∧ Tendsto rad atTop (𝓝 rho) ∧
            ∃ (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
              (maps : PointedRiemannianConvergenceMaps X.connectedComponent Pl f),
              let U := fun i => connectedComponentOpen (I := ThreeModel) (X.obj i).basepoint
              let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
              let maps' := maps.liftTargetOpen U hp
              ∃ M : MetricConvergenceData maps',
                metricScalarAt Pl.metric Pl.basepoint = 1 ∧
                (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData maps' n) ∧
                (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
                (∀ R : ℝ, 0 ≤ R → R < rho →
                  IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
                (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint
                  (rad n) ⊆ maps'.target n) ∧
                (∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop, ∀ y ∈ maps'.source n,
                  ∀ v : TangentSpace ThreeModel y,
                    (1 - eta) * Pl.metric.inner y v v ≤
                      (X.obj (f n)).metric.inner (maps'.map n y)
                        (mfderiv ThreeModel ThreeModel (maps'.map n) y v)
                        (mfderiv ThreeModel ThreeModel (maps'.map n) y v) ∧
                    (X.obj (f n)).metric.inner (maps'.map n y)
                        (mfderiv ThreeModel ThreeModel (maps'.map n) y v)
                        (mfderiv ThreeModel ThreeModel (maps'.map n) y v) ≤
                      (1 + eta) * Pl.metric.inner y v v) ∧
                (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint
                  (z (f n)) ≠ ⊤) ∧
                Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric
                  (X.obj (f n)).basepoint (z (f n))).toReal) atTop (𝓝 rho) ∧
                Tendsto (fun n => metricScalarAt (metric (ind (f n))) (z (f n)) /
                  Q (ind (f n))) atTop atTop := by
  obtain ⟨ε₀, hε₀, hescape⟩ := exists_scalar_escape_of_local_curvature_derivative_bounds P g Rn mn hNJ
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hSUP hacc hrad hord hPB hb A hA
  let Awork : ℝ := 4 * A + 4
  have hAwork : 1 < Awork := by dsimp only [Awork]; linarith only [hA]
  have hAAwork : A ≤ Awork := by dsimp only [Awork]; linarith only [hA]
  obtain ⟨Haux, _m0, Kb, _Tb, hHaux, _hm0, _hKb, _hTb, hrun⟩ :=
    hescape S F q hTower hdiag hSUP hacc hrad hord hPB hb Awork hAwork
  have hHauxPos : 0 < Haux := (by norm_num : (0 : ℝ) < 4).trans_le hHaux
  let chi : ℝ := max 1 (max Kb (4 * max C2 1) / Haux)
  have hchi : 1 ≤ chi := le_max_left _ _
  have hscale : max Kb (4 * max C2 1) ≤ chi * Haux :=
    (div_le_iff₀ hHauxPos).mp (le_max_right _ _)
  let Hbase : ℝ := chi * Haux
  have hHbase : 4 ≤ Hbase := hHaux.trans (by
    dsimp only [Hbase]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hchi hHauxPos.le)
  have hHbasePos : 0 < Hbase := (by norm_num : (0 : ℝ) < 4).trans_le hHbase
  let Rad : ℝ := A * Real.sqrt Hbase + 3
  have hsqrt : 2 ≤ Real.sqrt Hbase := by
    nlinarith only [Real.sq_sqrt hHbasePos.le, Real.sqrt_nonneg Hbase, hHbase]
  have hradDiv : Rad / Real.sqrt Hbase ≤ A + 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hHbasePos)).mpr
    dsimp only [Rad]
    nlinarith only [hsqrt]
  have hfit : A + Rad / Real.sqrt (chi * Haux) ≤ 2 * A + 2 := by
    change A + Rad / Real.sqrt Hbase ≤ 2 * A + 2
    linarith only [hradDiv]
  have hbuffer : (2 * A + 2) + 1 + 1 ≤ Awork := by
    dsimp only [Awork]
    linarith only [hA]
  have hrunFixed := hrun (2 * A + 2) 1 1 (by positivity) zero_lt_one zero_lt_one
    hbuffer chi hchi hscale Rad A hA.le hfit
  refine ⟨Hbase, hHbase, ?_⟩
  intro idx H t p x r htime hsmall hvol hx htlim hbad hnat
  obtain ⟨N, hanchors⟩ := exists_scalar_anchor_sequence H t p x r hA hHbase hsmall hx hbad
  refine ⟨N, ?_⟩
  intro φ
  obtain ⟨hφ, anchor, hanchorR, hanchorDist, hgeom, hnorm, _hratio, hbadQ, hfailure⟩ := hanchors
  refine ⟨hφ, anchor, ?_⟩
  intro stage metric
  let Q : ℕ → ℝ := fun i => chi * (Haux * (r (φ i) ^ 2)⁻¹)
  have hQ (i : ℕ) : 0 < Q i :=
    mul_pos (zero_lt_one.trans_le hchi)
      (mul_pos hHauxPos (inv_pos.mpr (sq_pos_of_pos (hsmall (φ i)).1)))
  have hscaleSeed (i : ℕ) : Q i = Hbase * (r (φ i) ^ 2)⁻¹ :=
    (mul_assoc chi Haux ((r (φ i) ^ 2)⁻¹)).symm
  refine ⟨Q, hQ, hscaleSeed, ?_⟩
  intro Xall
  let Qseed : ℕ → ℝ := fun i => Hbase * (r (φ i) ^ 2)⁻¹
  have hQseed (i : ℕ) : 0 < Qseed i :=
    mul_pos hHbasePos (inv_pos.mpr (sq_pos_of_pos (hsmall (φ i)).1))
  have hmetricSeed (i : ℕ) : scaleMetric (Q i) (hQ i) (metric i) =
      scaleMetric (Qseed i) (hQseed i) (metric i) :=
    guard_scaleMetric_congr_NJ_C11SP (metric i) (hQ i) (hQseed i) (hscaleSeed i)
  have hanchorPrimary (i : ℕ) : metricScalarAt (metric i) (anchor i) = Q i :=
    (hanchorR i).trans (hscaleSeed i).symm
  have hnormPrimary (i : ℕ) :
      riemannianEDistOf (Xall.obj i).metric (anchor i) (x (φ i)) <
        ENNReal.ofReal (A * Real.sqrt Hbase) := by
    change riemannianEDistOf (scaleMetric (Q i) (hQ i) (metric i)) _ _ < _
    exact (hmetricSeed i).symm ▸ hnorm i
  have hbadPrimary : Tendsto (fun i => metricScalarAt (metric i) (x (φ i)) / Q i)
      atTop atTop := by
    have heq : (fun i => metricScalarAt (metric i) (x (φ i)) / Q i) =
        fun i => metricScalarAt (metric i) (x (φ i)) / Qseed i :=
      funext fun i => congrArg (fun q => metricScalarAt (metric i) (x (φ i)) / q)
        (hscaleSeed i)
    exact heq.symm ▸ hbadQ
  refine ⟨hanchorPrimary, hanchorDist, ?_, hnormPrimary, hbadPrimary, ?_⟩
  · intro i
    obtain ⟨L, γ, s, hL, hlen, hstart, hend, hsmooth, _hcomp, hdist, hs, hbase,
      _hlast, hclosed, _hopen, _hdistend, _hshort⟩ := hgeom i
    refine ⟨L, γ, s, hL, hlen, hstart, hend, hsmooth, hdist, hs, hbase, ?_⟩
    intro v hv
    obtain ⟨hfoot, hscalar⟩ := hclosed v hv
    exact ⟨hfoot, (hscaleSeed i).symm ▸ hscalar⟩
  · have hvolWork (i : ℕ) : ENNReal.ofReal (Awork⁻¹ * r i ^ 3) ≤
        ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i) :=
      seed_volume_of_parameter_le (hsmall i) hA hAAwork (hvol i)
    have hfailurePrimary : ∃ R : ℝ, 0 < R ∧ R + 2 ≤ Rad ∧
        ¬ ∃ B : ℝ, ∀ᶠ i in atTop, ∀ z : (stage i).Carrier,
          riemannianEDistOf (Xall.obj i).metric (anchor i) z < ENNReal.ofReal R →
            metricScalarAt (metric i) z / Q i ≤ B := by
      obtain ⟨R, hR, hRad, hfail⟩ := hfailure
      refine ⟨R, hR, hRad, ?_⟩
      rintro ⟨B, hB⟩
      apply hfail
      refine ⟨B, ?_⟩
      filter_upwards [hB] with i hi z hz
      have hzPrimary : riemannianEDistOf (Xall.obj i).metric (anchor i) z <
          ENNReal.ofReal R := by
        change riemannianEDistOf (scaleMetric (Q i) (hQ i) (metric i)) _ _ < _
        exact (hmetricSeed i).symm ▸ hz
      exact hscaleSeed i ▸ hi z hzPrimary
    exact hrunFixed (idx ∘ φ) (fun i => t (φ i)) (fun i => p (φ i)) anchor
      (r ∘ φ) (fun i => htime (φ i)) (fun i => hsmall (φ i))
      (fun i => hvolWork (φ i)) (fun i => hnat (φ i))
      (htlim.comp hφ.tendsto_atTop) hanchorPrimary hanchorDist hfailurePrimary

end DifferentialGeometry.RicciFlow.LongTime
