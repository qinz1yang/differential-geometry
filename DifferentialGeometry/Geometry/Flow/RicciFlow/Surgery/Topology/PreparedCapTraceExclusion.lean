import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Schauder.Holder.Composition
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactnessLowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedZeroComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiAE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceSlope
import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformTipCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import DifferentialGeometry.Geometry.Metric.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.SpatialCapFrontier
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
import DifferentialGeometry.Geometry.Neck.ScalarNormalization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteStaticCapInclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricSeam
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedMetricCutCapEvent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCoreHalfSpaceModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapReparametrization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecentPreparedCapProductExclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCompactComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTraceConstruction
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Metric.CompactSourceCurves
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.CurveVariation
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Embedding.Compact
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Topology.Manifold.AffineBallTransport
import DifferentialGeometry.Topology.Manifold.BallChartModelIsotopy
import DifferentialGeometry.Topology.Manifold.BallChartStraightening
import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
import DifferentialGeometry.Topology.Manifold.CollarFamily
import DifferentialGeometry.Topology.Manifold.Interval.TangentLift
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.EndNeckPerturbation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_upper_bound
    (D r eps a₀ B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ ε₀ δ₀ : ℝ, 0 < θ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ c : ℝ, 0 < c → ∃ Qmin R εprod : ℝ,
        0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hQ : 0 < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x v)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : standardCapWindow D,
        ‖u.val‖ ≤ StandardCap.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q → 2 * q₀ < metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        metricDerivNorm n (Diffeomorph.pullbackMetricCross
          ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ₀,ε₀,δ₀,hθ₀,hε₀,hεhalf,hδ₀,hall⟩ :=
    exists_uniform_recent_prepared_cap_product_exclusion_of_scalar_upper_bound.{u, 0, 0, u}
      D r eps a₀ B C ha₀ hB heps hepssmall hr hfit
  let θ := min θ₀ (min (1/(4*B)) (6 * (C : ℝ) * B + 1)⁻¹)
  have hθ : 0 < θ := lt_min hθ₀ (lt_min (by positivity) (by positivity))
  have hθsmall : B * θ ≤ 1/4 := by
    have hh : θ ≤ 1 / (4 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp hh
    nlinarith only [hd]
  have hbudget : 6 * (C : ℝ) * (B * θ) ≤ 1 := by
    have hh : θ ≤ (6 * (C : ℝ) * B + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hb := (le_div_iff₀ (by positivity : 0 < 6 * (C : ℝ) * B + 1)).mp
      (show θ ≤ 1 / (6 * (C : ℝ) * B + 1) by simpa only [one_div] using hh)
    nlinarith only [hb,hθ.le]
  refine ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,?_⟩
  intro c hc
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,hexclude⟩ := hall c hc
  refine ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,?_⟩
  intro H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ hQ hQlower hderiv hfinal hcrossTime fixed Dbig ζ m hmargin
    hm hζ S hcap center precision order d w Jbig hJbig hzero hmark x hscalarLower hscalarUpper hthreshold
    F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  have hQx : 0 < metricScalarAt L.metric x := (mul_pos hc hQ).trans_le hscalarLower
  rcases H.exists_backwardPointTrace_or_recent_presented_cap_of_incoming_slab
      first last hle G L hinit x hq₀ (Q := B * Q) (θ := B * θ)
      (by linarith) hθsmall hbudget (by
        intro j hf hl
        have heq : (B * θ) / (B * Q) = θ / Q := by field_simp
        rw [heq]
        exact hcrossTime j hf hl)
      (by nlinarith only [hscalarUpper,mul_pos hB hQ]) (fun j hf hl => hderiv j hf.le hl) (hfinal x.val)
      (fun j _ _ => (records j).old_eq_retained) S hcap with htrace | ⟨j,hf,hl,A,b,z,hpres,hbirth,hscalar,hqcap,hagepos,hage,_⟩
  · exact htrace
  · obtain ⟨u,hu,hmarku⟩ := hmark j hf hl b z
    have hageQ : Q * (s - H.time j.succ) ≤ θ₀ := by
      have hh := hcrossTime j hf hl
      have ht : s - H.time j.succ < θ / Q := by linarith
      have hm := (lt_div_iff₀ hQ).mp ht
      exact (by nlinarith : Q * (s - H.time j.succ) ≤ θ).trans (min_le_left _ _)
    have hrmark : ‖u.val‖ < r := hu.trans_lt (by linarith [inv_pos.mpr heps])
    let _ : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp [ThreeSpace]⟩
    exact False.elim (hexclude (w j hf hl b) hmargin hm hζ H j.succ last hl s G L hinit
      (Jbig j hf hl b) (hJbig j hf hl b) (S j hf hl b).neck.scale q₀
      (S j hf hl b).neck.scale_pos hq₀ (hzero j hf hl b) parameters records hfixed hlower
      (fun k hk hkl => hδ k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      (fun k hk hkl => hderiv k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      hfinal u x A hrmark (hbirth.trans hmarku.symm) Q hQ hscalarLower hscalarUpper hthreshold hQlower
      (by nlinarith only [hqcap]) hageQ hprod hdim O V Φ hcapture hproduct)

theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_bounds
    (D r eps a₀ c B : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀) (hc : 0 < c) (hB : 0 < B)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hQ : 0 < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x v)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : standardCapWindow D,
        ‖u.val‖ ≤ StandardCap.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), c * Q ≤ metricScalarAt L.metric x →
      metricScalarAt L.metric x ≤ B * Q → 2 * q₀ < metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        metricDerivNorm n (Diffeomorph.pullbackMetricCross
          ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ,ε₀,δ₀,hθ,hε₀,hεhalf,hδ₀,hall⟩ :=
    exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_upper_bound
      D r eps a₀ B C ha₀ hB heps hepssmall hr hfit
  obtain ⟨Qmin,R,εprod,hQmin,hR,hεprod,hεquarter,hcase⟩ := hall c hc
  exact ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,hcase⟩

theorem exists_uniform_backward_trace_of_prepared_caps_and_product_chart
    (D r eps a₀ : ℝ) (C : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ θ Qmin R εprod ε₀ δ₀ : ℝ,
      0 < θ ∧ 0 < Qmin ∧ 0 < R ∧ 0 < εprod ∧ εprod ≤ 1 / 4 ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      ∀ (q₀ Q : ℝ) (hq₀ : 0 < q₀) (hthreshold : 2 * q₀ < Q), Qmin ≤ Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - θ / Q < H.time j.succ) →
      ∀ {fixed : StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ} (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      ∀ (S : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ b : (H.event j).RetainedBoundaryIndex, (H.event j).PresentedStaticCap fixed Dbig m ζ b),
      (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
        ∀ (b : (H.event j).RetainedBoundaryIndex) (z : ThreeBall),
          (S j hf hl b).neck.scale / 2 ≤
            metricScalarAt (S j hf hl b).witness.metric ((S j hf hl b).witness.cap z)) →
      ∀ (center : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → (H.event j).incoming.terminalRegularOpen)
        (precision : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℝ)
        (order : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → ℕ)
        (d : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          normalizedDatum (H.event j).terminal.metric (center j hf hl b)
            (precision j hf hl b) (order j hf hl b))
        (w : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
          ∀ b : (H.event j).RetainedBoundaryIndex,
          StandardCap.CanonicalStaticInsertionWitness (d j hf hl b)
            fixed.collarLength fixed.collar_pos Dbig m ζ)
        (Jbig : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
          (H.event j).RetainedBoundaryIndex → standardCapWindow Dbig → (H.stage j.succ).Carrier),
      (∀ j hf hl b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig j hf hl b)) →
      (∀ j hf hl b x (v z : TangentSpace ThreeModel x),
        (w j hf hl b).windowMetric.inner x v z =
          (S j hf hl b).neck.scale * (H.initialMetric j.succ).inner (Jbig j hf hl b x)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x v)
            (mfderiv ThreeModel ThreeModel (Jbig j hf hl b) x z)) →
      (∀ j hf hl b z, ∃ u : standardCapWindow D,
        ‖u.val‖ ≤ StandardCap.transitionEnd ∧
        Jbig j hf hl b ⟨u.val, by
          have hu := u.property
          change ‖u.val‖ < D + 1 at hu
          change ‖u.val‖ < Dbig + 1
          linarith⟩ = (S j hf hl b).inclusion ((S j hf hl b).witness.cap z)) →
      ∀ (x : G.terminalRegularOpen), Q = metricScalarAt L.metric x →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), ThreeModel⟯ V),
      riemannianBallOf (scaleMetric Q (by linarith) L.metric) x R ⊆ V →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        metricDerivNorm n (Diffeomorph.pullbackMetricCross
          ((scaleMetric Q (by linarith) L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ εprod) →
      Nonempty (BackwardPointTrace H first last hle x.val) := by
  obtain ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,htrace⟩ :=
    exists_uniform_backward_trace_of_prepared_caps_and_product_chart_of_scalar_bounds
      D r eps a₀ 1 1 C ha₀ (by norm_num) (by norm_num) heps hepssmall hr hfit
  refine ⟨θ,Qmin,R,εprod,ε₀,δ₀,hθ,hQmin,hR,hεprod,hεquarter,hε₀,hεhalf,hδ₀,?_⟩
  intro H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ hthreshold hQlower hderiv hfinal hcrossTime fixed Dbig ζ m hmargin
    hm hζ S hcap center precision order d w Jbig hJbig hzero hmark x hQeq
    F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture hproduct
  exact htrace H first last hle s G L hinit parameters records hfixed hlower hδ
    q₀ Q hq₀ (by linarith) hQlower hderiv hfinal hcrossTime hmargin hm hζ S hcap
    center precision order d w Jbig hJbig hzero hmark x
    (by simpa only [one_mul] using hQeq.le) (by simpa only [one_mul] using hQeq.ge)
    (by simpa only [hQeq] using hthreshold) hprod hdim O V Φ hcapture hproduct

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
