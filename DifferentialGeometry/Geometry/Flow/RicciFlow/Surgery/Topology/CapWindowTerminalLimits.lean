module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedTerminalCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryTerminalVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ParabolicTerminalBallFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PreparedCapBallCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindow.UniformBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTraceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialCapScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.MinimizingSegment
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

noncomputable section
open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.endpoint_scalar_eq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (A : P.ClosedSlab a s)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    metricScalarAt (A.endpointTerminalLimitMetric P).metric x = A.flow.scalar s x.val :=
  RicciRestriction.metricScalarAt_restrictOpen _ _ _


private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_eventually_backward_window_on_bounded_scalar_ball_of_growing_preparation :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (R Amax : ℝ), 0 < R → 1 ≤ Amax →
    ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i) j (parameters i)),
      (∀ i j, j.succ ≤ last i → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ last i → ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ last i → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, ((H i).stage (last i)).Carrier,
      Tendsto (fun i => (A i).flow.scalar (time i) (x i)) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      (∀ᶠ i in atTop, ∀ y, y ∈ riemannianClosedBallOf ((A i).flow.metric (time i)) (x i)
          (R / Real.sqrt ((A i).flow.scalar (time i) (x i))) →
        (A i).flow.scalar (time i) y ≤ 2 * Amax * (A i).flow.scalar (time i) (x i)) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i), v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i) * Real.sqrt ((A i).flow.scalar (time i) (x i)) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i) v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i) v)|) ∨
        C * (A i).flow.scalar (time i) (x i) ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i)) (Iic (time i)) (time i)|) →
      ∃ θ : ℝ, 0 < θ ∧ 6 * C * (Amax * θ) ≤ 1 ∧ ∀ᶠ i in atTop,
        ∃ (first : Fin ((H i).eventCount + 1)) (hle : first ≤ last i),
          (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i) ∧
          ∀ y ∈ riemannianClosedBallOf ((A i).flow.metric (time i)) (x i)
            (R / Real.sqrt ((A i).flow.scalar (time i) (x i))),
            Nonempty (BackwardPointTrace (H i) first (last i) hle y) := by
  obtain ⟨C, hC, hbase⟩ := EventData.ObservedHistory.exists_eventually_backward_window_on_bounded_scalar_ball_at_scalar_derivative_contact
  refine ⟨C, hC, ?_⟩
  intro R Amax hR hAmax eps heps hepssmall
  let rcap := DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 2 +
    2 * (2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (R + 1) * Real.sqrt (8 * Amax))
  let D := 64 * (rcap + eps⁻¹) + 1
  have hrcap : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < rcap := by
    dsimp [rcap]
    nlinarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos, Real.sqrt_nonneg (8 * Amax), mul_nonneg (by linarith : 0 ≤ R + 1) (Real.sqrt_nonneg (8 * Amax))]
  have hfit : 64 * (rcap + eps⁻¹) < D := by dsimp [D]; linarith
  have hcapture : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (R + 1) * Real.sqrt (8 * Amax) < rcap / 2 := by
    dsimp [rcap]
    nlinarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
  obtain ⟨δ₀, hδ₀, htrace⟩ := hbase R Amax hR hAmax 4 le_rfl D rcap eps
    heps hepssmall hrcap hfit hcapture
  intro H last time A hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hupper hfail
  have hevent := (hmargin.eventually_ge_atTop (D + 1)).and ((hδ δ₀ hδ₀).and hupper)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  let f : ℕ → ℕ := fun i => i + M
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat M
  have hgood (i : ℕ) := hM (f i) (by dsimp [f]; omega)
  obtain ⟨θ, hθ, hbudget, htraces⟩ := htrace
    (fun i => H (f i)) (fun i => last (f i)) (fun i => time (f i))
    (fun i => A (f i)) (fun i => hinit (f i)) (fun i => parameters (f i))
    (fun i => records (f i)) (fun i => hcanonical (f i)) (fun i => (hgood i).1)
    (fun i => hm (f i)) (herrorlim.comp hf) (fun i => hcap (f i))
    q₀ a₀ a hq₀ ha₀ ha (fun i => htime (f i)) (fun i => hfixed (f i))
    (fun i => hlower (f i)) (fun i => (hgood i).2.1) (fun i => hderiv (f i))
    (fun i => hfinal (f i)) (fun i => x (f i)) (hhigh.comp hf)
    (fun i => hgradient (f i)) (fun i => (hgood i).2.2) (fun i => hfail (f i))
  refine ⟨θ, hθ, hbudget, ?_⟩
  have hmapped : ∀ᶠ i in Filter.map f atTop,
      ∃ (first : Fin ((H i).eventCount + 1)) (hle : first ≤ last i),
        (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i) ∧
        ∀ y ∈ riemannianClosedBallOf ((A i).flow.metric (time i)) (x i)
          (R / Real.sqrt ((A i).flow.scalar (time i) (x i))),
          Nonempty (BackwardPointTrace (H i) first (last i) hle y) := htraces
  simpa only [f, map_add_atTop_eq_nat] using hmapped


private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_buffered_backward_traces_of_scalar_derivative_contacts :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
      let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i));
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i) j (parameters i)),
      (∀ i j, j.succ ≤ last i → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ last i → ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ last i → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, (G i).terminalRegularOpen,
      Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      ∀ hQ : ∀ i, 0 < (A i).flow.scalar (time i) (x i).val,
      ∀ rho : ℝ, 0 < rho →
      (∀ R : ℝ, 0 < R → R < rho → ∃ B : ℝ,
        ∀ᶠ i in atTop, ∀ y : (G i).terminalRegularOpen,
          y ∈ riemannianClosedBallOf
            (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) R →
          metricScalarAt (L i).metric y ≤ B * (A i).flow.scalar (time i) (x i).val) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i).val, v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i).val * Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i).val v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i).val v)|) ∨
        C * (A i).flow.scalar (time i) (x i).val ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i).val) (Iic (time i)) (time i)|) →
      ∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
        0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * C * (Amax * θ) ≤ 1 ∧
        ∀ᶠ i in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r)) ∧
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r),
            metricScalarAt (L i).metric y ≤ 2 * (Amax * (A i).flow.scalar (time i) (x i).val)) ∧
          ∃ (first : Fin ((H i).eventCount + 1)) (hle : first ≤ last i),
            (∀ y ∈ riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r),
              Nonempty (BackwardPointTrace (H i) first (last i) hle y.val)) ∧
            (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val := by
  obtain ⟨C, hC, hbase⟩ := EventData.ObservedHistory.exists_eventually_backward_window_on_bounded_scalar_ball_of_growing_preparation
  refine ⟨C, hC, ?_⟩
  intro eps heps hepssmall H last time A G L hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ rho hrho hupper hfail R hR hRrho
  let r := (rho - R) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hRrho)
  have hRr : R + r < rho := by dsimp [r]; linarith only [hRrho]
  obtain ⟨B, hB⟩ := hupper (R + r) (by positivity) hRr
  let Amax := max 1 B
  have hAmax : 1 ≤ Amax := le_max_left _ _
  have hscalar (i : ℕ) (y : (G i).terminalRegularOpen) :
      metricScalarAt (L i).metric y = (A i).flow.scalar (time i) y.val := by
    change metricScalarAt (((A i).flow.metric (time i)).restrictOpen (G i).terminalRegularOpen) y = _
    rw [RicciRestriction.metricScalarAt_restrictOpen]
    rfl
  have hbound : ∀ᶠ i in atTop, ∀ y,
      y ∈ riemannianClosedBallOf ((A i).flow.metric (time i)) (x i).val
        ((R + r) / Real.sqrt ((A i).flow.scalar (time i) (x i).val)) →
      (A i).flow.scalar (time i) y ≤ 2 * Amax * (A i).flow.scalar (time i) (x i).val := by
    filter_upwards [hB] with i hi y hy
    let y' : (G i).terminalRegularOpen := ⟨y, by
      change y ∈ (G i).terminalRegularRegion
      rw [(A i).terminalRegularRegion_eq_univ ((H i).stage (last i))]
      trivial⟩
    have hy' := ((A i).mem_scaled_endpoint_closedBall_iff _ (hQ i) (x i) y' (R + r)).mpr hy
    have hb := hi y' hy'
    rw [hscalar] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by
      have hbA : B ≤ Amax := le_max_right _ _
      linarith) (hQ i).le)
  obtain ⟨θ, hθ, hbudget, htraces⟩ := hbase (R + r) Amax (by positivity) hAmax eps heps hepssmall
    H last time A hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal (fun i => (x i).val)
    hhigh hgradient hbound hfail
  refine ⟨r, Amax, θ, hr, hRr, hAmax, hθ, hbudget, ?_⟩
  filter_upwards [htraces, hB] with i hi hbi
  have _hcompact : CompactSpace (G i).terminalRegularOpen := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (G i).terminalRegularRegion
    rw [(A i).terminalRegularRegion_eq_univ ((H i).stage (last i))]
    exact isCompact_univ
  refine ⟨(Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact, ?_, ?_⟩
  · intro y hy
    have hb := hbi y hy
    have hcoef : B ≤ 2 * Amax := by have := le_max_right (1 : ℝ) B; dsimp [Amax] at *; linarith
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef (hQ i).le])
  · obtain ⟨first, hle, hstart, ht⟩ := hi
    refine ⟨first, hle, ?_, hstart⟩
    intro y hy
    exact ht y.val (((A i).mem_scaled_endpoint_closedBall_iff _ (hQ i) (x i) y (R + r)).mp hy)


private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_scalar_escape_radius_with_buffered_backward_traces_of_contacts :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
      let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i));
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i) j (parameters i)),
      (∀ i j, j.succ ≤ last i → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ last i → ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ last i → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, (G i).terminalRegularOpen,
      Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      ∀ hQ : ∀ i, 0 < (A i).flow.scalar (time i) (x i).val,
      (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (time i),
        q₀ < (G i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
            C * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
              Real.sqrt (((G i).flow.metric t).inner y v v)) →
      (∀ i, q₀ ≤ (A i).flow.scalar (time i) (x i).val) →
      (∃ R : ℝ, 0 < R ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
        ∀ y : (G i).terminalRegularOpen,
          riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric)
            (x i) y < ENNReal.ofReal R →
          metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i).val, v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i).val * Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i).val v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i).val v)|) ∨
        C * (A i).flow.scalar (time i) (x i).val ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i).val) (Iic (time i)) (time i)|) →
      ∃ (rho : ℝ), 0 < rho ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
        (∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
          0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * C * (Amax * θ) ≤ 1 ∧
          ∀ᶠ i in atTop,
            IsCompact (riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r)) ∧
            (∀ y ∈ riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r),
              metricScalarAt (L i).metric y ≤ 2 * (Amax * (A i).flow.scalar (time i) (x i).val)) ∧
            ∃ (first : Fin ((H i).eventCount + 1)) (hle : first ≤ last i),
              (∀ y ∈ riemannianClosedBallOf
                (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQ i) (L i).metric) (x i) (R + r),
                Nonempty (BackwardPointTrace (H i) first (last i) hle y.val)) ∧
              (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val) ∧
        ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
          (∀ i, riemannianEDistOf
            (scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) (hQ (ind i)) (L (ind i)).metric)
              (x (ind i)) (z i) ≠ ⊤) ∧
          Tendsto (fun i => (riemannianEDistOf
            (scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) (hQ (ind i)) (L (ind i)).metric)
              (x (ind i)) (z i)).toReal) atTop (𝓝 rho) ∧
          Tendsto (fun i => metricScalarAt (L (ind i)).metric (z i) /
            (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) atTop atTop := by
  obtain ⟨C, hC, hbuffer⟩ := EventData.ObservedHistory.exists_buffered_backward_traces_of_scalar_derivative_contacts
  refine ⟨C, hC, ?_⟩
  intro eps heps hepssmall H last time A G L hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ hinterior hqQ hfailure hfail
  have hscalar (i : ℕ) (y : (G i).terminalRegularOpen) :
      metricScalarAt (L i).metric y = (A i).flow.scalar (time i) y.val := by
    change metricScalarAt (((A i).flow.metric (time i)).restrictOpen (G i).terminalRegularOpen) y = _
    rw [RicciRestriction.metricScalarAt_restrictOpen]
    rfl
  obtain ⟨rho, ind, hrho, hind, hinner, z, hfinite, hdist, hscalarEscape⟩ :=
    exists_terminal_scalar_escape_radius_of_derivative_bounds
      (fun i => (H i).stage (last i)) (fun i => (H i).time (last i)) time G L x
      (fun i => (A i).flow.scalar (time i) (x i).val) hQ C (fun _ => q₀) hqQ
      hinterior (fun _ => C) hfinal (fun i => (hscalar i (x i)).le) hfailure
  refine ⟨rho, hrho, ind, hind, ?_, z, hfinite, hdist, hscalarEscape⟩
  apply hbuffer eps heps hepssmall H last time A hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ rho hrho ?_ hfail
  intro R hR hRrho
  obtain ⟨B, hB⟩ := hinner R hR hRrho
  refine ⟨B, ?_⟩
  filter_upwards [hB] with i hi y hy
  exact (div_le_iff₀ (hQ i)).mp (hi.2 y hy)


theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_uniform_canonical_cap_closedBall_curvature_derivative_bound
    (N : ℕ) (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ B : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : CutoffParameters) (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k parameters)
        (b : (H.event j).RetainedBoundaryIndex),
      ((records j).static b).hasCanonicalWindow → D + 1 ≤ parameters.modelRadius →
      max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c, (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ((records j).static b).neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : Topology.Manifold.ThreeBall) (x : G.terminalRegularOpen)
        (A : BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = ((records j).static b).inclusion (((records j).static b).witness.cap z) →
      ∀ (Q Cscale d ρ : ℝ) (hQ : 0 < Q), 0 < Cscale →
      ((records j).static b).neck.scale ≤ Cscale * Q → 0 ≤ d → 0 ≤ ρ →
      ∀ y : G.terminalRegularOpen,
      riemannianEDistOf L.metric x y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + ρ) * Real.sqrt Cscale < r / 2 →
      ∀ p ∈ riemannianClosedBallOf L.metric y (ρ / Real.sqrt Q), ∀ k ≤ N,
        CurvatureOperator.Derivatives.curvDerivNormSq k (scaleMetric Q hQ L.metric) p ≤ Cscale ^ (k+2) * B ∧
        CurvatureOperator.Derivatives.curvDerivNorm k (scaleMetric Q hQ L.metric) p ≤ Real.sqrt (Cscale ^ (k+2) * B) := by
  obtain ⟨C₀, hC₀, _, η, ε₀, δ₀, B, hB, hη, hε₀, hεhalf, hδ₀, hprepared⟩ :=
    EventData.ObservedHistory.exists_uniform_prepared_incoming_cap_closedBall_curvature_derivative_bound.{u, 0, 0, u} N D r eps C heps hepssmall hr hfit
  refine ⟨C₀, η, ε₀, δ₀, B, hC₀, hB, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H j last hle s G L hinit parameters records b hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth Q Cscale d ρ hQ hCscale
    hscale hd hρ y hnear hreserve
  let S := (records j).static b
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  have hD : 0 < D := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have := inv_pos.mpr heps
    linarith
  let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      linarith)
  let uSmall : StaticCap.standardCapWindow D := ⟨u.val, by
    change ‖u.val‖ < D + 1
    have := inv_pos.mpr heps
    linarith⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v a) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v b) := by
    intro v a b
    rw [← H.event_output j]
    exact hmetric v a b
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall := by
    rw [Function.comp_apply, hinc, hucap]
    exact hbirth
  obtain ⟨Ξ, hΞ, hΞbirth, hΞpoint, hΞmetric, hΞjets, hball⟩ :=
    hprepared w hmargin hm hε H j.succ last hle s G L hinit S.window S.window_smooth
      S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap hmetric' parameters records
      hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  apply hball Q Cscale d ρ hQ hCscale hscale hd hρ y hnear
  change 2 * ‖u.val‖ + (d + ρ) * Real.sqrt Cscale < r / 2
  linarith


theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_uniform_terminal_closedBall_curvature_derivative_bound
    (N : ℕ) (D rcap eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hrcap : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < rcap)
    (hfit : 64 * (rcap + eps⁻¹) < D) :
    ∃ C₀ η ε₀ δ₀ Bcap : ℝ, 0 < C₀ ∧ 1 ≤ Bcap ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)), first ≤ last →
      ∀ (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (x : G.terminalRegularOpen) (a r q Q θ : ℝ),
      0 ≤ a → 0 < r → 0 < q → q ≤ Q → ∀ hQ : 1 ≤ Q, 0 < θ → θ ≤ 1 / 4 →
      6 * C * θ ≤ 1 → 4 * θ ≤ η →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (2 * a + r) * 2 < rcap / 2 →
      IsCompact (riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q)) →
      ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        Perelman.PhiAlmostNonnegative (H.event k).incoming.flow
          (Ico (H.time k.castSucc) (H.time k.succ)) Phi) →
      Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi →
      (∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
        metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * Q) →
      ∀ (parameters : CutoffParameters) (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k parameters),
      D + 1 ≤ parameters.modelRadius → max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder →
      parameters.modelAccuracy ≤ ε₀ →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ b : (H.event k).RetainedBoundaryIndex, ((records k).static b).hasCanonicalWindow) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → ∀ b, (records k).delta b ≤ δ₀) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ (b : (H.event k).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          ((records k).static b).neck.scale / 2 ≤
            metricScalarAt ((records k).static b).witness.metric (((records k).static b).witness.cap z)) →
      ∀ a₀ : ℝ,
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ b : (H.event k).RetainedBoundaryIndex,
          q ≤ C₀ * ((records k).static b).neck.scale ∧ 1 ≤ a₀ * ((records k).static b).neck.scale) →
      H.time first ≤ s - θ / Q →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → s - θ / Q < H.time k.succ) →
      let B := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
      ∀ y ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt Q), ∀ m ≤ N,
        CurvatureOperator.Derivatives.curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) y ≤
          max (shiLocalUniformBound 3 m (B * (θ / 4))
            (((r / 2) / (4 * Real.exp (9 * B * θ))) * Real.sqrt B /
              (4 * Real.exp (9 * B * (θ / 4)))) * B / Real.sqrt (θ / 4) ^ m)
            (Real.sqrt ((4 : ℝ) ^ (m+2) * Bcap)) := by
  obtain ⟨C₀, η, ε₀, δ₀, Bcap, hC₀, hBcap, hη, hε₀, hεhalf, hδ₀, hcapjets⟩ :=
    EventData.ObservedHistory.exists_uniform_canonical_cap_closedBall_curvature_derivative_bound N D rcap eps C
      heps hepssmall hrcap hfit
  refine ⟨C₀, η, ε₀, δ₀, Bcap, hC₀, hBcap, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H first last hle s G L hinit x a r q Q θ ha hr hq hqQ hQ hθ hθsmall
    hbudget hηθ hreserve hcompact Phi hPhi hderiv hfinal hpinch hpinchFinal hscalar
    parameters records hmargin hm haccuracy hcanonical hδ hcap a₀ hfixed hlower hscalePremises
    hroom hcrossTime
  dsimp only
  rcases H.curvature_derivative_bound_on_closedBall_or_recent_static_cap first last hle G L
    hinit x ha hr hq hqQ hQ hθ hcompact hPhi hderiv (fun y _ => hfinal y.val)
    hpinch hpinchFinal hscalar records hθsmall hcrossTime hcap hroom hbudget with
    hjets | ⟨z, hz, j, hf, hl, A, b, u, _, _, hbirth, _, hcapscale, _, hage, _⟩
  · intro y hy m _
    exact (hjets y hy m).trans (le_max_left _ _)
  · have hQpos : 0 < Q := zero_lt_one.trans_le hQ
    have hnear : riemannianEDistOf L.metric z x ≤ ENNReal.ofReal ((a + r) / Real.sqrt Q) := by
      rw [riemannianEDistOf_comm]
      exact hz
    have hwhole := hcapjets H j last hl s G L hinit parameters records b (hcanonical j hf hl b)
      hmargin hm haccuracy q a₀ hq (hscalePremises j hf hl b).1 (hscalePremises j hf hl b).2
      hfixed hlower (fun k hk hkl => hδ k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      (fun k hk hkl => hderiv k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      hfinal (hage.le.trans hηθ) u z A hbirth Q 4 (a + r) a hQpos (by norm_num)
      hcapscale.le (add_nonneg ha hr.le) ha x hnear (by norm_num; nlinarith only [hreserve])
    intro y hy m hmN
    exact (hwhole y hy m hmN).2.trans (le_max_right _ _)


theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_uniform_terminal_closedBall_curvature_derivative_bound_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (N : ℕ) (D Dbig rcap eps c ρ q : ℝ) (C : ℝ≥0)
    (hmargin : D + 1 ≤ Dbig) (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hrcap : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < rcap)
    (hfit : 64 * (rcap + eps⁻¹) < D) :
    ∃ (Phi : ℝ → ℝ) (η ε₀ δ₀ Bcap : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      1 ≤ Bcap ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      ∀ (first last : Fin (H.eventCount + 1)), first ≤ last →
      ∀ (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (x : G.terminalRegularOpen) (a r Q θ : ℝ),
      0 ≤ a → 0 < r → q ≤ Q → ∀ hQ : 1 ≤ Q, 0 < θ → θ ≤ 1 / 4 →
      6 * C * θ ≤ 1 → 4 * θ ≤ η →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (2 * a + r) * 2 < rcap / 2 →
      IsCompact (riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q)) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      (∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
        metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * Q) →
      ∀ (parameters : CutoffParameters) (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k parameters),
      parameters.modelRadius = Dbig → parameters.recenterConstant ≤ c → max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder →
      parameters.modelAccuracy ≤ ε₀ →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
        ∀ b : (H.event k).RetainedBoundaryIndex, ((records k).static b).hasCanonicalWindow) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → parameters.delta (H.time k.succ) ≤ δ₀) →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → parameters.neckRadius (H.time k.succ) ≤ ρ) →
      H.time first ≤ s - θ / Q →
      (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → s - θ / Q < H.time k.succ) →
      let B := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
      ∀ y ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt Q), ∀ m ≤ N,
        CurvatureOperator.Derivatives.curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) y ≤
          max (shiLocalUniformBound 3 m (B * (θ / 4))
            (((r / 2) / (4 * Real.exp (9 * B * θ))) * Real.sqrt B /
              (4 * Real.exp (9 * B * (θ / 4)))) * B / Real.sqrt (θ / 4) ^ m)
            (Real.sqrt ((4 : ℝ) ^ (m+2) * Bcap)) := by
  obtain ⟨C₀, η, εjet, δjet, Bcap, hC₀, hBcap, hη, hεjet, hεjethalf, hδjet, hbound⟩ :=
    EventData.ObservedHistory.exists_uniform_terminal_closedBall_curvature_derivative_bound N D rcap eps C
      heps hepssmall hrcap hfit
  have hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have := inv_pos.mpr heps
    linarith
  obtain ⟨εscalar, hεscalar, hcaplower⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  obtain ⟨a₀, δscale, _, hδscale, hscales⟩ :=
    exists_uniform_identified_initial_pinching_and_static_cap_scale P g
      (q₀ := q) (C₀ := C₀) hc hρ hC₀
  obtain ⟨Phi, hPhi, hpinch⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P g
  refine ⟨Phi, η, min εjet εscalar, min δjet δscale, Bcap, hPhi, hBcap, hη,
    lt_min hεjet hεscalar, (min_le_left _ _).trans hεjethalf, lt_min hδjet hδscale, ?_⟩
  intro H hH first last hle s G L hinit x a r Q θ ha hr hqQ hQ hθ hθsmall hbudget
    hηθ hreserve hcompact hderiv hfinal hscalar parameters records hmodel hpc hm haccuracy
    hcanonical hδ hrad hroom hcrossTime
  obtain ⟨hfixed, hlower, hscale⟩ := hscales H hH parameters hpc records
  have hcap : ∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
      ∀ (b : (H.event k).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records k).static b).neck.scale / 2 ≤
          metricScalarAt ((records k).static b).witness.metric (((records k).static b).witness.cap z) := by
    intro k hf hl b z
    have hb := hcaplower (H.event k) (fixed := parameters.fixed)
      (m := parameters.modelOrder) (ε := parameters.modelAccuracy)
    rw [← hmodel] at hb
    exact hb (haccuracy.trans (min_le_right _ _)) (by omega) ((records k).static b)
      (hcanonical k hf hl b) z
  exact hbound H first last hle s G L hinit x a r q Q θ ha hr hq hqQ hQ hθ hθsmall
    hbudget hηθ hreserve hcompact Phi hPhi hderiv hfinal
    (fun k _ _ => hpinch H hH parameters records k.castSucc (H.time k.succ)
      (H.event k).incoming (H.event_initial k))
    (hpinch H hH parameters records last s G hinit) hscalar parameters records
    (by rw [hmodel]; exact hmargin) hm (haccuracy.trans (min_le_left _ _)) hcanonical
    (fun k hf hl b => ((records k).delta_le b).trans ((hδ k hf hl).trans (min_le_left _ _)))
    hcap a₀ hfixed hlower
    (fun k hf hl => hscale k ((hδ k hf hl).trans (min_le_right _ _)) (hrad k hf hl))
    hroom hcrossTime


theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_uniform_parabolic_ball_or_volume_lower_of_spatial_rm_bound
    (D rcap eps R₁ : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hrcap : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < rcap)
    (hfit : 64 * (rcap + eps⁻¹) < D)
    (hR₁ : 0 < R₁) (hRmargin : R₁ + 1 < D)
    (hreserve : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + 4 < R₁ / 2) :
    ∃ C₀ η ε₀ δ₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
    ∀ (θ : ℝ) (hθ : 0 < θ), θ ≤ 1 / 4 → 4 * θ ≤ η →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
      (x : G.terminalRegularOpen) {r q : ℝ} (hr : 0 < r),
    r ≤ 1 → let Q := 16 / r ^ 2;
    G.flow.metric (H.time last) = H.initialMetric last →
    IsCompact (riemannianClosedBallOf L.metric x (r / 2)) →
    0 < q → q ≤ Q →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) →
    (Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi) →
    (∀ y ∈ riemannianBallOf L.metric x r,
      r ^ 4 * normSq0S L.metric y 4 (metricRm04At L.metric y) ≤ 1) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      s - θ / Q < H.time j.succ) →
    ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records j).static b).neck.scale / 2 ≤
          metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z)) →
    D + 1 ≤ parameters.modelRadius → ⌈eps⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    parameters.modelAccuracy ≤ ε₀ →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
      ∀ b : (H.event k).RetainedBoundaryIndex, ((records k).static b).hasCanonicalWindow) →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last → ∀ b, (records k).delta b ≤ δ₀) →
    ∀ a₀ : ℝ,
    (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc → k.succ ≤ last →
      ∀ b : (H.event k).RetainedBoundaryIndex,
        q ≤ C₀ * ((records k).static b).neck.scale ∧ 1 ≤ a₀ * ((records k).static b).neck.scale) →
    H.time first ≤ s - θ / Q →
    6 * C * θ ≤ 1 →
    let K := riemannianClosedBallOf L.metric x (r / 2)
    (∃ (p : H.backwardSurvivorIncomingFootprint first last hle G K)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorIncomingFootprint first last hle G K)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K p = x ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      IsSolutionOn S (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q)))) ∧
      S.metric s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∃ B : Noncollapsing.FlowMetricBall (D := (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q))))) S ⟨s, sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q)), le_rfl⟩,
        B.center = p ∧ B.radius = α * r / 4 ∧ B.IsParabolicallyRmControlled ∧
        B.set = riemannianBallOf (S.metric s) p (α * r / 4) ∧
        H.backwardSurvivorIncomingFootprintMap first last hle G K '' B.set =
          riemannianBallOf L.metric x (α * r / 4) ∧
        B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x (α * r / 4)) ∧
        IsCompact (riemannianClosedBallOf (S.metric s) p (α * r / 4))) ∨
      ENNReal.ofReal κ * ENNReal.ofReal (α * r / 4) ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x (α * r / 4)) := by
  obtain ⟨C₀,η,ε₀,δ₀,κ,hC₀,hκ,hη,hε₀,hεhalf,hδ₀,hvolume⟩ :=
    EventData.ObservedHistory.exists_uniform_canonical_cap_nearby_ball_volume_lower D rcap eps R₁ C heps hepssmall
      hrcap hfit hR₁ hRmargin
  refine ⟨C₀,η,ε₀,δ₀,κ,hC₀,hκ,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro Phi hPhi θ hθ hθsmall hηθ
  obtain ⟨α,hα,hα1,hαθ,hball⟩ :=
    EventData.ObservedHistory.exists_uniform_parabolically_controlled_ball_or_recent_cap_of_spatial_rm_bound hPhi hθ hθsmall
  refine ⟨α,hα,hα1,hαθ,?_⟩
  intro H first last hle s G L x r q hr hr1 Q hinit hcompact hq hqQ hderiv hfinal hpinch hpinchFinal hRm hcrossTime parameters records hcap hmargin hm haccuracy hcanonical hδ a₀ hfixed hlower hscalePremises hroom hbudget
  rcases hball H first last hle G L x hr hr1 hinit hcompact hq hqQ
    hderiv (fun y _ => hfinal y.val) hpinch hpinchFinal hRm hcrossTime parameters records hcap
    hroom hbudget with htested | hrecent
  · exact Or.inl htested
  · right
    obtain ⟨y,hy,j,hf,hl,A,b,z,_,_,hbirth,_,hscale,_,hage,_⟩ := hrecent
    have hQ : 0 < Q := div_pos (by norm_num) (sq_pos_of_pos hr)
    have hroot : Real.sqrt Q = 4 / r := by
      dsimp [Q]
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq hr.le]
      norm_num
    have hhalf : 2 / Real.sqrt Q = r / 2 := by rw [hroot]; field_simp; norm_num
    have hnear : riemannianEDistOf L.metric y x ≤ ENNReal.ofReal (2 / Real.sqrt Q) := by
      rw [riemannianEDistOf_comm,hhalf]
      exact hy
    have hsmall : α * Real.sqrt (4 : ℝ) ≤ 1 := by
      norm_num
      nlinarith only [hα, hαθ, hθsmall]
    have hv := hvolume H j last hl s G L hinit parameters records b
      (hcanonical j hf hl b) hmargin hm haccuracy q a₀ hq (hscalePremises j hf hl b).1
      (hscalePremises j hf hl b).2 hfixed hlower
      (fun k hk hkl => hδ k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      (fun k hk hkl => hderiv k ((hf.trans j.castSucc_lt_succ.le).trans hk) hkl)
      hfinal (hage.le.trans hηθ) z y A hbirth Q 4 2 hQ hscale.le (by norm_num) x hnear
      (by linarith only [hreserve]) α hα hsmall
    have hrad : α / Real.sqrt Q = α * r / 4 := by
      rw [hroot]
      exact div_div_eq_mul_div α 4 r
    simpa only [hrad] using hv


private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.terminal_ray_sqrt_radius_lt_four
    (q radius : ℝ) (hq : 0 < q) (hradius : 0 < radius)
    (hqr : q < 4 * (16 / radius ^ 2)) :
    Real.sqrt q * (radius / 2) < 4 := by
  have hqdiv : q < 64 / radius ^ 2 := by
    convert hqr using 1
    ring
  have hproduct : q * radius ^ 2 < 64 :=
    (lt_div_iff₀ (sq_pos_of_pos hradius)).mp hqdiv
  have hs : (Real.sqrt q * radius) ^ 2 < 8 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    norm_num only [Nat.reducePow]
    exact hproduct
  have hn := mul_nonneg (Real.sqrt_nonneg q) hradius.le
  nlinarith only [hs, hn]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_terminal_ray_cap_offset_exclusion_of_vanishing_age
    (N : ℕ) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + 2 * eps⁻¹ + 1) < D)
    (hdepth : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + 4000 < r / 2)
    (hN : ⌈eps⁻¹⌉₊ ≤ N) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ≥0,
      ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (rho : ℝ), 0 < rho → ∀ R : Ico 0 rho → ℝ,
      Tendsto R (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop →
      ∀ᶠ tau : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
      ∀ (H : ℕ → EventData.ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (time i))
        (L : ∀ i, (G i).TerminalLimitMetric),
      (∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i k, GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (G i).flow.scalar t x →
        |derivWithin (fun v => (G i).flow.scalar v x) (Iic t) t| ≤ C * (G i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (y : ∀ i, (G i).terminalRegularOpen)
        (trace : ∀ i, BackwardPointTrace (H i) (event i).succ (last i) (hle i) (y i).val),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ (Q radius : ℕ → ℝ) (hQ : ∀ i, 0 < Q i),
      ∀ (x : ∀ i, (G i).terminalRegularOpen),
      (∀ᶠ i in atTop, 0 < radius i ∧ q i < 4 * (16 / radius i ^ 2) ∧
        y i ∈ riemannianClosedBallOf (L i).metric (x i) (radius i / 2)) →
      ∀ (γ : ∀ i, ℝ → (G i).terminalRegularOpen) (ell : ℕ → ℝ),
      Tendsto ell atTop (𝓝 rho) →
      (∀ᶠ i in atTop, ∀ a ∈ Icc 0 (ell i), ∀ b ∈ Icc 0 (ell i),
        riemannianEDistOf (scaleMetric (Q i) (hQ i) (L i).metric)
          (γ i a) (γ i b) = ENNReal.ofReal |a - b|) →
      (∀ᶠ i in atTop, γ i tau = x i) →
      Tendsto (fun i => metricScalarAt (L i).metric (x i) / Q i) atTop (𝓝 (R tau)) →
      Tendsto (fun i => metricScalarAt (L i).metric (γ i (ell i)) / Q i) atTop atTop → False := by
  let r₁ := r + eps⁻¹ + 1
  have hepssmall' : eps < 1 / 11 := by linarith only [hepssmall]
  have hr₁ : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r₁ := by
    dsimp [r₁]
    linarith only [hr, inv_pos.mpr heps]
  have hfit₁ : 64 * (r₁ + eps⁻¹) < D := by dsimp [r₁]; linarith only [hfit]
  have hfit' : r + eps⁻¹ + 1 ≤ D := by
    have hrpos : 0 < r := by
      linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
    linarith only [hfit, hrpos, inv_pos.mpr heps]
  obtain ⟨C₀, B, Cderiv, hC₀, hB, hCderiv, hproducer⟩ :=
    EventData.ObservedHistory.exists_uniform_canonical_cap_window_convergence_and_uniform_scalar_derivative_bounds_at_vanishing_age
      N D r₁ eps heps hepssmall hr₁ hfit₁
  refine ⟨C₀, hC₀, fun C => ?_⟩
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hmake⟩ := hproducer C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro rho hrho R hR
  filter_upwards [StandardCap.eventually_minimizing_segment_near_cap_core_exclusion_of_scalar_blowup
    D r eps heps hepssmall' hr hfit' hdepth rho hrho R hR] with tau hbad
  intro H event last hle time G L hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z y trace hbirth Q radius hQ x hnear γ ell hell hmin hpoint hmark hend
  obtain ⟨x₀, delta, order, datum, w, hwscalar, hwmetric, u, Ξ, hΞ, gflow, hmargin', hpos, S,
    hu, hucap, hΞsmooth, hΞbirth, hΞpoint, hslabs, hlast, hS, hgram, hjets, hbounds, hzero,
    hmetric, hterminal, hconvergence, hmarked, hcaps⟩ :=
    hmake H event last hle time G L hinit parameters records boundary hcanonical hmargin hm
      herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal hage hagelim z y trace hbirth
  clear hmake hproducer hcaps hmarked hmetric hzero hbounds hjets hgram hS hlast hslabs
    hΞbirth hucap hwmetric hwscalar hB hCderiv
  clear w datum order delta x₀ gflow hmargin' B Cderiv
  clear hinit hcanonical hmargin hm herror herrorlim hq₀ hqcap hacap hfixed hlower hδ
    hderiv hfinal hage hagelim hbirth trace z q₀ a₀
  let g := fun i => (S i).metric (age i)
  let h := fun i => scaleMetric (Q i) (hQ i) (L i).metric
  let qnorm := fun i => q i / Q i
  have hratio (i : ℕ) (inner : ℝ) : q i * inner = qnorm i * (Q i * inner) := by
    change q i * inner = (q i / Q i) * (Q i * inner)
    rw [← mul_assoc, div_mul_cancel₀ _ (hQ i).ne']
  have hqnorm (i) : 0 < qnorm i := div_pos (cap i).neck.scale_pos (hQ i)
  let Φ := fun i => (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i
  have hΦ (i) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Φ i) :=
    isLocalDiffeomorph_comp ((H i).backwardSurvivorIncomingMap_isLocalDiffeomorph
      (event i).succ (last i) (hle i) (G i)) (hΞ i)
  have hinj (i) : Function.Injective (Φ i) :=
    ((H i).backwardSurvivorIncomingMap_injective (event i).succ (last i) (hle i) (G i)).comp
      (hΞsmooth i).isEmbedding.injective
  have hmetric' (i) (z : StaticCap.standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
      (g i).inner z v w = qnorm i * (h i).inner (Φ i z)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ i) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ i) z w) := by
    exact (hterminal i z v w).trans
      (hratio i
        ((L i).metric.inner (Φ i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ i) z w)))
  have hscaled (i) : scaleMetric (qnorm i) (hqnorm i) (h i) =
      scaleMetric (q i) (cap i).neck.scale_pos (L i).metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    exact (hratio i ((L i).metric.inner z v w)).symm
  have hnear' : ∀ᶠ i in atTop, riemannianEDistOf (scaleMetric (qnorm i) (hqnorm i) (h i))
      (x i) (Φ i (u i)) ≤ ENNReal.ofReal 4 := by
    filter_upwards [hnear] with i hi
    rw [hscaled i, show Φ i (u i) = y i from hΞpoint i]
    have hroot : Real.sqrt ((cap i).neck.scale) * (radius i / 2) < 4 :=
      EventData.ObservedHistory.terminal_ray_sqrt_radius_lt_four (cap i).neck.scale (radius i)
        (cap i).neck.scale_pos hi.1 hi.2.1
    rw [edistOf_scale]
    apply le_of_lt
    change ENNReal.ofReal (Real.sqrt ((cap i).neck.scale)) *
      riemannianEDistOf (L i).metric (x i) (y i) < ENNReal.ofReal 4
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt ((cap i).neck.scale)) *
          ENNReal.ofReal (radius i / 2) := mul_le_mul' le_rfl hi.2.2
      _ = ENNReal.ofReal (Real.sqrt ((cap i).neck.scale) * (radius i / 2)) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ < ENNReal.ofReal 4 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mpr hroot
  have hscalar (i) (z : (G i).terminalRegularOpen) :
      metricScalarAt (h i) z = metricScalarAt (L i).metric z / Q i := by
    dsimp [h]
    rw [metricScalarAt_scaleMetric, inv_mul_eq_div]
  exact hbad N hN g (hconvergence (r + eps⁻¹) (by dsimp [r₁]; linarith only))
    (fun i => (G i).terminalRegularOpen) h qnorm hqnorm Φ hΦ hinj hmetric' u
    (Eventually.of_forall hu) x hnear' γ ell hell hmin hpoint
    (by simpa only [hscalar] using hmark) (by simpa only [hscalar] using hend)


abbrev _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.TestedPointedConvergenceBody (C : ℝ≥0) (eps : ℝ) : Prop :=
      ∀ (H : ℕ → RetainedCoreHistory.{u})
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
          ((H i).time (Fin.last (H i).eventCount)) (time i)),
      let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
      let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage ((Fin.last (H i).eventCount)));
      ∀ (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) = (H i).initialMetric (Fin.last (H i).eventCount)),
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i).toHistory j (parameters i)),
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ (b : ((H i).toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, (G i).terminalRegularOpen,
      Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      ∀ hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val,
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i),
        q₀ < (G i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
            C * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
              Real.sqrt (((G i).flow.metric t).inner y v v)) →
      (∀ i, q₀ ≤ (A i).flow.scalar (time i) (x i).val) →
      (∃ R : ℝ, 0 < R ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
        ∀ y : (G i).terminalRegularOpen,
          riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
            (x i) y < ENNReal.ofReal R →
          metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i).val, v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i).val * Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i).val v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i).val v)|) ∨
        C * (A i).flow.scalar (time i) (x i).val ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i).val) (Iic (time i)) (time i)|) →
      ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) Phi) →
      (∀ i, Perelman.PhiAlmostNonnegative (G i).flow (Ico ((H i).time (Fin.last (H i).eventCount)) (time i)) Phi) →
      (∀ i, (H i).horizon < time i) →
      ∀ κ σ : ℝ, 0 < κ → 0 < σ →
      (∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i),
        let B := (H i).extendHorizon t ht.le
          ((G i).closedPrefix t ((H i).time_le_horizon.trans_lt ht) hts) (hinit i);
        let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩;
        ∀ (y : (B.toHistory.stageAt tm).Carrier) (b : ℝ), 0 < b → b ≤ σ →
          B.toHistory.isParabolicallyRmControlledBall tm y b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b)) →
      ∃ (rho : ℝ), 0 < rho ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
        ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
        (∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
          0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * C * (Amax * θ) ≤ 1 ∧
          ∀ᶠ i in atTop,
            IsCompact (riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
              (x i) (R + r)) ∧
            (∀ y ∈ riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
              (x i) (R + r), metricScalarAt (L i).metric y ≤ 2 * (Amax * (A i).flow.scalar (time i) (x i).val)) ∧
            ∃ first : Fin ((H i).eventCount + 1),
              (∀ y ∈ riemannianClosedBallOf
                (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
                (x i) (R + r), Nonempty (BackwardPointTrace (H i).toHistory first
                  (Fin.last (H i).eventCount) (Fin.le_last first) y.val)) ∧
              (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val) ∧
        let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := (G (ind i)).terminalRegularOpen
                basepoint := x (ind i)
                metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
                  (zero_lt_one.trans_le (hQ (ind i))) (L (ind i)).metric } };
        ∃ (f : ℕ → ℕ), StrictMono f ∧
          ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
          ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
            (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
            let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint;
            let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i);
            let F' := F.liftTargetOpen U hp;
            ∃ M : Convergence.MetricConvergenceData F',
              metricScalarAt P.metric P.basepoint = 1 ∧
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
              (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
              (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
              (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
              (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ y ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
                (1 - eps) * P.metric.inner y v v ≤
                    (X.obj (f n)).metric.inner (F'.map n y)
                      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ∧
                  (X.obj (f n)).metric.inner (F'.map n y)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ≤
                      (1 + eps) * P.metric.inner y v v) ∧
              (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n)) ≠ ⊤) ∧
              Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n))).toReal)
                atTop (𝓝 rho) ∧
              Tendsto (fun n => metricScalarAt (L (ind (f n))).metric (z (f n)) /
                (A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val) atTop atTop


private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_tested_pointed_convergence_with_backward_traces_at_scalar_escape_of_contacts :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      EventData.ObservedHistory.TestedPointedConvergenceBody C eps := by
  obtain ⟨C, hC, hbase⟩ := EventData.ObservedHistory.exists_scalar_escape_radius_with_buffered_backward_traces_of_contacts
  refine ⟨C, hC, ?_⟩
  intro eps heps hepssmall H time A G L hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ hinterior hqQ hfailure hfail
    Phi hPhi hpinch hpinchFinal hs κ σ hκ hσ htested
  obtain ⟨rho, hrho, ind, hind, hbuf, z, hfinite, hdist, hscalarEscape⟩ :=
    hbase eps heps hepssmall (fun i => (H i).toHistory) (fun i => Fin.last (H i).eventCount)
      time A hinit parameters records hcanonical hmargin hm herrorlim hcap q₀ a₀ a hq₀ ha₀ ha htime
      hfixed hlower hδ hderiv hfinal x hhigh hgradient (fun i => zero_lt_one.trans_le (hQ i))
      hinterior hqQ hfailure hfail
  refine ⟨rho, hrho, ind, hind, z, ?_, ?_⟩
  · intro R hR hRrho
    obtain ⟨r, Amax, θ, hr, hRr, hA, hθ, hbudget, hbuffers⟩ := hbuf R hR hRrho
    refine ⟨r, Amax, θ, hr, hRr, hA, hθ, hbudget, hbuffers.mono ?_⟩
    intro i hi
    obtain ⟨first, hle, htraces, hstart⟩ := hi.2.2
    exact ⟨hi.1, hi.2.1, first, htraces, hstart⟩
  · obtain ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact, hcapture, hmetric⟩ :=
      RetainedCoreHistory.exists_normalized_terminal_pointed_convergence_of_tested_backward_traces
        Phi hPhi (fun i => H (ind i)) (fun i => time (ind i))
        (fun i => G (ind i)) (fun i => L (ind i)) (fun i => hinit (ind i))
        (fun i => hs (ind i)) (fun i => x (ind i)) (fun _ => q₀)
        (fun i => (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) (fun i => (EventData.ObservedHistory.endpoint_scalar_eq (A (ind i)) (x (ind i))).symm) (fun _ => hq₀) (fun i => hqQ (ind i)) (fun i => hQ (ind i))
        (fun i j => hderiv (ind i) j (Fin.le_last _)) (fun i => hfinal (ind i))
        (fun i => hpinch (ind i)) (fun i => hpinchFinal (ind i)) hrho (by
          intro R hR hRrho
          obtain ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hb⟩ := hbuf R hR hRrho
          refine ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, ?_⟩
          filter_upwards [hind.tendsto_atTop.eventually hb] with i hi
          obtain ⟨first, hle, htrace, hstart⟩ := hi.2.2
          exact ⟨hi.1, hi.2.1, first, htrace, hstart⟩) hκ hσ (fun i => htested (ind i))
    refine ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact, hcapture,
      hmetric, fun n => hfinite (f n), hdist.comp hf.tendsto_atTop, hscalarEscape.comp hf.tendsto_atTop⟩


end ObservedHistory

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem RetainedCoreHistory.exists_normalized_pointed_convergence_at_scalar_escape_of_scalar_derivative_contact :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      ∀ (H : ℕ → RetainedCoreHistory.{u})
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
          ((H i).time (Fin.last (H i).eventCount)) (time i)),
      let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
      let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage ((Fin.last (H i).eventCount)));
      ∀ (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) = (H i).initialMetric (Fin.last (H i).eventCount)),
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i).toHistory j (parameters i)),
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ (b : ((H i).toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, (G i).terminalRegularOpen,
      Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      ∀ hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val,
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i),
        q₀ < (G i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
            C * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
              Real.sqrt (((G i).flow.metric t).inner y v v)) →
      (∀ i, q₀ ≤ (A i).flow.scalar (time i) (x i).val) →
      (∃ R : ℝ, 0 < R ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
        ∀ y : (G i).terminalRegularOpen,
          riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
            (x i) y < ENNReal.ofReal R →
          metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i).val, v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i).val * Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i).val v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i).val v)|) ∨
        C * (A i).flow.scalar (time i) (x i).val ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i).val) (Iic (time i)) (time i)|) →
      ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) Phi) →
      (∀ i, Perelman.PhiAlmostNonnegative (G i).flow (Ico ((H i).time (Fin.last (H i).eventCount)) (time i)) Phi) →
      (∀ i, (H i).horizon < time i) →
      ∀ κ σ : ℝ, 0 < κ → 0 < σ →
      (∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i),
        let B := (H i).extendHorizon t ht.le
          ((G i).closedPrefix t ((H i).time_le_horizon.trans_lt ht) hts) (hinit i);
        let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩;
        ∀ (y : (B.toHistory.stageAt tm).Carrier) (b : ℝ), 0 < b → b ≤ σ →
          B.toHistory.isParabolicallyRmControlledBall tm y b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b)) →
      ∃ (rho : ℝ), 0 < rho ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
        ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
        let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := (G (ind i)).terminalRegularOpen
                basepoint := x (ind i)
                metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
                  (zero_lt_one.trans_le (hQ (ind i))) (L (ind i)).metric } };
        ∃ (f : ℕ → ℕ), StrictMono f ∧
          ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
          ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
            (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
            let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint;
            let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i);
            let F' := F.liftTargetOpen U hp;
            ∃ M : Convergence.MetricConvergenceData F',
              metricScalarAt P.metric P.basepoint = 1 ∧
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
              (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
              (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
              (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
              (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ y ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
                (1 - eps) * P.metric.inner y v v ≤
                    (X.obj (f n)).metric.inner (F'.map n y)
                      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ∧
                  (X.obj (f n)).metric.inner (F'.map n y)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ≤
                      (1 + eps) * P.metric.inner y v v) ∧
              (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n)) ≠ ⊤) ∧
              Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n))).toReal)
                atTop (𝓝 rho) ∧
              Tendsto (fun n => metricScalarAt (L (ind (f n))).metric (z (f n)) /
                (A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val) atTop atTop := by
  obtain ⟨C, hC, hbase⟩ := EventData.ObservedHistory.exists_scalar_escape_radius_with_buffered_backward_traces_of_contacts
  refine ⟨C, hC, ?_⟩
  intro eps heps hepssmall H time A G L hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ hinterior hqQ hfailure hfail
    Phi hPhi hpinch hpinchFinal hs κ σ hκ hσ htested
  obtain ⟨rho, hrho, ind, hind, hbuf, z, hfinite, hdist, hscalarEscape⟩ :=
    hbase eps heps hepssmall (fun i => (H i).toHistory) (fun i => Fin.last (H i).eventCount)
      time A hinit parameters records hcanonical hmargin hm herrorlim hcap q₀ a₀ a hq₀ ha₀ ha htime
      hfixed hlower hδ hderiv hfinal x hhigh hgradient (fun i => zero_lt_one.trans_le (hQ i))
      hinterior hqQ hfailure hfail
  refine ⟨rho, hrho, ind, hind, z, ?_⟩
  dsimp only
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact, hcapture, hmetric⟩ :=
    RetainedCoreHistory.exists_normalized_terminal_pointed_convergence_of_tested_backward_traces
      Phi hPhi (fun i => H (ind i)) (fun i => time (ind i))
      (fun i => G (ind i)) (fun i => L (ind i)) (fun i => hinit (ind i))
      (fun i => hs (ind i)) (fun i => x (ind i)) (fun _ => q₀)
      (fun i => (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) (fun i => (EventData.ObservedHistory.endpoint_scalar_eq (A (ind i)) (x (ind i))).symm) (fun _ => hq₀) (fun i => hqQ (ind i)) (fun i => hQ (ind i))
      (fun i j => hderiv (ind i) j (Fin.le_last _)) (fun i => hfinal (ind i))
      (fun i => hpinch (ind i)) (fun i => hpinchFinal (ind i)) hrho (by
        intro R hR hRrho
        obtain ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hb⟩ := hbuf R hR hRrho
        refine ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, ?_⟩
        filter_upwards [hind.tendsto_atTop.eventually hb] with i hi
        obtain ⟨first, hle, htrace, hstart⟩ := hi.2.2
        exact ⟨hi.1, hi.2.1, first, htrace, hstart⟩) hκ hσ (fun i => htested (ind i))
  refine ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact, hcapture,
    hmetric, fun n => hfinite (f n), hdist.comp hf.tendsto_atTop, hscalarEscape.comp hf.tendsto_atTop⟩


abbrev CompatibleScalarEscapeBody (C : ℝ≥0) (eps : ℝ) : Prop :=
      ∀ (H : ℕ → RetainedCoreHistory.{u})
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
          ((H i).time (Fin.last (H i).eventCount)) (time i)),
      let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
      let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage ((Fin.last (H i).eventCount)));
      ∀ (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) = (H i).initialMetric (Fin.last (H i).eventCount)),
      ∀ (parameters : ℕ → CutoffParameters)
        (records : ∀ i j, GeometricCutoffRecord (H i).toHistory j (parameters i)),
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, ((records i j).static b).hasCanonicalWindow) →
      Tendsto (fun i => (parameters i).modelRadius) atTop atTop →
      (∀ i, max ⌈eps⁻¹⌉₊ 4 + 2 ≤ (parameters i).modelOrder) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ (b : ((H i).toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤
          metricScalarAt ((records i j).static b).witness.metric (((records i j).static b).witness.cap z)) →
      ∀ q₀ a₀ a : ℝ, 0 < q₀ → 0 < a₀ → 0 < a →
      (∀ i, a ≤ time i) →
      (∀ i x, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ x) →
      (∀ i x, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ b, (records i j).delta b ≤ δ) →
      (∀ i j, j.succ ≤ (Fin.last (H i).eventCount) → ∀ y : ((H i).stage j.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
          q₀ < ((H i).toHistory.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) →
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i), q₀ < (A i).flow.scalar t y →
        |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤ C * (A i).flow.scalar t y ^ 2) →
      ∀ x : ∀ i, (G i).terminalRegularOpen,
      let Q := fun i => (A i).flow.scalar (time i) (x i).val;
      Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop →
      (∀ i y, q₀ < (A i).flow.scalar (time i) y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) y v)| ≤
          C * (A i).flow.scalar (time i) y * Real.sqrt ((A i).flow.scalar (time i) y) *
            Real.sqrt (((A i).flow.metric (time i)).inner y v v)) →
      ∀ hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val,
      (∀ i y, ∀ t ∈ Ioo ((H i).time ((Fin.last (H i).eventCount))) (time i),
        q₀ < (G i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
            C * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
              Real.sqrt (((G i).flow.metric t).inner y v v)) →
      (∀ i, q₀ ≤ (A i).flow.scalar (time i) (x i).val) →
      (∃ R : ℝ, 0 < R ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
        ∀ y : (G i).terminalRegularOpen,
          riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
            (x i) y < ENNReal.ofReal R →
          metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i).val, v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (x i).val * Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i).val v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i).val v)|) ∨
        C * (A i).flow.scalar (time i) (x i).val ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (x i).val) (Iic (time i)) (time i)|) →
      ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) Phi) →
      (∀ i, Perelman.PhiAlmostNonnegative (G i).flow (Ico ((H i).time (Fin.last (H i).eventCount)) (time i)) Phi) →
      (∀ i, (H i).horizon < time i) →
      ∀ κ σ : ℝ, 0 < κ → 0 < σ →
      (∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i),
        let B := (H i).extendHorizon t ht.le
          ((G i).closedPrefix t ((H i).time_le_horizon.trans_lt ht) hts) (hinit i);
        let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩;
        ∀ (y : (B.toHistory.stageAt tm).Carrier) (b : ℝ), 0 < b → b ≤ σ →
          B.toHistory.isParabolicallyRmControlledBall tm y b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b)) →
      ∃ (rho : ℝ), 0 < rho ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
        ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
        (∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
          0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * C * (Amax * θ) ≤ 1 ∧
          ∀ᶠ i in atTop,
            IsCompact (riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
              (x i) (R + r)) ∧
            (∀ y ∈ riemannianClosedBallOf
              (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
              (x i) (R + r), metricScalarAt (L i).metric y ≤ 2 * (Amax * (A i).flow.scalar (time i) (x i).val)) ∧
            ∃ first : Fin ((H i).eventCount + 1),
              (∀ y ∈ riemannianClosedBallOf
                (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i)) (L i).metric)
                (x i) (R + r), Nonempty (BackwardPointTrace (H i).toHistory first
                  (Fin.last (H i).eventCount) (Fin.le_last first) y.val)) ∧
              (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val) ∧
        let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := (G (ind i)).terminalRegularOpen
                basepoint := x (ind i)
                metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
                  (zero_lt_one.trans_le (hQ (ind i))) (L (ind i)).metric } };
        ∃ (f : ℕ → ℕ), StrictMono f ∧
          ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
          ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
            (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
            let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint;
            let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i);
            let F' := F.liftTargetOpen U hp;
            ∃ M : Convergence.MetricConvergenceData F',
              metricScalarAt P.metric P.basepoint = 1 ∧
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
              (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
              (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
              (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
              (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ y ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
                (1 - eps) * P.metric.inner y v v ≤
                    (X.obj (f n)).metric.inner (F'.map n y)
                      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ∧
                  (X.obj (f n)).metric.inner (F'.map n y)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ≤
                      (1 + eps) * P.metric.inner y v v) ∧
              (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n)) ≠ ⊤) ∧
              Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n))).toReal)
                atTop (𝓝 rho) ∧
              Tendsto (fun n => metricScalarAt (L (ind (f n))).metric (z (f n)) /
                (A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val) atTop atTop ∧
              ∀ (V : ℕ → TopologicalSpace.Opens P.M), (∀ n, IsCompact (closure (V n : Set P.M))) →
    ∃ Rrow rrow Arow θ : ℕ → ℝ, ∃ hθ : ∀ n, 0 < θ n, ∃ B : ℕ → ℕ → ℝ, ∃ N : ℕ → ℕ,
    ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V n),
      (∀ n, 0 < Rrow n ∧ 0 < rrow n ∧ Rrow n + rrow n < rho ∧ 1 ≤ Arow n ∧
        6 * C * (Arow n * θ n) ≤ 1 ∧ ∀ m, 0 ≤ B n m) ∧
      (∀ n i,
      ∃ first : Fin ((H (ind (f (i + N n)))).eventCount + 1), ∃ hle : first ≤ Fin.last (H (ind (f (i + N n)))).eventCount,
      ∃ (Ψ : (V n) → (H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprint first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
        (G (ind (f (i + N n)))) (riemannianClosedBallOf
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))))
        (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
        (hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : (V n) => F'.map (i + N n) z.val))
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprint first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
            (G (ind (f (i + N n)))) (riemannianClosedBallOf
              (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))))),
        ((V n) : Set P.M) ⊆ F'.source (i + N n) ∧
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric)
          (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric)
          (x (ind (f (i + N n)))) ((Rrow n) + (rrow n)), metricScalarAt (L (ind (f (i + N n)))).metric y ≤ 2 * ((Arow n) * Q (ind (f (i + N n))))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n)),
          Nonempty (BackwardPointTrace (H (ind (f (i + N n)))).toHistory first (Fin.last (H (ind (f (i + N n)))).eventCount) hle y.val)) ∧
        (H (ind (f (i + N n)))).time first ≤ time (ind (f (i + N n))) - (θ n) / Q (ind (f (i + N n))) ∧
        Function.Injective Ψ ∧
        (H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
          (G (ind (f (i + N n)))) (riemannianClosedBallOf
            (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))) ∘ Ψ =
              (fun z : (V n) => F'.map (i + N n) z.val) ∧
        IsSolutionOn (S n i) (RealTimeInterval.closed (-(θ n)) 0 (neg_nonpos.mpr (hθ n).le)) ∧
        (S n i).metric 0 = localPullMetric
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric)
          (fun z : (V n) => F'.map (i + N n) z.val) hFv ∧
        (∀ t, (S n i).metric t = localPullMetric
          (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (gflow (time (ind (f (i + N n))) + t / Q (ind (f (i + N n)))))) Ψ hΨ) ∧
        (∀ (j : Fin (H (ind (f (i + N n)))).eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ Fin.last (H (ind (f (i + N n)))).eventCount),
          ∀ t ∈ Icc ((H (ind (f (i + N n)))).time j.castSucc) ((H (ind (f (i + N n)))).time j.succ),
            gflow t = (((H (ind (f (i + N n)))).toHistory.backwardSurvivorSlabMetric first (Fin.last (H (ind (f (i + N n)))).eventCount) hle j hf hl t).restrictOpen ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingDomain first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
                (G (ind (f (i + N n)))))).restrictOpen
                  ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprint first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
                    (G (ind (f (i + N n)))) (riemannianClosedBallOf
                      (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))))) ∧
        (∀ t ∈ Icc ((H (ind (f (i + N n)))).time (Fin.last (H (ind (f (i + N n)))).eventCount)) (time (ind (f (i + N n)))),
          gflow t = ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingMetric first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
            (G (ind (f (i + N n)))) (L (ind (f (i + N n)))) t).restrictOpen
              ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprint first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
                (G (ind (f (i + N n)))) (riemannianClosedBallOf
                  (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))))) ∧
        gflow (time (ind (f (i + N n)))) = localPullMetric (L (ind (f (i + N n)))).metric
          ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
            (G (ind (f (i + N n)))) (riemannianClosedBallOf
              (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n))))
          ((H (ind (f (i + N n)))).toHistory.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (Fin.last (H (ind (f (i + N n)))).eventCount) hle
            (G (ind (f (i + N n)))) (riemannianClosedBallOf
              (scaleMetric (Q (ind (f (i + N n)))) (zero_lt_one.trans_le (hQ (ind (f (i + N n))))) (L (ind (f (i + N n)))).metric) (x (ind (f (i + N n)))) ((Rrow n) + (rrow n)))) ∧
        ∀ m : ℕ, ∀ t ∈ Icc (-((θ n) / 2)) 0, ∀ z : (V n),
          CurvatureOperator.Derivatives.curvDerivNorm m ((S n i).metric t) z ≤ (B n) m ) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V n),
        (∀ n, g n 0 = P.metric.restrictOpen (V n)) ∧
        (∀ n, IsSolutionOn ({ metric := g n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V n)) (RealTimeInterval.closed (-(θ n / 4)) 0 (by linarith [hθ n]))) ∧
        (∀ n, ∀ K : Set (V n), IsCompact K → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(θ n / 4)) 0,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K k ((S n (ψ i - N n)).metric t)
              (g n t) (P.metric.restrictOpen (V n)) < ε) ∧
        (∀ n m t, t ∈ Icc (-(θ n / 4)) 0 → t ∈ Icc (-(θ m / 4)) 0 →
          (g n t).restrictOpenOfSubset (inf_le_left : V n ⊓ V m ≤ V n) =
            (g m t).restrictOpenOfSubset (inf_le_right : V n ⊓ V m ≤ V m)) ∧
        ∀ n t, t ∈ Icc (-(θ n / 4)) 0 → ∀ y : V n,
          metricAlgebraicCurvatureTensorAt (g n t) y ∈
            algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)


theorem RetainedCoreHistory.exists_compatible_historical_solution_limits_at_scalar_escape_of_scalar_derivative_contact :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 1000 →
      CompatibleScalarEscapeBody C eps := by
  obtain ⟨C, hC, hbase⟩ := EventData.ObservedHistory.exists_tested_pointed_convergence_with_backward_traces_at_scalar_escape_of_contacts
  refine ⟨C, hC, ?_⟩
  intro eps heps hepssmall H time A G L hinit parameters records hcanonical hmargin hm herrorlim hcap
    q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x Q hhigh hgradient hQ hinterior hqQ hfailure hfail
    Phi hPhi hpinch hpinchFinal hs κ σ hκ hσ htested
  obtain ⟨rho, hrho, ind, hind, z, hbuffer, f, hf, r, hr, hrlim, P, F, M, hpointed⟩ :=
    hbase eps heps hepssmall H time A hinit parameters records hcanonical hmargin hm herrorlim hcap
      q₀ a₀ a hq₀ ha₀ ha htime hfixed hlower hδ hderiv hfinal x hhigh hgradient hQ hinterior hqQ hfailure hfail
      Phi hPhi hpinch hpinchFinal hs κ σ hκ hσ htested
  have hdomains := hpointed.2.1
  have hradial := hpointed.2.2.1
  have hcompact := hpointed.2.2.2.1
  refine ⟨rho, hrho, ind, hind, z, hbuffer, f, hf, r, hr, hrlim, P, F, M, hpointed.1, ?_⟩
  refine ⟨hdomains, hradial, hcompact, hpointed.2.2.2.2.1, hpointed.2.2.2.2.2.1,
    hpointed.2.2.2.2.2.2.1, hpointed.2.2.2.2.2.2.2.1, hpointed.2.2.2.2.2.2.2.2, ?_⟩
  intro V hV
  have hrows := EventData.ObservedHistory.exists_compatible_historical_solution_limits_of_pointed_convergence
    (fun i => (H (ind i)).toHistory) (fun i => Fin.last (H (ind i)).eventCount)
    (fun i => G (ind i)) (fun i => x (ind i)) (fun i => L (ind i)) (fun i => hinit (ind i))
    (fun _ => q₀) (fun i => Q (ind i)) (fun _ => hq₀) (fun i => hqQ (ind i)) (fun i => hQ (ind i))
    _ M hdomains hrho hradial hcompact Phi hPhi
    (fun i j _ => hderiv (ind i) j (Fin.le_last _)) (fun i => hfinal (ind i))
    (fun i j _ => hpinch (ind i) j) (fun i => hpinchFinal (ind i))
    (by
      intro R hR hRrho
      obtain ⟨r, Amax, θ, hr, hRr, hA, hθ, hbudget, hevent⟩ := hbuffer R hR hRrho
      refine ⟨r, Amax, θ, hr, hRr, hA, hθ, hbudget, ?_⟩
      filter_upwards [(hind.comp hf).tendsto_atTop.eventually hevent] with i hi
      obtain ⟨first, htrace, hstart⟩ := hi.2.2
      exact ⟨hi.1, hi.2.1, first, Fin.le_last _, htrace, hstart⟩) V hV
  obtain ⟨Rrow, rrow, Arow, θ, hθ, B, N, S, hrowdata⟩ := hrows
  obtain ⟨ψ, hsubsequence⟩ := hrowdata.2.2
  obtain ⟨g, hsolution⟩ := hsubsequence.2
  have hψ := hsubsequence.1
  have hsource := hrowdata.2.1
  have hgconv := hsolution.2.2.1
  refine ⟨Rrow, rrow, Arow, θ, hθ, B, N, S, hrowdata.1, hsource, ψ, hψ,
    g, hsolution.1, hsolution.2.1, hgconv, hsolution.2.2.2, ?_⟩
  intro n t ht
  let _ : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V n).isOpen)
  have hscale : Tendsto (fun i => Q (ind (f (ψ i - N n + N n)))) atTop atTop := by
    apply ((hhigh.comp hind.tendsto_atTop).comp (hf.comp hψ).tendsto_atTop).congr'
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (N n))] with i hi
    simp only [Function.comp_apply, Nat.sub_add_cancel hi]
    rfl
  refine DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
    (fun i => (S n (ψ i - N n)).metric t) (g n t) (P.metric.restrictOpen (V n))
    ?_ hPhi (fun i => Q (ind (f (ψ i - N n + N n))))
    hscale ?_
  · intro K hK m ε hε
    obtain ⟨j, hj⟩ := hgconv n K hK m ε hε
    exact ⟨j, fun i hi => hj i hi t ht⟩
  · apply Eventually.of_forall
    intro i y
    obtain ⟨first, hle, Ψ, hΨ, hFv, gflow, hrow⟩ := hsource n (ψ i - N n)
    have hstart := hrow.2.2.2.2.1
    have hmetrics := hrow.2.2.2.2.2.2.2.2.2
    have hp := (H (ind (f (ψ i - N n + N n)))).toHistory.phiAlmostNonnegative_parabolic_backwardSurvivorIncomingFootprint_localPullback
      first (Fin.last _) hle _ _ _ gflow hmetrics.2.1 hmetrics.2.2.1 hPhi.contDiff.continuous
      (fun j _ _ => hpinch (ind (f (ψ i - N n + N n))) j)
      (hpinchFinal (ind (f (ψ i - N n + N n))))
      (zero_lt_one.trans_le (hQ (ind (f (ψ i - N n + N n))))) hstart
      Ψ hΨ (S n (ψ i - N n)) (fun v _ => hmetrics.1 v)
    exact hp t ⟨by linarith only [ht.1, hθ n], ht.2⟩ y


theorem RetainedCoreHistory.exists_uniform_terminal_volume_lower_of_spatial_rm_bound_and_tested_history
    (D rcap eps R₁ κtest : ℝ) (C : ℝ≥0) (hκtest : 0 < κtest)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hrcap : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < rcap)
    (hfit : 64 * (rcap + eps⁻¹) < D)
    (hR₁ : 0 < R₁) (hRmargin : R₁ + 1 < D)
    (hreserve : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + 4 < R₁ / 2) :
    ∃ C₀ η ε₀ δ₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
    ∀ (θ : ℝ), 0 < θ → θ ≤ 1 / 4 → 4 * θ ≤ η →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
    ∀ (H : RetainedCoreHistory.{u}) (first : Fin (H.eventCount + 1))
      {s : ℝ} (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
        (H.time (Fin.last H.eventCount)) s) (L : G.TerminalLimitMetric)
      (x : G.terminalRegularOpen) {r q σ : ℝ},
    0 < r →
    r ≤ 1 → let Q := 16 / r ^ 2;
    ∀ hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount),
    H.horizon < s →
    IsCompact (riemannianClosedBallOf L.metric x (r / 2)) →
    0 < q → q ≤ Q →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y : (H.stage (Fin.last H.eventCount)).Carrier,
      ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc →
      Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) →
    (Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) Phi) →
    (∀ y ∈ riemannianBallOf L.metric x r,
      r ^ 4 * normSq0S L.metric y 4 (metricRm04At L.metric y) ≤ 1) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc →
      s - θ / Q < H.time j.succ) →
    ∀ (parameters : CutoffParameters)
      (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H.toHistory j parameters),
    (∀ j : Fin H.eventCount, first ≤ j.castSucc →
      ∀ (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records j).static b).neck.scale / 2 ≤
          metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z)) →
    D + 1 ≤ parameters.modelRadius → ⌈eps⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    parameters.modelAccuracy ≤ ε₀ →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc →
      ∀ b : (H.toHistory.event k).RetainedBoundaryIndex, ((records k).static b).hasCanonicalWindow) →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc → ∀ b, (records k).delta b ≤ δ₀) →
    ∀ a₀ : ℝ,
    (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ k : Fin H.eventCount, first ≤ k.castSucc →
      ∀ b : (H.toHistory.event k).RetainedBoundaryIndex,
        q ≤ C₀ * ((records k).static b).neck.scale ∧ 1 ≤ a₀ * ((records k).static b).neck.scale) →
    H.time first ≤ s - θ / Q →
    6 * C * θ ≤ 1 →
    α * r / 4 ≤ σ →
    (∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κtest * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) →
    ENNReal.ofReal κ * ENNReal.ofReal (α * r / 4) ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
        (riemannianBallOf L.metric x (α * r / 4)) := by
  obtain ⟨C₀, η, ε₀, δ₀, κcap, hC₀, hκcap, hη, hε₀, hεhalf, hδ₀, hvolume⟩ :=
    EventData.ObservedHistory.exists_uniform_parabolic_ball_or_volume_lower_of_spatial_rm_bound
      D rcap eps R₁ C heps hepssmall hrcap hfit hR₁ hRmargin hreserve
  refine ⟨C₀, η, ε₀, δ₀, min κcap κtest, hC₀, lt_min hκcap hκtest,
    hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro Phi hPhi θ hθ hθsmall hηθ
  obtain ⟨α, hα, hα1, hαθ, hball⟩ := hvolume Phi hPhi θ hθ hθsmall hηθ
  refine ⟨α, hα, hα1, hαθ, ?_⟩
  intro H first s G L x r q σ hr hr1
  dsimp only
  intro hinit hs hcompact hq hqQ hderiv hfinal hpinch hpinchFinal hRm hcrossTime
    parameters records hcap hmargin hm haccuracy hcanonical hδ a₀ hfixed hlower
    hscalePremises hroom hbudget hrσ htested
  rcases hball H.toHistory first (Fin.last H.eventCount) (Fin.le_last first) G L x hr hr1
    hinit hcompact hq hqQ (fun j hf _ => hderiv j hf) hfinal
    (fun j hf _ => hpinch j hf) hpinchFinal hRm (fun j hf _ => hcrossTime j hf)
    parameters records (fun j hf _ => hcap j hf) hmargin hm haccuracy
    (fun j hf _ => hcanonical j hf) (fun j hf _ => hδ j hf) a₀ hfixed hlower
    (fun j hf _ => hscalePremises j hf) hroom hbudget with
    hflow | hcapvolume
  · obtain ⟨p, S, _, _, _, _, hslabs, hlast, B, _, hradius, hB, _, himage, _, _⟩ := hflow
    have hclosed : IsClosed (riemannianClosedBallOf L.metric x B.radius) :=
      isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist L.metric x) continuous_const
    have hradiusle : B.radius ≤ r / 2 := by rw [hradius]; nlinarith
    have hcompactB : IsCompact (riemannianClosedBallOf L.metric x B.radius) :=
      hcompact.of_isClosed_subset hclosed (riemannianClosedBallOf_mono L.metric x hradiusle)
    have hvol := H.terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball
      G L hinit hs first (riemannianClosedBallOf L.metric x (r / 2)) hroom
      (sub_le_self s (div_nonneg hθ.le (by positivity))) S
      (fun j hf => hslabs j hf (Fin.le_last _)) hlast x B hB hcompactB
      (by simpa only [hradius] using himage) (by simpa only [hradius] using hrσ) htested
    rw [hradius] at hvol
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right κcap κtest)) le_rfl).trans hvol
  · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left κcap κtest)) le_rfl).trans hcapvolume


end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end
