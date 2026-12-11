module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EscapeRay
public import DifferentialGeometry.Geometry.Neck.RayNeckConeEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueTracedLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EscapeSectionalCurvature

public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hC2 {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlab Fs (sl i)).restrictIncoming le_rfl (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 2000000)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((sliceSlab Fs (sl i)).restrictIncoming le_rfl (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric ((sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlab Fs (sl (f n))).restrictIncoming le_rfl (sliceSlab Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    {κ : ℝ} (σ : ℕ → ℝ) (hκ : 0 < κ)
    (hσlim : Tendsto (fun i => σ i *
      Real.sqrt ((sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)) atTop atTop)
    (hloc : ∀ i (w : ((sliceSlab Fs (sl i)).restrictIncoming le_rfl
        (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen),
      riemannianEDistOf ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric
        ((sliceHistory Fs (sl i)).stage
          (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric (x i) w <
        ENNReal.ofReal (σ i) →
      ∀ b : ℝ, 0 < b → b ≤ σ i →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((sliceSlab Fs (sl i)).restrictIncoming le_rfl
              (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen
            ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric
              ((sliceHistory Fs (sl i)).stage
                (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric
            (riemannianBallOf ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric
              ((sliceHistory Fs (sl i)).stage
                (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric w b))
    (htrace : ∀ xW : ℕ → Pl.M, Tendsto (fun n => metricScalarAt Pl.metric (xW n)) atTop atTop →
      ∃ θ₂ : ℝ, 0 < θ₂ ∧ ∀ m, ∀ᶠ n in atTop,
        ∃ first : Fin ((sliceHistory Fs (sl (f n))).eventCount + 1),
          (sliceHistory Fs (sl (f n))).time first ≤ (sl (f n)).time - θ₂ /
            (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (F.map n (xW m)).val ∧
          ∀ w ∈ riemannianBallOf ((sliceSlab Fs (sl (f n))).flow.metric (sl (f n)).time)
            (F.map n (xW m)).val
            (Real.sqrt ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time
              (F.map n (xW m)).val))⁻¹,
            Nonempty (BackwardPointTrace (sliceHistory Fs (sl (f n))).toHistory first
              (Fin.last (sliceHistory Fs (sl (f n))).eventCount) (Fin.le_last first) w)) :
    False := by
  obtain ⟨phi, hadm, hphi⟩ := slice_pinching Hp
  have h1 := escape_ray_necks
    (fun i => (sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sliceHistory Fs (sl i)).time (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlab Fs (sl i)) Ctime
    ⟨Hp.C2, by linarith only [Hp.C2_ge_one]⟩ (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹)
    (fun i y t ht hq => sliceSlab_derivative Hp (sl i) Ctime _ hP2 le_rfl y t ht hq)
    (fun i y t ht hq v => sliceSlab_gradient Hp (sl i) _ le_rfl y t ht hq v)
    x hQ hqQ hqlim halpha (by linarith only [halpha1]) heps (fun i y hy => sliceSlab_canonical Hp (sl i) y hy)
    hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite hdist hhigh
  obtain ⟨hfin, γ, -, hiso, hblow, t₀, -, ht₀ρ, hnk⟩ := h1
  have hsec := escape_sec_nonneg
    (fun i => (sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sliceHistory Fs (sl i)).time (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlab Fs (sl i)) x hQ hadm
    (fun i => (hphi (sl i)).2.2) Pl F M hcanonical hQlim
  let _ : EMetricSpace Pl.M := Pl.emetricSpace
  let _ : MetricSpace Pl.M := EMetricSpace.toMetricSpace hfin
  obtain ⟨_, -, _, -, W, hW, hrest⟩ :=
    DifferentialGeometry.Geometry.Neck.cone_end_of_ray_necks Pl.metric (fun _ _ => rfl) hsec hrho γ hiso hblow halpha halpha1
      ht₀ρ hnk
  have key := terminal_slab_punctured_cone_end_exclusion_of_trace_chains_local
    (fun i => sliceHistory Fs (sl i)) (fun i => (sl i).time) (fun i => sliceSlab Fs (sl i))
    (fun i => sliceSlab_initial Fs (sl i)) (fun i => slice_preceding Fs (sl i)) Ctime
    (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹)
    (fun i => inv_pos.mpr (pow_pos (Hp.parameters.neckRadius_pos _ (sl i).positive.le) 2))
    (fun i j y t ht hq => sliceHistory_eventSlabsDerivative Hp (sl i) Ctime _ hP2 le_rfl j
      (Fin.castSucc_lt_last j) y t ht hq)
    (fun i y t ht hq => sliceSlab_derivative Hp (sl i) Ctime _ hP2 le_rfl y t ht hq)
    x hQ hqQ hadm (fun i j => (hphi (sl i)).1 j) (fun i => (hphi (sl i)).2.2) σ hκ hσlim hloc
    (fun i y hy => sliceSlab_canonical Hp (sl i) y hy) hf Pl F M hcanonical hradial hcompact
    W hW
  obtain ⟨qW, delta, hdelta, _, _, hK, hcover, xW, times, _, _, hx, _, hQW, hclow,
    ⟨B, _, hB⟩, hcone, _⟩ := hrest
  obtain ⟨θ₂, hθ₂, htr⟩ := htrace (fun n => (xW n : Pl.M))
    (by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hQW)
  refine key qW delta hdelta hK hcover hcone xW hx
    (by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hQW) θ₂ hθ₂ htr
    (((2 * alpha)⁻¹) ^ 2 / 8) (by positivity)
    (Eventually.of_forall fun n => by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hclow n)
    ⟨B, hB.mono fun n hn => by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hn⟩

end DifferentialGeometry.RicciFlow.LongTime
