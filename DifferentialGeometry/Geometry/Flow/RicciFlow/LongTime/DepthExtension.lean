module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionWitnessControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WitnessDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaDepthSchedule
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedBallSurvivalDistance
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Topology.Compactness.SubsequenceUniformBoundAtLeastOne
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarControl

public section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem seed_trace_distance_le_of_hamiltonIvey (H : EventData.ObservedHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (y : (H.stageAt σ).Carrier) {R L ρ θ K r ℓ aP : ℝ}
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hbound : ∀ a : ℝ, 1 ≤ a → ∀ R ν : ℝ, (R, ν) ∈ fixedHamiltonIveyRegion a → -ν ≤ Phi R)
    (hpinJ : ∀ (k : Fin (H.eventCount + 1)) (τ : ℝ), τ ∈ H.stageDomain k → (σ : ℝ) - θ ≤ τ →
      τ ≤ σ → ∀ q : (H.stage k).Carrier,
        Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric k τ) (aP + τ) q)
    (haP : 1 ≤ aP + ((σ : ℝ) - θ))
    (htr : H.isTracedRegion σ y ρ θ K) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hrad : r + Real.exp (3 * Phi (9 * K) * θ) * ℓ ≤ ρ)
    (hdist : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y ρ,
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ), (σ : ℝ) - θ ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage σ) (H.activeStage_mono hvs) x,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT)))
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R))
    (x₁ : (H.stageAt σ).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y r)
    (j : Fin H.eventCount) (hjσ : j.castSucc ≤ H.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace H j.castSucc (H.activeStage σ) hjσ x₁)
    (v : ℝ) (hvθ : (σ : ℝ) - θ ≤ v) (hvσ : v ≤ σ) (hv1 : H.time j.castSucc ≤ v)
    (hv2 : v < H.time j.succ) (x : (H.stage j.castSucc).Carrier)
    (hx : riemannianEDistOf ((H.event j).incoming.flow.metric v)
      (tr.point j.castSucc le_rfl hjσ) x < ENNReal.ofReal ℓ)
    (τ : ℝ) (hτθ : (σ : ℝ) - θ ≤ τ) (hτσ : τ ≤ σ) (hτ1 : H.time j.castSucc < τ)
    (hτ2 : τ < H.time j.succ) (haτ : (aSeed : ℝ) ≤ τ)
    (h1 : H.activeStage aSeed ≤ j.castSucc) (h2 : j.castSucc ≤ H.activeStage Tn) :
    riemannianEDistOf ((H.event j).incoming.flow.metric τ)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  have hdom : v ∈ H.stageDomain j.castSucc := by
    simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show v ∈ Ico (H.time j.castSucc) (H.time j.succ) from ⟨hv1, hv2⟩)
  have hz : riemannianEDistOf (H.stageMetric j.castSucc v) (tr.point j.castSucc le_rfl hjσ) x <
      ENNReal.ofReal ℓ := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hx
  obtain ⟨x', hx', -, A, hA, -⟩ := H.survives_of_traced_ball σ y hPhi hbound hpinJ haP htr
    hK hℓ hrad x₁ hx₁ j.castSucc hjσ tr v hvθ hvσ hdom x hz
  have h0 : (0 : ℝ) ≤ τ := (H.time_nonneg _).trans hτ1.le
  let τI : Icc (0 : ℝ) H.horizon := ⟨τ, h0, hτσ.trans σ.2.2⟩
  have hact : H.activeStage τI = j.castSucc := H.activeStage_eq_castSucc j τI hτ1.le hτ2
  have hav : aSeed ≤ τI := haτ
  have hvs : τI ≤ σ := hτσ
  obtain ⟨A', hA'⟩ := Local.exists_trace_of_eq_first H hact.symm hjσ (H.activeStage_mono hvs) A
  have hs := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace hact (H.activeStage_mono hav)
    (H.activeStage_mono (hvs.trans hsT)) h1 h2
  have hpt : HEq (A'.point (H.activeStage τI) le_rfl (H.activeStage_mono hvs)) x :=
    hA'.trans (heq_of_eq hA)
  have h := hdist x' hx' τI hav hvs hτθ A'
  rw [Local.edist_stage_eq j hact τ _ _ _ x hs hpt] at h
  exact h

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_subseq_forall_depthExtendable_of_anyTime
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) {Cst : ℝ≥0}
    (hsurvive : ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n)
    (hextend : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → EventData.ObservedHistory.DepthExtendable Hs ts ys R σ T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
          ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
          (A / Real.sqrt (R (σ i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
        (w : ℝ) = ts (σ i) - T' / R (σ i) →
      ∀ (hwt : w ≤ ts (σ i))
        (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
          ((Hs (σ i)).activeStage (ts (σ i)))
          ((Hs (σ i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
          (Bt.point ((Hs (σ i)).activeStage w) le_rfl
            ((Hs (σ i)).activeStage_mono hwt)) ≤
          M * R (σ i)) →
      EventData.ObservedHistory.DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ) (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappaC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))))
    {ε : ℝ} (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hbcadC : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ →
        ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T K : ℝ, -σ' < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * Dw / Real.sqrt (R n))
          (T / R n) (K * R n)) →
        ∀ᶠ n in map φ atTop,
        ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
        ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₁)
          (tr₂ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₂),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n)
    {C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, ts n ≤ Tn n) (has : ∀ n, aSeed n ≤ ts n)
    (p : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedTrace n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
                ((Hs n).activeStage_mono (hsT n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    (hKh : Hs = fun n => (K n).toHistory) (r : ℕ → ℝ)
    (hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (ts n : ℝ))
    (htime : ∀ᶠ n in atTop, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ᶠ n in atTop, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (p n) (r n))
    (hclock : ∀ᶠ n in atTop, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ᶠ n in atTop, ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion
        ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ') (a₀ + τ') x)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ)
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q n))
    (hcan : ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
      ((recordsK n i hi).static b).hasCanonicalWindow)
    (hord : ∀ᶠ n in atTop, 2 ≤ (q n).modelOrder)
    (hrad : ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        (ts n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale)
    (hT₀ : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (ts n : ℝ) - T / R n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ((∀ᶠ n in atTop, (q n).modelAccuracy ≤ ε₀) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable Hs ts ys R σ T) := by
  subst hKh
  obtain ⟨ε₀, hε₀, hW⟩ := exists_spatialCanonicalWitness_with_capTubeNeckChart_and_abs_deriv_le_of_dist_le.{u}
  refine ⟨ε₀, hε₀, fun hacc => ?_⟩
  obtain ⟨hwC, hdC⟩ := hW K ts ys R r L Tn aSeed haT hsT has p seedTrace hhalf
    htime hR hL hsmall hclock hRr ha₀ hpin q T₀ recordsK hcan hacc hord hrad hsep hT₀ hgood hwin
  exact EventData.ObservedHistory.exists_subseq_forall_depthExtendable_kappaC _ ts ys R hR hRlim hsurvive hanchor0
    hextend hr₀ hw hseed hκ ρnc hradii hkappaC hPhi hpinch hε hεX hεN (Cs := 4)
    (qs := fun n => 4 * R n) (fun _ => le_rfl) hwC (Cq := 4) (qcan := fun n => 4 * R n)
    (fun _ => le_rfl) hdC hbcadC

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventually_backward_trace_distance_le_of_depthExtendable (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hdistC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (ha1 : ∀ n, 1 ≤ (aSeed n : ℝ))
    (aP : ℕ → ℝ) (haP : ∀ n, 0 ≤ aP n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s) (aP n + s) x)
    (hDext : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∀ᶠ n in atTop,
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
        v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
        (tr : Surgery.Topology.BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
        riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
        ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
            (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ∀ τ : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ τ → τ ≤ v →
          (Kh n).time j'.castSucc < τ →
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric τ)
              ((seedTrace n).point j'.castSucc h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨Phi, hPhi, hbound⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
      (a₀ := 1) one_pos
  have hM : 0 ≤ max Rad 0 := le_max_right _ _
  have hθ : 0 < max B 0 - σ₁ + 1 := by linarith [le_max_right B 0]
  set θb : ℝ := max B 0 - σ₁ + 1 with hθbdef
  set D : ℝ := Dw + 2 * (Dd + max Rad 0) + 1 with hDdef
  have hD : 0 < D := by rw [hDdef]; linarith
  obtain ⟨C₀, -, hfin⟩ := DifferentialGeometry.Topology.exists_const_ge_one_eventually_of_subseq_tail (P := fun n (_ : ℝ) =>
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
          v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
        ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Dw / Real.sqrt (R n)),
        ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
          (tr : Surgery.Topology.BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
        ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
          (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              ((seedTrace n).point j'.castSucc h1 h2) w ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
          ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
              (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
          ∀ τ : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ τ → τ ≤ v →
            (Kh n).time j'.castSucc < τ →
            riemannianEDistOf (((Kh n).event j').incoming.flow.metric τ)
                ((seedTrace n).point j'.castSucc h1 h2) x ≤
              riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                  ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                    ((Kh n).activeStage_mono (hsT n))) (y n) +
                ENNReal.ofReal (L n / Real.sqrt (R n))) (by
    intro φ hφ
    obtain ⟨ψ, hψ, hdx⟩ := hDext φ hφ
    obtain ⟨K, hK, htr⟩ := hdx θb hθ (2 * D) (by positivity)
    have hφψ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
    have htr' : ∀ᶠ n in map (φ ∘ ψ) atTop, (Kh n).isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (θb / R n) (K * R n) := Filter.eventually_map.mpr htr
    have hfoot := hdistC (φ ∘ ψ) (hφ.comp hψ) D θb K hD hθ hK htr'
    have hRt : Tendsto R atTop atTop :=
      tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hE := (DifferentialGeometry.Analysis.eventually_exp_pinching_mul_inv_le_two
      hPhi.quotientTendsto hRt hK hθ).filter_mono hφψ
    have hW := (hwin θb hθ).filter_mono hφψ
    have hL0 := (hL.eventually_ge_atTop 0).filter_mono hφψ
    refine ⟨ψ, hψ, 1, ?_⟩
    change ∀ᶠ m in map (φ ∘ ψ) atTop, (fun n => ∀ C : ℝ, 1 ≤ C →
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
          v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
        ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Dw / Real.sqrt (R n)),
        ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
          (tr : Surgery.Topology.BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
        ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
          (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              ((seedTrace n).point j'.castSucc h1 h2) w ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
          ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
              (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
          ∀ τ : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ τ → τ ≤ v →
            (Kh n).time j'.castSucc < τ →
            riemannianEDistOf (((Kh n).event j').incoming.flow.metric τ)
                ((seedTrace n).point j'.castSucc h1 h2) x ≤
              riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                  ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                    ((Kh n).activeStage_mono (hsT n))) (y n) +
                ENNReal.ofReal (L n / Real.sqrt (R n))) m
    filter_upwards [htr', hfoot, hE, hW, hL0] with n htri hfi hEi hWi hLi
    intro _ _ j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w _hwseed hwnear hRw x hx τ hτ hτv
      hτ1
    have hRn := hR n
    have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
    have hRw0 : 0 < ((Kh n).event j').incoming.flow.scalar v w := hRn.trans_le hRw
    have hℓ : 0 < (Dd + max Rad 0) / Real.sqrt (R n) := div_pos (by linarith) hsR
    have hrad' : Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w) ≤
        max Rad 0 / Real.sqrt (R n) :=
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hM hsR (Real.sqrt_le_sqrt hRw))
    have hzx : riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) x <
          ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) :=
      calc riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) x
          ≤ riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              (tr.point j'.castSucc le_rfl hjσ) w +
            riemannianEDistOf (((Kh n).event j').incoming.flow.metric v) w x :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (Dd / Real.sqrt (R n)) +
              ENNReal.ofReal (max Rad 0 / Real.sqrt (R n)) :=
            ENNReal.add_lt_add hwnear (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrad'))
        _ = ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) := by
            rw [← ENNReal.ofReal_add (div_nonneg hDd.le hsR.le) (div_nonneg hM hsR.le),
              ← add_div]
    have hB : B / ((Kh n).event j').incoming.flow.scalar v w ≤ max B 0 / R n :=
      (div_le_div_of_nonneg_right (le_max_left _ _) hRw0.le).trans
        (div_le_div_of_nonneg_left (le_max_right _ _) hRn hRw)
    have hθR : θb / R n = max B 0 / R n - σ₁ / R n + 1 / R n := by
      rw [hθbdef]
      ring
    have h1R : 0 < 1 / R n := one_div_pos.2 hRn
    have hB0 : 0 ≤ max B 0 / R n := div_nonneg (le_max_right _ _) hRn.le
    have hvθ : (σ n : ℝ) - θb / R n ≤ v := by linarith
    have hτθ : (σ n : ℝ) - θb / R n ≤ τ := by linarith
    have hvσ : v ≤ (σ n : ℝ) := by
      have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
      linarith
    have hpinJ : ∀ (k : Fin ((Kh n).eventCount + 1)) (t : ℝ), t ∈ (Kh n).stageDomain k →
        (σ n : ℝ) - θb / R n ≤ t → t ≤ σ n → ∀ q : ((Kh n).stage k).Carrier,
          Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric k t) (aP n + t) q := by
      intro k t hdom htθ htσ q
      have h1n := ha1 n
      let tI : Icc (0 : ℝ) (Kh n).horizon := ⟨t, by linarith, htσ.trans (σ n).2.2⟩
      have hk : (Kh n).activeStage tI = k := ((Kh n).mem_stageDomain_iff tI k).mp hdom
      subst hk
      exact hpin n tI q
    have haP' : 1 ≤ aP n + ((σ n : ℝ) - θb / R n) := by linarith [haP n, ha1 n]
    have hDM : 0 ≤ (Dd + max Rad 0) / Real.sqrt (R n) := hℓ.le
    have hrad : Dw / Real.sqrt (R n) +
        Real.exp (3 * Phi (9 * (K * R n)) * (θb / R n)) * ((Dd + max Rad 0) / Real.sqrt (R n)) ≤
        D / Real.sqrt (R n) := by
      have e1 := mul_le_mul_of_nonneg_right hEi hDM
      have e3 : Dw / Real.sqrt (R n) + 2 * ((Dd + max Rad 0) / Real.sqrt (R n)) +
          1 / Real.sqrt (R n) = D / Real.sqrt (R n) := by rw [hDdef]; ring
      have e4 : 0 ≤ 1 / Real.sqrt (R n) := div_nonneg zero_le_one hsR.le
      linarith
    have htrD : (Kh n).isTracedRegion (σ n) (y n) (D / Real.sqrt (R n)) (θb / R n) (K * R n) :=
      htri.mono_radius (div_pos hD hsR) (div_le_div_of_nonneg_right (by linarith) hsR.le)
    have hcl := seed_trace_distance_le_of_hamiltonIvey (Kh n) (haT n) (hsT n) (has n) (seedTrace n)
      (y n) hPhi hbound hpinJ haP' htrD (mul_nonneg hK hRn.le) hℓ hrad hfi x₁ hx₁ j' hjσ tr v
      hvθ hvσ hv1.le hv2 x hzx τ hτθ (hτv.trans hvσ) hτ1 (lt_of_le_of_lt hτv hv2)
      (hWi.trans hτθ) h1 h2
    refine hcl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact hfin

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
