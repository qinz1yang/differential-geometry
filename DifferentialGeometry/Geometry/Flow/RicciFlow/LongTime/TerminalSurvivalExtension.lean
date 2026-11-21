module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowPrefixTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitTwinScaleSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventSlabDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastSlabTraceTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaEventSlabEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedShift

@[expose] public section

section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (DepthExtendable)

namespace ObservedHistory

theorem depthExtensionBlock_of_derivativeSlots_and_separation
    {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters} {δb : ℕ → ℝ}
    {H : ℕ → RetainedCoreHistory.{u}}
    {records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      GeometricCutoffRecord (H n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (H n).toHistory i (pF n))
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    {a₀ : ℕ → ℝ} (hHI : ∀ n x, InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      (pF n).delta ((H n).time i.succ) ≤ δb n)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
        ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (T₀ n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hj : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (A : BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : standardCapWindow (p n).modelRadius),
      A.point j.succ le_rfl hl = ((records n j hj).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - (H n).time j.succ ≤ θcap n * (((records n j hj).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (y n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    {eps C1' C2' Cg : ℝ} {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, ts n ≤ Tn n) (has : ∀ n, aSeed n ≤ ts n)
    (pT : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (pT n))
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
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    {r : ℝ} (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀X : ℕ → ℝ) (ha₀X : ∀ n, 0 ≤ a₀X n)
    (hpinX : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (qX : ℕ → CutoffParameters) (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      GeometricCutoffRecord (Hs n) e (qX n))
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore)
    (hcanX : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
      ((recordsX n e he).static b).hasCanonicalWindow)
    (hDmX : ∀ n, StandardCap.transitionEnd + 10 < (qX n).modelRadius)
    (haccX : ∀ n : ℕ, (qX n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hmX : ∀ n, 2 ≤ (qX n).modelOrder)
    (hsepT : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (ts n : ℝ) - T / R n < (Hs n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((recordsX n e he).static b).neck.scale)
    (hfinX : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
        ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
          ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤) :
    ∃ (Cst : ℝ≥0),
    (∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) ∧
    (∀ σs : ℕ → ℕ, StrictMono σs → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Hs ts ys R σs T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σs i)).stageMetric
          ((Hs (σs i)).activeStage (ts (σs i))) (ts (σs i))) (ys (σs i))
          (A / Real.sqrt (R (σs i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σs i)).horizon),
        (w : ℝ) = ts (σs i) - T' / R (σs i) →
      ∀ (hwt : w ≤ ts (σs i))
        (Bt : BackwardPointTrace (Hs (σs i)) ((Hs (σs i)).activeStage w)
          ((Hs (σs i)).activeStage (ts (σs i)))
          ((Hs (σs i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σs i)).stageMetric ((Hs (σs i)).activeStage w) w)
          (Bt.point ((Hs (σs i)).activeStage w) le_rfl
            ((Hs (σs i)).activeStage_mono hwt)) ≤
          M * R (σs i)) →
      DepthExtendable Hs ts ys R σs (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1)))) := by
  have hceilQ := hceilQ_of_firstExit_sepT (eps := eps) (C1' := C1') (C2' := C2')
    (Ctime' := Ctime') (Cg := Cg) hC2 hr hend hGi hat hts Hs hHs Tn aSeed ts haT hsT has pT
    hsmall hclock seedTrace a₀X ha₀X hpinX ys R L hR hRlim hL hgood hwin hRa qX T₀X hT₀X recordsX
    hOldX hcanX hDmX haccX hmX hsepT hfinX
  have hextE := depthExtendable_of_lateHamiltonIvey hphi recordsF hHI hend hGi hcan hδF hqcan hpar
    hscale hbirthA hθcap hpinch hslab hat hts hderG hnot hT₀ hRt Hs ts ys R hHs hts' hys hRn hR
    hRlim Tn aSeed haT hsT has pT seedTrace L hL hgood hwin hC2 hr hsmall hclock a₀X ha₀X hpinX
    hRa qX T₀X hT₀X recordsX hOldX hcanX hDmX haccX hmX hsepT hfinX
  refine ⟨Ctime' * Real.toNNReal (max Cg 1) + Ctime' * Real.toNNReal (max Cg 1), ?_,
    hextend_lower Hs ts ys R hR hextE⟩
  intro A T Q hA hT hQ hstep
  exact RetainedCoreHistory.hsurvive_no (Cball := Q) hphi recordsF hHI hend hGi hcan hδF
    hqcan hpar hscale hbirthA hθcap hpinch hslab hat hts hderG hnot hT₀ hRt Hs ts ys R hHs hts' hys
    hRn hRlim (le_max_right _ _) (hceilQ Q hQ) A T hA hT (sideCond_no hQ hT hstep)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u})

abbrev finalE (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) : RetainedCoreHistory.{u} :=
  (K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
    ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT hTs

def finalPrefixRecord (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) {p : CutoffParameters}
    (e : Fin (K.finalE hfin hT hTs).toHistory.eventCount)
    (R : GeometricCutoffRecord K.toHistory
      (Fin.castLE (Nat.le_of_lt_succ (Fin.last K.eventCount).isLt) e) p) :
    GeometricCutoffRecord (K.finalE hfin hT hTs).toHistory e p :=
  GeometricCutoffRecord.extendHorizon (H := K.prefixAt (Fin.last K.eventCount)) T hT.le
    (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).closedPrefix T hT hTs)
    (K.horizon_slab_initial_metric hfin) (K.geometricCutoffRecordOfPrefix (Fin.last K.eventCount) R)

def finalPrefixRecords (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) {p : CutoffParameters}
    {T₀ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p) :
    ∀ e : Fin (K.finalE hfin hT hTs).toHistory.eventCount,
      T₀ ≤ (K.finalE hfin hT hTs).toHistory.time e.succ →
      GeometricCutoffRecord (K.finalE hfin hT hTs).toHistory e p :=
  fun e he => K.finalPrefixRecord hfin hT hTs e
    (records (Fin.castLE (Nat.le_of_lt_succ (Fin.last K.eventCount).isLt) e) he)

theorem finalPrefixRecords_hcan (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) {p : CutoffParameters}
    {T₀ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p)
    (hcan : ∀ i hi b, ((records i hi).static b).hasCanonicalWindow) :
    ∀ (e : Fin (K.finalE hfin hT hTs).toHistory.eventCount)
      (he : T₀ ≤ (K.finalE hfin hT hTs).toHistory.time e.succ) b,
      (((K.finalPrefixRecords hfin hT hTs records) e he).static b).hasCanonicalWindow :=
  fun e he b => hcan (Fin.castLE (Nat.le_of_lt_succ (Fin.last K.eventCount).isLt) e) he b

theorem inFixedHamiltonIveyRegion_terminalExtension (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) {a₀ : ℝ}
    (hpin : ∀ (τ' : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt τ').Carrier),
      InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (τ : Icc (0 : ℝ) (K.finalE hfin hT hTs).toHistory.horizon)
    (x : ((K.finalE hfin hT hTs).toHistory.stageAt τ).Carrier) :
    InFixedHamiltonIveyRegion ((K.finalE hfin hT hTs).toHistory.stageMetric
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) τ) (a₀ + τ) x := by
  let τ' : Icc (0 : ℝ) K.toHistory.horizon := ⟨τ, τ.2.1, τ.2.2.trans hTs.le⟩
  have hAτ : @Eq (Fin (K.toHistory.eventCount + 1))
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) (K.toHistory.activeStage τ') :=
    K.activeStage hfin hT hTs τ τ' rfl
  have h := K.toHistory.inFixedHamiltonIveyRegion_stage hpin τ'
    ((K.finalE hfin hT hTs).toHistory.activeStage τ) hAτ.symm x
  have hmv : (K.finalE hfin hT hTs).toHistory.stageMetric
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) τ =
      K.toHistory.stageMetric ((K.finalE hfin hT hTs).toHistory.activeStage τ) τ :=
    K.stageMetric hfin hT hTs _ _
  rw [hmv]
  exact h

theorem hfinX (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon)
    (E : ObservedHistory.{u}) (hE : E = (K.finalE hfin hT hTs).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (yE : (E.stageAt τ).Carrier) (yK : (K.toHistory.stageAt τ').Carrier) (hy : HEq yE yK)
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (hasK : aK ≤ τ') (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ τ) (hsTE : τ ≤ τ) (hasE : aE ≤ τ)
    (pTE : (E.stageAt τ).Carrier)
    (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage τ)
      (E.activeStage_mono haTE) pTE)
    (hseed : ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage τ)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2'))
    (hfinK : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
        (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
          (K.toHistory.activeStage_mono hsTK)) yK ≠ ⊤) :
    riemannianEDistOf (E.stageMetric (E.activeStage τ) τ)
        (seedE.point (E.activeStage τ) (E.activeStage_mono hasE) (E.activeStage_mono hsTE))
        yE ≠ ⊤ := by
  subst hE
  have hidxτ : @Eq (Fin (K.toHistory.eventCount + 1))
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) (K.toHistory.activeStage τ') :=
    K.activeStage hfin hT hTs τ τ' hττ
  have hmetτ : (K.finalE hfin hT hTs).toHistory.stageMetric
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) τ' =
      K.toHistory.stageMetric ((K.finalE hfin hT hTs).toHistory.activeStage τ) τ' :=
    K.stageMetric hfin hT hTs _ _
  have e2 := riemannianEDistOf_congr K.toHistory hidxτ τ' _ hmetτ
    (seedE.point ((K.finalE hfin hT hTs).toHistory.activeStage τ)
      ((K.finalE hfin hT hTs).toHistory.activeStage_mono hasE)
      ((K.finalE hfin hT hTs).toHistory.activeStage_mono hsTE)) yE _ yK
    (hseed τ τ' hττ _ _ (K.toHistory.activeStage_mono hasK)
      (K.toHistory.activeStage_mono hsTK)) hy
  have e3 := congrArg (fun w : ℝ => riemannianEDistOf
    ((K.finalE hfin hT hTs).toHistory.stageMetric
      ((K.finalE hfin hT hTs).toHistory.activeStage τ) w)
    (seedE.point ((K.finalE hfin hT hTs).toHistory.activeStage τ)
      ((K.finalE hfin hT hTs).toHistory.activeStage_mono hasE)
      ((K.finalE hfin hT hTs).toHistory.activeStage_mono hsTE)) yE) hττ
  exact fun h => hfinK (e2.symm.trans (e3.symm.trans h))

theorem finalSlab_derivativeBound (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {Ctime : ℝ≥0} {Q q T Tmax : ℝ} (hq : Q ≤ q) (hq0 : 0 ≤ q) (hT : T ≤ K.horizon)
    (hTm : T ≤ Tmax)
    (h : (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl)).DerivativeBoundBefore Ctime Q
      (min K.horizon Tmax)) :
    (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl)).DerivativeBoundBefore (2 * Ctime)
      (2 * q) T :=
  OrientedThreeStage.IncomingSlab.DerivativeBoundBefore.mono _ h (by
      have : Ctime ≤ 2 * Ctime := by
        rw [two_mul]; exact le_self_add
      exact this) (by linarith) (le_min hT hTm)

end RetainedCoreHistory

namespace ObservedHistory

theorem hsepT {r : ℝ} (hr : 0 < r)
    (K : ℕ → RetainedCoreHistory.{u}) (tK : ℕ → ℝ)
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < tK n) (htK : ∀ n, tK n < (K n).horizon)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (R : ℕ → ℝ) (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (ts : ∀ n, Icc (0 : ℝ)
      ((K n).finalE ((htl n).trans (htK n)) (htl n) (htK n)).toHistory.horizon)
    (hσ : ∀ n, (ts n : ℝ) = σ n)
    {qK : ℕ → CutoffParameters} {T₀K : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (qK n))
    (hsepK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          ((recordsK n i hi).static b).neck.scale) :
    ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (e : Fin ((K n).finalE ((htl n).trans (htK n)) (htl n) (htK n)).toHistory.eventCount)
        (he : T₀K n ≤ ((K n).finalE ((htl n).trans (htK n)) (htl n) (htK n)).toHistory.time
          e.succ) b,
        (ts n : ℝ) - T / R n <
          ((K n).finalE ((htl n).trans (htK n)) (htl n) (htK n)).toHistory.time e.succ →
        2 * max (3 / r ^ 2) (C * R n) <
          (((K n).finalPrefixRecords ((htl n).trans (htK n)) (htl n) (htK n) (recordsK n) e
            he).static b).neck.scale := by
  intro T hT C hC
  filter_upwards [hsepK T hT (C + 3 / r ^ 2) (by positivity), hR1] with n hn hRn
  intro e he b hlt
  have hlt' : (σ n : ℝ) - T / R n <
      (K n).time (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) e).succ := by
    rw [← hσ n]
    exact hlt
  exact (two_max_r_le hr hC hRn).trans_lt
    (hn (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) e) he b hlt')

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (DepthExtendable)

namespace ObservedHistory

theorem finalSurvExt_of_engine
    {K : ℕ → RetainedCoreHistory.{u}} {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R : ℕ → ℝ}
    (hevF : ∀ n, (K n).time (Fin.last (K n).eventCount) < (σ n : ℝ) ∧
      (σ n : ℝ) < (K n).horizon)
    {Ctime : ℝ≥0} {ε C1 C2 Cg : ℝ} (hC2 : 0 ≤ C2)
    {qK : ℕ → CutoffParameters} {T₀K : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (qK n)}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (qK n).modelOrder)
    (hT₀K : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - T / R n)
    (hT₀Kσ : ∀ n, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2)
    (hsepK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          ((recordsK n i hi).static b).neck.scale)
    {pF : ℕ → CutoffParameters}
    (recordsFK : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    (hδFK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {Q a₀K : ℕ → ℝ}
    (ha₀pos : ∀ n, 0 < a₀K n)
    (hHIK : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
      -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthAK : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀K n)) phi)
    (hpinchFK : ∀ n, Perelman.PhiAlmostNonnegative
      (((K n).finalSlab ((hevF n).1.trans (hevF n).2)).restrictIncoming le_rfl
        ((hevF n).1.trans (hevF n).2) le_rfl).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀K n)) phi)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (hslabT : ∀ n (i : Fin (K n).eventCount),
      ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time i.succ) (Tn n : ℝ)))
    (hderT : ∀ n, (((K n).finalSlab ((hevF n).1.trans (hevF n).2)).restrictIncoming le_rfl
        ((hevF n).1.trans (hevF n).2) le_rfl).DerivativeBoundBefore Ctime (Q n)
        (min (K n).horizon (Tn n : ℝ)))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2) (h1 : ∀ n, 1 ≤ (aSeed n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) 1)
    (hhalf : ∀ n, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hgoodK : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v)
      (hvs : v ≤ σ n), (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (yK n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z
          →
        (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z)
    (hRdef : ∀ n, R n = metricScalarAt ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n))
    (hRpos : ∀ n, 0 < R n) (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (σ n)) (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (yK n) ≠ ⊤)
    (hDmK : ∀ n, StandardCap.transitionEnd + 10 < (qK n).modelRadius)
    (hnot : ∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier),
      HEq (yK n) yG' →
      ¬ (∃ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (qK n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹)) :
    ∃ (Cst : ℝ≥0),
    (∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((K n).toHistory.stageMetric
            ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n) (A / Real.sqrt (R n)),
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            z ≤ Q * R n) →
        (K n).toHistory.isTracedRegion (σ n) (yK n) (A / Real.sqrt (R n)) (T / R n) (Kc * R n)) ∧
    (∀ σs : ℕ → ℕ, StrictMono σs → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable (fun n => (K n).toHistory) σ yK R σs T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((K (σs i)).toHistory.stageMetric
          ((K (σs i)).toHistory.activeStage (σ (σs i))) (σ (σs i))) (yK (σs i))
          (A / Real.sqrt (R (σs i))),
      ∀ (w : Icc (0 : ℝ) (K (σs i)).toHistory.horizon),
        (w : ℝ) = σ (σs i) - T' / R (σs i) →
      ∀ (hwt : w ≤ σ (σs i))
        (Bt : BackwardPointTrace (K (σs i)).toHistory ((K (σs i)).toHistory.activeStage w)
          ((K (σs i)).toHistory.activeStage (σ (σs i)))
          ((K (σs i)).toHistory.activeStage_mono hwt) x),
        metricScalarAt ((K (σs i)).toHistory.stageMetric ((K (σs i)).toHistory.activeStage w) w)
          (Bt.point ((K (σs i)).toHistory.activeStage w) le_rfl
            ((K (σs i)).toHistory.activeStage_mono hwt)) ≤
          M * R (σs i)) →
      DepthExtendable (fun n => (K n).toHistory) σ yK R σs
        (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1)))) := by
  have hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon := fun n =>
    (hevF n).1.trans (hevF n).2
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hact : ∀ n, (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount := fun n =>
    le_antisymm (Fin.le_last _) ((K n).toHistory.le_activeStage (σ n) _ (hevF n).1.le)
  let yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier := fun n =>
    cast (congrArg (fun m => ((K n).stage m).Carrier) (hact n)) (yK n)
  have hyG : ∀ n, HEq (yK n) (yG n) := fun n => (cast_heq _ _).symm
  let Hs : ℕ → ObservedHistory.{u} := fun n =>
    ((K n).finalE (hfin n) (hevF n).1 (hevF n).2).toHistory
  let ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon := fun n =>
    ((K n).prefixAt (Fin.last (K n).eventCount)).extendAtTime ((K n).prefixAt_time_last _)
      (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
      ((K n).horizon_slab_initial_metric (hfin n)) (hevF n).1 (hevF n).2
  have hHs' : ∀ n, Hs n = (((K n).prefixAt (Fin.last (K n).eventCount)).extendAt
      ((K n).prefixAt_time_last _) (((K n).finalSlab ((hevF n).1.trans (hevF n).2)).restrictIncoming
        le_rfl ((hevF n).1.trans (hevF n).2) le_rfl)
      ((K n).horizon_slab_initial_metric ((hevF n).1.trans (hevF n).2)) (hevF n).1 (hevF n).2).toHistory :=
    fun _ => rfl
  have hσ' : ∀ n, (ts n : ℝ) = σ n := fun _ => rfl
  have hAτ : ∀ n, @Eq (Fin ((K n).toHistory.eventCount + 1)) ((Hs n).activeStage (ts n))
      ((K n).toHistory.activeStage (σ n)) := fun n =>
    (K n).activeStage (hfin n) (hevF n).1 (hevF n).2 (ts n) (σ n) (hσ' n)
  let ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier := fun n =>
    cast (congrArg (fun m => ((K n).stage m).Carrier) (hAτ n).symm) (yK n)
  have hysK : ∀ n, HEq (ys n) (yK n) := fun n => cast_heq _ _
  have hys : ∀ n, HEq (ys n) (yG n) := fun n => (hysK n).trans (hyG n)
  obtain ⟨aE, haTE, pTE, seedE, haa, hseedE, hsmE, hclockE⟩ :=
    exists_seedSeq_hsmall hHs' hσ' Tn aSeed haT hsT has pT seedTrace hclock hsm hhalf
  have hgoodE := hgood_seq (haTK := haT) (hsTK := hsT) (hasK := has) (haTE := haTE)
    (hsTE := fun _ => le_rfl) (hasE := haTE) hHs' hσ' hysK haa hseedE hgoodK
  have hwinE := hwinE_of_clock (TnE := ts) (aE := aE) (fun _ => le_rfl) (fun _ => rfl)
    (by norm_num : (0 : ℝ) < 1 / 100) hclockE hRlim
  have hscalE := scal_of_extendAt
    (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
    (G := fun n => ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    (s := fun n => (K n).horizon) (t := fun n => (σ n : ℝ)) (y := yG)
    (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon_slab_initial_metric (hfin n))
    (fun n => (hevF n).1) (fun n => (hevF n).2) Hs ts ys
    (fun n => (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl).flow.scalar
      (σ n) (yG n)) rfl HEq.rfl hys (fun _ => rfl)
  have hRn : ∀ n, R n =
      (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl).flow.scalar
        (σ n) (yG n) := fun n =>
    (hRdef n).trans ((metricScalarAt_eq_of_finalExtension (K n) (hfin n) (hevF n).1 (hevF n).2 (ts n) (σ n)
      (hσ' n) (ys n) (yK n) (hysK n)).symm.trans (hscalE n))
  have hσ1 : ∀ n, 1 ≤ (σ n : ℝ) := fun n => by
    have := hhalf n; have := h1 n; have := hclock n; linarith
  have hq0 : ∀ n : ℕ, 0 ≤ max ((n : ℝ) + 1) (Q n) := fun n =>
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1).trans (le_max_left _ _)
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := hRlim.eventually_ge_atTop 1
  have hsum := depthExtensionBlock_of_derivativeSlots_and_separation (Ctime := Ctime) (phi := phi) hphi
    (D := fun n => (n : ℝ) + 1) (θcap := fun n => 1 - 1 / ((n : ℝ) + 2))
    (qcan := fun n => max ((n : ℝ) + 1) (Q n)) (s := fun n => (K n).horizon)
    (t := fun n => (σ n : ℝ)) (T₀ := T₀K) (p := qK) (pF := pF)
    (δb := fun n => 1 / ((n : ℝ) + 1))
    (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
    (records := fun n => (K n).prefixLateRecords (Fin.last (K n).eventCount) (recordsK n))
    (fun n i => (K n).geometricCutoffRecordOfPrefix (Fin.last (K n).eventCount)
      (recordsFK n (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) i)))
    (G := fun n => ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    (y := yG) (a₀ := a₀K) (fun n x => hHIK n x)
    (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon_slab_initial_metric (hfin n))
    (fun n => (K n).prefixLateRecords_hcan (Fin.last (K n).eventCount) (recordsK n)
      (hcanK n))
    (fun n i hi => hδFK n (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) i) hi)
    (fun n => le_max_left _ _) (fun n => ⟨hacc n, le_rfl, hrad n, hord n, le_rfl⟩)
    (fun n i hi b => hscaleK n (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) i)
      hi b)
    (hbirthAK.mono fun n h i hi b =>
      h (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) i) hi b)
    (fun n => le_rfl)
    (fun n => ⟨fun i => hpinchK n (Fin.castLE (Nat.le_of_lt_succ
      (Fin.last (K n).eventCount).isLt) i), hpinchFK n⟩)
    (fun n => (K n).prefix_eventSlabsDerivative (Fin.last (K n).eventCount) (le_max_right _ _)
      (fun i => le_trans (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.time_le_horizon_at
        i.succ) (le_trans (hevF n).1.le (hsT n))) (hslabT n))
    (fun n => (hevF n).1) (fun n => (hevF n).2)
    (fun n => (K n).finalSlab_derivativeBound (hfin n) (le_max_right _ _) (hq0 n)
      (hevF n).2.le (hsT n) (hderT n))
    (fun n => RetainedCoreHistory.capNot_mono ((K n).prefixAt (Fin.last (K n).eventCount))
      (Fin.last _) _ (yG n) le_rfl le_rfl
      ((K n).not_capWindowPoint_prefix_of_late (Fin.last (K n).eventCount) (recordsK n)
        (yG n) (hnot n (yG n) (hyG n))))
    (by
      intro B
      filter_upwards [hT₀K (max B 1) (lt_of_lt_of_le one_pos (le_max_right _ _))] with n hn
      change T₀K n ≤ (σ n : ℝ) - B / (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
        le_rfl).flow.scalar (σ n) (yG n)
      rw [← hRn n]
      have : B / R n ≤ max B 1 / R n :=
        div_le_div_of_nonneg_right (le_max_left _ _) (hRpos n).le
      linarith)
    (by
      change Tendsto (fun n => (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
        le_rfl).flow.scalar (σ n) (yG n) * (σ n : ℝ)) atTop atTop
      have hfun : (fun n => (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
          le_rfl).flow.scalar (σ n) (yG n) * (σ n : ℝ)) = fun n => R n * (σ n : ℝ) :=
        funext fun n => by rw [← hRn n]
      rw [hfun]
      refine tendsto_atTop_mono (fun n => ?_) hRlim
      have := hRpos n; have := hσ1 n
      nlinarith)
    Hs ts ys R rfl HEq.rfl hys hRn hRpos hRlim ((fun n => aE n) |> fun _ => ts) aE haTE
    (fun _ => le_rfl) haTE pTE seedE L hL hgoodE hwinE hC2 (by norm_num) hsmE hclockE a₀K
    (fun n => (ha₀pos n).le)
    (fun n τ x => (K n).inFixedHamiltonIveyRegion_terminalExtension (hfin n) (hevF n).1 (hevF n).2
      (hpin_kernel K recordsFK ha₀pos hHIK n) τ x)
    (fun n => by
      have h1' : (1 : ℝ) ≤ aE n := (h1 n).trans (haa n)
      have hR1' : (1 : ℝ) ≤ R n := by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith [hRr n]
      exact one_le_mul_of_one_le_of_one_le hR1' h1')
    qK T₀K (fun n => by rw [hclockE n]; exact hT₀Kσ n)
    (fun n => (K n).finalPrefixRecords (hfin n) (hevF n).1 (hevF n).2 (recordsK n))
    (fun n e _ => rfl)
    (fun n => (K n).finalPrefixRecords_hcan (hfin n) (hevF n).1 (hevF n).2 (recordsK n)
      (hcanK n))
    hDmK hacc (fun n => (Nat.le_add_left 2 n).trans (hord n))
    (hsepT (r := 1 / 100) (by norm_num) K (fun n => (σ n : ℝ)) (fun n => (hevF n).1)
      (fun n => (hevF n).2) σ R hR1 ts hσ' recordsK hsepK)
    (fun n => (K n).hfinX (hfin n) (hevF n).1 (hevF n).2 (Hs n) rfl (ts n) (σ n)
      (hσ' n) (ys n) (yK n) (hysK n) (Tn n) (aSeed n) (haT n) (hsT n) (has n) (pT n)
      (seedTrace n) (aE n) (haTE n) le_rfl (haTE n) (pTE n) (seedE n) (hseedE n) (hfinK n))
  obtain ⟨Cst, hsurvE, hextE⟩ := hsum
  exact ⟨Cst, exists_isTracedRegion_of_lastSlab_extension hHs' hσ' hysK hsurvE,
    depthExtendable_add_of_lastSlab_extension hHs' hσ' hysK hextE⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
