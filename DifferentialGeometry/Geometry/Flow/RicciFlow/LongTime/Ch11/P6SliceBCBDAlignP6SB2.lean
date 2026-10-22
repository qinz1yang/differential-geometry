import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KappaDriverCondP6KA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SliceBCBDP6SB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SelectionP6X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HscalCrossEventP6E

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood.FiniteHorn

universe u

namespace ObservedHistory

theorem slab_pos_of_activeStage_P6SB2 (H : ObservedHistory.{u}) (τ : Icc (0 : ℝ) H.horizon)
    (hlast : H.activeStage τ < Fin.last H.eventCount)
    (hin : H.time (H.activeStage τ) < τ) :
    ∃ j : Fin H.eventCount, H.time j.castSucc < (τ : ℝ) ∧ (τ : ℝ) < H.time j.succ := by
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlast)
  have hlt : (H.activeStage τ).val < H.eventCount := by
    rw [← hj]
    exact j.isLt
  have h1 := H.activeStage_before_next τ hlt
  have hfin : (⟨(H.activeStage τ).val + 1, by omega⟩ : Fin (H.eventCount + 1)) = j.succ := by
    apply Fin.ext
    change (H.activeStage τ).val + 1 = j.succ.val
    rw [Fin.val_succ, ← hj, Fin.val_castSucc]
  refine ⟨j, ?_, h1.trans_eq (congrArg H.time hfin)⟩
  rw [hj]
  exact hin

theorem hanchor0_rescale_P6SB2 {H : ℕ → ObservedHistory.{u}}
    {ts : ∀ n, Icc (0 : ℝ) (H n).horizon} {ys : ∀ n, ((H n).stageAt (ts n)).Carrier}
    {R R' : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hR' : ∀ n, 0 < R' n) {C : ℝ} (hC : 0 < C)
    (hle : ∀ᶠ n in atTop, R' n ≤ C * R n)
    (h' : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R' n)),
        metricScalarAt ((H n).stageMetric ((H n).activeStage (ts n)) (ts n)) z ≤ Q * R' n) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((H n).stageMetric ((H n).activeStage (ts n)) (ts n)) z ≤ Q * R n := by
  intro A hA
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  obtain ⟨Q, hQ, hev⟩ := h' (A * Real.sqrt C) (mul_pos hA hsC)
  refine ⟨max 2 (Q * C), le_max_left _ _, ?_⟩
  filter_upwards [hev, hle] with n hn hlen
  intro z hz
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
  have hsR' : 0 < Real.sqrt (R' n) := Real.sqrt_pos.mpr (hR' n)
  have hsq : Real.sqrt (R' n) ≤ Real.sqrt C * Real.sqrt (R n) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt hlen
  have hrad : A / Real.sqrt (R n) ≤ A * Real.sqrt C / Real.sqrt (R' n) := by
    rw [div_le_div_iff₀ hsR hsR']
    calc A * Real.sqrt (R' n) ≤ A * (Real.sqrt C * Real.sqrt (R n)) :=
          mul_le_mul_of_nonneg_left hsq hA.le
      _ = A * Real.sqrt C * Real.sqrt (R n) := by ring
  have h1 := hn z (riemannianBallOf_mono _ _ hrad hz)
  have hQ0 : 0 ≤ Q := by linarith
  calc _ ≤ Q * R' n := h1
    _ ≤ Q * (C * R n) := mul_le_mul_of_nonneg_left hlen hQ0
    _ = Q * C * R n := by ring
    _ ≤ max 2 (Q * C) * R n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hR n).le

theorem centerScalar_le_of_isTracedRegion_P6SB2 {H : ObservedHistory.{u}}
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {ρ τ K : ℝ}
    (h : H.isTracedRegion t p ρ τ K) (hK : 0 ≤ K) :
    metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ 9 * K := by
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ := by
    change riemannianEDistOf _ p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr h.radius_pos
  have h1 := scalar_le_of_normSq_le_P6E _ p (h.normSq_le p hp)
  rwa [abs_of_nonneg hK] at h1

theorem exists_kernelFrame_hanchor0_P6SB2 (Hs : ℕ → ObservedHistory.{u})
    {K : ℕ → RetainedCoreHistory.{u}} (hHs : Hs = fun n => (K n).toHistory)
    (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier)
    (hpos : ∀ n, ∃ j : Fin (Hs n).eventCount,
      (Hs n).time j.castSucc < (ts n : ℝ) ∧ (ts n : ℝ) < (Hs n).time j.succ)
    (R : ℕ → ℝ)
    (hRdef : ∀ n, R n = metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
      (ys n)) :
    ∃ (j : ∀ n, Fin (K n).eventCount) (yG : ∀ n, ((K n).stage (j n).castSucc).Carrier),
      (∀ n, (K n).time (j n).castSucc < (ts n : ℝ)) ∧
      (∀ n, (ts n : ℝ) < (K n).time (j n).succ) ∧ (∀ n, HEq (ys n) (yG n)) ∧
      (∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n)) ∧
      ((∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.base.metric (ts n))
            (yG n)
            (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n))),
          ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) z ≤
            Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n)) →
      ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) := by
  subst hHs
  obtain ⟨j, yG, hjt, htj, hyG, hsc⟩ := RetainedCoreHistory.eventInterior_data_P6X ts ys hpos
  have hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n) :=
    fun n => (hRdef n).trans (hsc n)
  exact ⟨j, yG, hjt, htj, hyG, hRn, fun hK =>
    hanchor0_obs_of_kernel_P6SB (t := fun n => (ts n : ℝ)) hjt htj ts (fun _ => rfl) ys yG hyG R
      hRn hK⟩

theorem hanchor0_driver_of_kernel_traced_P6SB2 (Hs : ℕ → ObservedHistory.{u})
    {K : ℕ → RetainedCoreHistory.{u}} (hHs : Hs = fun n => (K n).toHistory)
    (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier)
    {j : ∀ n, Fin (K n).eventCount} {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hjt : ∀ n, (K n).time (j n).castSucc < (ts n : ℝ))
    (htj : ∀ n, (ts n : ℝ) < (K n).time (j n).succ) (hyG : ∀ n, HEq (ys n) (yG n))
    (Rc : ℕ → ℝ) (hRc : ∀ n, 0 < Rc n)
    (hRcn : ∀ n, Rc n = ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (ρ τ : ℕ → ℝ)
    (htr : ∀ᶠ n in atTop,
      (Hs n).isTracedRegion (ts n) (ys n) (ρ n) (τ n) (K₀ * R n))
    (hK : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.base.metric (ts n))
          (yG n)
          (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n))),
        ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) z ≤
          Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n)) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n := by
  subst hHs
  have h' := hanchor0_obs_of_kernel_P6SB (t := fun n => (ts n : ℝ)) hjt htj ts (fun _ => rfl) ys yG
    hyG Rc hRcn hK
  have hC : (0 : ℝ) < 9 * K₀ + 1 := by linarith
  refine hanchor0_rescale_P6SB2 (H := fun n => (K n).toHistory) hR hRc hC ?_ h'
  filter_upwards [htr] with n hn
  have hKR : 0 ≤ K₀ * R n := mul_nonneg hK₀ (hR n).le
  have hc := centerScalar_le_of_isTracedRegion_P6SB2 hn hKR
  have hact : (K n).toHistory.activeStage (ts n) = (j n).castSucc :=
    (K n).activeStage_eq_of_mem_slab_P6SB (j n) (ts n) (hjt n).le (htj n)
  rw [(K n).scalar_of_incoming_P6X (j n) hact.symm (ts n) (yG n) (ys n) (hyG n), ← hRcn n] at hc
  nlinarith [hR n]

theorem exists_subseq_forall_depthExtendable_ofKernel_P6SB2
    (Hs : ℕ → ObservedHistory.{u}) {K : ℕ → RetainedCoreHistory.{u}}
    (hHs : Hs = fun n => (K n).toHistory) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) {Cst : ℝ≥0}
    (hsurvive : ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (hextend : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Hs ts ys R σ T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
          ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
          (A / Real.sqrt (R (σ i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
        (w : ℝ) = ts (σ i) - T' / R (σ i) →
      ∀ (hwt : w ≤ ts (σ i))
        (Bt : BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
          ((Hs (σ i)).activeStage (ts (σ i)))
          ((Hs (σ i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
          (Bt.point ((Hs (σ i)).activeStage w) le_rfl
            ((Hs (σ i)).activeStage_mono hwt)) ≤
          M * R (σ i)) →
      DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Integral.Measure.riemannianVolumeMeasure ThreeModel ((Hs n).stageAt (ts n)).Carrier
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
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))))
    {ε : ℝ} (hε : 0 < ε) (hεX : ε ≤ crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ crossingNeckAccuracy.{u}) {C1s C2s Cs : ℝ}
    {qs : ℕ → ℝ} (hqs : ∀ n, qs n ≤ Cs * R n)
    (hwitC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε)
    {Ctime : ℝ≥0} {Cq : ℝ} {qcan : ℕ → ℝ} (hqcan : ∀ n, qcan n ≤ Cq * R n)
    (hderivC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v')
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ^ 2)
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
        ∀ (tr₁ : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₁)
          (tr₂ : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₂),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n)
    (hpos : ∀ n, ∃ j : Fin (Hs n).eventCount,
      (Hs n).time j.castSucc < (ts n : ℝ) ∧ (ts n : ℝ) < (Hs n).time j.succ)
    (hRdef : ∀ n, R n = metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
      (ys n))
    (hK : ∀ (j : ∀ n, Fin (K n).eventCount) (yG : ∀ n, ((K n).stage (j n).castSucc).Carrier),
      (∀ n, (K n).time (j n).castSucc < (ts n : ℝ)) →
      (∀ n, (ts n : ℝ) < (K n).time (j n).succ) → (∀ n, HEq (ys n) (yG n)) →
      (∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n)) →
      ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.base.metric (ts n))
            (yG n)
            (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n))),
          ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) z ≤
            Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (ts n) (yG n)):
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → DepthExtendable Hs ts ys R σ T  := by
  obtain ⟨j, yG, hjt, htj, hyG, hRn, himp⟩ :=
    exists_kernelFrame_hanchor0_P6SB2 Hs hHs ts ys hpos R hRdef
  exact exists_subseq_forall_depthExtendable_kappaC_P6KA Hs ts ys R hR
    hRlim hsurvive (himp (hK j yG hjt htj hyG hRn)) hextend hr₀ hw hseed hκ ρnc hradii hkappaC hPhi
    hpinch hε hεX hεN hqs hwitC hqcan hderivC hbcadC

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
