module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedFamily
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciRiemannNorm

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem traces_to_bottom (H : EventData.ObservedHistory.{u}) {ae t : Icc (0 : ℝ) H.horizon}
    (het : ae ≤ t) {τ r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hexp : Real.exp (9 * K * τ) < 2) (hwin : (t : ℝ) - ae ≤ τ * r ^ 2)
    {y : (H.stageAt t).Carrier}
    (Y : BackwardPointTrace H (H.activeStage ae) (H.activeStage t) (H.activeStage_mono het) y)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : ae ≤ v) (hvt : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) (20 * r),
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
        (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ K / r ^ 2)
    (hbar : ∀ (i : Fin H.eventCount) (hf : H.activeStage ae ≤ i.castSucc)
        (hl : i.succ ≤ H.activeStage t) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric
        (Y.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      ∀ (x : (H.event i).incoming.terminalRegularOpen) (y : (H.stage i.succ).Carrier),
        y ∈ U → (H.event i).RegularCrossing x.val y → U ⊆ interior (range (H.event i).oldOutput)) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hev : ae ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (Y.point (H.activeStage v) (H.activeStage_mono hev) (H.activeStage_mono hvt)) (2 * r),
        Nonempty (BackwardPointTrace H (H.activeStage ae) (H.activeStage v)
          (H.activeStage_mono hev) z) := by
  intro v hev hvt z hz
  by_cases hlt : ae < v
  · have hpos : 0 < (v : ℝ) - ae := sub_pos.mpr hlt
    have hr2 : 0 < r ^ 2 := by positivity
    set τv : ℝ := ((v : ℝ) - ae) / r ^ 2 with hτv
    have hτv0 : 0 < τv := div_pos hpos hr2
    have hτvr : τv * r ^ 2 = (v : ℝ) - ae := by rw [hτv]; field_simp
    have hτvle : τv ≤ τ := by
      rw [hτv, div_le_iff₀ hr2]
      have : (v : ℝ) ≤ t := hvt
      linarith
    have hexpv : Real.exp (9 * K * τv) < 2 := by
      have h9 := mul_le_mul_of_nonneg_left hτvle (by positivity : (0 : ℝ) ≤ 9 * K)
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr h9) hexp
    let Yv := Y.restrictLast (H.activeStage_mono hev) (H.activeStage_mono hvt)
    have hTR := traced_family_of_trace H hev hτv0 hr hK hexpv Yv
      (fun w haw hwv q hq => hbound w haw (hwv.trans hvt) q hq)
      (fun i hf hl U hU => hbar i hf (hl.trans (H.activeStage_mono hvt)) U hU)
      v (by rw [hτvr]; linarith) le_rfl
    obtain ⟨-, -, a, hav, ha, hball⟩ := hTR
    have hae : a = ae := Subtype.ext (by rw [ha, hτvr]; ring)
    subst hae
    obtain ⟨A, -⟩ := hball z hz
    exact ⟨A⟩
  · have hve : v = ae := le_antisymm (not_lt.mp hlt) hev
    subst hve
    exact ⟨BackwardPointTrace.singleton H (H.activeStage v) z⟩

theorem boot (H : EventData.ObservedHistory.{u}) {a' ae t a : Icc (0 : ℝ) H.horizon}
    (ha'e : a' ≤ ae) (het : ae ≤ t) (hta : t ≤ a) (ha' : a' ≤ a)
    {y : (H.stageAt a).Carrier}
    (Y : BackwardPointTrace H (H.activeStage a') (H.activeStage a) (H.activeStage_mono ha') y)
    {ρ B c r d : ℝ} (hr : 0 < r) (hc : 0 < c) (hcB : 16 * max B 1 * c ≤ 1)
    (hwin : (t : ℝ) - ae ≤ c * r ^ 2)
    (hRm : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a' ≤ v) (hva : v ≤ a),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hva)) ρ,
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
        (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ B / r ^ 2)
    (hTr : ∀ (v : Icc (0 : ℝ) H.horizon) (hev : ae ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (Y.point (H.activeStage v) (H.activeStage_mono (ha'e.trans hev))
            (H.activeStage_mono (hvt.trans hta))) ρ,
        Nonempty (BackwardPointTrace H (H.activeStage ae) (H.activeStage v)
          (H.activeStage_mono hev) z))
    {q : (H.stageAt t).Carrier}
    (Q : BackwardPointTrace H (H.activeStage ae) (H.activeStage t) (H.activeStage_mono het) q)
    (hq : riemannianEDistOf (H.stageMetric (H.activeStage t) t)
      (Y.point (H.activeStage t) (H.activeStage_mono (ha'e.trans het))
        (H.activeStage_mono hta)) q < ENNReal.ofReal d)
    (hd : d + r < ρ / 2) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hev : ae ≤ v) (hvt : v ≤ t),
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
        (Y.point (H.activeStage v) (H.activeStage_mono (ha'e.trans hev))
          (H.activeStage_mono (hvt.trans hta)))
        (Q.point (H.activeStage v) (H.activeStage_mono hev) (H.activeStage_mono hvt)) <
        ENNReal.ofReal (d + r) := by
  intro v hev hvt
  set B' : ℝ := max B 1 with hB'
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos hB'1
  set C : ℝ := 3 * B' * c with hCdef
  have hC : 0 < C := by positivity
  let Yt := traceRestrict (Y.restrictLast (H.activeStage_mono (ha'e.trans het))
    (H.activeStage_mono hta)) (H.activeStage_mono ha'e) (H.activeStage_mono het)
  set dt := (riemannianEDistOf (H.stageMetric (H.activeStage t) t)
    (Y.point (H.activeStage t) (H.activeStage_mono (ha'e.trans het))
      (H.activeStage_mono hta)) q).toReal with hdt_def
  have hdt : dt < d := ENNReal.toReal_lt_of_lt_ofReal hq
  have hdt0 : 0 ≤ dt := ENNReal.toReal_nonneg
  have htae0 : 0 ≤ (t : ℝ) - ae := sub_nonneg.mpr het
  have h16 : 16 * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hB'1 (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith
  have hE : 16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - ae) ≤ r := by
    have h1 : Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - ae) =
        Real.sqrt (C / 3 * ((t : ℝ) - ae)) := (Real.sqrt_mul (by positivity) _).symm
    have h2 : C / 3 * ((t : ℝ) - ae) ≤ (r / 16) ^ 2 := by
      have e : C / 3 = B' * c := by rw [hCdef]; ring
      rw [e]
      have h3 : B' * c * ((t : ℝ) - ae) ≤ B' * c * (c * r ^ 2) :=
        mul_le_mul_of_nonneg_left hwin (by positivity)
      have h4 : (16 * B' * c) * (16 * c) ≤ 1 * 1 :=
        mul_le_mul hcB h16 (by positivity) (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
      nlinarith
    have h3 : Real.sqrt (C / 3 * ((t : ℝ) - ae)) ≤ r / 16 :=
      calc _ ≤ Real.sqrt ((r / 16) ^ 2) := Real.sqrt_le_sqrt h2
        _ = r / 16 := Real.sqrt_sq (by positivity)
    rw [mul_assoc, h1]
    linarith
  have hS : Real.sqrt (3 * ((t : ℝ) - ae) / C) ≤ r := by
    have h1 : 3 * ((t : ℝ) - ae) / C ≤ r ^ 2 := by
      rw [div_le_iff₀ hC, hCdef]
      have : c * r ^ 2 ≤ B' * (c * r ^ 2) := by
        have := mul_le_mul_of_nonneg_right hB'1 (by positivity : (0 : ℝ) ≤ c * r ^ 2)
        linarith
      nlinarith
    calc _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h1
      _ = r := Real.sqrt_sq hr.le
  have hq' : riemannianEDistOf (H.stageMetric (H.activeStage t) t)
      (Y.point (H.activeStage t) (H.activeStage_mono (ha'e.trans het))
        (H.activeStage_mono hta)) q < ENNReal.ofReal ρ :=
    lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
  have hroom : dt + 16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - ae) < ρ / 2 := by linarith
  have hR0 : dt + 16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - ae) +
      Real.sqrt (3 * ((t : ℝ) - ae) / C) < ρ := by linarith
  have hRic : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : ae ≤ w) (hwt : w ≤ t), (ae : ℝ) < w →
      ∀ z : (H.stageAt w).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage w) w)
          (Yt.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwt)) z <
          ENNReal.ofReal ρ →
      ∀ x : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      ricciTensor (H.stageMetric (H.activeStage w) w) z x x ≤
        C / ((w : ℝ) - ae) * (H.stageMetric (H.activeStage w) w).inner z x x := by
    intro w haw hwt hlt z hz x
    have hb := hRm w (ha'e.trans haw) (hwt.trans hta) z hz
    have hB0 : 0 ≤ B / r ^ 2 := (Real.sqrt_nonneg _).trans hb
    have hR : ricciTensor (H.stageMetric (H.activeStage w) w) z x x ≤
        3 * (B / r ^ 2) * (H.stageMetric (H.activeStage w) w).inner z x x := by
      have h1 := abs_ricciTensor_apply_le_finrank_mul_norm (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (H.stageMetric (H.activeStage w) w) z x
      have hfin : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
      rw [hfin] at h1
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num))
        (metric_inner_self_nonneg (H.stageMetric (H.activeStage w) w) z x)))
    have hg := metric_inner_self_nonneg (H.stageMetric (H.activeStage w) w) z x
    have hsub : 0 < (w : ℝ) - ae := sub_pos.mpr hlt
    have hcoef : 3 * (B / r ^ 2) ≤ C / ((w : ℝ) - ae) := by
      rw [le_div_iff₀ hsub, hCdef]
      have hwle : (w : ℝ) - ae ≤ c * r ^ 2 := by
        have : (w : ℝ) ≤ t := hwt
        linarith
      have h1 : 3 * (B / r ^ 2) * ((w : ℝ) - ae) ≤ 3 * (B / r ^ 2) * (c * r ^ 2) :=
        mul_le_mul_of_nonneg_left hwle (by linarith)
      have h2 : 3 * (B / r ^ 2) * (c * r ^ 2) = 3 * B * c := by field_simp
      have h3 : 3 * B * c ≤ 3 * B' * c := by nlinarith
      linarith
    exact hR.trans (mul_le_mul_of_nonneg_right hcoef hg)
  have hboot := dist_trace_boot H het Yt Q hC (by linarith) hq' hroom hR0
    (fun w haw hwt z hz => hTr w haw hwt z hz) hRic v hev hvt
  have hsv := Real.sqrt_nonneg ((v : ℝ) - ae)
  have hsC : 0 ≤ 16 * Real.sqrt (C / 3) := by positivity
  refine lt_of_le_of_lt hboot ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  have := mul_nonneg hsC hsv
  rw [mul_sub]
  linarith

theorem ball_subset (H : EventData.ObservedHistory.{u}) (v : Icc (0 : ℝ) H.horizon)
    {p z : (H.stageAt v).Carrier} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : riemannianEDistOf (H.stageMetric (H.activeStage v) v) p z < ENNReal.ofReal α)
    (hγ : α + β ≤ γ) :
    riemannianBallOf (H.stageMetric (H.activeStage v) v) z β ⊆
      riemannianBallOf (H.stageMetric (H.activeStage v) v) p γ := by
  intro q hq
  change riemannianEDistOf (H.stageMetric (H.activeStage v) v) p q < ENNReal.ofReal γ
  calc riemannianEDistOf (H.stageMetric (H.activeStage v) v) p q
      ≤ riemannianEDistOf (H.stageMetric (H.activeStage v) v) p z +
          riemannianEDistOf (H.stageMetric (H.activeStage v) v) z q :=
        riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal α + ENNReal.ofReal β := ENNReal.add_lt_add h hq
    _ = ENNReal.ofReal (α + β) := (ENNReal.ofReal_add hα hβ).symm
    _ ≤ ENNReal.ofReal γ := ENNReal.ofReal_le_ofReal hγ

end DifferentialGeometry.RicciFlow.LongTime

end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hU_of_parts {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hBig : ∀ σ ℓ wst A : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst → 0 < A →
      ∃ B T₁ b₁ : ℝ, 0 < B ∧ 0 < T₁ ∧ 0 < b₁ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₁ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (r : ℝ), 0 < r → r ≤ b₁ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon), a ≤ u → (u : ℝ) - r ^ 2 ≤ a →
      ∀ (y : (N.stageAt a).Carrier) (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
        (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
        (a' : ℝ) = a - ℓ * r ^ 2 →
        (∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
          hasSmallParabolicCurvature N w
            (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
            (σ * r) ∧
          ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r)) →
        ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage w) w)
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa)) (A * r),
            Real.sqrt (normSq0S (N.stageMetric (N.activeStage w) w) q 4
              (metricRm04At (N.stageMetric (N.activeStage w) w) q)) ≤ B / r ^ 2 ∧
            metricScalarAt (N.stageMetric (N.activeStage w) w) q ≤ B / r ^ 2 ∧
            SectionalBoundedBelowAt (N.stageMetric (N.activeStage w) w) q (-(r ^ 2)⁻¹))
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    (hrc : ∃ Trc : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      Trc ≤ (F.tower.history n).toHistory.time i.succ →
      Hp.parameters.recenterConstant *
        Hp.parameters.delta ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2) :
    ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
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
        (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) (20 * r),
            Real.sqrt (normSq0S (N.stageMetric (N.activeStage v) v) q 4
              (metricRm04At (N.stageMetric (N.activeStage v) v) q)) ≤ B / r ^ 2) →
        (∀ (i : Fin N.eventCount) (hf : N.activeStage a ≤ i.castSucc)
            (hl : i.succ ≤ N.activeStage u) (U : Set (N.stage i.succ).Carrier),
          U ⊆ riemannianBallOf (N.event i).outputMetric
            (X.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) → IsPreconnected U →
          (∀ y ∈ U, metricScalarAt (N.event i).outputMetric y ≤ (9 * B) / r ^ 2) →
          ∀ (x : (N.event i).incoming.terminalRegularOpen) (y : (N.stage i.succ).Carrier),
            y ∈ U → (N.event i).RegularCrossing x.val y →
            U ⊆ interior (range (N.event i).oldOutput)) →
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
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) (20 * r),
              Real.sqrt (normSq0S (N.stageMetric (N.activeStage v) v) q 4
                (metricRm04At (N.stageMetric (N.activeStage v) v) q)) ≤ B / r ^ 2) ∧
          (∀ (i : Fin N.eventCount) (hf : N.activeStage ae ≤ i.castSucc)
              (hl : i.succ ≤ N.activeStage u) (U : Set (N.stage i.succ).Carrier),
            U ⊆ riemannianBallOf (N.event i).outputMetric
              ((X.concat Z).point i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) →
            IsPreconnected U →
            (∀ y ∈ U, metricScalarAt (N.event i).outputMetric y ≤ (9 * B) / r ^ 2) →
            ∀ (x : (N.event i).incoming.terminalRegularOpen) (y : (N.stage i.succ).Carrier),
              y ∈ U → (N.event i).RegularCrossing x.val y →
              U ⊆ interior (range (N.event i).oldOutput)) ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2) := by
  obtain ⟨Trc, hrcT⟩ := hrc
  intro σ ℓ wst hσ hσ1 hℓ hwst
  obtain ⟨B, T₁, b₁, hB, hT₁, hb₁, hBigI⟩ := hBig σ ℓ wst 50 hσ hσ1 hℓ hwst (by norm_num)
  set KY : ℝ := 25 * B / 4 with hKY
  have hKY0 : 0 < KY := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set τ : ℝ := Real.log 2 / (18 * KY) with hτdef
  have hτ0 : 0 < τ := by positivity
  have hexp : Real.exp (9 * KY * τ) < 2 := by
    have e : 9 * KY * τ = Real.log 2 / 2 := by rw [hτdef]; field_simp; ring
    rw [e]
    calc Real.exp (Real.log 2 / 2) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith only [hlog])
      _ = 2 := Real.exp_log (by norm_num)
  have hM : 0 < 16 * max B 1 := by positivity
  set c : ℝ := min ℓ (min (min (25 * τ / 4) (1 / (16 * max B 1))) 1) with hcdef
  have hc0 : 0 < c := lt_min hℓ (lt_min (lt_min (by positivity) (by positivity)) one_pos)
  have hcℓ : c ≤ ℓ := min_le_left _ _
  have hcτ : c ≤ 25 * τ / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcM : c ≤ 1 / (16 * max B 1) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hcB : 16 * max B 1 * c ≤ 1 := by
    calc 16 * max B 1 * c ≤ 16 * max B 1 * (1 / (16 * max B 1)) :=
          mul_le_mul_of_nonneg_left hcM hM.le
      _ = 1 := by field_simp
  refine ⟨B, c, 2 * B + 2, min b₁ (1 / 2), max (max T₁ 1) (2 * Trc), hB, hc0, hcℓ,
    (by linarith only [hB]), lt_min hb₁ (by norm_num),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro s N u hTu hus x r hr hrb a hau X hua hbud hRmX hbarX hsecX y hy hseed
  obtain ⟨a', ha', Y, ha'eq, hstrip⟩ := hseed
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hsq : Real.sqrt (u : ℝ) ^ 2 = u := Real.sq_sqrt hu0
  have hrb1 : r ≤ b₁ * Real.sqrt u := le_trans hrb (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Real.sqrt_nonneg _))
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2u : r ^ 2 ≤ (u : ℝ) / 4 := by
    have h1 : r ≤ 1 / 2 * Real.sqrt u :=
      le_trans hrb (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ hr.le h1 2
    nlinarith only [h2, hsq]
  have hcr : c * r ^ 2 ≤ r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc1 hr2.le
    linarith only [this]
  have hae0 : 0 ≤ (a : ℝ) - c * r ^ 2 := by
    have : (u : ℝ) - r ^ 2 ≤ a := hua
    linarith only [hu0, hr2u, hcr, this]
  let ae : Icc (0 : ℝ) N.horizon :=
    ⟨(a : ℝ) - c * r ^ 2, hae0, (sub_le_self _ (by positivity)).trans a.2.2⟩
  have haeval : (ae : ℝ) = a - c * r ^ 2 := rfl
  have haa : ae ≤ a := show (a : ℝ) - c * r ^ 2 ≤ a from sub_le_self _ (by positivity)
  have ha'e : a' ≤ ae := by
    change (a' : ℝ) ≤ (a : ℝ) - c * r ^ 2
    rw [ha'eq]
    have := mul_le_mul_of_nonneg_right hcℓ hr2.le
    linarith only [this]
  have hBigY := hBigI s u (((le_max_left T₁ 1).trans (le_max_left _ _)).trans hTu) hus r hr
    hrb1 a hau hua y a' ha' Y ha'eq hstrip
  have hTrc : Trc ≤ (ae : ℝ) := by
    change Trc ≤ (a : ℝ) - c * r ^ 2
    have h1 : 2 * Trc ≤ (u : ℝ) := (le_max_right _ _).trans hTu
    have : (u : ℝ) - r ^ 2 ≤ a := hua
    linarith only [h1, this, hr2u, hcr]
  have hbarY := strip_barrier_slice Hp hscale hrcT s (B := B) (C₀ := 2 * B + 2) (r := r)
    (ρ := 50 * r) (by positivity) hr (by nlinarith only [hB, sq_nonneg B]) ha'e haa hTrc
    (fun m i hi h => hbud m i hi h) Y (fun w haw hwa q hq => (hBigY w haw hwa q hq).2.1)
  let Yae := traceRestrict Y (N.activeStage_mono ha'e) (N.activeStage_mono haa)
  have e20 : (20 : ℝ) * (5 * r / 2) = 50 * r := by ring
  have eK : KY / (5 * r / 2) ^ 2 = B / r ^ 2 := by rw [hKY]; field_simp; ring
  have hwin : (a : ℝ) - ae ≤ τ * (5 * r / 2) ^ 2 := by
    rw [haeval]
    have h1 := mul_le_mul_of_nonneg_right hcτ hr2.le
    have e : τ * (5 * r / 2) ^ 2 = 25 * τ / 4 * r ^ 2 := by ring
    rw [e]
    linarith only [h1]
  have htb := traces_to_bottom N haa (by positivity) hKY0 hexp hwin Yae
    (fun v hav hvt q hq => by
      rw [e20] at hq
      rw [eK]
      exact (hBigY v (ha'e.trans hav) hvt q hq).1)
    (fun i hf hl U hU _ _ _ _ _ _ => hbarY i hf hl U (by rw [e20] at hU; exact hU))
  have hYa : Y.point (N.activeStage a) (N.activeStage_mono (ha'e.trans haa))
      (N.activeStage_mono (le_refl a)) = y := Y.endpoint_eq
  have hxa : X.point (N.activeStage a) le_rfl (N.activeStage_mono hau) ∈
      riemannianBallOf (N.stageMetric (N.activeStage a) a)
        (Yae.point (N.activeStage a) (N.activeStage_mono haa) (N.activeStage_mono (le_refl a)))
        (2 * (5 * r / 2)) := by
    change riemannianEDistOf (N.stageMetric (N.activeStage a) a)
      (Y.point (N.activeStage a) (N.activeStage_mono (ha'e.trans haa))
        (N.activeStage_mono (le_refl a))) _ < _
    rw [hYa, riemannianEDistOf_comm]
    exact lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith only [hr.le]))
  let Z := Classical.choice (htb a haa (le_refl a) _ hxa)
  have hdist := boot N ha'e haa (le_refl a) ha' Y (ρ := 5 * r) (d := r / 2) hr hc0 hcB
    (by rw [haeval]; linarith only [])
    (fun v hav hva q hq => (hBigY v hav hva q
      (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hr.le])))).1)
    (fun v hev hvt z hz => htb v hev hvt z (by rw [show (2 : ℝ) * (5 * r / 2) = 5 * r by ring]; exact hz))
    Z
    (by
      rw [hYa, riemannianEDistOf_comm]
      exact hy)
    (by linarith only [hr])
  have hin : ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a) {β : ℝ}, 0 ≤ β →
      β ≤ 20 * r →
      riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) β ⊆
      riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (Y.point (N.activeStage v) (N.activeStage_mono (ha'e.trans hav))
          (N.activeStage_mono hva)) (50 * r) := by
    intro v hav hva β hβ0 hβ
    exact ball_subset N v (by positivity) hβ0 (hdist v hav hva)
      (by linarith only [hβ, hr.le])
  have hout : ∀ (i : Fin N.eventCount) (hf : N.activeStage ae ≤ i.castSucc)
      (hl : i.succ ≤ N.activeStage a),
      riemannianBallOf (N.event i).outputMetric
          (Z.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) ⊆
        riemannianBallOf (N.event i).outputMetric
          (Y.point i.succ ((N.activeStage_mono ha'e).trans (hf.trans i.castSucc_lt_succ.le)) hl)
          (50 * r) := by
    intro i hf hl
    let e : Icc (0 : ℝ) N.horizon := ⟨N.time i.succ, N.time_nonneg _, N.time_le_horizon_at _⟩
    have hae : ae ≤ e :=
      (time_lt_of_activeStage_lt N ae i.succ (hf.trans_lt i.castSucc_lt_succ)).le
    have hea : e ≤ a := (N.time_strictMono.monotone hl).trans (N.activeStage_time_le a)
    have hej : N.activeStage e = i.succ := N.activeStage_at_time i.succ
    have key : ∀ (j : Fin (N.eventCount + 1)) (hj : N.activeStage e = j)
        (h1 : N.activeStage ae ≤ j) (h1' : N.activeStage a' ≤ j) (h2 : j ≤ N.activeStage a),
        riemannianBallOf (N.stageMetric j e) (Z.point j h1 h2) (20 * r) ⊆
          riemannianBallOf (N.stageMetric j e) (Y.point j h1' h2) (50 * r) := by
      intro j hj h1 h1' h2
      subst hj
      exact hin e hae hea (by positivity) le_rfl
    have hb := key i.succ hej (hf.trans i.castSucc_lt_succ.le)
      ((N.activeStage_mono ha'e).trans (hf.trans i.castSucc_lt_succ.le)) hl
    have hmetricE : N.stageMetric i.succ e = (N.event i).outputMetric :=
      (N.stageMetric_initial i.succ).trans (N.event_output i).symm
    rw [hmetricE] at hb
    exact hb
  refine ⟨ae, haa, Z, haeval, ?_, ?_, ?_, ?_⟩
  · intro v hav hvu q hq
    rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact (hBigY v (ha'e.trans hav) hva q (hin v hav hva (by positivity) le_rfl hq)).1
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact hRmX v hav' hvu q hq
  · intro i hf hl U hU hpc hsc x' y' hy' hcr'
    by_cases hia : i.succ ≤ N.activeStage a
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ hia] at hU
      exact hbarY i hf hia U (hU.trans (hout i hf hia))
    · have hai : N.activeStage a ≤ i.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hia)
      rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _
        (hai.trans i.castSucc_lt_succ.le)] at hU
      exact hbarX i hai hl U hU hpc hsc x' y' hy' hcr'
  · intro v hav hvu q hq
    rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact (hBigY v (ha'e.trans hav) hva q
        (hin v hav hva hr.le (by linarith only [hr.le]) hq)).2.2
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact hsecX v hav' hvu q hq
  · intro v hav hva q hq
    exact (hBigY v (ha'e.trans hav) hva q (hin v hav hva hr.le (by linarith only [hr.le]) hq)).2.1

end DifferentialGeometry.RicciFlow.LongTime

end

end
