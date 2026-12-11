module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Dist
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_capWindow_scalar_lower :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
        {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}, ε ≤ ε₀ → 2 ≤ m →
        ∀ {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b),
          S.hasCanonicalWindow → ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ < D →
            S.neck.scale / 2 ≤ metricScalarAt E.outputMetric (S.window x) := by
  obtain ⟨ε₀, hε₀, hb⟩ :=
    Surgery.StandardCap.exists_uniform_window_image_scalar_lower_bound_of_scaled_pullback
  refine ⟨ε₀, hε₀, ?_⟩
  intro P Q a s E fixed D m ε hε hm b S hcan x hx
  obtain ⟨x₀, δ, k, d, w, -, hinner, -⟩ := hcan
  exact hb w hε hm E.outputMetric S.window S.window_smooth S.neck.scale S.neck.scale_pos hinner
    x hx

theorem exists_not_ageZeroCapPoint_of_scalar_lt :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {e : Fin H.eventCount} {q : Surgery.Topology.CutoffParameters}
        (R : Surgery.Topology.GeometricCutoffRecord H e q), q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        (∀ b, (R.static b).hasCanonicalWindow) → ∀ {Dcap : ℝ}, Dcap + 1 ≤ q.modelRadius →
        ∀ z : (H.stage e.succ).Carrier,
          (∀ b, metricScalarAt (H.event e).outputMetric z < (R.static b).neck.scale / 2) →
          ¬ ∃ (b : (H.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
            z = (R.static b).window x ∧ ‖x.val‖ < Dcap + 1 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_capWindow_scalar_lower.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H e q R hacc hm hcan Dcap hD z hz
  rintro ⟨b, x, rfl, hx⟩
  have hlow := h (H.event e) hacc hm (R.static b) (hcan b) x (lt_of_lt_of_le hx hD)
  linarith [hz b]

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.inv_two_mul_sq_lt_static_scale {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (b : (H.event i).RetainedBoundaryIndex) :
    (2 * p.neckRadius (H.time i.succ) ^ 2)⁻¹ < (R.static b).neck.scale := by
  have ht : 0 ≤ H.time i.succ := H.time_nonneg i.succ
  have hn := R.nominal_small ⟨b.1.1⟩
  have hnpos := R.nominal_pos ⟨b.1.1⟩
  have hδ := p.delta_pos _ ht
  have hδ1 := p.delta_lt_one _ ht
  have hρ := p.neckRadius_pos _ ht
  have hr : R.nominalRadius ⟨b.1.1⟩ < p.neckRadius (H.time i.succ) := by
    refine hn.trans_le ?_
    have h2 : p.delta (H.time i.succ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hNlow : (p.neckRadius (H.time i.succ) ^ 2)⁻¹ < (R.neck b.1.1).scale := by
    rw [R.scale_eq b.1.1]
    exact inv_strictAnti₀ (pow_pos hnpos 2) (by nlinarith)
  have hNpos : 0 < (R.neck b.1.1).scale := (inv_pos.mpr (pow_pos hρ 2)).trans hNlow
  have hΛδα : p.recenterConstant * R.delta b.1.1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (R.delta_le b.1.1)
      (by linarith [p.recenterConstant_ge_four])).trans hΛδ
  have hhalf : 1 / 2 ≤ (R.static b).neck.scale / (R.neck b.1.1).scale := by
    have := (abs_le.mp ((R.recenter_scale_comparison b).trans hΛδα)).1
    linarith
  have hS : (R.neck b.1.1).scale / 2 ≤ (R.static b).neck.scale := by
    rw [le_div_iff₀ hNpos] at hhalf
    linarith
  have h2 : (2 * p.neckRadius (H.time i.succ) ^ 2)⁻¹ =
      (p.neckRadius (H.time i.succ) ^ 2)⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [h2]
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.capWindowPoint_of_ageZero (H : Surgery.Topology.RetainedCoreHistory.{u})
    {p : Surgery.Topology.CutoffParameters}
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (e : Fin H.eventCount) (z : (H.stage e.succ).Carrier) {Dcap θcap : ℝ} (hθ : 0 ≤ θcap)
    (hz : ∃ (b : (H.toHistory.event e).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      z = ((records e).static b).window x ∧ ‖x.val‖ < Dcap + 1) :
    H.CapWindowPoint records e.succ z (H.time e.succ) Dcap θcap := by
  obtain ⟨b, x, hzx, hx⟩ := hz
  unfold Surgery.Topology.RetainedCoreHistory.CapWindowPoint
  refine ⟨e, le_rfl, Surgery.Topology.BackwardPointTrace.singleton H.toHistory e.succ z, b, x, hzx, hx, ?_⟩
  rw [sub_self]
  exact mul_nonneg hθ (inv_nonneg.mpr ((records e).static b).neck.scale_pos.le)

theorem not_mem_capWindow_inner_of_not_ageZero {H : EventData.ObservedHistory.{u}}
    {e : Fin H.eventCount} {q : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H e q) {Dcap : ℝ}
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 9 < Dcap) {z : (H.stage e.succ).Carrier}
    (hnot : ¬ ∃ (b : (H.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
      z = (R.static b).window x ∧ ‖x.val‖ < Dcap + 1)
    (b : (H.event e).RetainedBoundaryIndex) :
    z ∉ (R.static b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  rintro ⟨x, hx, hzx⟩
  have hx' : ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 := hx
  exact hnot ⟨b, x, hzx.symm, by linarith⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.not_mem_capWindow_inner_of_not_capWindowPoint
    (H : Surgery.Topology.RetainedCoreHistory.{u}) {p : Surgery.Topology.CutoffParameters}
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (e : Fin H.eventCount) (z : (H.stage e.succ).Carrier) {Dcap θcap : ℝ} (hθ : 0 ≤ θcap)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 9 < Dcap)
    (hnot : ¬ H.CapWindowPoint records e.succ z (H.time e.succ) Dcap θcap)
    (b : (H.toHistory.event e).RetainedBoundaryIndex) :
    z ∉ ((records e).static b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} :=
  not_mem_capWindow_inner_of_not_ageZero (records e) hD
    (fun hz => hnot (H.capWindowPoint_of_ageZero records e z hθ hz)) b

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_succ_time (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount) :
    H.stageMetric e.succ (H.time e.succ) = (H.event e).outputMetric := by
  rw [H.stageMetric_initial, H.event_output]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_succ_le_of_eventually (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {pm : (H.stage e.castSucc).Carrier} {pp : (H.stage e.succ).Carrier}
    (hc : (H.event e).RegularCrossing pm pp) {B : ℝ}
    (hev : ∀ᶠ t in 𝓝[<] H.time e.succ, metricScalarAt (H.stageMetric e.castSucc t) pm ≤ B) :
    metricScalarAt (H.event e).outputMetric pp ≤ B := by
  let p' : (H.event e).incoming.terminalRegularOpen :=
    ⟨pm, hc.mem_terminalRegularRegion (H.event e)⟩
  have hc' : (H.event e).RegularCrossing p'.val pp := hc
  have hlim := (H.event e).terminal.tendsto_scalar p'
  have hle : metricScalarAt (H.event e).terminal.metric p' ≤ B := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hev] with t ht
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at ht
    exact ht
  rw [← hc'.scalar_eq (H.event e)]
  exact hle

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_succ_le_of_slab (H : EventData.ObservedHistory.{u}) (e : Fin H.eventCount)
    {pm : (H.stage e.castSucc).Carrier} {pp : (H.stage e.succ).Carrier}
    (hc : (H.event e).RegularCrossing pm pp) {v B : ℝ} (hv : v < H.time e.succ)
    (hslab : ∀ t' : ℝ, v < t' → H.time e.castSucc < t' → t' < H.time e.succ →
      metricScalarAt (H.stageMetric e.castSucc t') pm ≤ B) :
    metricScalarAt (H.event e).outputMetric pp ≤ B := by
  have hlt : max v (H.time e.castSucc) < H.time e.succ :=
    max_lt hv (H.time_strictMono e.castSucc_lt_succ)
  refine H.scalar_succ_le_of_eventually e hc ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  exact hslab t (lt_of_le_of_lt (le_max_left _ _) ht.1)
    (lt_of_le_of_lt (le_max_right _ _) ht.1) ht.2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.seed_scalar_le_of_smallParabolic (H : EventData.ObservedHistory.{u})
    {T aSeed : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) {p : (H.stageAt T).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r)
    (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (τ : Icc (0 : ℝ) H.horizon) (h1 : aSeed ≤ τ) (h2 : τ ≤ T) (k : Fin (H.eventCount + 1))
    (hk : H.activeStage τ = k) (hk1 : H.activeStage aSeed ≤ k) (hk2 : k ≤ H.activeStage T) :
    metricScalarAt (H.stageMetric k τ) (seedTrace.point k hk1 hk2) ≤ 3 / r ^ 2 := by
  obtain ⟨hr, a, hat, ha, htr⟩ := hsmall
  obtain rfl : a = aSeed := Subtype.ext (ha.trans hclock.symm)
  have hpp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage T) T) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨A, hA⟩ := htr p hpp
  obtain rfl : A = seedTrace := Subsingleton.elim _ _
  subst hk
  have hb := hA.1 τ h1 h2
  have hr3 : Real.sqrt 3 * r ≠ 0 := by positivity
  have habs := scalar_abs_le_div_sq_of_rm_bound _ _ hr3 hb
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp
  have hsq : (Real.sqrt 3 * r) ^ 2 = 3 * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hdim, hsq] at habs
  have h9 : (3 : ℝ) ^ 2 / (3 * r ^ 2) = 3 / r ^ 2 := by
    field_simp
  rw [h9] at habs
  exact (le_abs_self _).trans habs

end ObservedHistory

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hprot_of_not_ageZeroCapPoint (H : EventData.ObservedHistory.{u})
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
    {p : (H.stageAt T).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q θ Rad T₀ Dcap : ℝ} {q : Surgery.Topology.CutoffParameters}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 9 < Dcap)
    (hnot : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
      ∀ he : T₀ ≤ H.time e.succ,
        (¬ ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
          seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 =
            ((records e he).static b).window z ∧ ‖z.val‖ < Dcap + 1) ∧
        ¬ ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
          tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 =
            ((records e he).static b).window z ∧ ‖z.val‖ < Dcap + 1) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
      ∀ (he : T₀ ≤ H.time e.succ) b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he b
  have hn := hnot x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he
  exact ⟨not_mem_capWindow_inner_of_not_ageZero (records e he) hD hn.1 b,
    not_mem_capWindow_inner_of_not_ageZero (records e he) hD hn.2 b⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_hprot_of_scalar_lt :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}) {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
        {p : (H.stageAt T).Carrier}
        (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
          (H.activeStage_mono haT) p)
        (y : (H.stageAt s).Carrier) {Q θ Rad T₀ : ℝ} {q : Surgery.Topology.CutoffParameters}
        (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q),
        (∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
          ((records e he).static b).hasCanonicalWindow) →
        q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
        (∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
            (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
          ∀ (he : T₀ ≤ H.time e.succ) b,
            metricScalarAt (H.event e).outputMetric
                (seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2) <
              ((records e he).static b).neck.scale / 2 ∧
            metricScalarAt (H.event e).outputMetric
                (tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4) <
              ((records e he).static b).neck.scale / 2) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
            (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
          ∀ (he : T₀ ≤ H.time e.succ) b,
            seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
              tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_not_ageZeroCapPoint_of_scalar_lt.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H T aSeed s haT p seedTrace y Q θ Rad T₀ q records hcan hacc hm hDm hscal
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 9 < q.modelRadius - 1 := by linarith
  have hD1 : q.modelRadius - 1 + 1 ≤ q.modelRadius := by linarith
  refine H.hprot_of_not_ageZeroCapPoint haT seedTrace y records hD ?_
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he
  have hs := hscal x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he
  exact ⟨h (records e he) hacc hm (hcan e he) hD1 _ fun b => (hs b).1,
    h (records e he) hacc hm (hcan e he) hD1 _ fun b => (hs b).2⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_hprot_of_seed_slab_scalar :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}) {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
        {p : (H.stageAt T).Carrier} {r : ℝ},
        DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r → (aSeed : ℝ) = (T : ℝ) - r ^ 2 →
        ∀ (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
          (H.activeStage_mono haT) p)
        (y : (H.stageAt s).Carrier) {Q θ Rad T₀ B : ℝ} {q : Surgery.Topology.CutoffParameters}
        (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q),
        (∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
          ((records e he).static b).hasCanonicalWindow) →
        q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
        (∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
          2 * max (3 / r ^ 2) B < ((records e he).static b).neck.scale) →
        (∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s) (t' : ℝ),
            (v : ℝ) < t' → H.time e.castSucc < t' → t' < H.time e.succ →
            metricScalarAt (H.stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤ B) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
            (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
          ∀ (he : T₀ ≤ H.time e.succ) b,
            seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
              tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := EventData.ObservedHistory.exists_hprot_of_scalar_lt.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H T aSeed s haT p r hsmall hclock seedTrace y Q θ Rad T₀ B q records hcan hacc hm hDm
    hscale hslab
  refine h H haT seedTrace y records hcan hacc hm hDm ?_
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he b
  have hsc := hscale e he b
  have hmax1 : 3 / r ^ 2 ≤ max (3 / r ^ 2) B := le_max_left _ _
  have hmax2 : B ≤ max (3 / r ^ 2) B := le_max_right _ _
  refine ⟨?_, ?_⟩
  · have hτ1 : aSeed ≤ H.stageTime e.succ := by
      have hav' : (aSeed : ℝ) ≤ v := hav
      change (aSeed : ℝ) ≤ H.time e.succ
      exact hav'.trans hvτ.le
    have hτ2 : H.stageTime e.succ ≤ T := by
      change H.time e.succ ≤ (T : ℝ)
      exact (H.time_strictMono.monotone h2).trans (H.activeStage_time_le T)
    have hseed := H.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace
      (H.stageTime e.succ) hτ1 hτ2 e.succ (H.activeStage_stageTime e.succ)
      (h1.trans e.castSucc_lt_succ.le) h2
    change metricScalarAt (H.stageMetric e.succ (H.time e.succ)) _ ≤ _ at hseed
    rw [H.stageMetric_succ_time e] at hseed
    linarith
  · have hpt := H.scalar_succ_le_of_slab e (tr.crossing e h3 h4) hvτ
      (fun t' h₁ h₂ h₃ => hslab x hx v hav hvs hθv tr e h3 h4 t' h₁ h₂ h₃)
    linarith

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime.Dist
