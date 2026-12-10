module

public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.DistanceContracts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SmoothDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem terminal_edist_approx {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} (L : G.TerminalLimitMetric) (x y : G.terminalRegularOpen)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] s, riemannianEDistOf (G.flow.metric t) (x : P.Carrier) (y : P.Carrier) ≤
      riemannianEDistOf L.metric x y + ENNReal.ofReal δ := by
  by_cases htop : riemannianEDistOf L.metric x y = ⊤
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [htop, top_add]
    exact le_top
  · have heq : ENNReal.ofReal ((riemannianEDistOf L.metric x y).toReal + δ) =
        riemannianEDistOf L.metric x y + ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal htop]
    have hlt : riemannianEDistOf L.metric x y <
        ENNReal.ofReal ((riemannianEDistOf L.metric x y).toReal + δ) := by
      rw [heq]
      exact ENNReal.lt_add_right htop (ENNReal.ofReal_pos.2 hδ).ne'
    filter_upwards [L.eventually_riemannianEDistOf_lt x y hlt] with t ht
    rw [heq] at ht
    exact ht.le

theorem surgery_no_shortcut (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dc)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpprot : ∀ b, pp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hqprot : ∀ b, qp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
        riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp + ENNReal.ofReal δ := by
  obtain ⟨u, -, hu1, hu2⟩ := hp
  obtain ⟨w, -, hw1, hw2⟩ := hq
  subst hu1 hw1 hu2 hw2
  have hD4 := (H.event e).oldTerminal_edist_le_of_outside_canonical_cap_windows S hOld
    hcanonical hε hD u w hpprot hqprot
  have hout : H.stageMetric e.succ (H.time e.succ) = (H.event e).outputMetric := by
    rw [H.stageMetric_initial, H.event_output]
  rw [hout]
  filter_upwards [terminal_edist_approx (H.event e).terminal ((H.event e).oldTerminal u)
    ((H.event e).oldTerminal w) hδ] with t ht
  rw [stageMetric_castSucc_apply]
  rw [(H.event e).oldTerminal_eq u, (H.event e).oldTerminal_eq w] at ht
  exact ht.trans (add_le_add hD4 le_rfl)

theorem event_crossing_bound (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dc)
    {pm qm : (H.stage e.castSucc).Carrier} {pp qp : (H.stage e.succ).Carrier}
    (hp : (H.event e).RegularCrossing pm pp) (hq : (H.event e).RegularCrossing qm qp)
    (hpprot : ∀ b, pp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hqprot : ∀ b, qp ∉ (S b).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dc | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {t ℓ : ℝ} (hℓ : 0 < ℓ) (ht1 : H.time e.castSucc ≤ t) (ht2 : t < H.time e.succ)
    (hRic : ∀ t' ∈ Ioo t (H.time e.succ), ∀ z : (H.stage e.castSucc).Carrier,
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (H.stageMetric e.castSucc t') pm z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric e.castSucc t') qm z < ENNReal.ofReal ℓ) →
      ricciTensor (H.stageMetric e.castSucc t') z ξ ξ ≤
        (3 / ℓ ^ 2) * (H.stageMetric e.castSucc t').inner z ξ ξ) :
    riemannianEDistOf (H.stageMetric e.castSucc t) pm qm ≤
      riemannianEDistOf (H.stageMetric e.succ (H.time e.succ)) pp qp +
        ENNReal.ofReal ((8 / ℓ) * (H.time e.succ - t)) := by
  refine DifferentialGeometry.Analysis.Estimates.le_add_of_uniform_left_lipschitz_of_terminal_approx
    (f := fun t' => riemannianEDistOf (H.stageMetric e.castSucc t') pm qm)
    (div_nonneg (by norm_num) hℓ.le) ?_ ?_
  · intro t' ht'
    refine H.smooth_distance_distortion e.castSucc hℓ ht'.1 ht1 ?_
      (ht'.2.le.trans (H.time_le_horizon_at e.succ)) pm qm
      (fun τ hτ => hRic τ ⟨hτ.1, hτ.2.trans ht'.2⟩)
    intro e' he'
    obtain rfl : e = e' := Fin.castSucc_injective _ he'
    exact ht'.2
  · intro δ hδ
    obtain ⟨t', hf, ht'⟩ := ((H.surgery_no_shortcut e S hOld hcanonical hε hD hp hq
      hpprot hqprot hδ).and (Ioo_mem_nhdsLT ht2)).exists
    exact ⟨t', ⟨ht'.1.le, ht'.2⟩, hf⟩

theorem hevent_of_records (H : ObservedHistory.{u})
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
    {p : (H.stageAt T).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q θ Rad ℓ T₀ : ℝ} (hℓ : 0 < ℓ) (hT₀ : T₀ ≤ (s : ℝ) - θ / Q)
    {q : Surgery.Topology.CutoffParameters}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hOld : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprot : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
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
              {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hRic : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s) (t' : ℝ),
        (v : ℝ) < t' → H.time e.castSucc < t' → t' < H.time e.succ →
      ∀ z : (H.stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (riemannianEDistOf (H.stageMetric e.castSucc t')
            (seedTrace.point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2)) z <
            ENNReal.ofReal ℓ ∨
          riemannianEDistOf (H.stageMetric e.castSucc t')
            (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z < ENNReal.ofReal ℓ) →
        ricciTensor (H.stageMetric e.castSucc t') z ξ ξ ≤
          (3 / ℓ ^ 2) * (H.stageMetric e.castSucc t').inner z ξ ξ) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
      ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage s) (t : ℝ),
        (v : ℝ) ≤ t → H.time e.castSucc ≤ t → t < H.time e.succ →
      riemannianEDistOf (H.stageMetric e.castSucc t)
          (seedTrace.point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2))
          (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤
        riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2)
            (tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4) +
          ENNReal.ofReal (8 / ℓ * (H.time e.succ - t)) := by
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 t hvt ht1 ht2
  have hvτ : (v : ℝ) < H.time e.succ := lt_of_le_of_lt hvt ht2
  have he : T₀ ≤ H.time e.succ := hT₀.trans (hθv.trans hvτ.le)
  have hpr := hprot x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he
  exact H.event_crossing_bound e (records e he).static (hOld e he) (hcan e he) hacc hDm
    (seedTrace.crossing e _ _) (tr.crossing e h3 h4) (fun b => (hpr b).1) (fun b => (hpr b).2)
    hℓ ht1 ht2 (fun t' ht' z ξ hz =>
      hRic x hx v hav hvs hθv tr e h1 h2 h3 h4 t' (lt_of_le_of_lt hvt ht'.1)
        (lt_of_le_of_lt ht1 ht'.1) ht'.2 z ξ hz)

theorem terminal_edist_le_mul_of_hasUniformDistanceScalar {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a s : ℝ} (E : MetricCutCapEvent P Q a s) {C : ℝ≥0} (hE : E.HasUniformDistanceScalar C)
    (z w : E.old) :
    riemannianEDistOf E.terminal.metric (E.oldTerminal z) (E.oldTerminal w) ≤
      (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric (E.oldOutput z) (E.oldOutput w) := by
  refine ENNReal.le_of_forall_nnreal_lt fun N hN => ?_
  obtain ⟨G, hG, hLip⟩ := hE (E.oldTerminal w) N
  have hzN : min (riemannianEDistOf E.terminal.metric (E.oldTerminal z) (E.oldTerminal w))
      (N : ℝ≥0∞) = N := min_eq_right hN.le
  have hGz : G (E.oldOutput z) = (N : ℝ) := by
    rw [hG z, hzN]
    rfl
  have hGw : G (E.oldOutput w) = 0 := by
    rw [hG w, riemannianEDistOf_self, min_eq_left zero_le]
    rfl
  have h := hLip (E.oldOutput z) (E.oldOutput w)
  rw [hGz, hGw, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg N.coe_nonneg,
    ENNReal.ofReal_coe_nnreal] at h
  exact h

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
