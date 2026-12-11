module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventDistanceComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ComponentRicciDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalPath
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold Bundle TopologicalSpace DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem incoming_dist_le_terminal_of_ricci
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {b e a c C ℓ : ℝ}
    (G : P.IncomingSlab b e) (L : G.TerminalLimitMetric)
    (hbc : b ≤ c) (hce : c < e) (hac : a ≤ c) (hC : 0 < C) (hℓ : 0 ≤ ℓ)
    (x y : G.terminalRegularOpen)
    (hterminal : riemannianEDistOf L.metric x y ≤ ENNReal.ofReal ℓ)
    (hRic : ∀ v ∈ Ioo c e, ∀ z : P.Carrier, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (G.flow.metric v) x.val z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C)) ∨
        riemannianEDistOf (G.flow.metric v) y.val z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C))) →
      ricciTensor (G.flow.metric v) z w w ≤
        C / (v - a) * (G.flow.metric v).inner z w w) :
    riemannianEDistOf (G.flow.metric c) x.val y.val ≤
      ENNReal.ofReal (ℓ + 16 * Real.sqrt (C / 3) *
        (Real.sqrt (e - a) - Real.sqrt (c - a))) := by
  have happrox (ℓ' : ℝ) (hℓ' : ℓ < ℓ') :
      (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal +
          16 * Real.sqrt (C / 3) * Real.sqrt (c - a) ≤
        ℓ' + 16 * Real.sqrt (C / 3) * Real.sqrt (e - a) ∧
      riemannianEDistOf (G.flow.metric c) x.val y.val ≠ ⊤ := by
    let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : G.terminalRegularOpen → Type _) :=
      ⟨L.metric.toRiemannianMetric⟩
    have hlt : riemannianEDist DifferentialGeometry.Topology.Manifold.Background.ThreeModel x y < ENNReal.ofReal ℓ' :=
      hterminal.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hℓ.trans_lt hℓ')).mpr hℓ')
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hlen' : metricPathELength L.metric γ 0 1 < ENNReal.ofReal ℓ' := hlen
    let γ' : ℝ → P.Carrier := Subtype.val ∘ γ
    have hγ' : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ' :=
      (contMDiff_subtype_val (n := 1)).comp hγ
    have hdist (v : ℝ) : riemannianEDistOf (G.flow.metric v) x.val y.val ≤
        metricPathELength (G.flow.metric v) γ' 0 1 := by
      have hh := edistOf_le_metricPathELength (G.flow.metric v) zero_le_one hγ'.contMDiffOn
      simpa only [γ', Function.comp_apply, hγ0, hγ1] using hh
    have hlenfin (v : ℝ) : metricPathELength (G.flow.metric v) γ' 0 1 ≠ ⊤ := by
      rw [DifferentialGeometry.Geometry.pathLength_eq_ofReal_arcLength _ hγ']
      exact ENNReal.ofReal_ne_top
    have hfin (v : ℝ) : riemannianEDistOf (G.flow.metric v) x.val y.val ≠ ⊤ :=
      ne_top_of_le_ne_top (hlenfin v) (hdist v)
    have hyc : y.val ∈ connectedComponent x.val := by
      apply edistOf_ball_subset_connCompOpen (G.flow.metric c) x.val
        ((riemannianEDistOf (G.flow.metric c) x.val y.val).toReal + 1)
      exact (ENNReal.lt_ofReal_iff_toReal_lt (hfin c)).mpr (by linarith)
    let S := terminalPathSolution L
    have hS := terminalPathSolution_isSolution L
    have hcont := continuousOn_pathLength S hS
      (a := c) (b := e) (fun _ hv => ⟨hbc.trans hv.1, hv.2⟩) hγ
    have hcR : ContinuousOn (fun v => (metricPathELength (S.metric v) γ 0 1).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v - a)) (Icc c e) := by
      apply ContinuousOn.add
      · intro v hv
        have hfin' : metricPathELength (S.metric v) γ 0 1 ≠ ⊤ := by
          rw [DifferentialGeometry.Geometry.pathLength_eq_ofReal_arcLength _ hγ]
          exact ENNReal.ofReal_ne_top
        exact (ENNReal.continuousAt_toReal hfin').comp_continuousWithinAt
          (f := fun z => metricPathELength (S.metric z) γ 0 1) (hcont v hv)
      · fun_prop
    have hbound : ∀ v ∈ Ioo c e,
        (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal +
            16 * Real.sqrt (C / 3) * Real.sqrt (c - a) ≤
          (metricPathELength (S.metric v) γ 0 1).toReal +
            16 * Real.sqrt (C / 3) * Real.sqrt (v - a) := by
      intro v hv
      have hh := dist_le_of_ricci_inv_time_component G.flow G.equation hC hac hv.1.le
        (fun z hz => ⟨hbc.trans hz.1, hz.2.trans_lt hv.2⟩)
        (fun z hz => ⟨hbc.trans_lt hz.1, hz.2.trans_lt hv.2⟩)
        (fun _ _ => RiemannianMetricComplete.of_compact _) x.val y.val hyc
        (fun z hz => hRic z ⟨hz.1, hz.2.trans_lt hv.2⟩)
      have hmetric : S.metric v = (G.flow.metric v).restrictOpen G.terminalRegularOpen :=
        L.extendedMetric_before hv.2
      rw [hmetric, metricPathELength_restrictOpen _ _ _ hγ]
      exact hh.trans (add_le_add (ENNReal.toReal_mono (hlenfin v) (hdist v)) le_rfl)
    have hclosed := le_on_closure hbound continuousOn_const
      (by rw [closure_Ioo hce.ne]; exact hcR)
      (x := e) (by rw [closure_Ioo hce.ne]; exact ⟨hce.le, le_rfl⟩)
    have hterminalmetric : S.metric e = L.metric := L.extendedMetric_terminal
    rw [hterminalmetric] at hclosed
    exact ⟨hclosed.trans (add_le_add (ENNReal.toReal_lt_of_lt_ofReal hlen').le le_rfl), hfin c⟩
  have hfin := (happrox (ℓ + 1) (by linarith)).2
  have hreal : (riemannianEDistOf (G.flow.metric c) x.val y.val).toReal ≤
      ℓ + 16 * Real.sqrt (C / 3) * (Real.sqrt (e - a) - Real.sqrt (c - a)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hh := (happrox (ℓ + ε) (by linarith)).1
    linarith
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section
open Set Manifold TopologicalSpace DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def traceEDist (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t} {p q : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) : ℝ≥0∞ :=
  riemannianEDistOf (H.stageMetric (H.activeStage v) v)
    (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
    (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))

theorem traceEDist_at_stage (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t} {p q : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
    (j : Fin (H.eventCount + 1)) (hj : H.activeStage v = j)
    (haj : H.activeStage a ≤ j) (hjt : j ≤ H.activeStage t) :
    traceEDist H (hat := hat) X A v hav hvt =
      riemannianEDistOf (H.stageMetric j v) (X.point j haj hjt) (A.point j haj hjt) := by
  subst j
  rfl

theorem dist_trace_le (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t) {p q : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hq : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q < ENNReal.ofReal ρ)
    (hroom : (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
      16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - a) < ρ / 2)
    (hSF : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage v)
          (H.activeStage_mono hav) z))
    (hRic : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
      ∀ z : (H.stageAt v).Carrier, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal (Real.sqrt (3 * ((v : ℝ) - a) / C)) ∨
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal (Real.sqrt (3 * ((v : ℝ) - a) / C))) →
      ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
        C / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      traceEDist H (hat := hat) X A v hav hvt ≤
        ENNReal.ofReal ((riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
          16 * Real.sqrt (C / 3) * (Real.sqrt ((t : ℝ) - a) - Real.sqrt ((v : ℝ) - a))) := by
  let d := (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal
  let B := 16 * Real.sqrt (C / 3)
  let budget (v : ℝ) := d + B * (Real.sqrt ((t : ℝ) - a) - Real.sqrt (v - a))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbudget0 (v : ℝ) (hvt : v ≤ t) : 0 ≤ budget v := by
    have hh := Real.sqrt_le_sqrt (sub_le_sub_right hvt (a : ℝ))
    exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hB (sub_nonneg.mpr hh))
  have hbudgetρ (v : ℝ) : budget v < ρ := by
    have hh := mul_nonneg hB (Real.sqrt_nonneg (v - a))
    dsimp [budget, d, B] at hh ⊢
    linarith
  have hfin := ne_top_of_lt hq
  have hRicStage (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hva : (a : ℝ) < v) (j : Fin (H.eventCount + 1)) (hj : H.activeStage v = j)
      (haj : H.activeStage a ≤ j) (hjt : j ≤ H.activeStage t) :
      ∀ z : (H.stage j).Carrier, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (riemannianEDistOf (H.stageMetric j v) (X.point j haj hjt) z <
            ENNReal.ofReal (Real.sqrt (3 * ((v : ℝ) - a) / C)) ∨
          riemannianEDistOf (H.stageMetric j v) (A.point j haj hjt) z <
            ENNReal.ofReal (Real.sqrt (3 * ((v : ℝ) - a) / C))) →
        ricciTensor (H.stageMetric j v) z w w ≤
          C / ((v : ℝ) - a) * (H.stageMetric j v).inner z w w := by
    subst j
    exact hRic v hav hvt hva
  have hSFStage (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (j : Fin (H.eventCount + 1)) (hj : H.activeStage v = j)
      (haj : H.activeStage a ≤ j) (hjt : j ≤ H.activeStage t) :
      ∀ z ∈ riemannianBallOf (H.stageMetric j v) (X.point j haj hjt) ρ,
        Nonempty (BackwardPointTrace H (H.activeStage a) j haj z) := by
    subst j
    exact hSF v hav hvt
  have hslab (j : Fin (H.eventCount + 1)) (haj : H.activeStage a ≤ j)
      (hjt : j ≤ H.activeStage t) (b : ℝ) (hbt : b ≤ t)
      (G : (H.stage j).IncomingSlab (H.time j) b) (L : G.TerminalLimitMetric)
      (hactive : ∀ v : Icc (0 : ℝ) H.horizon, H.time j ≤ v.val → v.val < b → H.activeStage v = j)
      (hmetric : ∀ v ∈ Ico (H.time j) b, H.stageMetric j v = G.flow.metric v)
      (xm ym : G.terminalRegularOpen) (hxm : xm.val = X.point j haj hjt)
      (hym : ym.val = A.point j haj hjt)
      (hterm : riemannianEDistOf L.metric xm ym ≤ ENNReal.ofReal (budget b))
      (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hvj : H.time j ≤ v.val) (hvb : v.val < b) :
      traceEDist H (hat := hat) X A v hav hvt ≤ ENNReal.ofReal (budget v) := by
    have hh := incoming_dist_le_terminal_of_ricci G L hvj hvb hav hC
      (hbudget0 b hbt) xm ym hterm (fun z hz => by
        let z' : Icc (0 : ℝ) H.horizon :=
          ⟨z, v.property.1.trans hz.1.le, hz.2.le.trans (hbt.trans t.property.2)⟩
        have haz : a ≤ z' := hav.trans hz.1.le
        have hzt : z' ≤ t := hz.2.le.trans hbt
        have hjz := hactive z' (hvj.trans hz.1.le) hz.2
        have hr := hRicStage z' haz hzt (hav.trans_lt hz.1) j hjz haj hjt
        rw [hmetric z ⟨hvj.trans hz.1.le, hz.2⟩, ← hxm, ← hym] at hr
        exact hr)
    rw [traceEDist_at_stage H (hat := hat) X A v hav hvt j (hactive v hvj hvb) haj hjt,
      hmetric v ⟨hvj, hvb⟩, ← hxm, ← hym]
    convert hh using 1
    congr 1
    dsimp [budget, B]
    ring
  have hsame (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (hj : H.activeStage v = H.activeStage t) :
      traceEDist H (hat := hat) X A v hav hvt ≤ ENNReal.ofReal (budget v) := by
    by_cases hve : v = t
    · subst v
      simp only [traceEDist, X.endpoint_eq, A.endpoint_eq]
      dsimp [budget, d]
      rw [sub_self, mul_zero, add_zero, ENNReal.ofReal_toReal hfin]
    have hvlt : v < t := lt_of_le_of_ne hvt hve
    have hregular : H.time (H.activeStage t) < t.val := by
      have hh := H.activeStage_time_le v
      rw [hj] at hh
      exact hh.trans_lt hvlt
    let P := H.closedPrefixAt t hregular
    let G := P.restrictIncoming le_rfl P.lt le_rfl
    let L := P.endpointTerminalLimitMetric (H.stageAt t)
    have hfull : G.terminalRegularRegion = univ := P.terminalRegularRegion_eq_univ (H.stageAt t)
    let xm : G.terminalRegularOpen := ⟨p, by change p ∈ G.terminalRegularRegion; rw [hfull]; trivial⟩
    let ym : G.terminalRegularOpen := ⟨q, by change q ∈ G.terminalRegularRegion; rw [hfull]; trivial⟩
    have hL : L.metric = (H.stageMetric (H.activeStage t) t).restrictOpen G.terminalRegularOpen := by
      change (P.flow.metric t).restrictOpen G.terminalRegularOpen = _
      rw [H.closedPrefixAt_metric]
    have hterm : riemannianEDistOf L.metric xm ym ≤ ENNReal.ofReal (budget t) := by
      rw [hL, DifferentialGeometry.riemannianEDistOf_restrictOpen_eq_of_mem_ball _ _ xm ym (ρ := ρ) (by
        intro z _; change z ∈ G.terminalRegularRegion; rw [hfull]; trivial) hq]
      dsimp [budget, d]
      rw [sub_self, mul_zero, add_zero, ENNReal.ofReal_toReal hfin]
    exact hslab (H.activeStage t) (H.activeStage_mono hat) le_rfl t le_rfl G L
      (fun w hw hwt => le_antisymm (H.activeStage_mono hwt.le) (H.le_activeStage w _ hw))
      (fun w _ => (H.closedPrefixAt_metric t hregular w).symm) xm ym X.endpoint_eq.symm
      A.endpoint_eq.symm hterm v hav hvt (by simpa only [hj] using H.activeStage_time_le v) hvlt
  have hstage (j : Fin (H.eventCount + 1)) :
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), H.activeStage v = j →
        traceEDist H (hat := hat) X A v hav hvt ≤ ENNReal.ofReal (budget v) := by
    induction j using Fin.reverseInduction with
    | last =>
      intro v hav hvt hj
      apply hsame v hav hvt
      exact le_antisymm (H.activeStage_mono hvt) (hj.symm ▸ Fin.le_last _)
    | cast i ih =>
      intro v hav hvt hj
      have haj : H.activeStage a ≤ i.castSucc := hj ▸ H.activeStage_mono hav
      have hjt : i.castSucc ≤ H.activeStage t := hj ▸ H.activeStage_mono hvt
      by_cases hit : i.castSucc = H.activeStage t
      · exact hsame v hav hvt (hj.trans hit)
      have hist : i.succ ≤ H.activeStage t := Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne hjt hit)
      let e : Icc (0 : ℝ) H.horizon :=
        ⟨H.time i.succ, H.time_nonneg _, H.time_le_horizon_at _⟩
      have hae : a ≤ e :=
        (time_lt_of_activeStage_lt H a i.succ (haj.trans_lt i.castSucc_lt_succ)).le
      have het : e ≤ t := (H.time_strictMono.monotone hist).trans (H.activeStage_time_le t)
      have hej : H.activeStage e = i.succ := H.activeStage_at_time i.succ
      have hedist := ih e hae het hej
      rw [traceEDist_at_stage H (hat := hat) X A e hae het i.succ hej
        (haj.trans i.castSucc_lt_succ.le) hist] at hedist
      have hmetricE : H.stageMetric i.succ e = H.initialMetric i.succ := H.stageMetric_initial i.succ
      rw [hmetricE] at hedist
      let U := H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le
      let Bx := (X.restrictLast (haj.trans i.castSucc_lt_succ.le) hist).restrictFirst haj i.castSucc_lt_succ.le
      let By := (A.restrictLast (haj.trans i.castSucc_lt_succ.le) hist).restrictFirst haj i.castSucc_lt_succ.le
      let xp : U := ⟨X.point i.succ (haj.trans i.castSucc_lt_succ.le) hist, ⟨Bx⟩⟩
      let yp : U := ⟨A.point i.succ (haj.trans i.castSucc_lt_succ.le) hist, ⟨By⟩⟩
      have hball : riemannianBallOf (H.initialMetric i.succ) xp.val ρ ⊆ U := by
        have hSFstage := hSFStage e hae het i.succ hej (haj.trans i.castSucc_lt_succ.le) hist
        rw [hmetricE] at hSFstage
        intro z hz
        obtain ⟨Z⟩ := hSFstage z hz
        exact ⟨Z.restrictFirst haj i.castSucc_lt_succ.le⟩
      have hyshort : riemannianEDistOf (H.initialMetric i.succ) xp.val yp.val < ENNReal.ofReal ρ :=
        hedist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (hbudgetρ e))
      have hevent := terminal_edist_le_output_of_survivor_ball H i xp yp hball hyshort
      let xm : (H.event i).incoming.terminalRegularOpen :=
        ⟨X.point i.castSucc haj hjt, (X.crossing i haj hist).mem_terminalRegularRegion (H.event i)⟩
      let ym : (H.event i).incoming.terminalRegularOpen :=
        ⟨A.point i.castSucc haj hjt, (A.crossing i haj hist).mem_terminalRegularRegion (H.event i)⟩
      have hxm : H.backwardSurvivorTerminalMap i.castSucc i.succ i.castSucc_lt_succ.le
          i le_rfl le_rfl xp = xm := by
        apply Subtype.ext
        exact H.backwardSurvivorMap_eq_point i.castSucc i.succ i.castSucc_lt_succ.le
          i.castSucc le_rfl i.castSucc_lt_succ.le xp Bx
      have hym : H.backwardSurvivorTerminalMap i.castSucc i.succ i.castSucc_lt_succ.le
          i le_rfl le_rfl yp = ym := by
        apply Subtype.ext
        exact H.backwardSurvivorMap_eq_point i.castSucc i.succ i.castSucc_lt_succ.le
          i.castSucc le_rfl i.castSucc_lt_succ.le yp By
      rw [hxm, hym] at hevent
      exact hslab i.castSucc haj hjt e het (H.event i).incoming (H.event i).terminal
        (fun w hw hwe => activeStage_on_event H i w ⟨hw, hwe⟩)
        (fun w _ => by simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc])
        xm ym rfl rfl (hevent.trans hedist) v hav hvt
        (by simpa only [hj] using H.activeStage_time_le v)
        (time_lt_of_activeStage_lt H v i.succ (hj.symm ▸ i.castSucc_lt_succ))
  intro v hav hvt
  exact hstage (H.activeStage v) v hav hvt rfl

end DifferentialGeometry.RicciFlow.LongTime
