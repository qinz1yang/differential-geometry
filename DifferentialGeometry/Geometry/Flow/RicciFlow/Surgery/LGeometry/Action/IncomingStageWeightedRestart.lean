module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedStagePropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.EventContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedMinimumPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalDistanceUpperLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedMinimumPort
public import DifferentialGeometry.Analysis.Calculus.Semicontinuity
public import DifferentialGeometry.Analysis.Calculus.Monotone
public import DifferentialGeometry.Analysis.Calculus.WeightedGrowth
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedStagePropagation

public section

section

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry.Action
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_weighted_upper_neighborhood
    (r A k C D η : ℝ)
    (harg : D / r - A * (1 - 2 * k ^ 2 / r ^ 2) < 1 / 10)
    (hpositive : 0 < 2 * k * C + 2 * r * k) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∃ d : ℝ, k < d ∧ ∀ v ∈ Ioo k d,
      (D + e) / r - A * (1 - 2 * v ^ 2 / r ^ 2) < 1 / 10 ∧
      0 < 2 * v * (C + e) + 2 * r * v ∧
      DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
          ((D + e) / r - A * (1 - 2 * v ^ 2 / r ^ 2)) *
          (2 * v * (C + e) + 2 * r * v) <
        DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
          (D / r - A * (1 - 2 * k ^ 2 / r ^ 2)) *
          (2 * k * C + 2 * r * k) + η := by
  let arg : ℝ × ℝ → ℝ := fun z =>
    (D + z.1) / r - A * (1 - 2 * z.2 ^ 2 / r ^ 2)
  let factor : ℝ × ℝ → ℝ := fun z => 2 * z.2 * (C + z.1) + 2 * r * z.2
  let envelope : ℝ × ℝ → ℝ := fun z =>
    DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (arg z) * factor z
  have harg0 : arg (0, k) < 1 / 10 := by
    simpa only [arg, add_zero] using harg
  have hfactor0 : 0 < factor (0, k) := by
    simpa only [factor, add_zero] using hpositive
  have hargContinuous : Continuous arg := by dsimp only [arg]; fun_prop
  have hfactorContinuous : Continuous factor := by dsimp only [factor]; fun_prop
  have hphi : ContinuousAt DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
      (arg (0, k)) :=
    DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.contDiffOn.continuousOn.continuousAt
      (isOpen_Iio.mem_nhds harg0)
  have henvelope : ContinuousAt envelope (0, k) :=
    (hphi.comp hargContinuous.continuousAt).mul hfactorContinuous.continuousAt
  have hnear : ∀ᶠ z in 𝓝 ((0, k) : ℝ × ℝ),
      arg z < 1 / 10 ∧ 0 < factor z ∧ envelope z < envelope (0, k) + η :=
    (hargContinuous.continuousAt.eventually (Iio_mem_nhds harg0)).and
      ((hfactorContinuous.continuousAt.eventually (Ioi_mem_nhds hfactor0)).and
        (henvelope.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη))))
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ / 2, half_pos hδ, k + δ / 2, by linarith, ?_⟩
  intro v hv
  have hd : dist ((δ / 2, v) : ℝ × ℝ) (0, k) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_of_pos (half_pos hδ), abs_of_pos (sub_pos.mpr hv.1)]
    exact max_lt (by linarith) (by linarith [hv.2])
  simpa only [arg, factor, envelope, add_zero] using hδnear hd

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_physicalWeightedCost_lt_after_event_of_outside_canonical_cap_windows
    (H : EventData.ObservedHistory.{u})
    (i : Fin H.eventCount) (last : Fin (H.eventCount + 1)) (hl : i.succ ≤ last)
    {T B r A k b C : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hkb : k < b)
    (hevent : T - k ^ 2 = H.time i.succ)
    (hupper : T ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval i.castSucc last,
      ∀ t ∈ Ioo (H.regularizedStageStart T 0 j.val)
        (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ c : (H.event i).RetainedBoundaryIndex,
      (H.event i).PresentedStaticCap fixed D m ε c)
    (hOld : (H.event i).old = (H.event i).transition.trace.retainedCore)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : ε ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < D)
    (O z : (H.event i).old)
    (hO : ∀ c, (H.event i).oldOutput O ∉ (S c).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hz : ∀ c, (H.event i).oldOutput z ∉ (S c).window ''
      {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hinside : riemannianEDistOf (H.event i).outputMetric
        ((H.event i).oldOutput O) ((H.event i).oldOutput z) <
      ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)))
    (hcost : H.regularizedCost i.succ last hl T B 0 k p
      ((H.event i).oldOutput z) = (C : WithTop ℝ))
    (hpositive : 0 < 2 * k * C + 2 * r * k) :
    ∀ η : ℝ, 0 < η → ∃ d : ℝ, k < d ∧ d ≤ b ∧
      ∀ v ∈ Ioo k d,
        H.physicalWeightedCost i.castSucc last (i.castSucc_le_succ.trans hl)
            T B r A v p O.val.val z.val.val <
          H.physicalWeightedCost i.succ last hl T B r A k p
            ((H.event i).oldOutput O) ((H.event i).oldOutput z) + (η : WithTop ℝ) := by
  classical
  let E := H.event i
  let Dplus := riemannianEDistOf E.outputMetric (E.oldOutput O) (E.oldOutput z)
  let Dreal : ℝ := Dplus.toReal
  have hfinite : Dplus ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinside.le
  have hDnonneg : 0 ≤ Dreal := ENNReal.toReal_nonneg
  have hDreal : ENNReal.ofReal Dreal = Dplus := ENNReal.ofReal_toReal hfinite
  have harg : Dreal / r - A * (1 - 2 * k ^ 2 / r ^ 2) < 1 / 10 := by
    have hdist := ENNReal.toReal_lt_of_lt_ofReal hinside
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hr).mpr
    dsimp only [Dreal, Dplus, E]
    nlinarith only [hdist]
  have hpostMetric : H.stageMetric i.succ (T - k ^ 2) = E.outputMetric := by
    rw [hevent, H.stageMetric_initial]
    exact (H.event_output i).symm
  have hpost : H.physicalWeightedCost i.succ last hl T B r A k p
        (E.oldOutput O) (E.oldOutput z) =
      ((DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
          (Dreal / r - A * (1 - 2 * k ^ 2 / r ^ 2)) *
          (2 * k * C + 2 * r * k) : ℝ) : WithTop ℝ) := by
    have hins : riemannianEDistOf E.outputMetric (E.oldOutput O) (E.oldOutput z) <
        ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)) := hinside
    have hcostE : H.regularizedCost i.succ last hl T B 0 k p (E.oldOutput z) =
        (C : WithTop ℝ) := hcost
    simp only [EventData.ObservedHistory.physicalWeightedCost, hpostMetric, hins,
      ite_true, hcostE, WithTop.map_coe, Dreal, Dplus]
  have hterminal := E.oldTerminal_edist_le_of_outside_canonical_cap_windows
    S hOld hcanonical hε hD O z hO hz
  have hterminalFinite :
      riemannianEDistOf E.terminal.metric (E.oldTerminal O) (E.oldTerminal z) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite hterminal
  intro η hη
  obtain ⟨e, he, dweight, hkweight, hweight⟩ :=
    exists_weighted_upper_neighborhood r A k C Dreal η harg hpositive hη
  obtain ⟨t₀, ht₀, hlimit⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.eventually_ambient_edist_le _
      E.terminal (E.oldTerminal O) (E.oldTerminal z) hterminalFinite e he
  have htime : ∀ᶠ v in 𝓝 k, t₀ < T - v ^ 2 := by
    have hc : ContinuousAt (fun v : ℝ => T - v ^ 2) k := by fun_prop
    exact hc.eventually (Ioi_mem_nhds (by simpa only [hevent] using ht₀.2))
  obtain ⟨daction, hkaction, _, haction⟩ :=
    H.exists_regularizedCost_lt_after_event i last hl (u := 0) hkb hevent
      (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupper)
      hscalar p z hcost e he
  have hnear : ∀ᶠ v in 𝓝[>] k,
      H.physicalWeightedCost i.castSucc last (i.castSucc_le_succ.trans hl)
          T B r A v p O.val.val z.val.val <
        H.physicalWeightedCost i.succ last hl T B r A k p
          (E.oldOutput O) (E.oldOutput z) + (η : WithTop ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hkweight, Ioo_mem_nhdsGT hkaction,
      htime.filter_mono nhdsWithin_le_nhds] with v hvweight hvaction hvtime
    have hv : 0 < v := hk.trans hvweight.1
    have hbefore : T - v ^ 2 < H.time i.succ := by
      have hprod := mul_pos (sub_pos.mpr hvweight.1) (add_pos hv hk)
      nlinarith only [hprod, hevent]
    have hdistIncoming : riemannianEDistOf (H.stageMetric i.castSucc (T - v ^ 2))
        O.val.val z.val.val ≤ ENNReal.ofReal (Dreal + e) := by
      have ht := hlimit (T - v ^ 2) ⟨hvtime, hbefore⟩
      have hb := ht.trans (add_le_add hterminal le_rfl)
      rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
      rw [ENNReal.ofReal_add hDnonneg he.le, hDreal]
      simpa only [E.oldTerminal_eq O, E.oldTerminal_eq z] using hb
    have hdistReal :
        (riemannianEDistOf (H.stageMetric i.castSucc (T - v ^ 2))
          O.val.val z.val.val).toReal ≤ Dreal + e :=
      ENNReal.toReal_le_of_le_ofReal (add_nonneg hDnonneg he.le) hdistIncoming
    obtain ⟨hargUpper, hfactorUpper, henvelope⟩ := hweight v hvweight
    have hcutoff : Dreal + e < r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10) := by
      have hh := (div_lt_iff₀ hr).mp ((sub_lt_iff_lt_add).mp hargUpper)
      nlinarith only [hh]
    have hcutoffPos : 0 < r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10) :=
      (add_pos_of_nonneg_of_pos hDnonneg he).trans hcutoff
    have hinsideV : riemannianEDistOf (H.stageMetric i.castSucc (T - v ^ 2))
        O.val.val z.val.val <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) :=
      hdistIncoming.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hcutoffPos).mpr hcutoff)
    let argV :=
      (riemannianEDistOf (H.stageMetric i.castSucc (T - v ^ 2))
        O.val.val z.val.val).toReal / r - A * (1 - 2 * v ^ 2 / r ^ 2)
    have hargLe : argV ≤ (Dreal + e) / r - A * (1 - 2 * v ^ 2 / r ^ 2) :=
      sub_le_sub_right (div_le_div_of_nonneg_right hdistReal hr.le) _
    have hargV : argV < 1 / 10 := hargLe.trans_lt hargUpper
    have hphiPos := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos hargV
    have hphiLe := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.monotoneOn
      hargV hargUpper hargLe
    have hcostLt := haction v hvaction
    have hcostFinite : H.regularizedCost i.castSucc last
        (i.castSucc_le_succ.trans hl) T B 0 v p z.val.val ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hcostLt.le
    obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp hcostFinite
    have hcostEq : H.regularizedCost i.castSucc last
        (i.castSucc_le_succ.trans hl) T B 0 v p z.val.val = (L : WithTop ℝ) := hL.symm
    have hLupper : L < C + e := by
      rw [hcostEq] at hcostLt
      exact WithTop.coe_lt_coe.mp hcostLt
    have hfactorLe : 2 * v * L + 2 * r * v ≤ 2 * v * (C + e) + 2 * r * v :=
      add_le_add (mul_le_mul_of_nonneg_left hLupper.le (by positivity : (0 : ℝ) ≤ 2 * v))
        le_rfl
    have hvalue : H.physicalWeightedCost i.castSucc last
        (i.castSucc_le_succ.trans hl) T B r A v p O.val.val z.val.val =
        ((DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value argV *
          (2 * v * L + 2 * r * v) : ℝ) : WithTop ℝ) := by
      simp only [EventData.ObservedHistory.physicalWeightedCost, hinsideV, ite_true,
        hcostEq, WithTop.map_coe, argV]
    rw [hvalue, hpost, ← WithTop.coe_add]
    apply WithTop.coe_lt_coe.mpr
    calc
      DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value argV *
          (2 * v * L + 2 * r * v) ≤
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value argV *
            (2 * v * (C + e) + 2 * r * v) :=
        mul_le_mul_of_nonneg_left hfactorLe hphiPos.le
      _ ≤ DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
          ((Dreal + e) / r - A * (1 - 2 * v ^ 2 / r ^ 2)) *
            (2 * v * (C + e) + 2 * r * v) :=
        mul_le_mul_of_nonneg_right hphiLe hfactorUpper.le
      _ < _ := henvelope
  obtain ⟨d, hkd, hd⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hkb).mp hnear
  refine ⟨min d b, lt_min hkd hkb, min_le_right _ _, ?_⟩
  intro v hv
  exact hd ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩

end DifferentialGeometry.RicciFlow.Surgery.LGeometry.Action
end
end

section

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem physicalWeightedCost_nonnegative_of_recent_half_clock
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T r A v : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hhalf : v ^ 2 ≤ r ^ 2 / 2) (hT : 2 * r ^ 2 < T)
    (x : (H.stage last).Carrier) (O : (H.stage first).Carrier) :
    ∀ q : (H.stage first).Carrier,
      (0 : WithTop ℝ) ≤ H.physicalWeightedCost first last hle T (3 / a₀) r A v x O q := by
  classical
  intro q
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hlow := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀
    hfixed hscalar first last hle hr hv.le hhalf hT x q
  have hcube : 2 * v ^ 3 / r ^ 2 ≤ v := by
    apply (div_le_iff₀ hr2).mpr
    have hh := mul_le_mul_of_nonneg_right hhalf hv.le
    nlinarith only [hh]
  have hvr : v ≤ 3 * r / 4 := by
    apply (sq_le_sq₀ hv.le (by positivity : 0 ≤ 3 * r / 4)).mp
    nlinarith only [hhalf, hr2]
  by_cases hinside : riemannianEDistOf (H.stageMetric first (T - v ^ 2)) O q <
      ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10))
  · have harg : (riemannianEDistOf (H.stageMetric first (T - v ^ 2)) O q).toReal / r -
        A * (1 - 2 * v ^ 2 / r ^ 2) < 1 / 10 := by
      have hd := ENNReal.toReal_lt_of_lt_ofReal hinside
      apply (sub_lt_iff_lt_add).mpr
      apply (div_lt_iff₀ hr).mpr
      nlinarith only [hd]
    cases hcost : H.regularizedCost first last hle T (3 / a₀) 0 v x q
        using WithTop.recTopCoe with
    | top =>
      simp only [physicalWeightedCost, ite_eq_left hinside, hcost, WithTop.map_top]
      exact le_top
    | coe L =>
      have hL : -2 * v ^ 3 / r ^ 2 ≤ L :=
        WithTop.coe_le_coe.mp (hlow.trans_eq hcost)
      have hneg : -2 * v ^ 3 / r ^ 2 = -(2 * v ^ 3 / r ^ 2) := by ring
      have hmargin : r / 4 ≤ L + r := by linarith only [hL, hcube, hvr, hneg]
      have hfactor : 0 < 2 * v * L + 2 * r * v := by
        have hh := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hv)
          ((by positivity : 0 < r / 4).trans_le hmargin)
        nlinarith only [hh]
      have hpos := mul_pos (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos harg) hfactor
      simp only [physicalWeightedCost, ite_eq_left hinside, hcost, WithTop.map_coe]
      exact WithTop.coe_le_coe.mpr hpos.le
  · simp only [physicalWeightedCost, ite_eq_right hinside]
    exact le_top

private theorem exists_incoming_stage_traced_minimum_eq_at_event
    (H : ObservedHistory.{u})
    (aSeed t : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (p x : (H.stageAt t).Carrier)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (B r A k b : ℝ) (hr : 0 < r) (hk : 0 < k) (hkb : k < b)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (hhalf : k ^ 2 < r ^ 2 / 2)
    (i : Fin H.eventCount) (hl : i.succ ≤ H.activeStage t)
    (hevent : t.val - k ^ 2 = H.time i.succ)
    (hfSeed : H.activeStage aSeed ≤ i.castSucc)
    (O : (H.event i).old)
    (hO : O.val.val = seedTrace.point i.castSucc hfSeed (i.castSucc_le_succ.trans hl)) :
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace B r A
    ∃ d : ℝ, k < d ∧ d ≤ b ∧ d ^ 2 < r ^ 2 / 2 ∧
      ∀ v ∈ Ioo k d,
        0 < v ∧
        H.time i.castSucc < t.val - v ^ 2 ∧
        t.val - v ^ 2 < H.time i.succ ∧
        (aSeed : ℝ) ≤ t.val - v ^ 2 ∧
        ∃ (av : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ av) (hat : av ≤ t),
          (av : ℝ) = t.val - v ^ 2 ∧ H.activeStage av = i.castSucc ∧
          HEq (seedTrace.point (H.activeStage av) (H.activeStage_mono has)
            (H.activeStage_mono hat)) O.val.val ∧
          M v = sInf (Set.range
            (H.physicalWeightedCost i.castSucc (H.activeStage t)
              (i.castSucc_le_succ.trans hl) t.val B r A v x O.val.val)) := by
  classical
  dsimp only
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hOldSq : k ^ 2 < t.val - H.time i.castSucc := by
    have htimes := H.time_strictMono i.castSucc_lt_succ
    linarith only [hevent, htimes]
  have hcap : k < min b
      (min (Real.sqrt (r ^ 2 / 2)) (Real.sqrt (t.val - H.time i.castSucc))) :=
    lt_min hkb (lt_min ((Real.lt_sqrt hk.le).2 hhalf)
      ((Real.lt_sqrt hk.le).2 hOldSq))
  obtain ⟨d, hkd, hdcap⟩ := exists_between hcap
  have hdpos : 0 < d := hk.trans hkd
  have hdb : d < b := hdcap.trans_le (min_le_left _ _)
  have hdHalf : d < Real.sqrt (r ^ 2 / 2) :=
    hdcap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdOld : d < Real.sqrt (t.val - H.time i.castSucc) :=
    hdcap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d, hkd, hdb.le, (Real.lt_sqrt hdpos.le).1 hdHalf, ?_⟩
  intro v hv
  have hvpos : 0 < v := hk.trans hv.1
  have hvHalf : v ^ 2 < r ^ 2 / 2 :=
    (Real.lt_sqrt hvpos.le).1 (hv.2.trans hdHalf)
  have hvOld : v ^ 2 < t.val - H.time i.castSucc :=
    (Real.lt_sqrt hvpos.le).1 (hv.2.trans hdOld)
  have hbefore : H.time i.castSucc < t.val - v ^ 2 := by
    linarith only [hvOld]
  have hafter : t.val - v ^ 2 < H.time i.succ := by
    have hsq := mul_pos (sub_pos.mpr hv.1) (add_pos hvpos hk)
    nlinarith only [hsq, hevent]
  have hseed : (aSeed : ℝ) ≤ t.val - v ^ 2 := by
    rw [hSeedClock]
    nlinarith only [hvHalf, hr2]
  have hpast : t.val - v ^ 2 ∈
      Ioo (H.time i.castSucc) (H.stageEndTime i.castSucc) := by
    rw [H.stageEndTime_castSucc]
    exact ⟨hbefore, hafter⟩
  let av : Icc (0 : ℝ) H.horizon :=
    ⟨t.val - v ^ 2, aSeed.property.1.trans hseed,
      (sub_le_self t.val (sq_nonneg v)).trans t.property.2⟩
  have has : aSeed ≤ av := hseed
  have hat : av ≤ t := sub_le_self t.val (sq_nonneg v)
  have hstage : H.activeStage av = i.castSucc :=
    (H.mem_stageDomain_iff av i.castSucc).mp
      (H.mem_stageDomain_of_mem_Ioo hpast)
  have hpoint (j : Fin (H.eventCount + 1))
      (hjs : H.activeStage aSeed ≤ j) (hjt : j ≤ H.activeStage t)
      (hj : j = i.castSucc) : HEq (seedTrace.point j hjs hjt) O.val.val := by
    subst j
    exact heq_of_eq hO.symm
  have hwhole (j : Fin (H.eventCount + 1))
      (hjs : H.activeStage aSeed ≤ j) (hjt : j ≤ H.activeStage t)
      (hj : j = i.castSucc) :
      sInf (Set.range (H.physicalWeightedCost j (H.activeStage t) hjt
        t.val B r A v x (seedTrace.point j hjs hjt))) =
      sInf (Set.range (H.physicalWeightedCost i.castSucc (H.activeStage t)
        (i.castSucc_le_succ.trans hl) t.val B r A v x O.val.val)) := by
    subst j
    rw [hO]
  refine ⟨hvpos, hbefore, hafter, hseed, av, has, hat, rfl, hstage,
    hpoint (H.activeStage av) (H.activeStage_mono has)
      (H.activeStage_mono hat) hstage, ?_⟩
  dsimp only [tracedPhysicalWeightedMinimum]
  rw [dite_eq_left hseed]
  exact hwhole (H.activeStage av) (H.activeStage_mono has)
    (H.activeStage_mono hat) hstage

theorem traced_physical_weighted_minimum_right_control_of_event_window_data
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier)
    (r A k : ℝ) (hr : 0 < r) (hk : 0 < k)
    (hhalf : k ^ 2 < r ^ 2 / 2) (hT : 2 * r ^ 2 < t.val)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (i : Fin H.eventCount) (hfSeed : H.activeStage aSeed ≤ i.castSucc)
    (hl : i.succ ≤ H.activeStage t)
    (hevent : t.val - k ^ 2 = H.time i.succ)
    {Dcap εcap : ℝ} {ncap : ℕ}
    (S : ∀ c : (H.event i).RetainedBoundaryIndex,
      (H.event i).PresentedStaticCap parameters.fixed Dcap ncap εcap c)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : εcap ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap)
    (O z : (H.event i).old)
    (hOin : O.val.val = seedTrace.point i.castSucc hfSeed (i.castSucc_le_succ.trans hl))
    (hO : ∀ c, (H.event i).oldOutput O ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hz : ∀ c, (H.event i).oldOutput z ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (L : ℝ)
    (hinside : riemannianEDistOf (H.event i).outputMetric
        ((H.event i).oldOutput O) ((H.event i).oldOutput z) <
      ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)))
    (hcost : H.regularizedCost i.succ (H.activeStage t) hl t.val (3 / a₀) 0 k x
      ((H.event i).oldOutput z) = (L : WithTop ℝ))
    (hcontact : H.physicalWeightedCost i.succ (H.activeStage t) hl t.val (3 / a₀) r A k x
        ((H.event i).oldOutput O) ((H.event i).oldOutput z) =
      H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A k) :
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    let m : ℝ → ℝ := fun v => (M v).untopD 0
    M k ≠ ⊤ ∧ 0 < m k ∧
    (∀ η : ℝ, 0 < η → ∃ d : ℝ, k < d ∧ d ^ 2 < r ^ 2 / 2 ∧
      ∀ v ∈ Ioo k d,
        t.val - v ^ 2 ∈ Ioo (H.time i.castSucc) (H.time i.succ) ∧
        BddBelow (Set.range (H.physicalWeightedCost i.castSucc (H.activeStage t)
          (i.castSucc_le_succ.trans hl) t.val (3 / a₀) r A v x O.val.val)) ∧
        M v = sInf (Set.range (H.physicalWeightedCost i.castSucc (H.activeStage t)
          (i.castSucc_le_succ.trans hl) t.val (3 / a₀) r A v x O.val.val)) ∧
        M v ≠ ⊤ ∧ 0 ≤ m v ∧ M v < M k + (η : WithTop ℝ) ∧ m v < m k + η) ∧
    ∀ C : ℝ,
      UpperSemicontinuousWithinAt
        (fun v : ℝ => Real.exp (-C * v ^ 2 / r ^ 2 - 32 * v / r) * m v / v)
        (Ici k) k := by
  classical
  intro M m
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨b, hkb, _, hbhalf, hstage⟩ :=
    exists_incoming_stage_traced_minimum_eq_at_event H aSeed t hSeedTime p x seedTrace
      (3 / a₀) r A k (k + 1) hr hk (by linarith) hSeedClock hhalf i hl hevent hfSeed O hOin
  have hHI := (H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalar).1
  have hglobal (j : H.StageInterval i.castSucc (H.activeStage t)) (s : ℝ)
      (hs : s ∈ Ioo (H.regularizedStageStart t.val 0 j.val)
        (H.regularizedStageEnd t.val b j.val)) (y : (H.stage j.val).Carrier) :
      -(3 / a₀) ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) y := by
    have htime := H.mapsTo_regularizedStage_Ioo t.val 0 b j.val hs
    have htime0 : 0 ≤ t.val - s ^ 2 := (H.stageDomain_subset j.val htime).1
    have hden : 0 < a₀ + (t.val - s ^ 2) := by linarith only [ha₀, htime0]
    have hR := (hHI j.val (t.val - s ^ 2) htime y).2
    have hfrac : 3 / (a₀ + (t.val - s ^ 2)) ≤ 3 / a₀ := by
      apply (div_le_div_iff₀ hden ha₀).mpr
      linarith only [htime0]
    exact (show -(3 / a₀) ≤ -3 / (a₀ + (t.val - s ^ 2)) by
      simpa only [neg_div] using neg_le_neg hfrac).trans hR
  have hlow := H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀
    hfixed hscalar i.succ (H.activeStage t) hl hr hk.le hhalf.le hT x
    ((H.event i).oldOutput z)
  have hL : -2 * k ^ 3 / r ^ 2 ≤ L :=
    WithTop.coe_le_coe.mp (hlow.trans_eq hcost)
  have hcube : 2 * k ^ 3 / r ^ 2 ≤ k := by
    apply (div_le_iff₀ hr2).mpr
    have hh := mul_le_mul_of_nonneg_right hhalf.le hk.le
    nlinarith only [hh]
  have hkr : k ≤ 3 * r / 4 := by
    apply (sq_le_sq₀ hk.le (by positivity : 0 ≤ 3 * r / 4)).mp
    nlinarith only [hhalf, hr2]
  have hneg : -2 * k ^ 3 / r ^ 2 = -(2 * k ^ 3 / r ^ 2) := by ring
  have hmargin : r / 4 ≤ L + r := by linarith only [hL, hcube, hkr, hneg]
  have hpositive : 0 < 2 * k * L + 2 * r * k := by
    have hh := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk)
      ((by positivity : 0 < r / 4).trans_le hmargin)
    nlinarith only [hh]
  let dPost := riemannianEDistOf (H.event i).outputMetric
    ((H.event i).oldOutput O) ((H.event i).oldOutput z)
  have harg : dPost.toReal / r - A * (1 - 2 * k ^ 2 / r ^ 2) < 1 / 10 := by
    have hd := ENNReal.toReal_lt_of_lt_ofReal hinside
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hr).mpr
    dsimp only [dPost]
    nlinarith only [hd]
  let postValue : ℝ := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
    (dPost.toReal / r - A * (1 - 2 * k ^ 2 / r ^ 2)) * (2 * k * L + 2 * r * k)
  have hpostpos : 0 < postValue :=
    mul_pos (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos harg) hpositive
  have hpostMetric : H.stageMetric i.succ (t.val - k ^ 2) = (H.event i).outputMetric := by
    rw [hevent, H.stageMetric_initial]
    exact (H.event_output i).symm
  have hpost : H.physicalWeightedCost i.succ (H.activeStage t) hl t.val (3 / a₀) r A k x
      ((H.event i).oldOutput O) ((H.event i).oldOutput z) = (postValue : WithTop ℝ) := by
    simp only [physicalWeightedCost, hpostMetric, ite_eq_left hinside, hcost,
      WithTop.map_coe, postValue, dPost]
  have hMk : M k = (postValue : WithTop ℝ) := hcontact.symm.trans hpost
  have hmk : m k = postValue := by
    dsimp only [m]
    rw [hMk, WithTop.untopD_coe]
  have hMfinite : M k ≠ ⊤ := by rw [hMk]; exact WithTop.coe_ne_top
  have hmkpos : 0 < m k := hmk.symm ▸ hpostpos
  have htransfer := H.exists_physicalWeightedCost_lt_after_event_of_outside_canonical_cap_windows
    i (H.activeStage t) hl hr hk hkb hevent (H.activeStage_mem t) hglobal x S
    (records i).old_eq_retained hcanonical hε hD O z hO hz hinside hcost hpositive
  have hright : ∀ η : ℝ, 0 < η → ∃ d : ℝ, k < d ∧ d ^ 2 < r ^ 2 / 2 ∧
      ∀ v ∈ Ioo k d,
        t.val - v ^ 2 ∈ Ioo (H.time i.castSucc) (H.time i.succ) ∧
        BddBelow (Set.range (H.physicalWeightedCost i.castSucc (H.activeStage t)
          (i.castSucc_le_succ.trans hl) t.val (3 / a₀) r A v x O.val.val)) ∧
        M v = sInf (Set.range (H.physicalWeightedCost i.castSucc (H.activeStage t)
          (i.castSucc_le_succ.trans hl) t.val (3 / a₀) r A v x O.val.val)) ∧
        M v ≠ ⊤ ∧ 0 ≤ m v ∧ M v < M k + (η : WithTop ℝ) ∧ m v < m k + η := by
    intro η hη
    obtain ⟨d, hkd, hdb, hcomp⟩ := htransfer η hη
    have hdhalf : d ^ 2 < r ^ 2 / 2 :=
      (pow_le_pow_left₀ (hk.le.trans hkd.le) hdb 2).trans_lt hbhalf
    refine ⟨d, hkd, hdhalf, ?_⟩
    intro v hv
    have hvb : v ∈ Ioo k b := ⟨hv.1, hv.2.trans_le hdb⟩
    obtain ⟨hv0, htimeL, htimeR, _, _, _, _, _, _, _, hMstage⟩ := hstage v hvb
    have hvhalf : v ^ 2 ≤ r ^ 2 / 2 :=
      (pow_le_pow_left₀ hv0.le hv.2.le 2).trans hdhalf.le
    let W := H.physicalWeightedCost i.castSucc (H.activeStage t)
      (i.castSucc_le_succ.trans hl) t.val (3 / a₀) r A v x O.val.val
    have hWnonneg : ∀ q, (0 : WithTop ℝ) ≤ W q :=
      physicalWeightedCost_nonnegative_of_recent_half_clock H parameters records a₀ ha₀
        hfixed hscalar i.castSucc (H.activeStage t) (i.castSucc_le_succ.trans hl)
        t.val r A v hr hv0 hvhalf hT x O.val.val
    have hWbdd : BddBelow (Set.range W) := ⟨0, by
      rintro _ ⟨q, rfl⟩
      exact hWnonneg q⟩
    have hWne : (Set.range W).Nonempty := ⟨W z.val.val, ⟨z.val.val, rfl⟩⟩
    have hMs : M v = sInf (Set.range W) := hMstage
    have hMle : M v ≤ W z.val.val := by
      rw [hMs]
      exact csInf_le hWbdd ⟨z.val.val, rfl⟩
    have hMv0 : (0 : WithTop ℝ) ≤ M v := by
      rw [hMs]
      exact le_csInf hWne (by rintro _ ⟨q, rfl⟩; exact hWnonneg q)
    have hMvlt : M v < M k + (η : WithTop ℝ) := by
      have hh := hcomp v hv
      rw [hcontact] at hh
      exact hMle.trans_lt hh
    have hMvltReal : M v < ((postValue + η : ℝ) : WithTop ℝ) := by
      simpa only [hMk, WithTop.coe_add] using hMvlt
    have hfinite : M v ≠ ⊤ := ne_top_of_lt hMvltReal
    obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp hfinite
    have hmv : m v = value := by
      dsimp only [m]
      rw [← hvalue, WithTop.untopD_coe]
    have hmnonneg : 0 ≤ m v := by
      rw [hmv]
      exact WithTop.coe_le_coe.mp (by
        have h := hMv0
        rw [← hvalue] at h
        exact h)
    have hmlt : m v < m k + η := by
      rw [hmv, hmk]
      exact WithTop.coe_lt_coe.mp (by simpa only [← hvalue] using hMvltReal)
    exact ⟨⟨htimeL, htimeR⟩, hWbdd, hMstage, hfinite, hmnonneg, hMvlt, hmlt⟩
  refine ⟨hMfinite, hmkpos, hright, ?_⟩
  intro C
  let g : ℝ → ℝ := fun v => Real.exp (-C * v ^ 2 / r ^ 2 - 32 * v / r) / v
  have hgk : 0 < g k := div_pos (Real.exp_pos _) hk
  have hgcont : ContinuousAt g k := by
    have harg : ContinuousAt (fun v : ℝ => -C * v ^ 2 / r ^ 2 - 32 * v / r) k := by
      fun_prop
    exact (Real.continuous_exp.continuousAt.comp harg).div continuousAt_id hk.ne'
  have hfun : (fun v : ℝ =>
      Real.exp (-C * v ^ 2 / r ^ 2 - 32 * v / r) * m v / v) =
      fun v => g v * m v := by
    funext v
    dsimp only [g]
    ring
  rw [hfun]
  apply DifferentialGeometry.Analysis.upperSemicontinuousWithinAt_mul_of_right_le hgcont hgk
  intro η hη
  obtain ⟨d, hkd, _, hrightη⟩ := hright η hη
  filter_upwards [Ioo_mem_nhdsGT hkd] with v hv
  exact (hrightη v hv).2.2.2.2.2.2

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (weighted_infimum_antitone_on_fixed_regular_stage)

private theorem weighted_restart_sq_lt_sq (k w : ℝ) (hk : 0 < k) (hkw : k < w) :
    k ^ 2 < w ^ 2 := by
  have hsq := mul_pos (sub_pos.mpr hkw) (add_pos (hk.trans hkw) hk)
  have heq : (w - k) * (w + k) = w ^ 2 - k ^ 2 := by ring
  rw [heq] at hsq
  exact sub_pos.mp hsq

private theorem weighted_restart_guard_lt (C r : ℝ) (hr : 0 < r) :
    2 * r < 2 * r * (Real.exp (C / 2 + 32 / Real.sqrt 2) + 1) *
      Real.exp (-C / 2 - 32 / Real.sqrt 2) := by
  let D : ℝ := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
  let guard : ℝ := 2 * r * D * Real.exp (-C / 2 - 32 / Real.sqrt 2)
  have hcancelGuard : Real.exp (C / 2 + 32 / Real.sqrt 2) *
      Real.exp (-C / 2 - 32 / Real.sqrt 2) = 1 := by
    rw [← Real.exp_add,
      show (C / 2 + 32 / Real.sqrt 2) + (-C / 2 - 32 / Real.sqrt 2) = 0 by ring,
      Real.exp_zero]
  have hguard : 2 * r < guard := by
    have hformula : guard = 2 * r + 2 * r * Real.exp (-C / 2 - 32 / Real.sqrt 2) := by
      dsimp only [guard, D]
      calc
        2 * r * (Real.exp (C / 2 + 32 / Real.sqrt 2) + 1) *
            Real.exp (-C / 2 - 32 / Real.sqrt 2) =
            2 * r * (Real.exp (C / 2 + 32 / Real.sqrt 2) *
              Real.exp (-C / 2 - 32 / Real.sqrt 2)) +
              2 * r * Real.exp (-C / 2 - 32 / Real.sqrt 2) := by ring
        _ = 2 * r + 2 * r * Real.exp (-C / 2 - 32 / Real.sqrt 2) := by
          rw [hcancelGuard, mul_one]
    rw [hformula]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) hr) (Real.exp_pos _))
  exact hguard

private theorem traced_weighted_minimum_restarts_on_fixed_incoming_stage
    (a₀ : ℝ) (Cderiv : ℝ≥0) (ha₀ : 0 < a₀)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ)
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A) (hT : 2 * r ^ 2 < t.val)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (hSupportAt :
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0)
    (k b : ℝ) (hk : 0 < k) (hkb : k < b)
    (hbhalf : b ^ 2 ≤ r ^ 2 / 2)
    (eventIndex : Fin H.eventCount) (hfSeed : H.activeStage aSeed ≤ eventIndex.castSucc)
    (hl : eventIndex.succ ≤ H.activeStage t)
    (hevent : t.val - k ^ 2 = H.time eventIndex.succ)
    {Dcap εcap : ℝ} {ncap : ℕ}
    (S : ∀ c : (H.event eventIndex).RetainedBoundaryIndex,
      (H.event eventIndex).PresentedStaticCap parameters.fixed Dcap ncap εcap c)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : εcap ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap)
    (O z : (H.event eventIndex).old)
    (hOin : O.val.val = seedTrace.point eventIndex.castSucc hfSeed (eventIndex.castSucc_le_succ.trans hl))
    (hO : ∀ c, (H.event eventIndex).oldOutput O ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hz : ∀ c, (H.event eventIndex).oldOutput z ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (L : ℝ)
    (hinside : riemannianEDistOf (H.event eventIndex).outputMetric
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) <
      ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)))
    (hcost : H.regularizedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) 0 k x
      ((H.event eventIndex).oldOutput z) = (L : WithTop ℝ))
    (hcontact : H.physicalWeightedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) r A k x
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) =
      H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A k)
    (hclockEnd : H.time eventIndex.castSucc < t.val - b ^ 2) :
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : eventIndex.castSucc ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ b ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), eventIndex.castSucc ≤ i.castSucc → i.succ ≤ H.activeStage t →
        D * r ≤ nodeA i) →
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    let m : ℝ → ℝ := fun w => (M w).untopD 0
    let f : ℝ → ℝ := fun w =>
      Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
    f k ≤ 2 * r →
    (∀ w ∈ Icc k b, M w ≠ ⊤ ∧ 0 ≤ m w) ∧
    AntitoneOn f (Icc k b) ∧
    (∀ w ∈ Icc k b,
      m w ≤ Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) *
        (w / k) * m k ∧
      m w ≤ 2 * r * w * Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r)) := by
  classical
  intro C D nodeA nodeE nodeR nodeQ nodeRho hnode hfit M m f hclosed
  have hkhalf : k ^ 2 < r ^ 2 / 2 :=
    (weighted_restart_sq_lt_sq k b hk hkb).trans_le hbhalf
  obtain ⟨hfiniteK, hmkpos, hright, husc⟩ :=
    H.traced_physical_weighted_minimum_right_control_of_event_window_data
      parameters records a₀ ha₀ hfixed hscalar t p x r A k hr hk hkhalf hT
      aSeed hSeedTime hSeedClock seedTrace eventIndex hfSeed hl hevent
      S hcanonical hε hD O z hOin hO hz L hinside hcost hcontact
  have huscF : UpperSemicontinuousWithinAt f (Ici k) k := husc C
  obtain ⟨d₀, hkd₀, _, hnear⟩ := hright 1 (by norm_num)
  let d : ℝ := min d₀ b
  have hkd : k < d := lt_min hkd₀ hkb
  have hdb : d ≤ b := min_le_right _ _
  have hfiniteEntry (a : ℝ) (ha : a ∈ Ioo k d) : M a ≠ ⊤ :=
    (hnear a ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩).2.2.2.1
  let guard : ℝ := 2 * r * D * Real.exp (-C / 2 - 32 / Real.sqrt 2)
  have hguard : 2 * r < guard := weighted_restart_guard_lt C r hr
  have hgap : f k < guard := hclosed.trans_lt hguard
  have hstrip (a : ℝ) (ha : a ∈ Ioo k d) (hsmall : f a < guard) :
      (∀ w ∈ Icc a b, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w < 2 * r * w * D) ∧
        AntitoneOn f (Icc a b) := by
    have ha0 : 0 < a := hk.trans ha.1
    have hab : a ≤ b := ha.2.le.trans hdb
    have hclock (w : ℝ) (hw : w ∈ Icc a b) :
        t.val - w ^ 2 ∈ Ioo (H.time eventIndex.castSucc)
          (H.stageEndTime eventIndex.castSucc) := by
      have hw0 : 0 < w := ha0.trans_le hw.1
      have hwb : w ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hw0.le hw.2 2
      have hkw : k < w := ha.1.trans_le hw.1
      have hkwSq : k ^ 2 < w ^ 2 := weighted_restart_sq_lt_sq k w hk hkw
      rw [H.stageEndTime_castSucc]
      constructor
      · exact hclockEnd.trans_le (sub_le_sub_left hwb t.val)
      · calc
          t.val - w ^ 2 < t.val - k ^ 2 := sub_lt_sub_left hkwSq t.val
          _ = H.time eventIndex.succ := hevent
    have hentry : WithTop.map
        (fun value : ℝ => Real.exp (-C * a ^ 2 / r ^ 2 - 32 * a / r) * value / a) (M a) <
        (guard : WithTop ℝ) := by
      obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp (hfiniteEntry a ha)
      rw [← hvalue, WithTop.map_coe]
      apply WithTop.coe_lt_coe.mpr
      simpa only [f, m, ← hvalue, WithTop.untopD_coe] using hsmall
    have hs := weighted_infimum_antitone_on_fixed_regular_stage
      a₀ Cderiv ha₀ request H parameters records hfixed hscalar
      t p x r A hr hA hT aSeed hSeedTime hSeedClock seedTrace hSupportAt
      eventIndex.castSucc hfSeed (eventIndex.castSucc_le_succ.trans hl)
      a b ha0 hab hbhalf hclock nodeA nodeE nodeR nodeQ nodeRho hnode hfit hentry
    exact ⟨hs.1, hs.2.2.1⟩
  have hfanti : AntitoneOn f (Icc k b) :=
    DifferentialGeometry.Analysis.antitoneOn_Icc_of_right_upperSemicontinuousWithinAt
      hkb hkd hdb huscF hgap (fun a ha hsmall => (hstrip a ha hsmall).2)
  have hsmallNear : ∀ᶠ a in 𝓝[>] k, f a < guard :=
    (huscF.mono Ioi_subset_Ici_self) guard hgap
  have hall (w : ℝ) (hw : w ∈ Icc k b) : M w ≠ ⊤ ∧ 0 ≤ m w := by
    rcases eq_or_lt_of_le hw.1 with hkw | hkw
    · subst w
      exact ⟨hfiniteK, hmkpos.le⟩
    · obtain ⟨a, hsmall, ha⟩ :=
        (hsmallNear.and (Ioo_mem_nhdsGT (lt_min hkd hkw))).exists
      have had : a ∈ Ioo k d := ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩
      have haw : a ≤ w := (ha.2.trans_le (min_le_right _ _)).le
      have hs := (hstrip a had hsmall).1 w ⟨haw, hw.2⟩
      exact ⟨hs.1, hs.2.1⟩
  exact ⟨hall, hfanti,
    DifferentialGeometry.Analysis.le_exp_mul_of_antitoneOn_exp_mul_div
      hk hkb hfanti hclosed⟩

theorem traced_weighted_minimum_restarts_on_incoming_stage_without_loss
    (a₀ c : ℝ) (Cderiv : ℝ≥0) (ha₀ : 0 < a₀)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ)
    (hSupport :
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      H.time (H.activeStage t) < t.val →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0)
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hrecenter : parameters.recenterConstant ≤ c)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A) (hT : 2 * r ^ 2 < t.val)
    (hseed : H.isParabolicallyRmControlledBall t p r)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (hpole : H.time (H.activeStage t) < t.val)
    (k b : ℝ) (hk : 0 < k) (hkb : k < b)
    (hbhalf : b ^ 2 ≤ r ^ 2 / 2)
    (eventIndex : Fin H.eventCount) (hfSeed : H.activeStage aSeed ≤ eventIndex.castSucc)
    (hl : eventIndex.succ ≤ H.activeStage t)
    (hevent : t.val - k ^ 2 = H.time eventIndex.succ)
    {Dcap εcap : ℝ} {ncap : ℕ}
    (S : ∀ c : (H.event eventIndex).RetainedBoundaryIndex,
      (H.event eventIndex).PresentedStaticCap parameters.fixed Dcap ncap εcap c)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : εcap ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap)
    (O z : (H.event eventIndex).old)
    (hOin : O.val.val = seedTrace.point eventIndex.castSucc hfSeed (eventIndex.castSucc_le_succ.trans hl))
    (hO : ∀ c, (H.event eventIndex).oldOutput O ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hz : ∀ c, (H.event eventIndex).oldOutput z ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (L : ℝ)
    (hinside : riemannianEDistOf (H.event eventIndex).outputMetric
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) <
      ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)))
    (hcost : H.regularizedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) 0 k x
      ((H.event eventIndex).oldOutput z) = (L : WithTop ℝ))
    (hcontact : H.physicalWeightedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) r A k x
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) =
      H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A k)
    (hclockEnd : H.time eventIndex.castSucc < t.val - b ^ 2) :
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : eventIndex.castSucc ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ b ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), eventIndex.castSucc ≤ i.castSucc → i.succ ≤ H.activeStage t →
        D * r ≤ nodeA i) →
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    let m : ℝ → ℝ := fun w => (M w).untopD 0
    let f : ℝ → ℝ := fun w =>
      Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
    f k ≤ 2 * r →
    (∀ w ∈ Icc k b, M w ≠ ⊤ ∧ 0 ≤ m w) ∧
    AntitoneOn f (Icc k b) ∧
    (∀ w ∈ Icc k b,
      m w ≤ Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) *
        (w / k) * m k ∧
      m w ≤ 2 * r * w * Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r)) := by
  exact traced_weighted_minimum_restarts_on_fixed_incoming_stage a₀ Cderiv ha₀ request
    H parameters records hfixed hscalar t p x r A hr hA hT
    aSeed hSeedTime hSeedClock seedTrace
    (fun a has hat v hv hhalf hclock hpast =>
      hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
        aSeed hSeedTime hSeedClock seedTrace a has hat v hv hhalf hclock hpole hpast)
    k b hk hkb hbhalf
    eventIndex hfSeed hl hevent S hcanonical hε hD O z hOin hO hz L hinside hcost hcontact
    hclockEnd

theorem traced_weighted_minimum_restarts_on_incoming_stage_without_loss_at_closed_poles
    (a₀ c : ℝ) (Cderiv : ℝ≥0) (ha₀ : 0 < a₀)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ)
    (hSupport :
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      parameters.recenterConstant ≤ c →
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ),
      0 < r → 1 ≤ A → 2 * r ^ 2 < t.val →
      H.isParabolicallyRmControlledBall t p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t),
      (aSeed : ℝ) = t.val - r ^ 2 →
    ∀ seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p,
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t) (v : ℝ),
      0 < v → v ^ 2 ≤ r ^ 2 / 2 → (a : ℝ) = t.val - v ^ 2 →
      t.val - v ^ 2 ∈ Ioo (H.time (H.activeStage a)) (H.stageEndTime (H.activeStage a)) →
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : first ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ v ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last →
        D * r ≤ nodeA i) →
    ∀ q : (H.stage first).Carrier,
      (∀ y : (H.stage first).Carrier,
        H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
          H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O y) →
      H.physicalWeightedCost first last hle t.val (3 / a₀) r A v x O q ≤
        ((2 * r * v * D : ℝ) : WithTop ℝ) →
    ∃ L : ℝ,
      H.regularizedCost first last hle t.val (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
      L ≤ (D - 1) * r ∧
      (∀ (i : Fin H.eventCount), first ≤ i.castSucc → i.succ ≤ last → L < nodeA i) ∧
      riemannianEDistOf (H.stageMetric first (t.val - v ^ 2)) O q <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 10)) ∧
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) ∧
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ 0 = x ∧
    ∃ hEnd : gamma ⟨first, le_rfl, hle⟩ v = q,
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ))) ∧
      H.regularizedExtendedAction first last t.val (3 / a₀) 0 v gamma = (L : WithTop ℝ) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time i.succ)))
          (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time i.succ)))) ∧
      let g := H.stageMetric first (t.val - v ^ 2)
      let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
        Eq.mp (congrArg (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hEnd)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma ⟨first, le_rfl, hle⟩) v)
      let R := metricScalarAt g q
      ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
        IsOpen U ∧ (q, v) ∈ U ∧
        ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧ F (q, v) = L ∧
        (∀ z ∈ U, H.regularizedCost first last hle t.val (3 / a₀) 0 z.2 x z.1 ≤
          (F z : WithTop ℝ)) ∧
        gradientFun g (fun y => F (y, v)) q = V ∧
        HasDerivAt (fun w => F (q, w))
          (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v ∧
        laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + 1 / (2 * v) ∧
        (∀ᶠ y in 𝓝 q, H.regularizedCost first last hle t.val (3 / a₀) 0 v x y ≠ ⊤) ∧
        let t0 := t.val - v ^ 2
        let actualArg : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          (riemannianEDistOf (H.stageMetric first s) O y).toReal / r -
            A * (1 - 2 * ((t.val - s) / r ^ 2))
        let actualWeighted : ℝ → (H.stage first).Carrier → ℝ := fun s y =>
          DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg s y) *
          (2 * Real.sqrt (t.val - s) *
            (H.regularizedCost first last hle t.val (3 / a₀) 0
              (Real.sqrt (t.val - s)) x y).untopD 0 + 2 * r * Real.sqrt (t.val - s))
        IsLocalMin (actualWeighted t0) q ∧
        ∃ W : (H.stage first).Carrier × ℝ → ℝ,
          W (q, t0) = actualWeighted t0 q ∧
          (∀ᶠ y in 𝓝 q, actualWeighted t0 y ≤ W (y, t0)) ∧
          (∀ᶠ s in 𝓝 t0, actualWeighted s q ≤ W (q, s)) ∧
          IsLocalMin (fun y => W (y, t0)) q ∧
          DifferentiableAt ℝ (fun s => W (q, s)) t0 ∧
          0 ≤ laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
          -(C / r ^ 2) * actualWeighted t0 q -
            (7 + r / v) * DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value (actualArg t0 q) ≤
            deriv (fun s => W (q, s)) t0 -
              laplacian (leviCivitaConnection g) g (fun y => W (y, t0)) q ∧
        let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
        let Mstage : ℝ → WithTop ℝ := fun w => sInf (Set.range
          (H.physicalWeightedCost first last hle t.val (3 / a₀) r A w x O))
        let m : ℝ → ℝ := fun w => (M w).untopD 0
        let f : ℝ → ℝ := fun w =>
          Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
        (∀ᶠ w in 𝓝 v, M w = Mstage w) ∧
        M v = (actualWeighted t0 q : WithTop ℝ) ∧ m v = actualWeighted t0 q ∧
        (∀ᶠ w in 𝓝 v, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w ≤ W (q, t.val - w ^ 2)) ∧
        ∃ psi : ℝ → ℝ, ∃ d : ℝ,
          psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧ HasDerivAt psi d v ∧ d ≤ 0)
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hrecenter : parameters.recenterConstant ≤ c)
    (hfixed : ∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y)
    (hscalar : ∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier) (r A : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A) (hT : 2 * r ^ 2 < t.val)
    (hseed : H.isParabolicallyRmControlledBall t p r)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (k b : ℝ) (hk : 0 < k) (hkb : k < b)
    (hbhalf : b ^ 2 ≤ r ^ 2 / 2)
    (eventIndex : Fin H.eventCount) (hfSeed : H.activeStage aSeed ≤ eventIndex.castSucc)
    (hl : eventIndex.succ ≤ H.activeStage t)
    (hevent : t.val - k ^ 2 = H.time eventIndex.succ)
    {Dcap εcap : ℝ} {ncap : ℕ}
    (S : ∀ c : (H.event eventIndex).RetainedBoundaryIndex,
      (H.event eventIndex).PresentedStaticCap parameters.fixed Dcap ncap εcap c)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : εcap ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap)
    (O z : (H.event eventIndex).old)
    (hOin : O.val.val = seedTrace.point eventIndex.castSucc hfSeed (eventIndex.castSucc_le_succ.trans hl))
    (hO : ∀ c, (H.event eventIndex).oldOutput O ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hz : ∀ c, (H.event eventIndex).oldOutput z ∉ (S c).window ''
      {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (L : ℝ)
    (hinside : riemannianEDistOf (H.event eventIndex).outputMetric
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) <
      ENNReal.ofReal (r * (A * (1 - 2 * k ^ 2 / r ^ 2) + 1 / 10)))
    (hcost : H.regularizedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) 0 k x
      ((H.event eventIndex).oldOutput z) = (L : WithTop ℝ))
    (hcontact : H.physicalWeightedCost eventIndex.succ (H.activeStage t) hl t.val (3 / a₀) r A k x
        ((H.event eventIndex).oldOutput O) ((H.event eventIndex).oldOutput z) =
      H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A k)
    (hclockEnd : H.time eventIndex.castSucc < t.val - b ^ 2) :
    let C := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
    ∀ (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ),
      (∀ (i : Fin H.eventCount) (_hf : eventIndex.castSucc ≤ i.castSucc) (_hl : i.succ ≤ H.activeStage t),
        let req := request (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)
        0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧ b ≤ nodeE i ∧
        H.isParabolicallyRmControlledBall t x (nodeR i) ∧
        parameters.delta (H.time i.succ) ≤ req.2.2.2 ∧
        parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
        (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
          ∀ b, (records j).delta b ≤ req.2.2.2) ∧
        (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
          ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
            nodeQ i < metricScalarAt (H.stageMetric j s) y →
            |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
              Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
        (∀ b : (H.event i).RetainedBoundaryIndex,
          ∃ (Dbig ζ : ℝ) (m : ℕ)
            (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
            req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ m ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
            S.neck.scale = ((records i).static b).neck.scale)) →
      (∀ (i : Fin H.eventCount), eventIndex.castSucc ≤ i.castSucc → i.succ ≤ H.activeStage t →
        D * r ≤ nodeA i) →
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    let m : ℝ → ℝ := fun w => (M w).untopD 0
    let f : ℝ → ℝ := fun w =>
      Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
    f k ≤ 2 * r →
    (∀ w ∈ Icc k b, M w ≠ ⊤ ∧ 0 ≤ m w) ∧
    AntitoneOn f (Icc k b) ∧
    (∀ w ∈ Icc k b,
      m w ≤ Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) *
        (w / k) * m k ∧
      m w ≤ 2 * r * w * Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r)) := by
  exact traced_weighted_minimum_restarts_on_fixed_incoming_stage a₀ Cderiv ha₀ request
    H parameters records hfixed hscalar t p x r A hr hA hT
    aSeed hSeedTime hSeedClock seedTrace
    (fun a has hat v hv hhalf hclock hpast =>
      hSupport H parameters records hrecenter hfixed hscalar t p x r A hr hA hT hseed
        aSeed hSeedTime hSeedClock seedTrace a has hat v hv hhalf hclock hpast)
    k b hk hkb hbhalf
    eventIndex hfSeed hl hevent S hcanonical hε hD O z hOin hO hz L hinside hcost hcontact
    hclockEnd

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
