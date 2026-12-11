module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedMinimumPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.DistinctPoleWeightedStagePropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.NonnegativeClockRetainedCapWindowExterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut

public section

section DistinctPoleBirthWeightedMinimumPort

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem backward_trace_point_before_birth_eq_old
    (H : ObservedHistory.{u}) {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {endpoint : (H.stage last).Carrier} (trace : Surgery.Topology.BackwardPointTrace H first last hle endpoint)
    (i : Fin H.eventCount) (hlast : last = i.succ) (hf : first ≤ i.castSucc)
    (z : (H.event i).old) (hz : HEq ((H.event i).oldOutput z) endpoint) :
    trace.point i.castSucc hf (i.castSucc_le_succ.trans hlast.symm.le) = z.val.val := by
  have hEndpoint (j : Fin (H.eventCount + 1)) (hjf : first ≤ j) (hjl : j ≤ last)
      (hj : j = last) : HEq (trace.point j hjf hjl) endpoint := by
    subst j
    exact heq_of_eq trace.endpoint_eq
  obtain ⟨w, _hwInterior, hwin, hwout⟩ := trace.crossing i hf hlast.symm.le
  have hwz : (H.event i).oldOutput w = (H.event i).oldOutput z :=
    eq_of_heq ((heq_of_eq hwout).trans
      ((hEndpoint i.succ (hf.trans i.castSucc_le_succ) hlast.symm.le hlast.symm).trans hz.symm))
  have hweq : w = z := (H.event i).oldOutput_injective hwz
  exact hwin.symm.trans (congrArg (fun y : (H.event i).old => y.val.val) hweq)

private theorem exists_pos_clock_distance_lt_of_birth_terminal_distance_lt
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount)
    (hbirth : t.val = H.time i.succ) (O z : (H.event i).old) (R : ℝ)
    (hdist : riemannianEDistOf (H.event i).terminal.metric
      ((H.event i).oldTerminal O) ((H.event i).oldTerminal z) < ENNReal.ofReal R) :
    ∃ e : ℝ, 0 < e ∧ e ^ 2 < t.val - H.time i.castSucc ∧
      ∀ v : ℝ, 0 < v → v < e →
        riemannianEDistOf (H.stageMetric i.castSucc (t.val - v ^ 2))
          O.val.val z.val.val < ENNReal.ofReal R := by
  have hpast : H.time i.castSucc < t.val := by
    rw [hbirth]
    exact H.time_strictMono i.castSucc_lt_succ
  have hnear : ∀ᶠ s in 𝓝[<] t.val,
      riemannianEDistOf (H.stageMetric i.castSucc s) O.val.val z.val.val < ENNReal.ofReal R := by
    rw [hbirth]
    filter_upwards [(H.event i).terminal.eventually_riemannianEDistOf_lt
      ((H.event i).oldTerminal O) ((H.event i).oldTerminal z) hdist] with s hs
    simpa only [stageMetric_castSucc_apply, (H.event i).oldTerminal_eq] using hs
  obtain ⟨d, hd, hbound⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hpast).mp hnear
  let e : ℝ := Real.sqrt ((t.val - d) / 2)
  have hed : 0 < (t.val - d) / 2 := by linarith only [hd.2]
  have he : 0 < e := Real.sqrt_pos.mpr hed
  have he2 : e ^ 2 = (t.val - d) / 2 := Real.sq_sqrt hed.le
  refine ⟨e, he, ?_, ?_⟩
  · linarith only [he2, hd.1, hd.2]
  · intro v hv hve
    have hv2 : v ^ 2 < e ^ 2 := (sq_lt_sq₀ hv.le he.le).mpr hve
    exact hbound ⟨by linarith only [hv2, he2, hd.2],
      sub_lt_self _ (sq_pos_of_pos hv)⟩

theorem exists_distinct_pole_initial_weighted_minimum_and_limit_at_birth
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H i parameters)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hfixed : ∀ z, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ z)
    (hscalar : ∀ z, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) z)
    (aSeed t : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (p x : (H.stageAt t).Carrier) (r rho A : ℝ)
    (hr : 0 < r) (hA : 1 ≤ A)
    (hSeedClock : (aSeed : ℝ) = (t : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (hPoleTest : H.isParabolicallyRmControlledBall t x rho)
    (hrecent : 2 * r ^ 2 < (t : ℝ))
    (i : Fin H.eventCount) (hactive : H.activeStage t = i.succ)
    (hbirth : (t : ℝ) = H.time i.succ)
    {Dcap εcap : ℝ} {mcap : ℕ}
    (S : ∀ b : (H.event i).RetainedBoundaryIndex,
      (H.event i).PresentedStaticCap parameters.fixed Dcap mcap εcap b)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow)
    (hε : εcap ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap)
    (Oold xold : (H.event i).old)
    (hO : HEq ((H.event i).oldOutput Oold) p)
    (hx : HEq ((H.event i).oldOutput xold) x)
    (hOoutside : ∀ b, (H.event i).oldOutput Oold ∉ (S b).window ''
      {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hxoutside : ∀ b, (H.event i).oldOutput xold ∉ (S b).window ''
      {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hdist : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (A * r)) :
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    (∃ e : ℝ, 0 < e ∧ e ≤ r / 4 ∧ e ≤ rho / 2 ∧
      e ^ 2 < (t : ℝ) - H.time i.castSucc ∧ 6 * e ^ 3 / rho ^ 2 ≤ r / 4 ∧
      ∀ v : ℝ, 0 < v → v < e →
        ∃ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t),
          (a : ℝ) = (t : ℝ) - v ^ 2 ∧
          H.activeStage a = i.castSucc ∧
          let first := H.activeStage a
          let last := H.activeStage t
          let hle := H.activeStage_mono hat
          let O := seedTrace.point first (H.activeStage_mono has) hle
          ∃ poleTrace : Surgery.Topology.BackwardPointTrace H first last hle x,
            poleTrace.isRmControlled (hat := hat) rho ∧
            let y := poleTrace.point first le_rfl hle
            riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O y <
              ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2))) ∧
            ∃ action : ℝ,
              action ∈ H.regularizedC1ActionValues first last hle t 0 v x y ∧
              (action : WithTop ℝ) ∈ H.regularizedActionValues first last hle t (3 / a₀) 0 v x y ∧
              H.regularizedCost first last hle t (3 / a₀) 0 v x y ≤ (action : WithTop ℝ) ∧
              action ≤ 6 * v ^ 3 / rho ^ 2 ∧
              ∃ (q : (H.stage first).Carrier) (L m : ℝ),
                H.regularizedCost first last hle t (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
                riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O q <
                  ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 12)) ∧
                L ≤ action ∧ 3 * r / 4 ≤ L + r ∧
                H.physicalWeightedCost first last hle t (3 / a₀) r A v x O q = (m : WithTop ℝ) ∧
                M v = (m : WithTop ℝ) ∧ 0 < m ∧
                2 * r - 4 * v ^ 3 / r ^ 2 ≤ m / v ∧
                m / v ≤ 2 * r + 12 * v ^ 3 / rho ^ 2 ∧
                ∀ z : (H.stage first).Carrier,
                  H.physicalWeightedCost first last hle t (3 / a₀) r A v x O q ≤
                    H.physicalWeightedCost first last hle t (3 / a₀) r A v x O z) ∧
    (∀ᶠ v in 𝓝[>] (0 : ℝ), M v ≠ ⊤) ∧
    Tendsto (fun v : ℝ => (M v).untopD 0 / v) (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) := by
  classical
  intro M
  obtain ⟨hrho, aPole, hPoleTime, hPoleClock, hPoleTraces⟩ := hPoleTest
  have hxball : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) x rho := by
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) x x < ENNReal.ofReal rho
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hrho
  obtain ⟨fullPoleTrace, hFullPoleTrace⟩ := hPoleTraces x hxball
  have hpostDistAt (j : Fin (H.eventCount + 1)) (hj : j = i.succ)
      (p' x' : (H.stage j).Carrier)
      (hp' : HEq ((H.event i).oldOutput Oold) p')
      (hx' : HEq ((H.event i).oldOutput xold) x')
      (hd : riemannianEDistOf (H.stageMetric j t.val) p' x' < ENNReal.ofReal (A * r)) :
      riemannianEDistOf (H.event i).outputMetric
        ((H.event i).oldOutput Oold) ((H.event i).oldOutput xold) < ENNReal.ofReal (A * r) := by
    subst j
    rw [← eq_of_heq hp', ← eq_of_heq hx', hbirth, H.stageMetric_initial,
      ← H.event_output i] at hd
    exact hd
  have hpostDist := hpostDistAt (H.activeStage t) hactive p x hO hx hdist
  have hterminalDist :=
    ((H.event i).oldTerminal_edist_le_of_outside_canonical_cap_windows S
      (records i).old_eq_retained hcanonical hε hD Oold xold hOoutside hxoutside).trans_lt
        hpostDist
  obtain ⟨R, hdR, hRAr⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hterminalDist)
  have hR : riemannianEDistOf (H.event i).terminal.metric
      ((H.event i).oldTerminal Oold) ((H.event i).oldTerminal xold) < ENNReal.ofReal R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hterminalDist)).mpr hdR
  obtain ⟨eD, heD, heDage, hDistance⟩ :=
    exists_pos_clock_distance_lt_of_birth_terminal_distance_lt H t i hbirth Oold xold R hR
  have hgapCont : Continuous (fun w : ℝ => r * (A * (1 - 2 * w ^ 2 / r ^ 2))) := by
    fun_prop
  have hgap0 : R < r * (A * (1 - 2 * (0 : ℝ) ^ 2 / r ^ 2)) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, mul_one, mul_comm r A]
      using hRAr
  have hgap : ∀ᶠ w in 𝓝 (0 : ℝ), R < r * (A * (1 - 2 * w ^ 2 / r ^ 2)) :=
    hgapCont.continuousAt.eventually (Ioi_mem_nhds hgap0)
  have hcubeCont : Continuous (fun w : ℝ => 6 * w ^ 3 / rho ^ 2) := by fun_prop
  have hcube0 : 6 * (0 : ℝ) ^ 3 / rho ^ 2 < r / 4 := by
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div] using
      (div_pos hr (by norm_num : (0 : ℝ) < 4))
  have hcubeNear : ∀ᶠ w in 𝓝 (0 : ℝ), 6 * w ^ 3 / rho ^ 2 < r / 4 :=
    hcubeCont.continuousAt.eventually (Iio_mem_nhds hcube0)
  obtain ⟨d, hd, hsmall⟩ := Metric.eventually_nhds_iff.mp (hgap.and hcubeNear)
  let e : ℝ := min eD (min (r / 4) (min (rho / 2) (d / 2)))
  have he : 0 < e := lt_min heD (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have heeD : e ≤ eD := min_le_left _ _
  have her : e ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have herho : e ≤ rho / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hed : e < d := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hd)
  have heage : e ^ 2 < (t : ℝ) - H.time i.castSucc :=
    (pow_le_pow_left₀ he.le heeD 2).trans_lt heDage
  have heDist : dist e (0 : ℝ) < d := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos he] using hed
  have hecube : 6 * e ^ 3 / rho ^ 2 ≤ r / 4 := (hsmall heDist).2.le
  have hHI := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hscalar
  have hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ z : (H.stage j).Carrier, -(3 / a₀) ≤ metricScalarAt (H.stageMetric j s) z := by
    intro j s hs z
    have htime := (H.stageDomain_subset j hs).1
    have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
      div_le_div_of_nonneg_left (by norm_num) ha₀ (le_add_of_nonneg_right htime)
    exact (show -(3 / a₀) ≤ -3 / (a₀ + s) by
      simpa only [neg_div] using neg_le_neg hratio).trans (hHI.1 j s hs z).2
  have hlocal : ∀ v : ℝ, 0 < v → v < e →
      ∃ (a : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ a) (hat : a ≤ t),
        (a : ℝ) = (t : ℝ) - v ^ 2 ∧
        H.activeStage a = i.castSucc ∧
        let first := H.activeStage a
        let last := H.activeStage t
        let hle := H.activeStage_mono hat
        let O := seedTrace.point first (H.activeStage_mono has) hle
        ∃ poleTrace : Surgery.Topology.BackwardPointTrace H first last hle x,
          poleTrace.isRmControlled (hat := hat) rho ∧
          let y := poleTrace.point first le_rfl hle
          riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O y <
            ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2))) ∧
          ∃ action : ℝ,
            action ∈ H.regularizedC1ActionValues first last hle t 0 v x y ∧
            (action : WithTop ℝ) ∈ H.regularizedActionValues first last hle t (3 / a₀) 0 v x y ∧
            H.regularizedCost first last hle t (3 / a₀) 0 v x y ≤ (action : WithTop ℝ) ∧
            action ≤ 6 * v ^ 3 / rho ^ 2 ∧
            ∃ (q : (H.stage first).Carrier) (L m : ℝ),
              H.regularizedCost first last hle t (3 / a₀) 0 v x q = (L : WithTop ℝ) ∧
              riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O q <
                ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 12)) ∧
              L ≤ action ∧ 3 * r / 4 ≤ L + r ∧
              H.physicalWeightedCost first last hle t (3 / a₀) r A v x O q = (m : WithTop ℝ) ∧
              M v = (m : WithTop ℝ) ∧ 0 < m ∧
              2 * r - 4 * v ^ 3 / r ^ 2 ≤ m / v ∧
              m / v ≤ 2 * r + 12 * v ^ 3 / rho ^ 2 ∧
              ∀ z : (H.stage first).Carrier,
                H.physicalWeightedCost first last hle t (3 / a₀) r A v x O q ≤
                  H.physicalWeightedCost first last hle t (3 / a₀) r A v x O z := by
    intro v hv hve
    have hvr : v ≤ r / 4 := hve.le.trans her
    have hvrHalf : v ≤ r / 2 := by linarith
    have hvrho : v ≤ rho / 2 := hve.le.trans herho
    have hv2r : v ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hv.le (by linarith : v ≤ r) 2
    have hv2rho : v ^ 2 ≤ rho ^ 2 :=
      pow_le_pow_left₀ hv.le (by linarith : v ≤ rho) 2
    have hasTime : (aSeed : ℝ) ≤ (t : ℝ) - v ^ 2 := by
      rw [hSeedClock]
      linarith only [hv2r]
    let a : Icc (0 : ℝ) H.horizon :=
      ⟨(t : ℝ) - v ^ 2, aSeed.property.1.trans hasTime,
        (sub_le_self (t : ℝ) (sq_nonneg v)).trans t.property.2⟩
    have has : aSeed ≤ a := hasTime
    have hat : a ≤ t := sub_le_self (t : ℝ) (sq_nonneg v)
    have hPoleA : aPole ≤ a := by
      change (aPole : ℝ) ≤ (t : ℝ) - v ^ 2
      rw [hPoleClock]
      linarith only [hv2rho]
    have hstage : H.activeStage a = i.castSucc := by
      apply (H.mem_stageDomain_iff a i.castSucc).mp
      change (t : ℝ) - v ^ 2 ∈ H.stageDomain i.castSucc
      rw [stageDomain, Fin.lastCases_castSucc]
      refine ⟨?_, ?_⟩
      · have hh := (pow_le_pow_left₀ hv.le hve.le 2).trans_lt heage
        linarith only [hh]
      · rw [← hbirth]
        exact sub_lt_self _ (sq_pos_of_pos hv)
    let first := H.activeStage a
    let last := H.activeStage t
    let hle := H.activeStage_mono hat
    let O := seedTrace.point first (H.activeStage_mono has) hle
    let poleTrace : Surgery.Topology.BackwardPointTrace H first last hle x :=
      fullPoleTrace.restrictFirst (H.activeStage_mono hPoleA) hle
    have hpTrace : poleTrace.isRmControlled (hat := hat) rho :=
      hFullPoleTrace.restrictFirst fullPoleTrace hrho.le le_rfl hPoleA hat
    let y := poleTrace.point first le_rfl hle
    have hpair (j : Fin (H.eventCount + 1)) (hs : H.activeStage aSeed ≤ j)
        (hxj : first ≤ j) (hj : j ≤ last) (heq : j = i.castSucc) :
        riemannianEDistOf (H.stageMetric j ((t : ℝ) - v ^ 2))
          (seedTrace.point j hs hj) (poleTrace.point j hxj hj) =
            riemannianEDistOf (H.stageMetric i.castSucc ((t : ℝ) - v ^ 2))
              Oold.val.val xold.val.val := by
      subst j
      rw [backward_trace_point_before_birth_eq_old H seedTrace i hactive hs Oold hO,
        backward_trace_point_before_birth_eq_old H poleTrace i hactive hxj xold hx]
    have hvDist : dist v (0 : ℝ) < d := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hv] using hve.trans hed
    have hsmallv := hsmall hvDist
    have hplateau : riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O y <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2))) := by
      rw [show riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O y =
          riemannianEDistOf (H.stageMetric i.castSucc ((t : ℝ) - v ^ 2))
            Oold.val.val xold.val.val from
        hpair first (H.activeStage_mono has) le_rfl hle hstage]
      exact (hDistance v hv (hve.trans_le heeD)).trans_le
        (ENNReal.ofReal_le_ofReal hsmallv.1.le)
    obtain ⟨action, hC1, haction⟩ :=
      poleTrace.exists_regularizedC1ActionValues_le_of_isRmControlled hrho hv.le rfl hpTrace
    have hAC : (action : WithTop ℝ) ∈
        H.regularizedActionValues first last hle t (3 / a₀) 0 v x y :=
      H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle
        (fun j w hw z => hfloor j.val ((t : ℝ) - w ^ 2)
          (H.mapsTo_regularizedStage_Ioo t 0 v j.val hw) z) x y hC1
    have hcostle := H.regularizedCost_le_of_competitor first last hle t (3 / a₀) 0 v x y hAC
    have hhalf : v ^ 2 ≤ r ^ 2 / 2 := by
      have hh := pow_le_pow_left₀ hv.le hvrHalf 2
      nlinarith only [hh, sq_nonneg r]
    have hshift : 0 ≤ A * (1 - 2 * v ^ 2 / r ^ 2) := by
      apply mul_nonneg (by linarith only [hA])
      have hh : 2 * v ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr (by linarith)
      linarith only [hh]
    have hroom : 2 * v ^ 3 / r ^ 2 ≤ r / 4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      have hh := pow_le_pow_left₀ hv.le hvrHalf 3
      nlinarith only [hh]
    have hLsc : LowerSemicontinuous (H.regularizedCost first last hle t (3 / a₀) 0 v x) :=
      H.lowerSemicontinuous_regularizedCost first last hle t (3 / a₀) 0 v
        (by simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t)
        (fun j w hw z => hfloor j.val ((t : ℝ) - w ^ 2)
          (H.mapsTo_regularizedStage_Ioo t 0 v j.val hw) z) x
    have hLower (z : (H.stage first).Carrier) :
        ((-2 * v ^ 3 / r ^ 2 : ℝ) : WithTop ℝ) ≤
          H.regularizedCost first last hle t (3 / a₀) 0 v x z :=
      H.regularizedCost_ge_recent_half_time_of_cutoff_records records ha₀ hfixed hscalar
        first last hle hr hv.le hhalf hrecent x z
    have hactionSmall : action ≤ r / 4 := haction.trans hsmallv.2.le
    have hplateau' : riemannianEDistOf (H.stageMetric first ((t : ℝ) - v ^ 2)) O y <
        ENNReal.ofReal (r * (A * (1 - 2 * v ^ 2 / r ^ 2) + 1 / 20)) :=
      hplateau.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith only [hr]))
    obtain ⟨q, L, m, hcost, hinner, hLact, hLr, hW, hInf, hmpos, hlo, hhi, hglobal⟩ :=
      H.exists_physicalWeightedCost_minimum_of_plateau_competitor first last hle t (3 / a₀)
        r A v x O y hr hv hshift hroom hLsc hLower action hAC hactionSmall hplateau'
    have hM : M v = (m : WithTop ℝ) := by
      dsimp only [M, tracedPhysicalWeightedMinimum]
      rw [dite_eq_left hasTime]
      exact hInf
    have hhi' : m / v ≤ 2 * r + 12 * v ^ 3 / rho ^ 2 := by
      have h12 : 2 * action ≤ 12 * v ^ 3 / rho ^ 2 := by
        have h6 : 12 * v ^ 3 / rho ^ 2 = 2 * (6 * v ^ 3 / rho ^ 2) := by ring
        rw [h6]
        exact mul_le_mul_of_nonneg_left haction (by norm_num)
      linarith only [hhi, h12]
    refine ⟨a, has, hat, rfl, hstage, poleTrace, hpTrace, hplateau,
      action, hC1, hAC, hcostle, haction, q, L, m,
      hcost, hinner, hLact, hLr, hW, hM, hmpos, hlo, hhi', hglobal⟩
  have hbds : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      M v ≠ ⊤ ∧ 2 * r - 4 * v ^ 3 / r ^ 2 ≤ (M v).untopD 0 / v ∧
        (M v).untopD 0 / v ≤ 2 * r + 12 * v ^ 3 / rho ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT he] with v hv
    obtain ⟨a, has, hat, hclock, hstage, trace, htrace, hplateau, action, hC1, hAC,
      hcostle, haction, q, L, m, hcost, hinner, hLact, hLr, hW, hM, hmpos, hlo, hhi, hglobal⟩ :=
      hlocal v hv.1 hv.2
    rw [hM, WithTop.untopD_coe]
    exact ⟨WithTop.coe_ne_top, hlo, hhi⟩
  have hlowLimit : Tendsto (fun v : ℝ => 2 * r - 4 * v ^ 3 / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) := by
    have hc : Continuous (fun v : ℝ => 2 * r - 4 * v ^ 3 / r ^ 2) := by fun_prop
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div, sub_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hhighLimit : Tendsto (fun v : ℝ => 2 * r + 12 * v ^ 3 / rho ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) := by
    have hc : Continuous (fun v : ℝ => 2 * r + 12 * v ^ 3 / rho ^ 2) := by fun_prop
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div, add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨⟨e, he, her, herho, heage, hecube, hlocal⟩,
    hbds.mono (fun _ h => h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowLimit hhighLimit
      (hbds.mono (fun _ h => h.2.1)) (hbds.mono (fun _ h => h.2.2))⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end DistinctPoleBirthWeightedMinimumPort

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem actual_zero_clock_pair_receives_no_shortcut
    (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (t : Icc (0 : ℝ) H.horizon) (p x : (H.stageAt t).Carrier)
    (r Aact rTerm : ℝ) (hr : 0 < r)
    (hseed : H.isParabolicallyRmControlledBall t p r)
    (hrTerm : 0 < rTerm) (hrTermLe : rTerm ≤ r)
    (htest : H.isParabolicallyRmControlledBall t x rTerm)
    (hseedBudget : 3 * r ≤ Aact)
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (htrace : seedTrace.isRmControlled (hat := hSeedTime) r)
    (i : Fin H.eventCount) (hactive : H.activeStage t = i.succ)
    (hbirth : t.val = H.time i.succ)
    {D ε : ℝ} {m : ℕ}
    (S : ∀ c : (H.event i).RetainedBoundaryIndex,
      (H.event i).PresentedStaticCap parameters.fixed D m ε c)
    (hcanonical : ∀ c, (S c).hasCanonicalWindow)
    (hε : ε ≤ 1 / 2) (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < D)
    (hEndpoint : ∀ (pole : (H.stageAt t).Carrier),
      H.isParabolicallyRmControlledBall t pole rTerm →
      ∀ (L : ℝ) (q : (H.stage i.succ).Carrier),
        L ∈ H.regularizedC1ActionValues i.succ (H.activeStage t) hactive.symm.le
          t.val 0 0 pole q →
        L ≤ Aact →
        ∀ c : (H.event i).RetainedBoundaryIndex,
          q ∉ (S c).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) :
    ∃ hfSeed : H.activeStage aSeed ≤ i.castSucc,
    ∃ O z : (H.event i).old,
      O.val.val = seedTrace.point i.castSucc hfSeed
        (i.castSucc_le_succ.trans hactive.symm.le) ∧
      HEq ((H.event i).oldOutput O) p ∧ HEq ((H.event i).oldOutput z) x ∧
      (∀ c, (H.event i).oldOutput O ∉ (S c).window ''
        {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∧
      (∀ c, (H.event i).oldOutput z ∉ (S c).window ''
        {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∧
      riemannianEDistOf (H.event i).terminal.metric
        ((H.event i).oldTerminal O) ((H.event i).oldTerminal z) ≤
      riemannianEDistOf (H.event i).outputMetric
        ((H.event i).oldOutput O) ((H.event i).oldOutput z) := by
  classical
  have hZeroActionAt (j : Fin (H.eventCount + 1)) (hj : j = H.activeStage t)
      (hjl : j ≤ H.activeStage t) :
      ∃ y : (H.stage j).Carrier,
        (0 : ℝ) ∈ H.regularizedC1ActionValues j (H.activeStage t) hjl t.val 0 0 x y := by
    subst j
    refine ⟨x, (H.mem_regularizedC1ActionValues_self (H.activeStage t) x x).mpr ?_⟩
    have hupper : t.val - (0 : ℝ) ^ 2 ∈
        Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) := by
      simpa only [zero_pow two_ne_zero, sub_zero] using
        (show t.val ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) from
          ⟨H.activeStage_time_le t, H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)⟩)
    have hpast : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain (H.activeStage t) := by
      simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
    exact ⟨le_rfl, le_rfl, hupper, hpast, (fun _ => x), contMDiff_const,
      IntervalIntegrable.refl, rfl, rfl, by
        simp only [stageRegularizedAction, intervalIntegral.integral_same]⟩
  obtain ⟨_y, hZeroAction⟩ := hZeroActionAt i.succ hactive.symm hactive.symm.le
  rcases hZeroAction with ⟨_hu, _hv, _hupper, _hpast, gamma, hC1, hInt,
    hterminal, _hEnd, hNodes, hSum⟩
  have hAact : 0 ≤ Aact := (by positivity : 0 ≤ 3 * r).trans hseedBudget
  have hsmall : (∑ j : H.StageInterval i.succ (H.activeStage t),
      H.stageRegularizedAction j.val t.val (gamma j)
        (H.regularizedStageStart t.val 0 j.val)
        (H.regularizedStageEnd t.val 0 j.val)) ≤ Aact := hSum.trans_le hAact
  have hevent : t.val - (0 : ℝ) ^ 2 = H.time i.succ := by
    simpa only [zero_pow two_ne_zero, sub_zero] using hbirth
  obtain ⟨hfSeed, O, z, hOin, hOout, hzout, hOoutside, hzoutside⟩ :=
    H.exists_old_seed_and_endpoint_outside_retained_cap_windows_of_nonneg_clock
      parameters records t p x r 0 Aact rTerm hr le_rfl
      (by rw [zero_pow two_ne_zero]; positivity) hseed
      hrTerm hrTermLe htest hseedBudget aSeed hSeedTime hSeedClock seedTrace htrace
      i hactive.symm.le hevent S hcanonical hEndpoint gamma hC1 hInt hterminal hNodes hsmall
  have hSeedEndpoint (j : Fin (H.eventCount + 1))
      (hjf : H.activeStage aSeed ≤ j) (hjl : j ≤ H.activeStage t)
      (hj : j = H.activeStage t) : HEq (seedTrace.point j hjf hjl) p := by
    subst j
    exact heq_of_eq seedTrace.endpoint_eq
  have hO : HEq ((H.event i).oldOutput O) p :=
    (heq_of_eq hOout).trans (hSeedEndpoint i.succ
      (hfSeed.trans i.castSucc_le_succ) hactive.symm.le hactive.symm)
  have hJ : (⟨i.succ, le_rfl, hactive.symm.le⟩ :
      H.StageInterval i.succ (H.activeStage t)) =
      ⟨H.activeStage t, hactive.symm.le, le_rfl⟩ := Subtype.ext hactive.symm
  have hGammaHEq (j k : H.StageInterval i.succ (H.activeStage t)) (hjk : j = k) :
      HEq (gamma j 0) (gamma k 0) := by
    cases hjk
    rfl
  have hz : HEq ((H.event i).oldOutput z) x :=
    (heq_of_eq hzout).trans ((hGammaHEq _ _ hJ).trans (heq_of_eq hterminal))
  exact ⟨hfSeed, O, z, hOin, hO, hz, hOoutside, hzoutside,
    (H.event i).oldTerminal_edist_le_of_outside_canonical_cap_windows S
      (records i).old_eq_retained hcanonical hε hD O z hOoutside hzoutside⟩

theorem distinct_pole_birth_minimum_receives_first_incoming_stage
    (a₀ c : ℝ) (Cderiv : ℝ≥0) (ha₀ : 0 < a₀)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ)
    (hRequest : (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
        0 < req.1 ∧ req.1 ≤ 1 / 2 ∧ 0 < req.2.1 ∧ (DifferentialGeometry.Geometry.Neck.transitionEnd + 10) < req.2.1 ∧
          4 ≤ req.2.2.1 ∧ 0 < req.2.2.2))
    (hWindow : (∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
        let req := request Aact E rTerm qDeriv ρ
    ∀ (H : ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
      (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
      (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    ∀ (t : Icc (0 : ℝ) H.horizon)
      (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ),
      0 ≤ v → v ≤ E → t.val - v ^ 2 ∈ H.stageDomain first →
    ∀ (pole : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t pole rTerm →
    ∀ gamma : (j : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (gamma j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val t.val (gamma j)) volume
        (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) →
      gamma ⟨H.activeStage t, hle, le_rfl⟩ 0 = pole →
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
        ∃ z : (H.event j).old,
          z.val.val = gamma ⟨j.castSucc, hf, j.castSucc_le_succ.trans hl⟩
            (Real.sqrt (t.val - H.time j.succ)) ∧
          (H.event j).oldOutput z = gamma ⟨j.succ, hf.trans j.castSucc_le_succ, hl⟩
            (Real.sqrt (t.val - H.time j.succ))) →
      (∑ j : H.StageInterval first (H.activeStage t),
        H.stageRegularizedAction j.val t.val (gamma j)
          (H.regularizedStageStart t.val 0 j.val) (H.regularizedStageEnd t.val v j.val)) ≤ Aact →
    ∀ (i : Fin H.eventCount) (hf : first ≤ i.succ) (hl : i.succ ≤ H.activeStage t),
      t.val - v ^ 2 ≤ H.time i.succ →
      parameters.recenterConstant ≤ c →
      parameters.delta (H.time i.succ) ≤ req.2.2.2 →
      parameters.neckRadius (H.time i.succ) ≤ ρ →
      (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
        ∀ b, (records j).delta b ≤ req.2.2.2) →
      (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
        ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
          qDeriv < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
            Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) →
      ∀ (b : (H.event i).RetainedBoundaryIndex) (Dbig ζ : ℝ) (m : ℕ)
        (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        req.2.1 ≤ Dbig → req.2.2.1 ≤ m → ζ ≤ req.1 → S.hasCanonicalWindow →
        S.neck.scale = ((records i).static b).neck.scale →
        gamma ⟨i.succ, hf, hl⟩ (Real.sqrt (t.val - H.time i.succ)) ∉
          S.window '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dbig | ‖z.val‖ ≤ (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)}
      ))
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
    (hdist : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x <
      ENNReal.ofReal (A * r))
    (aSeed : Icc (0 : ℝ) H.horizon) (hSeedTime : aSeed ≤ t)
    (hSeedClock : (aSeed : ℝ) = t.val - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono hSeedTime) p)
    (poleEvent : Fin H.eventCount) (hactive : H.activeStage t = poleEvent.succ)
    (hbirth : t.val = H.time poleEvent.succ)
    (b Aact E rTerm qDeriv radiusCap : ℝ)
    (hb : 0 < b) (hhalf : b ^ 2 ≤ r ^ 2 / 2)
    (hage : H.time poleEvent.castSucc < t.val - b ^ 2)
    (hE : 0 ≤ E) (hrTerm : 0 < rTerm) (hqDeriv : 0 < qDeriv)
    (hRadiusCap : 0 < radiusCap) (hbE : b ≤ E) (hrTermLe : rTerm ≤ r)
    (hPoleTest : H.isParabolicallyRmControlledBall t x rTerm)
    (hfit : (Real.exp (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40) / 2 +
        32 / Real.sqrt 2) + 1) * r ≤ Aact)
    (hdelta : parameters.delta (H.time poleEvent.succ) ≤
      (request Aact E rTerm qDeriv radiusCap).2.2.2)
    (hRadius : parameters.neckRadius (H.time poleEvent.succ) ≤ radiusCap)
    {Dcap εcap : ℝ} {mcap : ℕ}
    (caps : ∀ j : (H.event poleEvent).RetainedBoundaryIndex,
      (H.event poleEvent).PresentedStaticCap parameters.fixed Dcap mcap εcap j)
    (hDcap : (request Aact E rTerm qDeriv radiusCap).2.1 ≤ Dcap)
    (hmcap : (request Aact E rTerm qDeriv radiusCap).2.2.1 ≤ mcap)
    (hεcap : εcap ≤ (request Aact E rTerm qDeriv radiusCap).1)
    (hcanonical : ∀ j, (caps j).hasCanonicalWindow)
    (hscale : ∀ j, (caps j).neck.scale = ((records poleEvent).static j).neck.scale) :
    ∃ hfSeed : H.activeStage aSeed ≤ poleEvent.castSucc,
    let Cweight := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
      (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    let M := H.tracedPhysicalWeightedMinimum aSeed t hSeedTime p x seedTrace (3 / a₀) r A
    let m : ℝ → ℝ := fun w => (M w).untopD 0
    let f : ℝ → ℝ := fun w =>
      Real.exp (-Cweight * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
    (∀ w ∈ Ioc (0 : ℝ) b,
      M w ≠ ⊤ ∧ 0 ≤ m w ∧
      m w ≤ 2 * r * w * Real.exp (Cweight * w ^ 2 / r ^ 2 + 32 * w / r)) ∧
    AntitoneOn f (Ioc (0 : ℝ) b) ∧
    (∀ w ∈ Ioc (0 : ℝ) b, f w ≤ 2 * r) ∧
    Tendsto (fun w : ℝ => m w / w) (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) ∧
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) ∧
    let hle := poleEvent.castSucc_le_succ.trans hactive.symm.le
    let O := seedTrace.point poleEvent.castSucc hfSeed hle
    ∀ w ∈ Ioc (0 : ℝ) b, ∃ y : (H.stage poleEvent.castSucc).Carrier,
      M w = H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
        t.val (3 / a₀) r A w x O y ∧
      ∀ z : (H.stage poleEvent.castSucc).Carrier,
        H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
          t.val (3 / a₀) r A w x O y ≤
        H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
          t.val (3 / a₀) r A w x O z := by
  classical
  let C0 := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound
    (2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
  have hC0 : 0 ≤ C0 := by
    apply DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.bound_nonneg
    nlinarith only [hA, sq_nonneg DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hDiv : (1 : ℝ) ≤ 32 / Real.sqrt 2 := by
    apply (le_div_iff₀ hsqrt).mpr
    nlinarith only [hsqrt2, sq_nonneg (Real.sqrt 2 - 1)]
  have hExponent : 1 ≤ C0 / 2 + 32 / Real.sqrt 2 := by
    linarith only [hC0, hDiv]
  have hD3 : 3 ≤ Real.exp (C0 / 2 + 32 / Real.sqrt 2) + 1 := by
    have hh := Real.add_one_le_exp (C0 / 2 + 32 / Real.sqrt 2)
    linarith only [hExponent, hh]
  have hseedBudget : 3 * r ≤ Aact :=
    (mul_le_mul_of_nonneg_right hD3 hr.le).trans hfit
  obtain ⟨_hεreq, hεhalf, _hRreq, hRbirth, _hmreq, _hδreq⟩ :=
    hRequest Aact E rTerm qDeriv radiusCap hE hrTerm hqDeriv hRadiusCap
  have hε : εcap ≤ 1 / 2 := hεcap.trans hεhalf
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < Dcap := hRbirth.trans_le hDcap
  have htrace : seedTrace.isRmControlled (hat := hSeedTime) r := by
    obtain ⟨_hr, aSeed', _hSeedTime', hSeedClock', hSeedTraces⟩ := hseed
    have haSeed : aSeed' = aSeed := Subtype.ext (hSeedClock'.trans hSeedClock.symm)
    subst aSeed'
    have hpball : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
      change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    obtain ⟨trace, hcontrol⟩ := hSeedTraces p hpball
    have heq : trace = seedTrace := Subsingleton.elim _ _
    simpa only [heq] using hcontrol
  have hLater (j : Fin H.eventCount) (hj : poleEvent.succ ≤ j.castSucc)
      (hjt : j.succ ≤ H.activeStage t) : False :=
    (not_lt_of_ge ((hjt.trans hactive.le).trans hj)) j.castSucc_lt_succ
  have hDerivative : ∀ j : Fin (H.eventCount + 1), poleEvent.succ ≤ j → j ≤ H.activeStage t →
      ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
        qDeriv < metricScalarAt (H.stageMetric j s) y →
        |derivWithin (fun u => metricScalarAt (H.stageMetric j u) y) (Iic s) s| ≤
          Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2 := by
    intro j hij _hjt _y s hs hsT _hQ
    have htime : t.val ≤ H.time j := by
      rw [hbirth]
      exact H.time_strictMono.monotone hij
    exact ((not_lt_of_ge hsT) (htime.trans_lt hs.1)).elim
  have hEndpoint : ∀ (pole : (H.stageAt t).Carrier),
      H.isParabolicallyRmControlledBall t pole rTerm →
      ∀ (L : ℝ) (q : (H.stage poleEvent.succ).Carrier),
        L ∈ H.regularizedC1ActionValues poleEvent.succ (H.activeStage t) hactive.symm.le
          t.val 0 0 pole q → L ≤ Aact →
        ∀ b : (H.event poleEvent).RetainedBoundaryIndex,
          q ∉ (caps b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow Dcap | ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
    intro pole hpole L q hAction hSmall b
    rcases hAction with ⟨_hu, _hv, _hupper, hpast, gamma, hC1, hInt,
      hterminal, hEnd, hNodes, hSum⟩
    have hstart : t.val - (0 : ℝ) ^ 2 ≤ H.time poleEvent.succ := by
      simpa only [zero_pow two_ne_zero, sub_zero] using hbirth.le
    have h := hWindow Aact E rTerm qDeriv radiusCap hE hrTerm hqDeriv hRadiusCap
      H parameters records hfixed hscalar t poleEvent.succ hactive.symm.le 0 le_rfl hE hpast
      pole hpole gamma hC1 hInt hterminal hNodes (hSum.trans_le hSmall)
      poleEvent le_rfl hactive.symm.le hstart hrecenter hdelta hRadius
      (by intro j hj hjt; exact (hLater j hj hjt).elim) hDerivative
      b Dcap εcap mcap (caps b) hDcap hmcap hεcap (hcanonical b) (hscale b)
    simpa only [← hbirth, sub_self, Real.sqrt_zero, hEnd] using h
  obtain ⟨hfSeed, Oold, xold, _hOin, hO, hx, hOoutside, hxoutside, _hDistance⟩ :=
    actual_zero_clock_pair_receives_no_shortcut H parameters records t p x r Aact rTerm
      hr hseed hrTerm hrTermLe hPoleTest hseedBudget aSeed hSeedTime hSeedClock seedTrace htrace
      poleEvent hactive hbirth caps hcanonical hε hD hEndpoint
  refine ⟨hfSeed, ?_⟩
  intro C M m f
  let D := Real.exp (C / 2 + 32 / Real.sqrt 2) + 1
  let guard := 2 * r * D * Real.exp (-C / 2 - 32 / Real.sqrt 2)
  let hle := poleEvent.castSucc_le_succ.trans hactive.symm.le
  let O := seedTrace.point poleEvent.castSucc hfSeed hle
  obtain ⟨_hinitialMinima, hfiniteNear, hlimit⟩ :=
    H.exists_distinct_pole_initial_weighted_minimum_and_limit_at_birth parameters records
      ha₀ hfixed hscalar aSeed t hSeedTime p x r rTerm A hr hA hSeedClock seedTrace hPoleTest hT
      poleEvent hactive hbirth caps hcanonical hε hD Oold xold hO hx hOoutside hxoutside hdist
  have hexp : Continuous (fun w : ℝ =>
      Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r)) := by fun_prop
  have hexpLimit : Tendsto (fun w : ℝ => Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, Real.exp_zero] using
      (hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun w : ℝ => Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-C * (0 : ℝ) ^ 2 / r ^ 2 - 32 * 0 / r))))
  have hfLimit : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (2 * r)) := by
    have hh := hexpLimit.mul hlimit
    convert hh using 1
    · funext w
      dsimp only [f, m, M]
      ring
    · simp only [one_mul]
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
  have hsmallNear : ∀ᶠ w in 𝓝[>] (0 : ℝ), f w < guard :=
    hfLimit.eventually (Iio_mem_nhds hguard)
  have hnodeIndex (j : Fin H.eventCount)
      (hf : poleEvent.castSucc ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t) :
      j = poleEvent := by
    apply Fin.ext
    have hh := hl.trans hactive.le
    change j.val + 1 ≤ poleEvent.val + 1 at hh
    change poleEvent.val ≤ j.val at hf
    omega
  have hstage (a : ℝ) (ha : 0 < a) (hab : a ≤ b)
      (hfinite : M a ≠ ⊤) (hsmall : f a < guard) :
      (∀ w ∈ Icc a b, M w ≠ ⊤ ∧ 0 ≤ m w ∧ m w < 2 * r * w * D) ∧
        AntitoneOn f (Icc a b) ∧
        ∀ w ∈ Icc a b, ∃ y : (H.stage poleEvent.castSucc).Carrier,
          M w = H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
            t.val (3 / a₀) r A w x O y ∧
          ∀ z : (H.stage poleEvent.castSucc).Carrier,
            H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
              t.val (3 / a₀) r A w x O y ≤
            H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
              t.val (3 / a₀) r A w x O z := by
    have hclock (w : ℝ) (hw : w ∈ Icc a b) :
        t.val - w ^ 2 ∈ Ioo (H.time poleEvent.castSucc) (H.stageEndTime poleEvent.castSucc) := by
      have hw0 : 0 < w := ha.trans_le hw.1
      have hsq := (sq_le_sq₀ hw0.le hb.le).mpr hw.2
      constructor
      · linarith only [hage, hsq]
      · rw [H.stageEndTime_castSucc, ← hbirth]
        exact sub_lt_self _ (sq_pos_of_pos hw0)
    have hentry : WithTop.map
        (fun z : ℝ => Real.exp (-C * a ^ 2 / r ^ 2 - 32 * a / r) * z / a) (M a) <
        (guard : WithTop ℝ) := by
      obtain ⟨value, hvalue⟩ := WithTop.ne_top_iff_exists.mp hfinite
      rw [← hvalue, WithTop.map_coe]
      apply WithTop.coe_lt_coe.mpr
      simpa only [f, m, ← hvalue, WithTop.untopD_coe] using hsmall
    have hs := distinct_pole_weighted_infimum_antitone_on_regular_stage_at_closed_poles
      a₀ c Cderiv ha₀ request hSupport H parameters records hrecenter hfixed hscalar
      t p x r A hr hA hT hseed aSeed hSeedTime hSeedClock seedTrace
      poleEvent.castSucc hfSeed hle a b ha hab hhalf hclock
      (fun _ => Aact) (fun _ => E) (fun _ => rTerm) (fun _ => qDeriv) (fun _ => radiusCap)
      (by
        intro j hf hl
        have hj := hnodeIndex j hf hl
        subst j
        exact ⟨hE, hrTerm, hqDeriv, hRadiusCap, hbE, hPoleTest, hdelta, hRadius,
          (by intro j hj hjt; exact (hLater j hj hjt).elim), hDerivative,
          fun z => ⟨Dcap, εcap, mcap, caps z, hDcap, hmcap, hεcap, hcanonical z, hscale z⟩⟩)
      (by intro _j _hf _hl; exact hfit) hentry
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.2⟩
  have hall (w : ℝ) (hw : w ∈ Ioc (0 : ℝ) b) : M w ≠ ⊤ ∧ 0 ≤ m w := by
    obtain ⟨a, hfinite, hsmall, ha⟩ :=
      (hfiniteNear.and (hsmallNear.and (Ioo_mem_nhdsGT hw.1))).exists
    have hs := hstage a ha.1 (ha.2.le.trans hw.2) hfinite hsmall
    exact ⟨(hs.1 w ⟨ha.2.le, hw.2⟩).1, (hs.1 w ⟨ha.2.le, hw.2⟩).2.1⟩
  have hfanti : AntitoneOn f (Ioc (0 : ℝ) b) := by
    intro u hu v hv huv
    obtain ⟨a, hfinite, hsmall, ha⟩ :=
      (hfiniteNear.and (hsmallNear.and (Ioo_mem_nhdsGT hu.1))).exists
    have hs := hstage a ha.1 (ha.2.le.trans hu.2) hfinite hsmall
    exact hs.2.1 ⟨ha.2.le, hu.2⟩ ⟨ha.2.le.trans huv, hv.2⟩ huv
  have hfBound (w : ℝ) (hw : w ∈ Ioc (0 : ℝ) b) : f w ≤ 2 * r := by
    apply ge_of_tendsto hfLimit
    filter_upwards [hfiniteNear, hsmallNear, Ioo_mem_nhdsGT hw.1]
      with a hfinite hsmall ha
    have hs := hstage a ha.1 (ha.2.le.trans hw.2) hfinite hsmall
    exact hs.2.1 ⟨le_rfl, ha.2.le.trans hw.2⟩ ⟨ha.2.le, hw.2⟩ ha.2.le
  refine ⟨?_, hfanti, hfBound, hlimit, hfLimit, ?_⟩
  · intro w hw
    refine ⟨(hall w hw).1, (hall w hw).2, ?_⟩
    have hh : Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w ≤ 2 * r * w :=
      (div_le_iff₀ hw.1).mp (hfBound w hw)
    have hcancel : Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r) *
        Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) = 1 := by
      rw [← Real.exp_add, show (C * w ^ 2 / r ^ 2 + 32 * w / r) +
        (-C * w ^ 2 / r ^ 2 - 32 * w / r) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hh
      (Real.exp_pos (C * w ^ 2 / r ^ 2 + 32 * w / r)).le
    have hm : m w ≤ Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r) * (2 * r * w) := by
      simpa only [← mul_assoc, hcancel, one_mul] using hmul
    simpa only [mul_comm] using hm
  · change ∀ w ∈ Ioc (0 : ℝ) b, ∃ y : (H.stage poleEvent.castSucc).Carrier,
        M w = H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
          t.val (3 / a₀) r A w x O y ∧
        ∀ z : (H.stage poleEvent.castSucc).Carrier,
          H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
            t.val (3 / a₀) r A w x O y ≤
          H.physicalWeightedCost poleEvent.castSucc (H.activeStage t) hle
            t.val (3 / a₀) r A w x O z
    intro w hw
    obtain ⟨a, hfinite, hsmall, ha⟩ :=
      (hfiniteNear.and (hsmallNear.and (Ioo_mem_nhdsGT hw.1))).exists
    have hs := hstage a ha.1 (ha.2.le.trans hw.2) hfinite hsmall
    exact hs.2.2 w ⟨ha.2.le, hw.2⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
