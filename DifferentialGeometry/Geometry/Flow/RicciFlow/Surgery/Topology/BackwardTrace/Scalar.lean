module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceLocalChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingForwardScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalReciprocalBound

@[expose] public section

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u
variable {H : ObservedHistory.{u}}

private theorem scalar_le_two_mul_of_reciprocal_bound
    {q Q R Rlast Δ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hscalar : Rlast ≤ Q)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| ≤ C * Δ)
    (htime : 2 * C * Δ * Q ≤ 1) : R ≤ 2 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hinv : Q⁻¹ ≤ (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqQ hscalar)
  have hhalf : C * Δ ≤ (2 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).mpr
    nlinarith
  have htwo : Q⁻¹ = 2 * (2 * Q)⁻¹ := by field_simp
  have hlower : (2 * Q)⁻¹ ≤ (max q R)⁻¹ := by
    rw [htwo] at hinv
    linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * Q) (hq.trans_le (le_max_left q R))).mp hlower)

private theorem scalar_le_two_mul_of_reciprocal_bound_of_le_three_halves
    {q Q R Rlast Δ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hscalar : Rlast ≤ (3 / 2 : ℝ) * Q)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| ≤ C * Δ)
    (htime : 6 * C * Δ * Q ≤ 1) : R ≤ 2 * Q := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hinv : ((3 / 2 : ℝ) * Q)⁻¹ ≤ (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le (by linarith) hscalar)
  have hsmall : C * Δ ≤ (6 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 6 * Q)).mpr
    nlinarith
  have heq : ((3 / 2 : ℝ) * Q)⁻¹ = (2 * Q)⁻¹ + (6 * Q)⁻¹ := by field_simp; ring
  have hlower : (2 * Q)⁻¹ ≤ (max q R)⁻¹ := by
    rw [heq] at hinv
    linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans ((inv_le_inv₀ (by positivity : 0 < 2 * Q)
    (hq.trans_le (le_max_left _ _))).mp hlower)

private theorem half_le_of_inv_max_sub_inv_le
    {q R Q d : ℝ} (hq : 0 < q) (hQ : 2 * q < Q)
    (hrec : |(max q R)⁻¹ - Q⁻¹| ≤ d) (hbudget : d * Q ≤ 1) : Q / 2 ≤ R := by
  have hQpos : 0 < Q := by linarith
  have hd : d ≤ Q⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hQpos).mpr hbudget
  have hinv : (max q R)⁻¹ ≤ (Q / 2)⁻¹ := by
    have h := (abs_le.mp hrec).2
    have heq : (Q / 2)⁻¹ = 2 * Q⁻¹ := by field_simp
    rw [heq]
    linarith
  have hmax : Q / 2 ≤ max q R :=
    (inv_le_inv₀ (hq.trans_le (le_max_left _ _)) (by positivity)).mp hinv
  rcases le_total q R with hqR | hRq
  · rwa [max_eq_right hqR] at hmax
  · rw [max_eq_left hRq] at hmax
    linarith

theorem inv_max_scalar_sub_endpoint_le
    (last first : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle endpoint)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      q < (H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) ^ 2) :
    |(max q (metricScalarAt (H.initialMetric first) (A.point first le_rfl hle)))⁻¹ -
      (max q (metricScalarAt (H.initialMetric last) endpoint))⁻¹| ≤
        C * (H.time last - H.time first) := by
  induction first using Fin.reverseInduction with
  | last =>
    have he : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) hle
    subst last
    simp only [A.endpoint_eq, sub_self, abs_zero, mul_zero, le_refl]
  | cast i ih =>
    by_cases he : i.castSucc = last
    · subst last
      simp only [A.endpoint_eq, sub_self, abs_zero, mul_zero, le_refl]
    · have hl : i.succ ≤ last := by
        apply Fin.le_iff_val_le_val.mpr
        have hlt : i.castSucc < last := lt_of_le_of_ne hle he
        exact Nat.succ_le_iff.mpr hlt
      let B := A.restrictFirst i.castSucc_lt_succ.le hl
      have htail := ih hl B (fun j hj hlast =>
        hbound j (i.castSucc_lt_succ.le.trans hj) hlast)
      have hcross := A.crossing i le_rfl hl
      let p : (H.event i).incoming.terminalRegularOpen :=
        ⟨A.point i.castSucc le_rfl hle, hcross.mem_terminalRegularRegion (H.event i)⟩
      have hstep := (H.event i).terminal.inv_max_scalar_initial_sub_terminal_le
        (H.event i).incoming hq p (hbound i le_rfl hl)
      have hscalar := MetricCutCapEvent.RegularCrossing.scalar_eq (H.event i)
        (p := p) hcross
      change |(max q (metricScalarAt ((H.event i).incoming.flow.base.metric
        (H.time i.castSucc)) p.val))⁻¹ -
        (max q (metricScalarAt (H.event i).terminal.metric p))⁻¹| ≤ _ at hstep
      rw [H.event_initial i] at hstep
      change metricScalarAt (H.event i).terminal.metric p =
        metricScalarAt (H.event i).outputMetric (A.point i.succ i.castSucc_lt_succ.le hl) at hscalar
      rw [H.event_output i] at hscalar
      rw [hscalar] at hstep
      have htri := abs_sub_le
        ((max q (metricScalarAt (H.initialMetric i.castSucc) (A.point i.castSucc le_rfl hle)))⁻¹)
        ((max q (metricScalarAt (H.initialMetric i.succ)
          (A.point i.succ i.castSucc_lt_succ.le hl)))⁻¹)
        ((max q (metricScalarAt (H.initialMetric last) endpoint))⁻¹)
      dsimp only [B, restrictFirst] at htail
      linarith only [htri, hstep, htail]

theorem scalar_le_two_mul_of_time_sub_le
    (last first : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      q < (H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric last) endpoint ≤ Q)
    (htime : 2 * C * (H.time last - H.time first) * Q ≤ 1) :
    metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    (inv_max_scalar_sub_endpoint_le last first hle endpoint A hq hbound) htime

theorem scalar_le_two_mul_initial_of_time_sub_le
    (last first : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      q < (H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 2 * C * (H.time last - H.time first) * Q ≤ 1) :
    metricScalarAt (H.initialMetric last) endpoint ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    ((abs_sub_comm _ _).trans_le
      (inv_max_scalar_sub_endpoint_le last first hle endpoint A hq hbound)) htime

section

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem inv_max_scalar_initial_sub_incoming_terminal_le
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤
        C * G.flow.scalar t x.val ^ 2) :
    |(max q (metricScalarAt (H.initialMetric first) (A.point first le_rfl hle)))⁻¹ -
      (max q (metricScalarAt L.metric x))⁻¹| ≤ C * (s - H.time first) := by
  have hpast := A.inv_max_scalar_sub_endpoint_le last first hle x.val hq hderiv
  have htail := L.inv_max_scalar_initial_sub_terminal_le G hq x hfinal
  change |(max q (metricScalarAt (G.flow.base.metric (H.time last)) x.val))⁻¹ - _| ≤ _ at htail
  rw [hinit] at htail
  have htri := abs_sub_le
    ((max q (metricScalarAt (H.initialMetric first) (A.point first le_rfl hle)))⁻¹)
    ((max q (metricScalarAt (H.initialMetric last) x.val))⁻¹)
    ((max q (metricScalarAt L.metric x))⁻¹)
  nlinarith

theorem scalar_incoming_terminal_le_two_mul_initial_of_time_sub_le
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤
        C * G.flow.scalar t x.val ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 2 * C * (s - H.time first) * Q ≤ 1) :
    metricScalarAt L.metric x ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    ((abs_sub_comm _ _).trans_le
      (A.inv_max_scalar_initial_sub_incoming_terminal_le G L hinit x hq hderiv hfinal)) htime

theorem scalar_incoming_le_two_mul_initial_of_time_sub_le
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    {t : ℝ} (ht : t ∈ Ico (H.time last) s)
    (htime : 2 * C * (t - H.time first) * Q ≤ 1) :
    G.flow.scalar t x ≤ 2 * Q := by
  have hpast := A.inv_max_scalar_sub_endpoint_le last first hle x hq hderiv
  have htail := (G.lipschitzOnWith_inv_max_scalar_at hq x hfinal).dist_le_mul
    (H.time last) ⟨le_rfl, G.lt⟩ t ht
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H.time last) t,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at htail
  change |(max q (metricScalarAt (G.flow.base.metric (H.time last)) x))⁻¹ -
    (max q (G.flow.scalar t x))⁻¹| ≤ _ at htail
  rw [hinit] at htail
  have htri := abs_sub_le
    ((max q (G.flow.scalar t x))⁻¹)
    ((max q (metricScalarAt (H.initialMetric last) x))⁻¹)
    ((max q (metricScalarAt (H.initialMetric first) (A.point first le_rfl hle)))⁻¹)
  rw [abs_sub_comm] at hpast htail
  exact scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar (by linarith) htime

theorem mem_incoming_terminalRegularRegion_of_initial_scalar_bound
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    {U : Set (H.stage last).Carrier} (hU : IsOpen U) (hx : x ∈ U)
    (hfinal : ∀ y ∈ U, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (htime : 8 * C * (s - H.time first) * Q ≤ 1) :
    x ∈ G.terminalRegularRegion := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast : H.time first ≤ H.time last := H.time_strictMono.monotone hle
  have hlength : 0 ≤ s - H.time first := by linarith [G.lt]
  have hstep : 2 * C * (H.time last - H.time first) * Q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [G.lt] :
        H.time last - H.time first ≤ s - H.time first) (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le
    nlinarith [mul_nonneg C.coe_nonneg (mul_nonneg hlength hQ.le)]
  have hstart := A.scalar_le_two_mul_initial_of_time_sub_le last first hle x hq hqQ
    hderiv hscalar hstep
  have hstartG : G.flow.scalar (H.time last) x ≤ 2 * Q := by
    change metricScalarAt (G.flow.base.metric (H.time last)) x ≤ 2 * Q
    rw [hinit]
    exact hstart
  apply G.mem_terminalRegularRegion_of_initial_scalar_bound
    (A := 2 * Q) (by positivity) (by linarith : q ≤ 2 * Q) hU hfinal hx hstartG
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hpast s) (by positivity : 0 ≤ 8 * (C : ℝ))) hQ.le
  nlinarith

end

theorem inv_max_scalar_sub_incoming_terminal_le_on_time_window
    {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hderiv : ∀ k : Fin H.eventCount, ∀ hfk : j.castSucc ≤ k.castSucc, ∀ hlk : k.succ ≤ last,
      ∀ v ∈ Ioo (H.time k.castSucc) (H.time k.succ), t ≤ v →
        q < (H.event k).incoming.flow.scalar v
          (A.point k.castSucc (hf.trans hfk) (k.castSucc_lt_succ.le.trans hlk)) →
        |derivWithin (fun w => (H.event k).incoming.flow.scalar w
          (A.point k.castSucc (hf.trans hfk) (k.castSucc_lt_succ.le.trans hlk))) (Iic v) v| ≤
          C * (H.event k).incoming.flow.scalar v
            (A.point k.castSucc (hf.trans hfk) (k.castSucc_lt_succ.le.trans hlk)) ^ 2)
    (hfinal : ∀ v ∈ Ioo (H.time last) s, t ≤ v → q < G.flow.scalar v x.val →
      |derivWithin (fun w => G.flow.scalar w x.val) (Iic v) v| ≤ C * G.flow.scalar v x.val ^ 2) :
    |(max q ((H.event j).incoming.flow.scalar t
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))))⁻¹ -
      (max q (metricScalarAt L.metric x))⁻¹| ≤ C * (s - t) := by
  let B := A.restrictFirst (hf.trans j.castSucc_lt_succ.le) hl
  have htail := B.inv_max_scalar_initial_sub_incoming_terminal_le G L hinit x hq
    (fun k hk hkl v hv => hderiv k (j.castSucc_lt_succ.le.trans hk) hkl v hv
      ((ht.2.le.trans (H.time_strictMono.monotone hk)).trans hv.1.le))
    (fun v hv => hfinal v hv ((ht.2.le.trans (H.time_strictMono.monotone hl)).trans hv.1.le))
  have hcross := A.crossing j hf hl
  let p : (H.event j).incoming.terminalRegularOpen :=
    ⟨A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl),
      hcross.mem_terminalRegularRegion (H.event j)⟩
  have hstep := (H.event j).terminal.inv_max_scalar_sub_terminal_le_on_time_window
    (H.event j).incoming hq p ht.1 ht.2
    (fun v hv => hderiv j le_rfl hl v ⟨ht.1.trans_lt hv.1,hv.2⟩ hv.1.le)
    (show t ∈ Ico t (H.time j.succ) from ⟨le_rfl,ht.2⟩)
  have heq := MetricCutCapEvent.RegularCrossing.scalar_eq (H.event j) (p := p) hcross
  rw [H.event_output j] at heq
  rw [heq] at hstep
  have htri := abs_sub_le
    ((max q ((H.event j).incoming.flow.scalar t p.val))⁻¹)
    ((max q (metricScalarAt (H.initialMetric j.succ)
      (A.point j.succ (hf.trans j.castSucc_lt_succ.le) hl)))⁻¹)
    ((max q (metricScalarAt L.metric x))⁻¹)
  dsimp only [B, restrictFirst] at htail
  nlinarith

theorem inv_max_scalar_sub_endpoint_le_at_time
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {endpoint : (H.stage last).Carrier} (A : BackwardPointTrace H first last hle endpoint)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      q < (H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) ^ 2)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {t : ℝ} (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    |(max q ((H.event i).incoming.flow.scalar t
        (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))))⁻¹ -
      (max q (metricScalarAt (H.initialMetric last) endpoint))⁻¹| ≤ C * (H.time last - t) := by
  let B := A.restrictFirst (hf.trans i.castSucc_lt_succ.le) hl
  have htail := inv_max_scalar_sub_endpoint_le last i.succ hl endpoint B hq
    (fun j hj hlast => hbound j ((hf.trans i.castSucc_lt_succ.le).trans hj) hlast)
  have hcross := A.crossing i hf hl
  let p : (H.event i).incoming.terminalRegularOpen :=
    ⟨A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
      hcross.mem_terminalRegularRegion (H.event i)⟩
  have hstep := (H.event i).terminal.inv_max_scalar_sub_terminal_le (H.event i).incoming
    hq p (hbound i hf hl) ht
  have heq := MetricCutCapEvent.RegularCrossing.scalar_eq (H.event i) (p := p) hcross
  rw [H.event_output i] at heq
  rw [heq] at hstep
  have htri := abs_sub_le
    ((max q ((H.event i).incoming.flow.scalar t p.val))⁻¹)
    ((max q (metricScalarAt (H.initialMetric i.succ)
      (A.point i.succ (hf.trans i.castSucc_lt_succ.le) hl)))⁻¹)
    ((max q (metricScalarAt (H.initialMetric last) endpoint))⁻¹)
  dsimp only [B, restrictFirst] at htail
  nlinarith

theorem inv_max_scalar_sub_terminal_le_at_time
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ)) :
    |(max q ((H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl)))⁻¹ -
      (max q (metricScalarAt (H.event i).terminal.metric x))⁻¹| ≤
      C * (H.time i.succ - t) := by
  have hlast := hbound i hle le_rfl
  simp only [A.endpoint_eq] at hlast
  by_cases he : j = i
  · subst j
    simpa only [A.endpoint_eq] using
      (H.event i).terminal.inv_max_scalar_sub_terminal_le (H.event i).incoming hq x hlast ht
  have hjnext : j.succ ≤ i.castSucc := by
    apply Fin.le_iff_val_le_val.mpr
    have hji : j.val ≠ i.val := fun h => he (Fin.ext h)
    have hjival : j.val ≤ i.val := hl
    change j.val + 1 ≤ i.val
    omega
  have hstep := inv_max_scalar_sub_endpoint_le_at_time A hq
    (fun k hk hkl => hbound k hk (k.castSucc_lt_succ.le.trans hkl)) j hf hjnext ht
  have htail := (H.event i).terminal.inv_max_scalar_initial_sub_terminal_le
    (H.event i).incoming hq x hlast
  change |(max q (metricScalarAt ((H.event i).incoming.flow.base.metric
    (H.time i.castSucc)) x.val))⁻¹ -
    (max q (metricScalarAt (H.event i).terminal.metric x))⁻¹| ≤ _ at htail
  rw [H.event_initial i] at htail
  have htri := abs_sub_le
    ((max q ((H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl)))⁻¹)
    ((max q (metricScalarAt (H.initialMetric i.castSucc) x.val))⁻¹)
    ((max q (metricScalarAt (H.event i).terminal.metric x))⁻¹)
  nlinarith

theorem inv_max_scalar_terminal_sub_terminal_le
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    (y : (H.event j).incoming.terminalRegularOpen) (hy : y.val = A.point j.castSucc hf hl) :
    |(max q (metricScalarAt (H.event j).terminal.metric y))⁻¹ -
      (max q (metricScalarAt (H.event i).terminal.metric x))⁻¹| ≤
      C * (H.time i.succ - H.time j.succ) := by
  have hlim := ((tendsto_const_nhds.max ((H.event j).terminal.tendsto_metricScalarAt y)).inv₀
    (ne_of_gt (hq.trans_le (le_max_left _ _))))
  apply le_of_tendsto_of_tendsto ((hlim.sub tendsto_const_nhds).abs)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)))
  filter_upwards [Ioo_mem_nhdsLT (H.event j).incoming.lt] with t ht
  have hh := inv_max_scalar_sub_terminal_le_at_time x A hq hbound j hf hl ⟨ht.1.le,ht.2⟩
  rw [← hy] at hh
  exact hh

section

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {endpoint : (H.stage last).Carrier}

theorem inv_max_scalar_sub_le_at_times
    (A : BackwardPointTrace H first last hle endpoint)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j ≤ k)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.castSucc ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans hf) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) ^ 2)
    {t b : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hb : b ∈ Ico (H.time k.castSucc) (H.time k.succ)) (htb : t ≤ b) :
    |(max q ((H.event j).incoming.flow.scalar t
        (A.point j.castSucc hj (Fin.castSucc_le_castSucc_iff.mpr hjk |>.trans hk))))⁻¹ -
      (max q ((H.event k).incoming.flow.scalar b
        (A.point k.castSucc (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)) hk)))⁻¹| ≤
      C * (b - t) := by
  have hjk' : j.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.mpr hjk
  have hfk : first ≤ k.castSucc := hj.trans hjk'
  have hlip := (H.event k).incoming.lipschitzOnWith_inv_max_scalar_at hq
    (A.point k.castSucc hfk hk) (hbound k hjk' le_rfl)
  by_cases he : j = k
  · subst j
    have hh := hlip.dist_le_mul t ht b hb
    simpa only [Real.dist_eq, abs_sub_comm t b, abs_of_nonneg (sub_nonneg.mpr htb)] using hh
  have hjnext : j.succ ≤ k.castSucc := by
    change j.val + 1 ≤ k.val
    have hne : j.val ≠ k.val := fun h => he (Fin.ext h)
    have hjval : j.val ≤ k.val := hjk
    omega
  let B := (A.restrictLast hfk hk).restrictFirst hj hjk'
  have hstep := B.inv_max_scalar_sub_endpoint_le_at_time hq
    (fun l hf hl => hbound l hf (l.castSucc_lt_succ.le.trans hl))
    j le_rfl hjnext ht
  have htail := hlip.dist_le_mul (H.time k.castSucc) ⟨le_rfl, (H.event k).incoming.lt⟩ b hb
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H.time k.castSucc) b,
    abs_of_nonneg (sub_nonneg.mpr hb.1)] at htail
  change |(max q (metricScalarAt ((H.event k).incoming.flow.base.metric
    (H.time k.castSucc)) (A.point k.castSucc hfk hk)))⁻¹ - _| ≤ _ at htail
  rw [H.event_initial k] at htail
  have htri := abs_sub_le
    ((max q ((H.event j).incoming.flow.scalar t (A.point j.castSucc hj (hjk'.trans hk))))⁻¹)
    ((max q (metricScalarAt (H.initialMetric k.castSucc) (A.point k.castSucc hfk hk)))⁻¹)
    ((max q ((H.event k).incoming.flow.scalar b (A.point k.castSucc hfk hk)))⁻¹)
  dsimp only [B, restrictLast, restrictFirst] at hstep
  nlinarith

theorem scalar_le_two_mul_of_scalar_le_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j ≤ k)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.castSucc ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans hf) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) ^ 2)
    {t b : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hb : b ∈ Ico (H.time k.castSucc) (H.time k.succ)) (htb : t ≤ b)
    (hqQ : q ≤ Q)
    (hscalar : (H.event k).incoming.flow.scalar b
      (A.point k.castSucc (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)) hk) ≤ Q)
    (htime : 2 * C * (b - t) * Q ≤ 1) :
    (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hj (Fin.castSucc_le_castSucc_iff.mpr hjk |>.trans hk)) ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    (A.inv_max_scalar_sub_le_at_times hq j k hj hjk hk hbound ht hb htb) htime

theorem scalar_le_two_mul_of_earlier_scalar_le_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j ≤ k)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.castSucc ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans hf) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) ^ 2)
    {t b : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hb : b ∈ Ico (H.time k.castSucc) (H.time k.succ)) (htb : t ≤ b)
    (hqQ : q ≤ Q)
    (hscalar : (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hj (Fin.castSucc_le_castSucc_iff.mpr hjk |>.trans hk)) ≤ Q)
    (htime : 2 * C * (b - t) * Q ≤ 1) :
    (H.event k).incoming.flow.scalar b
      (A.point k.castSucc (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)) hk) ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    ((abs_sub_comm _ _).trans_le
      (A.inv_max_scalar_sub_le_at_times hq j k hj hjk hk hbound ht hb htb)) htime

theorem inv_max_scalar_terminal_sub_le_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j.succ ≤ k.castSucc)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.succ ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk)) ^ 2)
    (y : (H.event j).incoming.terminalRegularOpen)
    (hy : y.val = A.point j.castSucc hj (j.castSucc_lt_succ.le.trans (hjk.trans hk)))
    {b : ℝ} (hb : b ∈ Ico (H.time k.castSucc) (H.time k.succ)) :
    |(max q (metricScalarAt (H.event j).terminal.metric y))⁻¹ -
      (max q ((H.event k).incoming.flow.scalar b
        (A.point k.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hjk)) hk)))⁻¹| ≤
      C * (b - H.time j.succ) := by
  have hfk : first ≤ k.castSucc := hj.trans (j.castSucc_lt_succ.le.trans hjk)
  let B := (A.restrictLast hfk hk).restrictFirst (hj.trans j.castSucc_lt_succ.le) hjk
  have hstep := B.inv_max_scalar_sub_endpoint_le k.castSucc j.succ hjk
    (A.point k.castSucc hfk hk) hq
    (fun l hf hl => hbound l hf (l.castSucc_lt_succ.le.trans hl))
  have hlip := (H.event k).incoming.lipschitzOnWith_inv_max_scalar_at hq
    (A.point k.castSucc hfk hk) (hbound k hjk le_rfl)
  have htail := hlip.dist_le_mul (H.time k.castSucc) ⟨le_rfl, (H.event k).incoming.lt⟩ b hb
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (H.time k.castSucc) b,
    abs_of_nonneg (sub_nonneg.mpr hb.1)] at htail
  change |(max q (metricScalarAt ((H.event k).incoming.flow.base.metric
    (H.time k.castSucc)) (A.point k.castSucc hfk hk)))⁻¹ - _| ≤ _ at htail
  rw [H.event_initial k] at htail
  have hcross := A.crossing j hj (hjk.trans hk)
  rw [← hy] at hcross
  have hscalar := MetricCutCapEvent.RegularCrossing.scalar_eq (H.event j) (p := y) hcross
  rw [H.event_output j] at hscalar
  rw [hscalar]
  have htri := abs_sub_le
    ((max q (metricScalarAt (H.initialMetric j.succ)
      (A.point j.succ (hj.trans j.castSucc_lt_succ.le) (hjk.trans hk))))⁻¹)
    ((max q (metricScalarAt (H.initialMetric k.castSucc) (A.point k.castSucc hfk hk)))⁻¹)
    ((max q ((H.event k).incoming.flow.scalar b (A.point k.castSucc hfk hk)))⁻¹)
  dsimp only [B, restrictLast, restrictFirst] at hstep
  nlinarith only [htri, hstep, htail]

theorem terminal_scalar_le_two_mul_of_scalar_le_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j.succ ≤ k.castSucc)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.succ ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hf)) (hl.trans hk)) ^ 2)
    (y : (H.event j).incoming.terminalRegularOpen)
    (hy : y.val = A.point j.castSucc hj (j.castSucc_lt_succ.le.trans (hjk.trans hk)))
    {b : ℝ} (hb : b ∈ Ico (H.time k.castSucc) (H.time k.succ))
    (hqQ : q ≤ Q)
    (hscalar : (H.event k).incoming.flow.scalar b
      (A.point k.castSucc (hj.trans (j.castSucc_lt_succ.le.trans hjk)) hk) ≤ Q)
    (htime : 2 * C * (b - H.time j.succ) * Q ≤ 1) :
    metricScalarAt (H.event j).terminal.metric y ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    (A.inv_max_scalar_terminal_sub_le_at_time hq j k hj hjk hk hbound y hy hb) htime

end

theorem scalar_le_two_mul_terminal_of_time_sub_le
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (hscalar : metricScalarAt (H.event i).terminal.metric x ≤ Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (htime : 2 * C * (H.time i.succ - t) * Q ≤ 1) :
    (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound hq hqQ hscalar
    (inv_max_scalar_sub_terminal_le_at_time x A hq hbound j hf hl ht) htime

theorem scalar_le_two_mul_of_terminal_scalar_le_three_halves
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (hscalar : metricScalarAt (H.event i).terminal.metric x ≤ (3 / 2 : ℝ) * Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (htime : 6 * C * (H.time i.succ - t) * Q ≤ 1) :
    (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound_of_le_three_halves hq hqQ hscalar
    (inv_max_scalar_sub_terminal_le_at_time x A hq hbound j hf hl ht) htime

theorem terminal_scalar_le_two_mul_of_time_sub_le
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (hscalar : metricScalarAt (H.event i).terminal.metric x ≤ (3 / 2 : ℝ) * Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    (y : (H.event j).incoming.terminalRegularOpen) (hy : y.val = A.point j.castSucc hf hl)
    (htime : 6 * C * (H.time i.succ - H.time j.succ) * Q ≤ 1) :
    metricScalarAt (H.event j).terminal.metric y ≤ 2 * Q :=
  scalar_le_two_mul_of_reciprocal_bound_of_le_three_halves hq hqQ hscalar
    (inv_max_scalar_terminal_sub_terminal_le x A hq hbound j hf hl y hy) htime

theorem riemannNorm_le_of_terminal_scalar_le
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (hscalar : metricScalarAt (H.event i).terminal.metric x ≤ 2 * Q)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (htime : 4 * C * (H.time i.succ - t) * Q ≤ 1) :
    (H.event j).incoming.riemannNorm t (A.point j.castSucc hf hl) ≤
      4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hs := scalar_le_two_mul_terminal_of_time_sub_le x A hq (by linarith : q ≤ 2 * Q)
    hbound hscalar j hf hl ht (by nlinarith : 2 * C * (H.time i.succ - t) * (2 * Q) ≤ 1)
  have hub : (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ 4 * Q := by
    linarith
  have hbridge : DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.RmNormBoundOn (H.event j).incoming.flow
      (2 * Real.sqrt 3) := fun t y basis horth _ ha =>
    DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le
      (H.event j).incoming.flow t y basis horth ha
  have hr := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_of_scalar_le
    (by positivity : 0 ≤ 2 * Real.sqrt 3) hbridge hPhi (hpinch j hf hl)
    (by simp [ThreeSpace] : Module.finrank ℝ ThreeSpace = 3) ht
    (A.point j.castSucc hf hl) hQ hub
  exact hr.trans_eq (by ring)

theorem riemannNorm_terminal_le_of_terminal_scalar_le
    {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (x : (H.event i).incoming.terminalRegularOpen)
    (A : BackwardPointTrace H first i.castSucc hle x.val)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf hl)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ^ 2)
    (hscalar : metricScalarAt (H.event i).terminal.metric x ≤ 2 * Q)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.castSucc ≤ i.castSucc)
    (y : (H.event j).incoming.terminalRegularOpen) (hy : y.val = A.point j.castSucc hf hl)
    (htime : 6 * C * (H.time i.succ - H.time j.succ) * Q ≤ 1) :
    Real.sqrt (Tensor0SBundle.normSq0S (H.event j).terminal.metric y 4
      (metricRm04At (H.event j).terminal.metric y)) ≤
      4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hΔ : 0 ≤ H.time i.succ - H.time j.succ := by
    have hji : j.val ≤ i.val := hl
    exact sub_nonneg.mpr (H.time_strictMono.monotone (by
      change j.val + 1 ≤ i.val + 1
      omega))
  have hsmall : 4 * C * (H.time i.succ - H.time j.succ) * Q < 1 := by
    nlinarith [C.coe_nonneg]
  have hnear : ∀ᶠ t in 𝓝[<] H.time j.succ,
      4 * C * (H.time i.succ - t) * Q ≤ 1 := by
    have hc : ContinuousAt (fun t : ℝ => 4 * C * (H.time i.succ - t) * Q) (H.time j.succ) := by fun_prop
    exact (hc.eventually_lt_const hsmall).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  apply le_of_tendsto ((H.event j).terminal.tendsto_riemannNorm y)
  filter_upwards [hnear, Ioo_mem_nhdsLT (H.event j).incoming.lt] with t htime' ht
  have hh := A.riemannNorm_le_of_terminal_scalar_le x hq hqQ hbound hscalar
    hPhi hpinch j hf hl ⟨ht.1.le,ht.2⟩ htime'
  rw [← hy] at hh
  exact hh

section

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {endpoint : (H.stage last).Carrier}

theorem scalar_le_two_mul_initial_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    {t : ℝ} (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (htime : 2 * C * (t - H.time first) * Q ≤ 1) :
    (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ≤ 2 * Q := by
  let B := A.restrictLast hf (j.castSucc_lt_succ.le.trans hl)
  exact B.scalar_incoming_le_two_mul_initial_of_time_sub_le
    (H.event j).incoming (H.event_initial j) _ hq hqQ
    (fun k hk hkj => hbound k hk (hkj.trans (j.castSucc_lt_succ.le.trans hl)))
    (hbound j hf hl) hscalar ht htime

theorem extended_riemannNorm_le_of_earlier_scalar_bound_at_time
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (j k : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjk : j ≤ k)
    (hk : k.castSucc ≤ last)
    (hbound : ∀ l : Fin H.eventCount, ∀ hf : j.castSucc ≤ l.castSucc,
      ∀ hl : l.castSucc ≤ k.castSucc, ∀ t ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hj.trans hf) (hl.trans hk))) (Iic t) t| ≤
        C * (H.event l).incoming.flow.scalar t (A.point l.castSucc (hj.trans hf) (hl.trans hk)) ^ 2)
    {τ : ℝ} (hτ : τ ∈ Ico (H.time j.castSucc) (H.time j.succ))
    (hscalar : (H.event j).incoming.flow.scalar τ
      (A.point j.castSucc hj (Fin.castSucc_le_castSucc_iff.mpr hjk |>.trans hk)) ≤ Q)
    (y : (H.event k).incoming.terminalRegularOpen)
    (hy : y.val = A.point k.castSucc (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)) hk)
    (hpinch : ∀ t ∈ Ico (H.time k.castSucc) (H.time k.succ), τ ≤ t →
      InFixedHamiltonIveyRegion ((H.event k).incoming.flow.base.metric t) a₀ y.val)
    (htime : 2 * C * (H.time k.succ - τ) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time k.castSucc) (H.time k.succ), τ ≤ t →
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
        ((H.event k).terminal.extendedMetric t) y 4
        (metricRm04At ((H.event k).terminal.extendedMetric t) y)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast (t : ℝ) (ht : t ∈ Ico (H.time k.castSucc) (H.time k.succ)) (hτt : τ ≤ t) :
      (H.event k).incoming.riemannNorm t y.val ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
    have hs := A.scalar_le_two_mul_of_earlier_scalar_le_at_time hq j k hj hjk hk
      hbound hτ ht hτt hqQ hscalar
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (by positivity)) hQ.le).trans htime)
    rw [← hy] at hs
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion
      ((H.event k).incoming.flow.base.metric t) y.val ha₀ le_rfl (hpinch t ht hτt) hs
    rw [max_eq_left (by positivity : 0 ≤ 2 * Q), show 2 * Q / 2 = Q by ring] at hr
    exact hr
  intro t ht hτt
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [(H.event k).terminal.extendedMetric_before hlt,
    Geometry.Neck.rmNormSq_restrictOpen]
    exact hpast t ⟨ht.1, hlt⟩ hτt
  · rw [OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    apply le_of_tendsto ((H.event k).terminal.tendsto_riemannNorm y)
    have hτk : τ < H.time k.succ := hτ.2.trans_le
      (H.time_strictMono.monotone (Fin.succ_le_succ_iff.mpr hjk))
    filter_upwards [Ioo_mem_nhdsLT (H.event k).incoming.lt, Ioo_mem_nhdsLT hτk] with t ht htτ
    exact hpast t ⟨ht.1.le, ht.2⟩ htτ.1.le

theorem extended_riemannNorm_le_of_initial_scalar_bound
    (A : BackwardPointTrace H first last hle endpoint)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (y : (H.event j).incoming.terminalRegularOpen)
    (hy : y.val = A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))
    (hpinch : ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
      InFixedHamiltonIveyRegion ((H.event j).incoming.flow.base.metric t) a₀ y.val)
    (htime : 2 * C * (H.time j.succ - H.time first) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S
        ((H.event j).terminal.extendedMetric t) y 4
        (metricRm04At ((H.event j).terminal.extendedMetric t) y)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast (t : ℝ) (ht : t ∈ Ico (H.time j.castSucc) (H.time j.succ)) :
      (H.event j).incoming.riemannNorm t y.val ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
    have hs := A.scalar_le_two_mul_initial_at_time hq hqQ hbound hscalar j hf hl ht
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (by positivity)) hQ.le).trans htime)
    rw [← hy] at hs
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion
      ((H.event j).incoming.flow.base.metric t) y.val ha₀ le_rfl (hpinch t ht) hs
    rw [max_eq_left (by positivity : 0 ≤ 2 * Q), show 2 * Q / 2 = Q by ring] at hr
    exact hr
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [(H.event j).terminal.extendedMetric_before hlt,
    Geometry.Neck.rmNormSq_restrictOpen]
    exact hpast t ⟨ht.1, hlt⟩
  · rw [OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    apply le_of_tendsto ((H.event j).terminal.tendsto_riemannNorm y)
    filter_upwards [Ioo_mem_nhdsLT (H.event j).incoming.lt] with t ht
    exact hpast t ⟨ht.1.le, ht.2⟩

end

section

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}
variable (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
  (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
  {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
  (hderiv : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
    ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
    q < (H.event j).incoming.flow.scalar t
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
    |derivWithin (fun v => (H.event j).incoming.flow.scalar v
      (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
      C * (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
  (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
    |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2)

include hinit hq hderiv hfinal in
theorem half_terminal_scalar_le_initial_of_time_sub_le
    (hthreshold : 2 * q < metricScalarAt L.metric x)
    (htime : C * (s - H.time first) * metricScalarAt L.metric x ≤ 1) :
    metricScalarAt L.metric x / 2 ≤
      metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) := by
  have hrec := A.inv_max_scalar_initial_sub_incoming_terminal_le G L hinit x hq hderiv hfinal
  rw [max_eq_right (by linarith : q ≤ metricScalarAt L.metric x)] at hrec
  exact half_le_of_inv_max_sub_inv_le hq hthreshold hrec htime

include hinit hq hderiv hfinal in
theorem terminal_scalar_div_le_birth_scale_of_time_sub_le
    {C₀ qcap : ℝ} (hC₀ : 0 < C₀)
    (hbirth : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ C₀ * qcap)
    (hthreshold : 2 * q < metricScalarAt L.metric x)
    (htime : C * (s - H.time first) * metricScalarAt L.metric x ≤ 1) :
    metricScalarAt L.metric x / (2 * C₀) ≤ qcap ∧ q < C₀ * qcap := by
  have hhalf := A.half_terminal_scalar_le_initial_of_time_sub_le G L hinit x hq
    hderiv hfinal hthreshold htime
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * C₀)).mpr
    nlinarith
  · linarith

end

theorem scalar_incoming_le_two_mul_of_scalar_bound_at_time
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    (x : (H.stage last).Carrier) (A : BackwardPointTrace H first last hle x)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {q Q τ : ℝ} {C : ℝ≥0} (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C*G.flow.scalar t x ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : (H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀)) ≤ Q)
    {t : ℝ} (ht : t ∈ Ico (H.time last) s) (htime : 2*C*(t-τ)*Q ≤ 1) :
    G.flow.scalar t x ≤ 2*Q := by
  let B := A.restrictFirst hfirst (j₀.castSucc_lt_succ.le.trans hj₀)
  have hpast := B.inv_max_scalar_sub_endpoint_le_at_time hQ
    (fun j hf hl t ht hR => hbound j hf hl t ht (hqQ.trans_lt hR)) j₀ le_rfl hj₀ hτ
  have htail := (G.lipschitzOnWith_inv_max_scalar_at hQ x (fun t ht hR => hfinal t ht (hqQ.trans_lt hR))).dist_le_mul
    (H.time last) ⟨le_rfl,G.lt⟩ t ht
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (H.time last) t,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at htail
  change |(max Q (metricScalarAt (G.flow.base.metric (H.time last)) x))⁻¹-
    (max Q (G.flow.scalar t x))⁻¹| ≤ _ at htail
  rw [hinit] at htail
  have htri := abs_sub_le
    ((max Q (G.flow.scalar t x))⁻¹)
    ((max Q (metricScalarAt (H.initialMetric last) x))⁻¹)
    ((max Q ((H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀))))⁻¹)
  dsimp only [B, BackwardPointTrace.restrictFirst] at hpast
  rw [abs_sub_comm] at hpast htail
  exact scalar_le_two_mul_of_reciprocal_bound hQ le_rfl hscalar (by linarith) htime

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
