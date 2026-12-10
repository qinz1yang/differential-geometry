module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryParamCompat.Defs
public import DifferentialGeometry.Analysis.Asymptotics.EventualBounds
public import DifferentialGeometry.Analysis.Real.Inequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthBudget
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowNeckScale
public import DifferentialGeometry.Analysis.Calculus.StepApproximation
import all Mathlib.Data.Nat.Find

open DifferentialGeometry.RicciFlow.LongTime

public section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryParamCompat
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem paramCompat_of_const (p : RicciFlow.Surgery.Topology.CutoffParameters) (θ : ℝ) {r : ℝ}
    (hρ : ∀ t, 0 ≤ t → p.neckRadius t = r) : SurgeryParamCompat p θ := by
  refine ⟨fun x hx y hy _ => by rw [hρ x (mem_Ici.mp hx), hρ y (mem_Ici.mp hy)],
    fun x y hx hxy _ => ?_⟩
  have h1 := p.delta_lt_one x hx
  have h2 := p.neckRadius_pos x hx
  rw [hρ y (hx.trans hxy)]
  rw [hρ x hx] at h2 ⊢
  nlinarith

theorem exists_paramCompat (p₀ : RicciFlow.Surgery.Topology.CutoffParameters) (θ : ℝ) :
    ∃ p : RicciFlow.Surgery.Topology.CutoffParameters, SurgeryParamCompat p θ :=
  ⟨withRadii p₀ (fun _ => 1 / 2) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => one_pos),
    paramCompat_of_const _ θ (r := 1) (fun _ _ => rfl)⟩

theorem paramCompat_rescale {q : RicciFlow.Surgery.Topology.CutoffParameters} {θ : ℝ}
    (hq : SurgeryParamCompat q θ) (μ : ℝ) (hμ : 0 < μ) :
    SurgeryParamCompat (q.rescale μ hμ) θ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  refine ⟨fun x hx y hy hxy => ?_, fun x y hx hxy hyθ => ?_⟩
  · change q.neckRadius (μ * y) / Real.sqrt μ ≤ q.neckRadius (μ * x) / Real.sqrt μ
    exact div_le_div_of_nonneg_right
      (hq.1 (mem_Ici.mpr (mul_nonneg hμ.le (mem_Ici.mp hx)))
        (mem_Ici.mpr (mul_nonneg hμ.le (mem_Ici.mp hy))) (mul_le_mul_of_nonneg_left hxy hμ.le))
      hs.le
  · change q.delta (μ * x) * (q.neckRadius (μ * x) / Real.sqrt μ) ≤
      q.neckRadius (μ * y) / Real.sqrt μ
    have hθx : μ * y ≤ θ * (μ * x) :=
      (mul_le_mul_of_nonneg_left hyθ hμ.le).trans_eq (by ring)
    have h := hq.2 (μ * x) (μ * y) (mul_nonneg hμ.le hx) (mul_le_mul_of_nonneg_left hxy hμ.le) hθx
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hs.le

theorem stepIndex_spec (s : ℕ → ℝ) (hunb : ∀ t : ℝ, ∃ j, t ≤ s j) (t : ℝ) :
    t ≤ s (stepIndex s hunb t) ∧ ∀ i < stepIndex s hunb t, s i < t := by
  classical
  refine ⟨Nat.find_spec (hunb t), fun i hi => lt_of_not_ge ?_⟩
  exact Nat.find_min (hunb t) hi

theorem stepIndex_le (s : ℕ → ℝ) (hunb : ∀ t : ℝ, ∃ j, t ≤ s j) {t : ℝ} {j : ℕ}
    (h : t ≤ s j) : stepIndex s hunb t ≤ j := by
  classical
  exact Nat.find_min' (hunb t) h

theorem at_most_one_step_in_window (s : ℕ → ℝ) (hunb : ∀ t : ℝ, ∃ j, t ≤ s j) {θ : ℝ}
    (hθ : 0 ≤ θ) (hsparse : ∀ j, θ * s j ≤ s (j + 1)) {x y : ℝ} (hxy : x ≤ y) (hyθ : y ≤ θ * x) :
    stepIndex s hunb x ≤ stepIndex s hunb y ∧
      stepIndex s hunb y ≤ stepIndex s hunb x + 1 := by
  have hx := stepIndex_spec s hunb x
  have hy := stepIndex_spec s hunb y
  refine ⟨stepIndex_le s hunb (hxy.trans hy.1), stepIndex_le s hunb ?_⟩
  exact hyθ.trans ((mul_le_mul_of_nonneg_left hx.1 hθ).trans (hsparse _))

theorem paramCompat_of_steps {p : RicciFlow.Surgery.Topology.CutoffParameters} {θ : ℝ} (hθ : 0 ≤ θ) (s r : ℕ → ℝ)
    (hunb : ∀ t : ℝ, ∃ j, t ≤ s j)
    (hρ : ∀ j t, 0 ≤ t → t ≤ s j → (∀ i < j, s i < t) → p.neckRadius t = r j)
    (hr : Antitone r) (hsparse : ∀ j, θ * s j ≤ s (j + 1))
    (hstep : ∀ j x, 0 ≤ x → x ≤ s j → (∀ i < j, s i < x) → p.delta x * r j ≤ r (j + 1)) :
    SurgeryParamCompat p θ :=
  DifferentialGeometry.antitoneOn_and_mul_le_of_sparse_steps p.neckRadius p.delta s r hθ hunb hρ hr
    hsparse hstep (fun x hx => p.delta_lt_one x hx) (fun x hx => p.neckRadius_pos x hx)

theorem window_le_two_mul {aSeed a Tn : ℝ} (hclock : aSeed = Tn - 1 ^ 2) (h1 : 1 ≤ aSeed)
    (has : aSeed ≤ a) : Tn ≤ 2 * a := by
  rw [one_pow] at hclock
  linarith

section Chain

variable {pBase : RicciFlow.Surgery.Topology.CutoffParameters} {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem nat_le_activation (n : ℕ) : (n : ℝ) ≤ (5 / 6 : ℝ) * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

theorem state_neckRadius_eq_band (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g)
    (j m : ℕ) (hjm : j ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (hright : t ≤ (5 / 6 : ℝ) * 3 ^ j)
    (hleft : ∀ i < j, (5 / 6 : ℝ) * 3 ^ i < t) :
    (S.state m).parameters.neckRadius t = (S.state j).radius := by
  induction m, hjm using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact (S.state 0).radius_after t ht0
    | succ k => exact (S.successor k).radius_after_activation t (hleft k (Nat.lt_succ_self k))
  | succ m hjm ih =>
    exact ((S.successor m).radius_before_activation t
      (hright.trans (DifferentialGeometry.Analysis.Real.mul_pow_le_mul_pow_of_le hjm))).trans ih

theorem neckRadius_diagonal_eq_band (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g)
    (j : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (hright : t ≤ (5 / 6 : ℝ) * 3 ^ j)
    (hleft : ∀ i < j, (5 / 6 : ℝ) * 3 ^ i < t) :
    (RicciFlow.Surgery.Topology.CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t =
      (S.state j).radius := by
  change (S.state (Nat.ceil t + 1)).parameters.neckRadius t = _
  refine state_neckRadius_eq_band S j (Nat.ceil t + 1) ?_ ht0 hright hleft
  cases j with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hk : (k : ℝ) < t := (nat_le_activation k).trans_lt (hleft k (Nat.lt_succ_self k))
    have hk' : k ≤ Nat.ceil t := by exact_mod_cast hk.le.trans (Nat.le_ceil t)
    omega

theorem paramCompat_of_chain (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ3 : θ ≤ 3)
    (hstep : ∀ j x, 0 ≤ x → x ≤ (5 / 6 : ℝ) * 3 ^ j → (∀ i < j, (5 / 6 : ℝ) * 3 ^ i < x) →
      (RicciFlow.Surgery.Topology.CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta x *
        (S.state j).radius ≤ (S.state (j + 1)).radius) :
    SurgeryParamCompat (RicciFlow.Surgery.Topology.CutoffParameters.diagonal (fun n => (S.observation n).parameters)) θ :=
  paramCompat_of_steps hθ0 (fun j => (5 / 6 : ℝ) * 3 ^ j) (fun j => (S.state j).radius)
    (fun t => ⟨Nat.ceil t, (Nat.le_ceil t).trans (nat_le_activation _)⟩)
    (fun j _ ht0 hright hleft => neckRadius_diagonal_eq_band S j ht0 hright hleft)
    (antitone_nat_of_succ_le fun n => (S.successor n).radius_le)
    (fun j => by
      have hp : (0 : ℝ) ≤ 3 ^ j := by positivity
      change θ * ((5 / 6 : ℝ) * 3 ^ j) ≤ (5 / 6 : ℝ) * 3 ^ (j + 1)
      rw [pow_succ]
      nlinarith)
    hstep

end Chain

theorem neckDelta_le_of_paramCompat {p : RicciFlow.Surgery.Topology.CutoffParameters} {θ a Tn τ : ℝ}
    (hpc : SurgeryParamCompat p θ) (hθ : 0 ≤ θ) (hTn0 : 0 ≤ Tn) (hwin : Tn ≤ θ * a)
    (haτ : a < τ) (hτ0 : 0 ≤ τ) :
    p.delta τ * p.neckRadius τ ≤ p.neckRadius Tn := by
  rcases le_or_gt τ Tn with hτT | hTτ
  · exact hpc.2 τ Tn hτ0 hτT (hwin.trans (mul_le_mul_of_nonneg_left haτ.le hθ))
  · have h1 := hpc.1 (mem_Ici.mpr hTn0) (mem_Ici.mpr hτ0) hTτ.le
    have h2 := p.delta_lt_one τ hτ0
    have h3 := p.neckRadius_pos τ hτ0
    nlinarith

theorem windowNeckDelta_of_paramCompat {H : RicciFlow.EventData.ObservedHistory.{u}} {p : RicciFlow.Surgery.Topology.CutoffParameters}
    {θ T₀ a Tn R : ℝ} (hpc : SurgeryParamCompat p θ) (hθ : 0 ≤ θ) (hTn0 : 0 ≤ Tn)
    (hwin : Tn ≤ θ * a) (hTn : R ≤ (p.neckRadius Tn ^ 2)⁻¹) :
    ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      R * (p.delta (H.time e.succ) * p.neckRadius (H.time e.succ)) ^ 2 ≤ 1 := by
  intro e _ hae
  have hτ := H.time_nonneg e.succ
  have hle := neckDelta_le_of_paramCompat hpc hθ hTn0 hwin hae hτ
  have hd := p.delta_pos _ hτ
  have hr := p.neckRadius_pos _ hτ
  have hrT := p.neckRadius_pos _ hTn0
  have hsq : (p.delta (H.time e.succ) * p.neckRadius (H.time e.succ)) ^ 2 ≤
      p.neckRadius Tn ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hRρ : R * p.neckRadius Tn ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hTn (pow_pos hrT 2).le
    rwa [inv_mul_cancel₀ (pow_pos hrT 2).ne'] at h
  rcases le_or_gt 0 R with hR | hR
  · nlinarith [mul_le_mul_of_nonneg_left hsq hR]
  · nlinarith [sq_nonneg (p.delta (H.time e.succ) * p.neckRadius (H.time e.succ))]

theorem hscale_of_paramCompat {H : RicciFlow.EventData.ObservedHistory.{u}} {p : RicciFlow.Surgery.Topology.CutoffParameters}
    {θ T₀ a Tn R r Qb : ℝ}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → RicciFlow.Surgery.Topology.GeometricCutoffRecord H e p)
    (hpc : SurgeryParamCompat p θ) (hθ : 0 ≤ θ) (hTn0 : 0 ≤ Tn) (hwin : Tn ≤ θ * a)
    (hTn : R ≤ (p.neckRadius Tn ^ 2)⁻¹)
    (hδ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      p.recenterConstant * p.delta (H.time e.succ) ≤ 1 / 2 ∧
        8 * Qb * p.delta (H.time e.succ) ^ 2 ≤ 1)
    (h3 : 3 / r ^ 2 ≤ 2 * (Qb * R)) (hQb : 0 ≤ Qb) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, a < H.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale := by
  have hW := windowNeckDelta_of_paramCompat (H := H) (T₀ := T₀) hpc hθ hTn0 hwin hTn
  refine hscale_of_fineBudget (M := 2 * max (3 / r ^ 2) (2 * (Qb * R))) records
    (fun e he hae => ⟨(hδ e he hae).1, ?_⟩)
  have hτ := H.time_nonneg e.succ
  have hk := hW e he hae
  have hd := (hδ e he hae).2
  have hd0 := p.delta_pos _ hτ
  set d := p.delta (H.time e.succ)
  set ρ := p.neckRadius (H.time e.succ)
  have h8 : 0 ≤ 8 * Qb * d ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hk h8
  have heq : 2 * (2 * (2 * (Qb * R))) * (d ^ 4 * ρ ^ 2) = 8 * Qb * d ^ 2 * (R * (d * ρ) ^ 2) := by
    ring
  rw [max_eq_right h3, heq]
  linarith

theorem hscale_of_paramCompat_rescale {H : RicciFlow.EventData.ObservedHistory.{u}} {q : RicciFlow.Surgery.Topology.CutoffParameters}
    {c : ℝ} (hc : 0 < c) {T₀ aSeed a Tn R r Qb : ℝ}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      RicciFlow.Surgery.Topology.GeometricCutoffRecord H e (q.rescale c hc))
    (hpc : SurgeryParamCompat q 2) (hclock : aSeed = Tn - 1 ^ 2) (h1 : 1 ≤ aSeed)
    (has : aSeed ≤ a) (hTn : R ≤ ((q.rescale c hc).neckRadius Tn ^ 2)⁻¹)
    (hδ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      (q.rescale c hc).recenterConstant * (q.rescale c hc).delta (H.time e.succ) ≤ 1 / 2 ∧
        8 * Qb * (q.rescale c hc).delta (H.time e.succ) ^ 2 ≤ 1)
    (h3 : 3 / r ^ 2 ≤ 2 * (Qb * R)) (hQb : 0 ≤ Qb) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, a < H.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale := by
  have hTn0 : 0 ≤ Tn := by rw [one_pow] at hclock; linarith
  exact hscale_of_paramCompat records (paramCompat_rescale hpc c hc) (by norm_num) hTn0
    (window_le_two_mul hclock h1 has) hTn hδ h3 hQb

theorem windowNeckScaleBudget_of_noStep {H : RicciFlow.EventData.ObservedHistory.{u}} {p : RicciFlow.Surgery.Topology.CutoffParameters}
    {T₀ a Tn R : ℝ} (hanti : AntitoneOn p.neckRadius (Ici 0)) (hTn0 : 0 ≤ Tn)
    (hflat : ∀ τ, a < τ → τ ≤ Tn → p.neckRadius τ = p.neckRadius Tn)
    (hTn : R ≤ (p.neckRadius Tn ^ 2)⁻¹) : WindowNeckScaleBudget H p T₀ a R := by
  intro e _ hae
  have hτ := H.time_nonneg e.succ
  rcases le_or_gt (H.time e.succ) Tn with hle | hlt
  · rw [hflat _ hae hle]
    exact hTn
  · have h1 := hanti (mem_Ici.mpr hTn0) (mem_Ici.mpr hτ) hlt.le
    have h2 := p.neckRadius_pos _ hτ
    have h3 : p.neckRadius (H.time e.succ) ^ 2 ≤ p.neckRadius Tn ^ 2 :=
      pow_le_pow_left₀ h2.le h1 2
    exact hTn.trans (inv_anti₀ (pow_pos h2 2) h3)

theorem paramCompat_not_windowBudget (p₀ : RicciFlow.Surgery.Topology.CutoffParameters) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d < 1) (θ : ℝ) :
    ∃ p : RicciFlow.Surgery.Topology.CutoffParameters, SurgeryParamCompat p θ ∧
      ¬ ((p.neckRadius 1 ^ 2)⁻¹ ≤ (p.neckRadius (3 / 4) ^ 2)⁻¹) := by
  have hρpos : ∀ t : ℝ, 0 < (if t < 1 then (1 : ℝ) else d) := fun t => by
    split_ifs
    · exact one_pos
    · exact hd0
  refine ⟨withRadii p₀ (fun _ => d) (fun t => if t < 1 then 1 else d) (fun _ => hd0)
    (fun _ => hd1) hρpos, ⟨?_, ?_⟩, ?_⟩
  · intro x _ y _ hxy
    change (if y < 1 then (1 : ℝ) else d) ≤ (if x < 1 then (1 : ℝ) else d)
    split_ifs <;> first | exact le_rfl | exact hd1.le | (exfalso; linarith)
  · intro x y _ _ _
    change d * (if x < 1 then (1 : ℝ) else d) ≤ (if y < 1 then (1 : ℝ) else d)
    split_ifs <;> nlinarith
  · change ¬ (((if (1 : ℝ) < 1 then (1 : ℝ) else d) ^ 2)⁻¹ ≤
      ((if (3 / 4 : ℝ) < 1 then (1 : ℝ) else d) ^ 2)⁻¹)
    rw [ite_eq_right (lt_irrefl _), ite_eq_left (by norm_num : (3 / 4 : ℝ) < 1), one_pow, inv_one]
    intro h
    have hd2 : d ^ 2 < 1 := by nlinarith
    have := (one_lt_inv₀ (pow_pos hd0 2)).mpr hd2
    linarith

theorem not_windowDelta_without_ratio (p₀ : RicciFlow.Surgery.Topology.CutoffParameters) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d < 1) :
    ∃ p : RicciFlow.Surgery.Topology.CutoffParameters, AntitoneOn p.neckRadius (Ici 0) ∧
      ¬ ((p.neckRadius 1 ^ 2)⁻¹ * (p.delta (3 / 4) * p.neckRadius (3 / 4)) ^ 2 ≤ 1) := by
  have hd3 : 0 < d ^ 3 := pow_pos hd0 3
  have hd3' : d ^ 3 < 1 := pow_lt_one₀ hd0.le hd1 (by norm_num)
  have hρpos : ∀ t : ℝ, 0 < (if t < 1 then (1 : ℝ) else d ^ 3) := fun t => by
    split_ifs
    · exact one_pos
    · exact hd3
  refine ⟨withRadii p₀ (fun _ => d) (fun t => if t < 1 then 1 else d ^ 3) (fun _ => hd0)
    (fun _ => hd1) hρpos, ?_, ?_⟩
  · intro x _ y _ hxy
    change (if y < 1 then (1 : ℝ) else d ^ 3) ≤ (if x < 1 then (1 : ℝ) else d ^ 3)
    split_ifs <;> first | exact le_rfl | exact hd3'.le | (exfalso; linarith)
  · change ¬ (((if (1 : ℝ) < 1 then (1 : ℝ) else d ^ 3) ^ 2)⁻¹ *
      (d * (if (3 / 4 : ℝ) < 1 then (1 : ℝ) else d ^ 3)) ^ 2 ≤ 1)
    rw [ite_eq_right (lt_irrefl _), ite_eq_left (by norm_num : (3 / 4 : ℝ) < 1), mul_one]
    intro h
    have h6 : (d ^ 3) ^ 2 = d ^ 4 * d ^ 2 := by ring
    have hd4 : d ^ 4 < 1 := pow_lt_one₀ hd0.le hd1 (by norm_num)
    have hd2 : 0 < d ^ 2 := pow_pos hd0 2
    rw [h6, mul_inv, mul_assoc, inv_mul_cancel₀ hd2.ne', mul_one] at h
    have := (one_lt_inv₀ (pow_pos hd0 4)).mpr hd4
    linarith

theorem exists_capBirthParamCompat (p₀ : RicciFlow.Surgery.Topology.CutoffParameters) {thr Qs Cb : ℕ → ℝ}
    (hQs : ∀ n, Qs n ≤ 0) (hCb : ∀ n, 0 ≤ Cb n) :
    ∃ p : ℕ → RicciFlow.Surgery.Topology.CutoffParameters, CapBirthParamCompat p thr Qs Cb := by
  have hΛ := p₀.recenterConstant_ge_four
  have hpos : ∀ _ : ℝ, 0 < 1 / (2 * p₀.recenterConstant) := fun _ => by positivity
  have hlt : ∀ _ : ℝ, 1 / (2 * p₀.recenterConstant) < 1 := fun _ => by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨fun _ => withRadii p₀ (fun _ => 1 / (2 * p₀.recenterConstant)) (fun _ => 1) hpos hlt
    (fun _ => one_pos), fun n => ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, ?_, ?_⟩⟩
  · change p₀.recenterConstant * (1 / (2 * p₀.recenterConstant)) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · change 2 * Qs n * ((1 / (2 * p₀.recenterConstant)) ^ 4 * 1 ^ 2) ≤ Cb n
    have h4 : 0 ≤ (1 / (2 * p₀.recenterConstant)) ^ 4 * 1 ^ 2 := by positivity
    nlinarith [hQs n, hCb n]

theorem qs_le_of_paramPoint {H : RicciFlow.EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : RicciFlow.Surgery.Topology.CutoffParameters} (Rec : RicciFlow.Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {Qs Cb t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ H.time i.succ)
    (hδa : AntitoneOn p.delta (Ici 0)) (hρa : AntitoneOn p.neckRadius (Ici 0))
    (hΛ : p.recenterConstant * p.delta t ≤ 1 / 2)
    (hpt : 2 * Qs * (p.delta t ^ 4 * p.neckRadius t ^ 2) ≤ Cb)
    (hCs : 0 ≤ Cb * (Rec.static b).neck.scale) :
    Qs ≤ Cb * (Rec.static b).neck.scale := by
  have hτ := H.time_nonneg i.succ
  have hd := hδa (mem_Ici.mpr ht0) (mem_Ici.mpr hτ) ht
  have hr := hρa (mem_Ici.mpr ht0) (mem_Ici.mpr hτ) ht
  have hdτ := p.delta_pos _ hτ
  have hrτ := p.neckRadius_pos _ hτ
  have hΛ4 := p.recenterConstant_ge_four
  have hΛτ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hd (by linarith)).trans hΛ
  have hlow := Rec.inv_two_mul_delta_sq_lt_static_scale hΛτ b
  set sc := (Rec.static b).neck.scale
  set hτv := p.delta (H.time i.succ) ^ 4 * p.neckRadius (H.time i.succ) ^ 2
  have hhpos : 0 < hτv := by positivity
  have hsc : 0 < sc := (inv_pos.mpr (by positivity)).trans hlow
  have h1 : 1 < sc * (2 * hτv) := (inv_lt_iff_one_lt_mul₀ (by positivity)).mp hlow
  have hht : hτv ≤ p.delta t ^ 4 * p.neckRadius t ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hdτ.le hd 4) (pow_le_pow_left₀ hrτ.le hr 2) (by positivity)
      (pow_nonneg (hdτ.le.trans hd) 4)
  rcases le_or_gt Qs 0 with hQ | hQ
  · linarith
  · have h2 : Qs < Qs * (sc * (2 * hτv)) := lt_mul_of_one_lt_right hQ h1
    have h3 : 2 * Qs * hτv ≤ Cb := (mul_le_mul_of_nonneg_left hht (by linarith)).trans hpt
    have h4 := mul_le_mul_of_nonneg_right h3 hsc.le
    nlinarith

theorem capBirthBudget_of_capBirthParamCompat {Ho : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}} {thr : ℕ → ℝ}
    {p : ℕ → RicciFlow.Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      RicciFlow.Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {Qs Cb : ℕ → ℝ} (hpc : CapBirthParamCompat p thr Qs Cb)
    (hCs : ∀ n i hi b, 0 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) :
    CapBirthBudget Ho thr p recordsK Qs Cb :=
  fun n i hi b => qs_le_of_paramPoint (recordsK n i hi) b (le_max_right _ _)
    (max_le hi ((Ho n).toHistory.time_nonneg i.succ)) (hpc n).1 (hpc n).2.1 (hpc n).2.2.1
    (hpc n).2.2.2 (hCs n i hi b)

theorem capBirthBudget_of_paramCompat {Ho : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}} {thr : ℕ → ℝ}
    {p : ℕ → RicciFlow.Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      RicciFlow.Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {Qs Cb : ℕ → ℝ} (hpc : CapBirthParamCompat p thr Qs Cb)
    (hJ7b : ∀ n i hi b, max (0 : ℝ) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) :
    CapBirthBudget Ho thr p recordsK Qs Cb :=
  capBirthBudget_of_capBirthParamCompat hpc fun n i hi b =>
    zero_le_one.trans ((le_max_right (0 : ℝ) 1).trans (hJ7b n i hi b))

theorem qcan_state_le_qcanSup {pBase : RicciFlow.Surgery.Topology.CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) (v : ℝ) :
    (S.state (Nat.ceil v)).prepared.qcan ≤ DifferentialGeometry.RicciFlow.LongTime.qcanSup S v :=
  Finset.le_sup' (fun m => (S.state m).prepared.qcan)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryParamCompat
