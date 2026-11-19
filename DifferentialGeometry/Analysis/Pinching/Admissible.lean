module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

structure AdmissiblePinchingFunction (Phi : Real → Real) : Prop where
  contDiff : ContDiff Real 1 Phi
  pos : ∀ s : Real, 0 < Phi s
  mono : Monotone Phi
  quotientAntitoneOn : AntitoneOn (fun s : Real => Phi s / s) (Set.Ioi 0)
  quotientTendsto : Tendsto (fun s : Real => Phi s / s) atTop (nhds 0)

theorem AdmissiblePinchingFunction.const {c : Real} (hc : 0 < c) :
    AdmissiblePinchingFunction (fun _ => c) where
  contDiff := contDiff_const
  pos := fun _ => hc
  mono := monotone_const
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [div_le_div_iff₀ hb' ha']
    nlinarith
  quotientTendsto := tendsto_const_nhds.div_atTop tendsto_id

theorem AdmissiblePinchingFunction.tendsto_comp_mul_div_zero {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {Λ : Real} (hΛ : 0 < Λ) :
    Tendsto (fun R : Real => Phi (Λ * R) / R) atTop (nhds 0) := by
  have h1 : Tendsto (fun R : Real => Phi (Λ * R) / (Λ * R)) atTop (nhds 0) :=
    hPhi.quotientTendsto.comp (tendsto_id.const_mul_atTop hΛ)
  have h2 : Tendsto (fun R : Real => Λ * (Phi (Λ * R) / (Λ * R))) atTop (nhds (Λ * 0)) :=
    h1.const_mul Λ
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  field_simp

theorem AdmissiblePinchingFunction.neg_mul_div_mul_le_neg {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {Λ R R' : Real} (hR : 0 < R)
    (hle : R' ≤ Λ * R) :
    -(Phi (Λ * R) / R * R) ≤ -Phi R' := by
  rw [div_mul_cancel₀ _ hR.ne']
  exact neg_le_neg (hPhi.mono hle)

theorem AdmissiblePinchingFunction.eventually_neg_le_div {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i) {eps : Real} (heps : 0 < eps) :
    ∀ᶠ i in atTop, -eps ≤ lam i / Q i := by
  have hC : (0 : Real) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / (2 * max C 1))
    (by positivity)
  have hbig : ∀ᶠ i in atTop, max N 1 * (Phi (max N 1) / eps) ≤ Q i :=
    Filter.tendsto_atTop.mp hQ (max N 1 * (Phi (max N 1) / eps))
  have hbig' : ∀ᶠ i in atTop, Phi (max N 1) / eps ≤ Q i := by
    filter_upwards [hbig] with i hi
    have h1 : (1 : Real) ≤ max N 1 := le_max_right N 1
    have h2 : 0 ≤ Phi (max N 1) / eps := le_of_lt (div_pos (hPhi.pos _) heps)
    nlinarith
  filter_upwards [hQpos, hpinch, hbound, hbig'] with i hQi hpi hbi hbgi
  have hkey : Phi (scal i) ≤ eps * Q i := by
    rcases le_total (scal i) (max N 1) with hcase | hcase
    · have h1 : Phi (scal i) ≤ Phi (max N 1) := hPhi.mono hcase
      have h2 : Phi (max N 1) ≤ eps * Q i := by
        rw [div_le_iff₀ heps] at hbgi
        linarith
      linarith
    · have hNpos : (0 : Real) < max N 1 := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
      have hspos : (0 : Real) < scal i := lt_of_lt_of_le hNpos hcase
      have hdist := hN (scal i) (le_trans (le_max_left N 1) hcase)
      rw [Real.dist_eq, sub_zero] at hdist
      have hquot : Phi (scal i) / scal i < eps / (2 * max C 1) := lt_of_abs_lt hdist
      rw [div_lt_iff₀ hspos] at hquot
      have hsC : scal i ≤ max C 1 * Q i := by
        have h1 : C * Q i ≤ max C 1 * Q i :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt hQi)
        linarith
      have hmul : eps / (2 * max C 1) * scal i ≤ eps / (2 * max C 1) * (max C 1 * Q i) :=
        mul_le_mul_of_nonneg_left hsC (le_of_lt (by positivity))
      have hsimp : eps / (2 * max C 1) * (max C 1 * Q i) = eps * Q i / 2 := by
        field_simp
      have hQinn : 0 ≤ eps * Q i := le_of_lt (mul_pos heps hQi)
      rw [hsimp] at hmul
      linarith
  have hlow : -(eps * Q i) ≤ lam i := by linarith
  rw [le_div_iff₀ hQi]
  linarith

theorem AdmissiblePinchingFunction.nonneg_of_tendsto_div {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C L : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i)
    (hlam : Tendsto (fun i => lam i / Q i) atTop (nhds L)) :
    0 ≤ L := by
  by_contra hcon
  have hneg : L < 0 := not_le.mp hcon
  have heps : (0 : Real) < -L / 2 := by linarith
  have hev := AdmissiblePinchingFunction.eventually_neg_le_div hPhi hQpos hQ hpinch hbound heps
  have hle : -(-L / 2) ≤ L := ge_of_tendsto hlam hev
  linarith

theorem AdmissiblePinchingFunction.add_const {Phi : Real → Real} {c : Real}
    (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 ≤ c) :
    AdmissiblePinchingFunction (fun s => Phi s + c) where
  contDiff := ContDiff.add hPhi.contDiff contDiff_const
  pos := fun s => by linarith [hPhi.pos s]
  mono := fun a b hab => by
    have := hPhi.mono hab
    dsimp only
    linarith
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    have h1 := hPhi.quotientAntitoneOn ha hb hab
    dsimp only at h1 ⊢
    have h2 : c / b ≤ c / a := by
      rw [div_le_div_iff₀ hb' ha']
      nlinarith
    rw [add_div, add_div]
    linarith
  quotientTendsto := by
    have heq : (fun s : Real => (Phi s + c) / s) = fun s : Real => Phi s / s + c / s := by
      funext s
      rw [add_div]
    rw [heq]
    simpa using hPhi.quotientTendsto.add (tendsto_const_nhds.div_atTop tendsto_id)

theorem AdmissiblePinchingFunction.two_mul_add {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) :
    AdmissiblePinchingFunction (fun s => 2 * Phi s + 2 * Phi 0) := by
  have h2 : AdmissiblePinchingFunction (fun s => 2 * Phi s) :=
    { contDiff := ContDiff.mul contDiff_const hPhi.contDiff
      pos := fun s => by have := hPhi.pos s; positivity
      mono := fun a b hab => by
        have := hPhi.mono hab
        dsimp only
        linarith
      quotientAntitoneOn := by
        intro a ha b hb hab
        have h1 := hPhi.quotientAntitoneOn ha hb hab
        dsimp only at h1 ⊢
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      quotientTendsto := by
        have heq : (fun s : ℝ => 2 * Phi s / s) = fun s : ℝ => 2 * (Phi s / s) := by
          funext s
          rw [mul_div_assoc]
        rw [heq]
        simpa using hPhi.quotientTendsto.const_mul 2 }
  exact h2.add_const (c := 2 * Phi 0) (by have := hPhi.pos 0; positivity)

def rescalePinchingFunction (Q : Real) (Phi : Real → Real) : Real → Real :=
  fun u => Q⁻¹ * Phi (Q * u)

theorem rescalePinchingFunction_div {Q : Real} (hQ : 0 < Q) (Phi : Real → Real)
    {u : Real} (hu : 0 < u) :
    rescalePinchingFunction Q Phi u / u = Phi (Q * u) / (Q * u) := by
  unfold rescalePinchingFunction
  field_simp

theorem rescalePinchingFunction_antitone {Φ : ℝ → ℝ} (hΦ : AdmissiblePinchingFunction Φ)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : A₀ ≤ A) (v : ℝ) :
    rescalePinchingFunction A Φ v ≤ rescalePinchingFunction A₀ Φ v := by
  have hApos : 0 < A := hA₀.trans_le hA
  unfold rescalePinchingFunction
  rcases le_or_gt v 0 with hv | hv
  · have h1 : Φ (A * v) ≤ Φ (A₀ * v) := hΦ.mono (by nlinarith)
    have h2 : A⁻¹ ≤ A₀⁻¹ := inv_anti₀ hA₀ hA
    have h3 := hΦ.pos (A * v)
    calc A⁻¹ * Φ (A * v) ≤ A₀⁻¹ * Φ (A * v) := mul_le_mul_of_nonneg_right h2 h3.le
      _ ≤ A₀⁻¹ * Φ (A₀ * v) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA₀.le)
  · have hq := hΦ.quotientAntitoneOn (show A₀ * v ∈ Set.Ioi 0 from mul_pos hA₀ hv)
      (show A * v ∈ Set.Ioi 0 from mul_pos hApos hv) (mul_le_mul_of_nonneg_right hA hv.le)
    have e1 : A⁻¹ * Φ (A * v) = v * (Φ (A * v) / (A * v)) := by
      field_simp
    have e2 : A₀⁻¹ * Φ (A₀ * v) = v * (Φ (A₀ * v) / (A₀ * v)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hq hv.le

theorem AdmissiblePinchingFunction.rescale {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : Real} (hQ : 0 < Q) :
    AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) where
  contDiff := by
    unfold rescalePinchingFunction
    exact ContDiff.mul contDiff_const
      (ContDiff.comp hPhi.contDiff (ContDiff.mul contDiff_const contDiff_id))
  pos := fun u => mul_pos (inv_pos.mpr hQ) (hPhi.pos _)
  mono := by
    intro a b hab
    unfold rescalePinchingFunction
    have hle : Phi (Q * a) ≤ Phi (Q * b) := hPhi.mono (by nlinarith)
    have hinv : (0 : Real) ≤ Q⁻¹ := le_of_lt (inv_pos.mpr hQ)
    exact mul_le_mul_of_nonneg_left hle hinv
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [rescalePinchingFunction_div hQ Phi ha', rescalePinchingFunction_div hQ Phi hb']
    exact hPhi.quotientAntitoneOn (by simpa using mul_pos hQ ha')
      (by simpa using mul_pos hQ hb') (by nlinarith)
  quotientTendsto := by
    have hmul : Tendsto (fun u : Real => Q * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hQ tendsto_id
    have hcomp : Tendsto (fun u : Real => Phi (Q * u) / (Q * u)) atTop (nhds 0) :=
      hPhi.quotientTendsto.comp hmul
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
    exact (rescalePinchingFunction_div hQ Phi hu).symm

theorem AdmissiblePinchingFunction.rescale_le {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : ℝ} (hQ : 1 ≤ Q) (u : ℝ) :
    rescalePinchingFunction Q Phi u ≤ Phi u := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hu : 0 < u
  · have huQ : u ≤ Q * u := by nlinarith
    have hquot := hPhi.quotientAntitoneOn hu (mul_pos hQpos hu) huQ
    dsimp only at hquot
    rw [← rescalePinchingFunction_div hQpos Phi hu] at hquot
    exact (div_le_div_iff_of_pos_right hu).mp hquot
  · have hum : u ≤ 0 := le_of_not_gt hu
    have hQu : Q * u ≤ u := by nlinarith
    have hle : Phi (Q * u) ≤ Phi u := hPhi.mono hQu
    have hInv : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
    calc
      rescalePinchingFunction Q Phi u = Q⁻¹ * Phi (Q * u) := rfl
      _ ≤ Q⁻¹ * Phi u := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hQpos.le)
      _ ≤ Phi u := by nlinarith [hPhi.pos u]

theorem exists_forall_rescalePinchingFunction_le {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {eps B : Real} (heps : 0 < eps) :
    ∃ Q0 : Real, 0 < Q0 ∧ ∀ Q : Real, Q0 ≤ Q → ∀ u : Real, u ∈ Set.Icc (0 : Real) B →
      rescalePinchingFunction Q Phi u ≤ eps := by
  have hB : (0 : Real) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / max B 1) (by positivity)
  refine ⟨max 1 (max N 1 / max B 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Q hQ0 u hu
  have hQ1 : (1 : Real) ≤ Q := le_trans (le_max_left _ _) hQ0
  have hQpos : (0 : Real) < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hQB : N ≤ Q * max B 1 := by
    have h1 : max N 1 / max B 1 ≤ Q := le_trans (le_max_right _ _) hQ0
    have h2 : max N 1 ≤ Q * max B 1 := by
      rw [div_le_iff₀ hB] at h1
      linarith
    exact le_trans (le_max_left N 1) h2
  have hQBpos : (0 : Real) < Q * max B 1 := mul_pos hQpos hB
  have hdist := hN (Q * max B 1) hQB
  rw [Real.dist_eq, sub_zero] at hdist
  have hquot : Phi (Q * max B 1) / (Q * max B 1) < eps / max B 1 :=
    lt_of_abs_lt hdist
  have hle : Phi (Q * u) ≤ Phi (Q * max B 1) := by
    refine hPhi.mono ?_
    have hub : u ≤ max B 1 := le_trans hu.2 (le_max_left B 1)
    nlinarith
  have h1 : Phi (Q * max B 1) < eps / max B 1 * (Q * max B 1) := (div_lt_iff₀ hQBpos).mp hquot
  have h2 : eps / max B 1 * (Q * max B 1) = eps * Q := by
    field_simp
  rw [h2] at h1
  unfold rescalePinchingFunction
  rw [inv_mul_eq_div, div_le_iff₀ hQpos]
  linarith

theorem AdmissiblePinchingFunction.exists_pos_forall_add_div_lt {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {L0 eta : Real} (heta : 0 < eta) :
    ∃ Q0 : Real, 0 < Q0 ∧ ∀ Q : Real, Q0 ≤ Q → ∀ L ∈ Set.Icc (1 : Real) L0,
      (Phi (4 * Q * L) + Phi 0) / Q < eta := by
  obtain ⟨Q0, hQ0pos, hQ0⟩ := exists_forall_rescalePinchingFunction_le
    (Phi := Phi) hPhi (eps := eta / 3) (B := 4 * L0) (by positivity)
  refine ⟨Q0, hQ0pos, ?_⟩
  intro Q hQ L hL
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0pos hQ
  have hL1 : (1 : Real) ≤ L := hL.1
  have hmem : 4 * L ∈ Set.Icc (0 : Real) (4 * L0) := ⟨by linarith, by linarith [hL.2]⟩
  have hzero : (0 : Real) ∈ Set.Icc (0 : Real) (4 * L0) :=
    ⟨le_rfl, by linarith [hL.2]⟩
  have hA := hQ0 Q hQ (4 * L) hmem
  have hB := hQ0 Q hQ 0 hzero
  rw [rescalePinchingFunction] at hA hB
  have hAeq : Q * (4 * L) = 4 * Q * L := by ring
  rw [hAeq] at hA
  rw [mul_zero] at hB
  rw [div_lt_iff₀ hQpos]
  have hA' : Phi (4 * Q * L) ≤ eta / 3 * Q := by
    rw [inv_mul_eq_div, div_le_iff₀ hQpos] at hA
    linarith
  have hB' : Phi 0 ≤ eta / 3 * Q := by
    rw [inv_mul_eq_div, div_le_iff₀ hQpos] at hB
    linarith
  nlinarith [hA', hB', heta, hQpos]

theorem exists_forall_rescalePinchingFunction_le_of_tendsto {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    (B δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, u ≤ B → rescalePinchingFunction (Q n) Phi u ≤ δ := by
  obtain ⟨Q0, hQ0, hle⟩ := exists_forall_rescalePinchingFunction_le hPhi (B := max B 0) hδ
  filter_upwards [hQ.eventually_ge_atTop Q0] with n hn u hu
  have hpos : 0 < Q n := hQ0.trans_le hn
  calc
    rescalePinchingFunction (Q n) Phi u ≤ rescalePinchingFunction (Q n) Phi (max B 0) :=
      mul_le_mul_of_nonneg_left
        (hPhi.mono (mul_le_mul_of_nonneg_left (hu.trans (le_max_left B 0)) hpos.le))
        (inv_nonneg.mpr hpos.le)
    _ ≤ δ := hle (Q n) hn (max B 0) ⟨le_max_right B 0, le_rfl⟩

end DifferentialGeometry.Analysis
