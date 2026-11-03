module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Analysis.Complex

private theorem radialSuspension_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ → ℂ} {R : ℝ} {h hInv : E → E}
    (hR : 0 ≤ R)
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hh : ∀ z : E, ‖z‖ = 1 →
      ‖h z‖ = 1 ∧ ‖hInv z‖ = 1 ∧ hInv (h z) = z ∧ h (hInv z) = z) :
    let S := fun w : E => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)
    let SInv := fun w : E => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)
    ∀ w ∈ Metric.closedBall (0 : E) R,
      ‖S w‖ = ‖w‖ ∧ ‖SInv w‖ = ‖w‖ ∧ SInv (S w) = w ∧ S (SInv w) = w := by
  let S := fun w : E => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)
  let SInv := fun w : E => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)
  change ∀ w ∈ Metric.closedBall (0 : E) R,
    ‖S w‖ = ‖w‖ ∧ ‖SInv w‖ = ‖w‖ ∧ SInv (S w) = w ∧ S (SInv w) = w
  have hαzero : α 0 = 0 := norm_eq_zero.mp (hαnorm 0 ⟨le_rfl, hR⟩)
  intro w hw
  by_cases hwzero : w = 0
  · subst w
    simp [S, SInv, hαzero]
  have hrne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hwzero
  have hrcne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
  have hr : ‖w‖ ∈ Set.Icc 0 R :=
    ⟨norm_nonneg w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  have hαr := hαnorm ‖w‖ hr
  have hαrne : α ‖w‖ ≠ 0 := norm_ne_zero_iff.mp (by rwa [hαr])
  have hrc : ‖(‖w‖ : ℂ)‖ = ‖w‖ := by simp
  have hunit : ‖(‖w‖ : ℂ)⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, hrc, inv_mul_cancel₀ hrne]
  have hunitInv : ‖(α ‖w‖)⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, hαr, inv_mul_cancel₀ hrne]
  have hSnorm : ‖S w‖ = ‖w‖ := by
    dsimp only [S]
    rw [norm_smul, hαr, (hh _ hunit).1, mul_one]
  have hSInvnorm : ‖SInv w‖ = ‖w‖ := by
    dsimp only [SInv]
    rw [norm_smul, hrc, (hh _ hunitInv).2.1, mul_one]
  refine ⟨hSnorm, hSInvnorm, ?_, ?_⟩
  · change (‖S w‖ : ℂ) • hInv ((α ‖S w‖)⁻¹ • S w) = w
    rw [hSnorm]
    change (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ •
      (α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w))) = w
    rw [smul_smul, inv_mul_cancel₀ hαrne, one_smul, (hh _ hunit).2.2.1]
    rw [smul_smul, mul_inv_cancel₀ hrcne, one_smul]
  · change α ‖SInv w‖ • h ((‖SInv w‖ : ℂ)⁻¹ • SInv w) = w
    rw [hSInvnorm]
    change α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ •
      ((‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w))) = w
    rw [smul_smul, inv_mul_cancel₀ hrcne, one_smul, (hh _ hunitInv).2.2.2]
    rw [smul_smul, mul_inv_cancel₀ hαrne, one_smul]

private theorem radial_weighted_div_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} {a b : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : ‖a‖ = ‖x‖) (hb : ‖b‖ = ‖y‖) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖y‖ * ‖a⁻¹ • x - b⁻¹ • y‖ ≤ ‖x - y‖ + ‖a - b‖ := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne (norm_ne_zero_iff.mpr hx))
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne (norm_ne_zero_iff.mpr hy))
  have hcoef : a⁻¹ * (b - a) * b⁻¹ = a⁻¹ - b⁻¹ := by
    field_simp [ha0, hb0]
  have heq : a⁻¹ • x - b⁻¹ • y =
      a⁻¹ • ((x - y) + (b - a) • (b⁻¹ • y)) := by
    calc
      a⁻¹ • x - b⁻¹ • y = (a⁻¹ • x - a⁻¹ • y) + (a⁻¹ - b⁻¹) • y := by
        rw [sub_smul]
        abel
      _ = (a⁻¹ • x - a⁻¹ • y) + (a⁻¹ * (b - a) * b⁻¹) • y := by rw [← hcoef]
      _ = a⁻¹ • (x - y) + a⁻¹ • ((b - a) • (b⁻¹ • y)) := by
        rw [smul_sub, smul_smul, smul_smul]
      _ = a⁻¹ • ((x - y) + (b - a) • (b⁻¹ • y)) := by rw [smul_add]
  have hunit : ‖b⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, hb, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hcoefNorm : ‖y‖ * ‖a⁻¹‖ ≤ 1 := by
    simpa only [norm_inv, ha] using mul_inv_le_one_of_le₀ hxy (norm_nonneg x)
  calc
    ‖y‖ * ‖a⁻¹ • x - b⁻¹ • y‖ =
        ‖y‖ * (‖a⁻¹‖ * ‖(x - y) + (b - a) • (b⁻¹ • y)‖) := by
      rw [heq, norm_smul]
    _ = (‖y‖ * ‖a⁻¹‖) * ‖(x - y) + (b - a) • (b⁻¹ • y)‖ := by ring
    _ ≤ ‖(x - y) + (b - a) • (b⁻¹ • y)‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) hcoefNorm
    _ ≤ ‖x - y‖ + ‖(b - a) • (b⁻¹ • y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + ‖a - b‖ := by rw [norm_smul, hunit, mul_one, norm_sub_rev b a]

private theorem radial_smul_div_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} {p q : E → ℂ} {h : E → E} {Kp Kq Kh : ℝ≥0}
    (hp : ∀ x ∈ s, ‖p x‖ = ‖x‖) (hq : ∀ x ∈ s, ‖q x‖ = ‖x‖)
    (hpLip : LipschitzOnWith Kp p s) (hqLip : LipschitzOnWith Kq q s)
    (hhnorm : ∀ z : E, ‖z‖ = 1 → ‖h z‖ = 1)
    (hhLip : LipschitzOnWith Kh h (Metric.sphere (0 : E) 1)) :
    LipschitzOnWith (Kp + Kh * (1 + Kq)) (fun x => p x • h ((q x)⁻¹ • x)) s := by
  have hordered : ∀ x ∈ s, ∀ y ∈ s, ‖y‖ ≤ ‖x‖ →
      ‖p x • h ((q x)⁻¹ • x) - p y • h ((q y)⁻¹ • y)‖ ≤
        ((Kp : ℝ) + (Kh : ℝ) * (1 + (Kq : ℝ))) * ‖x - y‖ := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := norm_eq_zero.mp
        (le_antisymm (by simpa only [hx0, norm_zero] using hxy) (norm_nonneg y))
      subst x
      subst y
      simp
    have hxunit : ‖(q x)⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, hq x hx, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hhx : ‖h ((q x)⁻¹ • x)‖ = 1 := hhnorm _ hxunit
    have hpbound : ‖p x - p y‖ ≤ (Kp : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hpLip.dist_le_mul x hx y hy
    by_cases hy0 : y = 0
    · subst y
      have hp0 : p 0 = 0 := norm_eq_zero.mp (by simpa only [norm_zero] using hp 0 hy)
      have hpbound0 : ‖p x‖ ≤ (Kp : ℝ) * ‖x - 0‖ := by
        simpa only [hp0, sub_zero] using hpbound
      have hleft : p x • h ((q x)⁻¹ • x) - p 0 • h ((q 0)⁻¹ • 0) =
          p x • h ((q x)⁻¹ • x) := by
        rw [hp0, zero_smul, sub_zero]
      have hbound : ‖p x • h ((q x)⁻¹ • x) - p 0 • h ((q 0)⁻¹ • 0)‖ ≤
          (Kp : ℝ) * ‖x - 0‖ := by
        rw [hleft, norm_smul, hhx, mul_one]
        exact hpbound0
      apply hbound.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_add_of_nonneg_right
        (mul_nonneg Kh.coe_nonneg (add_nonneg zero_le_one Kq.coe_nonneg))
    have hyunit : ‖(q y)⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, hq y hy, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hxSphere : (q x)⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hxunit
    have hySphere : (q y)⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hyunit
    have hhbound : ‖h ((q x)⁻¹ • x) - h ((q y)⁻¹ • y)‖ ≤
        (Kh : ℝ) * ‖(q x)⁻¹ • x - (q y)⁻¹ • y‖ := by
      simpa only [dist_eq_norm] using hhLip.dist_le_mul _ hxSphere _ hySphere
    have hqbound : ‖q x - q y‖ ≤ (Kq : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hqLip.dist_le_mul x hx y hy
    have hweighted : ‖y‖ * ‖(q x)⁻¹ • x - (q y)⁻¹ • y‖ ≤
        (1 + (Kq : ℝ)) * ‖x - y‖ := by
      calc
        _ ≤ ‖x - y‖ + ‖q x - q y‖ :=
          radial_weighted_div_sub_le hx0 hy0 (hq x hx) (hq y hy) hxy
        _ ≤ ‖x - y‖ + (Kq : ℝ) * ‖x - y‖ := add_le_add le_rfl hqbound
        _ = (1 + (Kq : ℝ)) * ‖x - y‖ := by ring
    have heq : p x • h ((q x)⁻¹ • x) - p y • h ((q y)⁻¹ • y) =
        (p x - p y) • h ((q x)⁻¹ • x) +
          p y • (h ((q x)⁻¹ • x) - h ((q y)⁻¹ • y)) := by
      rw [sub_smul, smul_sub]
      abel
    calc
      _ = ‖(p x - p y) • h ((q x)⁻¹ • x) +
          p y • (h ((q x)⁻¹ • x) - h ((q y)⁻¹ • y))‖ := by rw [heq]
      _ ≤ ‖(p x - p y) • h ((q x)⁻¹ • x)‖ +
          ‖p y • (h ((q x)⁻¹ • x) - h ((q y)⁻¹ • y))‖ := norm_add_le _ _
      _ = ‖p x - p y‖ + ‖y‖ * ‖h ((q x)⁻¹ • x) - h ((q y)⁻¹ • y)‖ := by
        rw [norm_smul, hhx, mul_one, norm_smul, hp y hy]
      _ ≤ (Kp : ℝ) * ‖x - y‖ + ‖y‖ * ((Kh : ℝ) * ‖(q x)⁻¹ • x - (q y)⁻¹ • y‖) :=
        add_le_add hpbound (mul_le_mul_of_nonneg_left hhbound (norm_nonneg y))
      _ = (Kp : ℝ) * ‖x - y‖ + (Kh : ℝ) * (‖y‖ * ‖(q x)⁻¹ • x - (q y)⁻¹ • y‖) := by ring
      _ ≤ (Kp : ℝ) * ‖x - y‖ + (Kh : ℝ) * ((1 + (Kq : ℝ)) * ‖x - y‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hweighted Kh.coe_nonneg)
      _ = ((Kp : ℝ) + (Kh : ℝ) * (1 + (Kq : ℝ))) * ‖x - y‖ := by ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one]
  rcases le_total ‖y‖ ‖x‖ with hxy | hyx
  · exact hordered x hx y hy hxy
  · simpa only [norm_sub_rev] using hordered y hy x hx hyx

private theorem radial_lipschitz_inputs
    {E : Type*} [NormedAddCommGroup E]
    {α : ℝ → ℂ} {R : ℝ} {L : ℝ≥0}
    (hαLip : LipschitzOnWith L α (Set.Icc 0 R)) :
    LipschitzOnWith L (fun w : E => α ‖w‖) (Metric.closedBall 0 R) ∧
    LipschitzOnWith 1 (fun w : E => (‖w‖ : ℂ)) (Metric.closedBall 0 R) := by
  have hn : LipschitzWith 1 (fun w : E => ‖w‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using dist_norm_norm_le x y
  constructor
  · have hm : Set.MapsTo (fun w : E => ‖w‖) (Metric.closedBall 0 R) (Set.Icc 0 R) := by
      intro w hw
      exact ⟨norm_nonneg w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
    simpa only [mul_one, Function.comp_def] using hαLip.comp hn.lipschitzOnWith hm
  · simpa only [mul_one, Function.comp_def] using
      (Complex.isometry_ofReal.lipschitzWith.comp hn).lipschitzOnWith

private theorem radial_suspension_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ → ℂ} {R : ℝ} {h : E → E} {L Kh : ℝ≥0}
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hαLip : LipschitzOnWith L α (Set.Icc 0 R))
    (hhnorm : ∀ z : E, ‖z‖ = 1 → ‖h z‖ = 1)
    (hhLip : LipschitzOnWith Kh h (Metric.sphere (0 : E) 1)) :
    LipschitzOnWith (L + 2 * Kh)
      (fun w : E => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)) (Metric.closedBall 0 R) := by
  obtain ⟨hαn, hn⟩ := radial_lipschitz_inputs (E := E) hαLip
  have hα : ∀ w ∈ Metric.closedBall (0 : E) R, ‖α ‖w‖‖ = ‖w‖ := by
    intro w hw
    exact hαnorm _ ⟨norm_nonneg w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  have hr : ∀ w ∈ Metric.closedBall (0 : E) R, ‖(‖w‖ : ℂ)‖ = ‖w‖ := by
    intro w _
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
  have ht := radial_smul_div_lipschitz (E := E) hα hr hαn hn hhnorm hhLip
  convert ht using 1
  ring

private theorem radial_suspension_inv_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ → ℂ} {R : ℝ} {hInv : E → E} {L Ki : ℝ≥0}
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hαLip : LipschitzOnWith L α (Set.Icc 0 R))
    (hinorm : ∀ z : E, ‖z‖ = 1 → ‖hInv z‖ = 1)
    (hiLip : LipschitzOnWith Ki hInv (Metric.sphere (0 : E) 1)) :
    LipschitzOnWith (1 + Ki * (L + 1))
      (fun w : E => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w))
      (Metric.closedBall 0 R) := by
  obtain ⟨hαn, hn⟩ := radial_lipschitz_inputs (E := E) hαLip
  have hα : ∀ w ∈ Metric.closedBall (0 : E) R, ‖α ‖w‖‖ = ‖w‖ := by
    intro w hw
    exact hαnorm _ ⟨norm_nonneg w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  have hr : ∀ w ∈ Metric.closedBall (0 : E) R, ‖(‖w‖ : ℂ)‖ = ‖w‖ := by
    intro w _
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
  simpa only [add_comm] using radial_smul_div_lipschitz (E := E) hr hα hn hαn hinorm hiLip

private theorem radial_suspension_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α : ℝ → ℂ} {R : ℝ} {h : E → E}
    (hαsmooth : ContDiffOn ℝ ∞ α (Set.Ioo 0 R))
    (hh : ∀ z : E, ‖z‖ = 1 → ContDiffAt ℝ ∞ h z)
    {w : E} (hw0 : w ≠ 0) (hwR : ‖w‖ < R) :
    ContDiffAt ℝ ∞ (fun w : E => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)) w := by
  have hr : ‖w‖ ∈ Set.Ioo (0 : ℝ) R := ⟨norm_pos_iff.mpr hw0, hwR⟩
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) w := contDiffAt_norm ℝ hw0
  have hα : ContDiffAt ℝ ∞ (fun z : E => α ‖z‖) w :=
    (hαsmooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).comp w hn
  have hnc : ContDiffAt ℝ ∞ (fun z : E => (‖z‖ : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hn
  have hn0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
  have hdir : ContDiffAt ℝ ∞ (fun z : E => (‖z‖ : ℂ)⁻¹ • z) w := by
    have hid : ContDiffAt ℝ ∞ (fun z : E => z) w := contDiffAt_id
    exact (hnc.fun_inv hn0).smul hid
  have hunit : ‖(‖w‖ : ℂ)⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hcomp : ContDiffAt ℝ ∞ (h ∘ fun z : E => (‖z‖ : ℂ)⁻¹ • z) w :=
    ContDiffAt.comp (f := fun z : E => (‖z‖ : ℂ)⁻¹ • z) w
      (hh ((‖w‖ : ℂ)⁻¹ • w) hunit) hdir
  exact hα.smul hcomp

private theorem radial_suspension_inverse_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α : ℝ → ℂ} {R : ℝ} {hInv : E → E}
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hαsmooth : ContDiffOn ℝ ∞ α (Set.Ioo 0 R))
    (hhInv : ∀ z : E, ‖z‖ = 1 → ContDiffAt ℝ ∞ hInv z)
    {w : E} (hw0 : w ≠ 0) (hwR : ‖w‖ < R) :
    ContDiffAt ℝ ∞ (fun w : E => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)) w := by
  have hr : ‖w‖ ∈ Set.Ioo (0 : ℝ) R := ⟨norm_pos_iff.mpr hw0, hwR⟩
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) w := contDiffAt_norm ℝ hw0
  have hα : ContDiffAt ℝ ∞ (fun z : E => α ‖z‖) w :=
    (hαsmooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).comp w hn
  have hnc : ContDiffAt ℝ ∞ (fun z : E => (‖z‖ : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hn
  have hαw : ‖α ‖w‖‖ = ‖w‖ := hαnorm _ ⟨norm_nonneg w, hwR.le⟩
  have hα0 : α ‖w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hαw]
    exact norm_ne_zero_iff.mpr hw0
  have hdir : ContDiffAt ℝ ∞ (fun z : E => (α ‖z‖)⁻¹ • z) w := by
    have hid : ContDiffAt ℝ ∞ (fun z : E => z) w := contDiffAt_id
    exact (hα.fun_inv hα0).smul hid
  have hunit : ‖(α ‖w‖)⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, hαw, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hcomp : ContDiffAt ℝ ∞ (hInv ∘ fun z : E => (α ‖z‖)⁻¹ • z) w :=
    ContDiffAt.comp (f := fun z : E => (α ‖z‖)⁻¹ • z) w
      (hhInv ((α ‖w‖)⁻¹ • w) hunit) hdir
  exact hnc.smul hcomp

private theorem radial_suspension_fderiv_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {α : ℝ → ℂ} {R : ℝ} {h hInv : E → E} :
    let S : E → E := fun w => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)
    let SInv : E → E := fun w => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)
    (∀ w ∈ Metric.closedBall (0 : E) R,
      ‖S w‖ = ‖w‖ ∧ ‖SInv w‖ = ‖w‖ ∧ SInv (S w) = w ∧ S (SInv w) = w) →
    ContDiffOn ℝ ∞ S (Metric.ball (0 : E) R \ {0}) →
    ContDiffOn ℝ ∞ SInv (Metric.ball (0 : E) R \ {0}) →
    ∀ w ∈ Metric.ball (0 : E) R \ {0},
      Function.Bijective (fderiv ℝ S w) ∧ Function.Bijective (fderiv ℝ SInv w) := by
  intro S SInv hclosed hS hSInv
  let U : Set E := Metric.ball (0 : E) R \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hmem {w : E} (hw : w ∈ U) : w ∈ Metric.closedBall (0 : E) R :=
    Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw.1).le
  have hmap (f : E → E)
      (hnorm : ∀ w ∈ Metric.closedBall (0 : E) R, ‖f w‖ = ‖w‖) :
      Set.MapsTo f U U := by
    intro w hw
    have hn := hnorm w (hmem hw)
    have hw0 : w ≠ 0 := by simpa only [Set.mem_singleton_iff] using hw.2
    have hfw0 : f w ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hn]
      exact norm_ne_zero_iff.mpr hw0
    refine ⟨?_, by simpa only [Set.mem_singleton_iff] using hfw0⟩
    rw [Metric.mem_ball, dist_zero_right, hn]
    simpa only [Metric.mem_ball, dist_zero_right] using hw.1
  have hbij (f g : E → E) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
      (hfmap : Set.MapsTo f U U) (hleft : ∀ w ∈ U, g (f w) = w) :
      ∀ w ∈ U, Function.Bijective (fderiv ℝ f w) := by
    intro w hw
    have hdf := ((hf w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hdg := ((hg (f w) (hfmap hw)).contDiffAt
      (hU.mem_nhds (hfmap hw))).differentiableAt (by simp)
    have heq : (g ∘ f) =ᶠ[𝓝 w] id := by
      filter_upwards [hU.mem_nhds hw] with z hz
      exact hleft z hz
    have hcomp : (fderiv ℝ g (f w)).comp (fderiv ℝ f w) =
        ContinuousLinearMap.id ℝ E :=
      ((hdg.hasFDerivAt.comp w hdf.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
        (hasFDerivAt_id w)
    have hinverse : Function.LeftInverse (fderiv ℝ g (f w)) (fderiv ℝ f w) := by
      intro v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun T : E →L[ℝ] E => T v) hcomp
    have hinj := hinverse.injective
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ f w).toLinearMap) hinj⟩
  intro w hw
  exact ⟨hbij S SInv hS hSInv (hmap S (fun z hz => (hclosed z hz).1))
      (fun z hz => (hclosed z (hmem hz)).2.2.1) w hw,
    hbij SInv S hSInv hS (hmap SInv (fun z hz => (hclosed z hz).2.1))
      (fun z hz => (hclosed z (hmem hz)).2.2.2) w hw⟩

theorem exists_openPartialHomeomorph_radialSuspension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
    {α : ℝ → ℂ} {R : ℝ} {h hInv : E → E} {L Kh Ki : ℝ≥0}
    (hR : 0 < R)
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hαLip : LipschitzOnWith L α (Set.Icc 0 R))
    (hαsmooth : ContDiffOn ℝ ∞ α (Set.Ioo 0 R))
    (hh : ∀ z : E, ‖z‖ = 1 →
      ‖h z‖ = 1 ∧ ‖hInv z‖ = 1 ∧ hInv (h z) = z ∧ h (hInv z) = z ∧
      ContDiffAt ℝ ∞ h z ∧ ContDiffAt ℝ ∞ hInv z)
    (hhLip : LipschitzOnWith Kh h (Metric.sphere (0 : E) 1))
    (hiLip : LipschitzOnWith Ki hInv (Metric.sphere (0 : E) 1)) :
    ∃ S : OpenPartialHomeomorph E E,
      S.source = Metric.ball 0 R ∧ S.target = Metric.ball 0 R ∧
      (∀ w, S w = α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)) ∧
      (∀ w, S.symm w = (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)) ∧
      (∀ w ∈ Metric.closedBall (0 : E) R,
        ‖S w‖ = ‖w‖ ∧ ‖S.symm w‖ = ‖w‖ ∧
        S.symm (S w) = w ∧ S (S.symm w) = w) ∧
      (∃ K J : ℝ≥0,
        LipschitzOnWith K (S : E → E) (Metric.closedBall 0 R) ∧
        LipschitzOnWith J (S.symm : E → E) (Metric.closedBall 0 R)) ∧
      ContDiffOn ℝ ∞ (S : E → E) (Metric.ball 0 R \ {0}) ∧
      ContDiffOn ℝ ∞ (S.symm : E → E) (Metric.ball 0 R \ {0}) ∧
      (∀ w ∈ Metric.ball (0 : E) R \ {0},
        Function.Bijective (fderiv ℝ (S : E → E) w) ∧
        Function.Bijective (fderiv ℝ (S.symm : E → E) w)) := by
  have hclosed := radialSuspension_closedBall hR.le hαnorm
    (fun z hz => ⟨(hh z hz).1, (hh z hz).2.1, (hh z hz).2.2.1, (hh z hz).2.2.2.1⟩)
  have hSmooth : ContDiffOn ℝ ∞
      (fun w : E => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)) (Metric.ball 0 R \ {0}) := by
    intro w hw
    exact (radial_suspension_contDiffAt hαsmooth
      (fun z hz => (hh z hz).2.2.2.2.1) hw.2 (by simpa only [Metric.mem_ball, dist_zero_right] using hw.1)).contDiffWithinAt
  have hiSmooth : ContDiffOn ℝ ∞
      (fun w : E => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)) (Metric.ball 0 R \ {0}) := by
    intro w hw
    exact (radial_suspension_inverse_contDiffAt hαnorm hαsmooth
      (fun z hz => (hh z hz).2.2.2.2.2) hw.2 (by simpa only [Metric.mem_ball, dist_zero_right] using hw.1)).contDiffWithinAt
  have hLip := radial_suspension_lipschitz hαnorm hαLip
    (fun z hz => (hh z hz).1) hhLip
  have hiLip' := radial_suspension_inv_lipschitz hαnorm hαLip
    (fun z hz => (hh z hz).2.1) hiLip
  let S : OpenPartialHomeomorph E E :=
    { toFun := fun w => α ‖w‖ • h ((‖w‖ : ℂ)⁻¹ • w)
      invFun := fun w => (‖w‖ : ℂ) • hInv ((α ‖w‖)⁻¹ • w)
      source := Metric.ball 0 R
      target := Metric.ball 0 R
      map_source' := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right,
          (hclosed w (Metric.ball_subset_closedBall hw)).1]
        simpa only [Metric.mem_ball, dist_zero_right] using hw
      map_target' := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right,
          (hclosed w (Metric.ball_subset_closedBall hw)).2.1]
        simpa only [Metric.mem_ball, dist_zero_right] using hw
      left_inv' := fun w hw => (hclosed w (Metric.ball_subset_closedBall hw)).2.2.1
      right_inv' := fun w hw => (hclosed w (Metric.ball_subset_closedBall hw)).2.2.2
      open_source := Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      continuousOn_toFun := hLip.continuousOn.mono Metric.ball_subset_closedBall
      continuousOn_invFun := hiLip'.continuousOn.mono Metric.ball_subset_closedBall }
  refine ⟨S, rfl, rfl, fun _ => rfl, fun _ => rfl, hclosed,
    ⟨L + 2 * Kh, 1 + Ki * (L + 1), hLip, hiLip'⟩,
    hSmooth, hiSmooth, ?_⟩
  exact radial_suspension_fderiv_bijective hclosed hSmooth hiSmooth

end DifferentialGeometry.Analysis.Complex
