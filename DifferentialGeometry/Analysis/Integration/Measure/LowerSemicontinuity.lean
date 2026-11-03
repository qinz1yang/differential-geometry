module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

theorem lintegral_le_liminf_of_tendsto_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} {g : ℕ → α → ℝ≥0∞}
    (hg : ∀ n, AEMeasurable (g n) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    ∫⁻ x, f x ∂μ ≤ liminf (fun n => ∫⁻ x, g n x ∂μ) atTop := by
  have hlim : ∀ᵐ x ∂μ, liminf (fun n => g n x) atTop = f x :=
    h.mono fun _ hx => hx.liminf_eq
  calc
    ∫⁻ x, f x ∂μ = ∫⁻ x, liminf (fun n => g n x) atTop ∂μ :=
      (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun n => ∫⁻ x, g n x ∂μ) atTop :=
      lintegral_liminf_le' hg

theorem integral_le_liminf_of_tendsto_ae_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {g : ℕ → α → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hg : ∀ n, Integrable (g n) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : ∀ n, 0 ≤ᵐ[μ] g n)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hbdd : ∃ B : ℝ, ∀ᶠ n in atTop, ∫ x, g n x ∂μ ≤ B) :
    ∫ x, f x ∂μ ≤ liminf (fun n => ∫ x, g n x ∂μ) atTop := by
  let L : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ
  have hL_eq : ∀ n, (L n).toReal = ∫ x, g n x ∂μ := fun n =>
    (integral_eq_lintegral_of_nonneg_ae (hg0 n) (hg n).aestronglyMeasurable).symm
  have hL_lt_top : ∀ n, L n < ⊤ := fun n =>
    (hasFiniteIntegral_iff_ofReal (hg0 n)).mp (hg n).hasFiniteIntegral
  obtain ⟨B, hB⟩ := hbdd
  let C : ℝ := max B 0
  have hL_bound : ∀ᶠ n in atTop, L n ≤ ENNReal.ofReal C := by
    filter_upwards [hB] with n hB
    rw [← ENNReal.ofReal_toReal (ne_of_lt (hL_lt_top n))]
    apply ENNReal.ofReal_le_ofReal
    rw [hL_eq n]
    exact hB.trans (le_max_left B 0)
  have hbdd_under : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) L :=
    ⟨0, Eventually.of_forall fun _ => bot_le⟩
  have hlim_le : liminf (fun n => L n) atTop ≤ ENNReal.ofReal C := by
    refine liminf_le_of_le hbdd_under ?_
    intro b hb
    obtain ⟨n, hn, hC⟩ := (hb.and hL_bound).exists
    exact hn.trans hC
  have hfatou : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ liminf (fun n => L n) atTop := by
    refine lintegral_le_liminf_of_tendsto_ae (f := fun x => ENNReal.ofReal (f x)) ?_ ?_
    · intro n
      exact (hg n).aemeasurable.ennreal_ofReal
    · filter_upwards [h] with x hx
      exact (ENNReal.continuous_ofReal.tendsto (f x)).comp hx
  have hreal_liminf : liminf (fun n => ∫ x, g n x ∂μ) atTop =
      (liminf (fun n => L n) atTop).toReal := by
    have htoReal := ENNReal.liminf_toReal_eq (u := L) (f := atTop)
      (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top hL_bound
    simpa only [hL_eq] using htoReal
  calc
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hf0 hfm
    _ ≤ (liminf (fun n => L n) atTop).toReal := by
      refine ENNReal.toReal_mono ?_ hfatou
      exact ne_of_lt (hlim_le.trans_lt ENNReal.ofReal_lt_top)
    _ = liminf (fun n => ∫ x, g n x ∂μ) atTop := hreal_liminf.symm

end DifferentialGeometry.Analysis
