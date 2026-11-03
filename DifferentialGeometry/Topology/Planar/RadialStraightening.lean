module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Complex.RadialSuspension

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Topology.Planar

private theorem radial_straightening_axis_of_suspension
    {α : ℝ → ℂ} {R : ℝ} {ζ : ℂ} {h S : ℂ → ℂ}
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hS : ∀ w, S w = α ‖w‖ * h (w / (‖w‖ : ℂ)))
    (hh1 : h 1 = 1) (hhneg : h (-1) = ζ) :
    ∀ r ∈ Set.Icc 0 R, S (r : ℂ) = α r ∧ S (-(r : ℂ)) = ζ * α r := by
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    have hαzero : α 0 = 0 := norm_eq_zero.mp (hαnorm 0 hr)
    simp [hS, hαzero]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  have hdiv : (-(r : ℂ)) / (r : ℂ) = -1 := by
    rw [neg_div, div_self hrne]
  constructor
  · rw [hS, hnorm, div_self hrne, hh1, mul_one]
  · rw [hS, norm_neg, hnorm, hdiv, hhneg, mul_comm]

theorem exists_radial_straightening
    {α : ℝ → ℂ} {R : ℝ} {ζ : ℂ} {h hInv : ℂ → ℂ}
    {L Kh Ki : ℝ≥0}
    (hR : 0 < R)
    (hαnorm : ∀ r ∈ Set.Icc 0 R, ‖α r‖ = r)
    (hαLip : LipschitzOnWith L α (Set.Icc 0 R))
    (hαsmooth : ContDiffOn ℝ ∞ α (Set.Ioo 0 R))
    (hh1 : h 1 = 1) (hhneg : h (-1) = ζ)
    (hh : ∀ z : ℂ, ‖z‖ = 1 →
      ‖h z‖ = 1 ∧ ‖hInv z‖ = 1 ∧ hInv (h z) = z ∧ h (hInv z) = z ∧
      ContDiffAt ℝ ∞ h z ∧ ContDiffAt ℝ ∞ hInv z)
    (hhLip : LipschitzOnWith Kh h (Metric.sphere (0 : ℂ) 1))
    (hiLip : LipschitzOnWith Ki hInv (Metric.sphere (0 : ℂ) 1)) :
    ∃ S : OpenPartialHomeomorph ℂ ℂ,
      S.source = Metric.ball 0 R ∧ S.target = Metric.ball 0 R ∧
      (∀ w, S w = α ‖w‖ * h (w / (‖w‖ : ℂ))) ∧
      (∀ w, S.symm w = (‖w‖ : ℂ) * hInv (w / α ‖w‖)) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) R,
        ‖S w‖ = ‖w‖ ∧ ‖S.symm w‖ = ‖w‖ ∧
        S.symm (S w) = w ∧ S (S.symm w) = w) ∧
      (∃ K J : ℝ≥0,
        LipschitzOnWith K (S : ℂ → ℂ) (Metric.closedBall 0 R) ∧
        LipschitzOnWith J (S.symm : ℂ → ℂ) (Metric.closedBall 0 R)) ∧
      ContDiffOn ℝ ∞ (S : ℂ → ℂ) (Metric.ball 0 R \ {0}) ∧
      ContDiffOn ℝ ∞ (S.symm : ℂ → ℂ) (Metric.ball 0 R \ {0}) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R \ {0},
        Function.Bijective (fderiv ℝ (S : ℂ → ℂ) w) ∧
        Function.Bijective (fderiv ℝ (S.symm : ℂ → ℂ) w)) ∧
      (∀ r ∈ Set.Icc 0 R, S (r : ℂ) = α r ∧ S (-(r : ℂ)) = ζ * α r) := by
  obtain ⟨S, hsource, htarget, happly, hsymm, hclosed, hLipschitz,
    hSmooth, hiSmooth, hbij⟩ :=
    DifferentialGeometry.Analysis.Complex.exists_openPartialHomeomorph_radialSuspension
      (E := ℂ) hR hαnorm hαLip hαsmooth hh hhLip hiLip
  have hformula : ∀ w, S w = α ‖w‖ * h (w / (‖w‖ : ℂ)) := by
    intro w
    rw [happly w]
    simp only [smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm ((‖w‖ : ℂ)⁻¹) w]
  have hsymmFormula : ∀ w, S.symm w = (‖w‖ : ℂ) * hInv (w / α ‖w‖) := by
    intro w
    rw [hsymm w]
    simp only [smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm ((α ‖w‖)⁻¹) w]
  refine ⟨S, hsource, htarget, hformula, hsymmFormula, hclosed, hLipschitz, ?_, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using hSmooth
  · simpa only [smul_eq_mul] using hiSmooth
  · simpa only [smul_eq_mul] using hbij
  · exact radial_straightening_axis_of_suspension hαnorm hformula hh1 hhneg

end DifferentialGeometry.Topology.Planar
