module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
public import DifferentialGeometry.Analysis.PDE.Quasilinear.Linearization
public import DifferentialGeometry.Analysis.Calculus.Variation.ParametrizedFundamentalTheoremOfCalculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem linearizedEquation_of_quasilinear_equations
    {O : Set ℂ} {h₁ h₂ : ℂ → ℝ} (hO : IsOpen O)
    (hh₁ : ContDiffOn ℝ ∞ h₁ O) (hh₂ : ContDiffOn ℝ ∞ h₂ O)
    (P : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ)
    (A : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → Matrix (Fin 2) (Fin 2) ℝ)
    (hAffine : ∀ y q K₁ K₂, P y q K₁ - P y q K₂ =
      ∑ i : Fin 2, ∑ j : Fin 2, A y q i j *
        (K₁ (![1, Complex.I] i) (![1, Complex.I] j) -
         K₂ (![1, Complex.I] i) (![1, Complex.I] j)))
    {D : Set (ℂ × (ℝ × (ℂ →L[ℝ] ℝ)))} (hD : IsOpen D)
    (hR : ContDiffOn ℝ ∞ (fun t : ℂ × (ℝ × (ℂ →L[ℝ] ℝ)) =>
      P t.1 t.2 (fderiv ℝ (fderiv ℝ h₂) t.1)) D)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
      (y, (1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y)) ∈ D)
    {S : Set ℂ} (hSO : S ⊆ O)
    (hEq₁ : ∀ y ∈ S, P y (h₁ y, fderiv ℝ h₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0)
    (hEq₂ : ∀ y ∈ S, P y (h₂ y, fderiv ℝ h₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0) :
    let beta : ℂ → Fin 2 → ℝ := fun y i =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ
        (fun q : ℝ × (ℂ →L[ℝ] ℝ) => P y q (fderiv ℝ (fderiv ℝ h₂) y))
        ((1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y))
        (0, ![Complex.reCLM, Complex.imCLM] i)
    let c : ℂ → ℝ := fun y =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ
        (fun q : ℝ × (ℂ →L[ℝ] ℝ) => P y q (fderiv ℝ (fderiv ℝ h₂) y))
        ((1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y))
        (1, 0)
    (∀ i, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧ ContDiffOn ℝ ∞ c O ∧
      ∀ y ∈ S,
        (∑ i : Fin 2, ∑ j : Fin 2, A y (h₁ y, fderiv ℝ h₁ y) i j *
          fderiv ℝ (fderiv ℝ (h₁ - h₂)) y (![1, Complex.I] i) (![1, Complex.I] j)) +
        (∑ i : Fin 2, beta y i * fderiv ℝ (h₁ - h₂) y (![1, Complex.I] i)) +
        c y * (h₁ - h₂) y = 0 := by
  let w : ℂ → ℝ := fun y => h₁ y - h₂ y
  let J₁ : ℂ → DifferentialGeometry.Analysis.GraphJet := fun y => (h₁ y, fderiv ℝ h₁ y)
  let J₂ : ℂ → DifferentialGeometry.Analysis.GraphJet := fun y => (h₂ y, fderiv ℝ h₂ y)
  let J : ℂ → ℝ → DifferentialGeometry.Analysis.GraphJet := fun y t => (1 - t) • J₂ y + t • J₁ y
  let R : ℂ → DifferentialGeometry.Analysis.GraphJet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
  let beta : ℂ → Fin 2 → ℝ := fun y i =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, ![Complex.reCLM, Complex.imCLM] i)
  let c : ℂ → ℝ := fun y => ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
  have hJ₁ : ContDiffOn ℝ ∞ J₁ O :=
    hh₁.prodMk (hh₁.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hJ₂ : ContDiffOn ℝ ∞ J₂ O :=
    hh₂.prodMk (hh₂.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hbeta (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => beta y i) O :=
    graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (0, ![Complex.reCLM, Complex.imCLM] i)
  have hc : ContDiffOn ℝ ∞ c O :=
    graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (1, 0)
  refine ⟨hbeta, hc, ?_⟩
  intro y hyS
  have hy := hSO hyS
  have hDw (q : ℂ) (hq : q ∈ O) :
      fderiv ℝ w q = fderiv ℝ h₁ q - fderiv ℝ h₂ q :=
    fderiv_sub ((hh₁.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
      ((hh₂.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
  have hD2w : fderiv ℝ (fderiv ℝ w) y =
      fderiv ℝ (fderiv ℝ h₁) y - fderiv ℝ (fderiv ℝ h₂) y := by
    have hn : fderiv ℝ w =ᶠ[𝓝 y] fun q => fderiv ℝ h₁ q - fderiv ℝ h₂ q := by
      filter_upwards [hO.mem_nhds hy] with q hq using hDw q hq
    rw [hn.fderiv_eq]
    exact fderiv_sub
      (((hh₁.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hy)).differentiableAt
        (by simp))
      (((hh₂.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hy)).differentiableAt
        (by simp))
  have hdiff := graph_jet_difference_coefficients hD hR y (J₁ y) (J₂ y) (hsegment y hy)
  change R y (J₁ y) - R y (J₂ y) =
    (∑ i : Fin 2, beta y i * (fderiv ℝ h₁ y - fderiv ℝ h₂ y) (![1, Complex.I] i)) + c y * w y
      at hdiff
  rw [← hDw y hy] at hdiff
  have hsplitP : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) - R y (J₁ y) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j) := by
    rw [hD2w]
    exact hAffine y (J₁ y) _ _
  have hzero₁ : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0 := hEq₁ y hyS
  have hzero₂ : R y (J₂ y) = 0 := hEq₂ y hyS
  change
    (∑ i : Fin 2, ∑ j : Fin 2, A y (J₁ y) i j *
      fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j)) +
    (∑ i : Fin 2, beta y i * fderiv ℝ w y (![1, Complex.I] i)) + c y * w y = 0
  linarith

end DifferentialGeometry.Analysis
