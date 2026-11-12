module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_comp_ne_zero_of_deriv_ne_zero {f : M → ℝ} {φ : ℝ → ℝ} {p : M} {c : ℝ}
    (hφ : HasDerivAt φ c (f p)) (hc : c ≠ 0)
    (hf : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (φ ∘ f) p ≠ 0 := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f p := by
    by_contra h
    exact hf (mfderiv_zero_of_not_mdifferentiableAt h)
  let L : TangentSpace I p →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p
  have hL : HasMFDerivAt I 𝓘(ℝ, ℝ) f p L := hfd.hasMFDerivAt
  have hφL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (f p)
      (ContinuousLinearMap.toSpanSingleton ℝ c) := hφ.hasFDerivAt.hasMFDerivAt
  have hcomp := hφL.comp p hL
  intro hzero
  rw [hcomp.mfderiv] at hzero
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I p, mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext h)
  have hvL : L v ≠ 0 := by
    change mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0
    exact hv
  have happ : ((ContinuousLinearMap.toSpanSingleton ℝ c).comp L) v = 0 :=
    congrArg (fun M : TangentSpace I p →L[ℝ] ℝ => M v) hzero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at happ
  exact (smul_ne_zero hvL hc) happ

end DifferentialGeometry

namespace DifferentialGeometry.Analysis

section Rank

variable {EM HM M EF HF F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] {k : ℕ}

theorem mfderiv_ne_zero_of_comp_fst {φ : EuclideanSpace ℝ (Fin k) × F → M} {G : M → ℝ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x₀ : EuclideanSpace ℝ (Fin k) × F}
    (hφ : MDifferentiableAt ((𝓡 k).prod IF) IM φ x₀)
    (hG : MDifferentiableAt IM 𝓘(ℝ, ℝ) G (φ x₀)) (hcomp : ∀ x, G (φ x) = h x.1)
    (hh : DifferentiableAt ℝ h x₀.1) (hh0 : fderiv ℝ h x₀.1 ≠ 0) :
    mfderiv IM 𝓘(ℝ, ℝ) G (φ x₀) ≠ 0 := by
  intro hG0
  have hd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 := hh.mdifferentiableAt
  have e1 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (G ∘ φ) x₀ =
      (mfderiv IM 𝓘(ℝ, ℝ) G (φ x₀)).comp (mfderiv ((𝓡 k).prod IF) IM φ x₀) :=
    mfderiv_comp x₀ hG hφ
  have e2 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (h ∘ Prod.fst) x₀ =
      (mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1).comp (mfderiv ((𝓡 k).prod IF) (𝓡 k) Prod.fst x₀) :=
    mfderiv_comp x₀ hd mdifferentiableAt_fst
  have e3 : G ∘ φ = h ∘ Prod.fst := funext hcomp
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ h x₀.1 v ≠ 0 := by
    by_contra hcon
    exact hh0 (ContinuousLinearMap.ext fun v => not_not.mp fun hv => hcon ⟨v, hv⟩)
  have hfst : mfderiv ((𝓡 k).prod IF) (𝓡 k) Prod.fst x₀ =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) EF := mfderiv_fst
  have hmh : mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 = fderiv ℝ h x₀.1 := mfderiv_eq_fderiv
  have h2 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (h ∘ Prod.fst) x₀
      ((v, (0 : EF)) : EuclideanSpace ℝ (Fin k) × EF) = fderiv ℝ h x₀.1 v := by
    rw [e2, hfst, hmh]
    rfl
  have h1 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (G ∘ φ) x₀
      ((v, (0 : EF)) : EuclideanSpace ℝ (Fin k) × EF) = 0 := by
    rw [e1, hG0]
    rfl
  rw [e3] at h1
  exact hv (h2.symm.trans h1)

end Rank

end DifferentialGeometry.Analysis
