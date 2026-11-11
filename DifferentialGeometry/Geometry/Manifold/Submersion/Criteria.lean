module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem surjective_mfderiv_fst_of_apply {v : M → ℝ × ℝ} {x : M}
    {A : TangentSpace I x →L[ℝ] ℝ × ℝ} (hv : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) v x A)
    (X : TangentSpace I x) (hX : (A X).1 ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun z => (v z).1) x) := by
  have hP : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => p.1) (v x)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) := hasFDerivAt_fst.hasMFDerivAt
  have hd : mfderiv I 𝓘(ℝ, ℝ) (fun z => (v z).1) x = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A :=
    (hP.comp x hv).mfderiv
  rw [hd]
  intro y
  change ℝ at y
  refine ⟨(y / (A X).1) • X, ?_⟩
  change ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A : TangentSpace I x →L[ℝ] ℝ)
    ((y / (A X).1) • X) = y
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  change y / (A X).1 * (A X).1 = y
  field_simp

theorem surjective_mfderiv_fst_sub_snd_of_apply {v : M → ℝ × ℝ} {x : M} {e : ℝ}
    {A : TangentSpace I x →L[ℝ] ℝ × ℝ} (hv : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) v x A)
    (X₁ X₂ : TangentSpace I x) (hdet : (A X₁).1 * (A X₂).2 - (A X₂).1 * (A X₁).2 ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => ((v z).1, e - (v z).2)) x) := by
  set B : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hB
  have hP : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, e - p.2)) (v x) B :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub e)).hasMFDerivAt
  have hd : mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun z => ((v z).1, e - (v z).2)) x = B.comp A :=
    (hP.comp x hv).mfderiv
  rw [hd]
  set a11 := (A X₁).1
  set a12 := (A X₂).1
  set a21 := (A X₁).2
  set a22 := (A X₂).2
  have hLX : ∀ α β : ℝ, B.comp A (α • X₁ + β • X₂) =
      (α * a11 + β * a12, -(α * a21 + β * a22)) := by
    intro α β
    apply Prod.ext
    · simp [hB, a11, a12]
    · simp [hB, a21, a22]
  intro w
  change ℝ × ℝ at w
  set D := a11 * a22 - a12 * a21 with hD
  refine ⟨((w.1 * a22 + a12 * w.2) / D) • X₁ + ((-(a11 * w.2) - a21 * w.1) / D) • X₂, ?_⟩
  refine (hLX _ _).trans ?_
  apply Prod.ext
  · change (w.1 * a22 + a12 * w.2) / D * a11 + (-(a11 * w.2) - a21 * w.1) / D * a12 = w.1
    field_simp
    ring
  · change -((w.1 * a22 + a12 * w.2) / D * a21 + (-(a11 * w.2) - a21 * w.1) / D * a22) = w.2
    field_simp
    ring

end DifferentialGeometry.Geometry.Manifold
