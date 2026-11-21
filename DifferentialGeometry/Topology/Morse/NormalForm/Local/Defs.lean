module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

open scoped Filter Interval Topology

namespace DifferentialGeometry.Topology.Morse

open Filter QuadraticForm
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def morseNormalFormWeights (morseIndex : ℕ) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i => if (i : ℕ) < morseIndex then -1 else 1

omit [FiniteDimensional ℝ E] in
noncomputable def morseTaylorBilin (g : E → ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ g) (t • x)

noncomputable def morseTaylorBilinAt (g : E → ℝ) (c x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  ∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ g) (c + t • (x - c))

section Completion

variable {n : ℕ}

abbrev MorseModel (n : ℕ) : Type :=
  Fin n → ℝ

def morseTail (x : MorseModel (n + 1)) : MorseModel n :=
  fun i => x i.succ

def morseHead (x : MorseModel (n + 1)) : ℝ :=
  x 0

def morseCons (h : ℝ) (t : MorseModel n) : MorseModel (n + 1) :=
  Fin.cons h t

def morseFirstBasisVector : MorseModel (n + 1) :=
  Fin.cons (1 : ℝ) 0

def morseZeroTail : MorseModel (n + 1) :=
  Fin.cons (0 : ℝ) 0

theorem morseCons_add (h₁ h₂ : ℝ) (t₁ t₂ : MorseModel n) :
    morseCons (h₁ + h₂) (t₁ + t₂) = morseCons h₁ t₁ + morseCons h₂ t₂ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_zero_add (t₁ t₂ : MorseModel n) :
    morseCons (0 : ℝ) (t₁ + t₂) = morseCons (0 : ℝ) t₁ + morseCons (0 : ℝ) t₂ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_zero_smul (c : ℝ) (t : MorseModel n) :
    morseCons (0 : ℝ) (c • t) = c • morseCons (0 : ℝ) t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_smul (c : ℝ) (h : ℝ) (t : MorseModel n) :
    morseCons (c * h) (c • t) = c • morseCons h t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

noncomputable def morseConsLinear : (ℝ × MorseModel n) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := fun p => morseCons p.1 p.2
    map_add' := by
      intro p q
      exact morseCons_add p.1 q.1 p.2 q.2
    map_smul' := by
      intro c p
      simp [morseCons_smul] }

noncomputable def morsePivot (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : ℝ :=
  a x morseFirstBasisVector morseFirstBasisVector

noncomputable def morseComplete (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : ℝ :=
  morseHead x + a x morseFirstBasisVector (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x

noncomputable def morseCompletionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : MorseModel (n + 1) :=
  morseCons (Real.sqrt |morsePivot a x| * morseComplete a x) (morseTail x)

noncomputable def morseReducedInner
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) (v : MorseModel n) : MorseModel n →ₗ[ℝ] ℝ :=
  { toFun := fun w =>
      a x (morseCons (0 : ℝ) v) (morseCons (0 : ℝ) w) -
        a x (morseCons (0 : ℝ) v) morseFirstBasisVector *
          a x morseFirstBasisVector (morseCons (0 : ℝ) w) / morsePivot a x
    map_add' := by
      intro w₁ w₂
      simp [map_add]
      ring
    map_smul' := by
      intro c w
      simp [map_smul]
      ring }

noncomputable def morseReducedFamily
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : LinearMap.BilinForm ℝ (MorseModel n) :=
  { toFun := fun v => morseReducedInner a x v
    map_add' := by
      intro v₁ v₂
      apply LinearMap.ext
      intro w
      rw [LinearMap.add_apply]
      simp [morseReducedInner, map_add]
      ring
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro w
      simp [morseReducedInner, map_smul]
      ring }

theorem morseHead_add (v w : MorseModel (n + 1)) :
    morseHead (v + w) = morseHead v + morseHead w := by
  simp [morseHead]

theorem morseTail_add (v w : MorseModel (n + 1)) :
    morseTail (v + w) = morseTail v + morseTail w := by
  funext i
  rfl

theorem morseHead_smul (c : ℝ) (v : MorseModel (n + 1)) :
    morseHead (c • v) = c * morseHead v := by
  simp [morseHead]

theorem morseTail_smul (c : ℝ) (v : MorseModel (n + 1)) :
    morseTail (c • v) = c • morseTail v := by
  funext i
  rfl

noncomputable def morseCompletionDerivMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (v : MorseModel (n + 1)) : MorseModel (n + 1) :=
  morseCons (Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0)) (morseTail v)

noncomputable def morseCompletionDeriv
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := morseCompletionDerivMap a d'
    map_add' := by
      intro v w
      dsimp [morseCompletionDerivMap]
      rw [morseHead_add, morseTail_add, map_add]
      have hhead :
          Real.sqrt |morsePivot a 0| * (morseHead v + morseHead w + (d' v + d' w) / morsePivot a 0) =
            Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0) +
              Real.sqrt |morsePivot a 0| * (morseHead w + d' w / morsePivot a 0) := by
        rw [add_div]
        ring
      rw [hhead]
      rw [morseCons_add]
    map_smul' := by
      intro c v
      dsimp [morseCompletionDerivMap]
      rw [morseHead_smul, morseTail_smul, map_smul]
      have hhead : Real.sqrt |morsePivot a 0| * (c * morseHead v + (c • d' v) / morsePivot a 0) =
          c * (Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0)) := by
        rw [smul_eq_mul]
        ring
      rw [hhead]
      funext i
      cases i using Fin.cases with
      | zero => simp [morseCons]
      | succ j => simp [morseCons]
      }

noncomputable def morseHeadProj : MorseModel (n + 1) →L[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin (n + 1))).toContinuousLinearMap

noncomputable def morseSqrtDeriv (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →L[ℝ] ℝ :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight (1 / (2 * Real.sqrt |morsePivot a 0|))).comp
    (((1 : ℝ →L[ℝ] ℝ).smulRight (SignType.sign (morsePivot a 0) : ℝ)).comp p')

noncomputable def morseCompleteDeriv
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →L[ℝ] ℝ :=
  morseHeadProj + (morsePivot a 0)⁻¹ • d'

noncomputable def morseConsLinearCLM : (ℝ × MorseModel n) →L[ℝ] MorseModel (n + 1) :=
  morseConsLinear.toContinuousLinearMap

noncomputable def morseTailProj : MorseModel (n + 1) →L[ℝ] MorseModel n :=
  ({ toFun := fun v => morseTail v
     map_add' := by intro v w; exact morseTail_add v w
     map_smul' := by intro c v; exact morseTail_smul c v } :
      MorseModel (n + 1) →ₗ[ℝ] MorseModel n).toContinuousLinearMap

noncomputable def morsePartial (f : MorseModel (n + 1) → ℝ) : MorseModel (n + 1) → ℝ :=
  fun x => fderiv ℝ f x morseFirstBasisVector

noncomputable def morsePartialMap (f : MorseModel (n + 1) → ℝ) : MorseModel (n + 1) → MorseModel (n + 1) :=
  fun x => morseCons (morsePartial f x) (morseTail x)

noncomputable def morsePartialDeriv (p' : MorseModel (n + 1) →L[ℝ] ℝ) :
    MorseModel (n + 1) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := fun v => morseCons (p' v) (morseTail v)
    map_add' := by
      intro v w
      rw [morseTail_add, map_add, morseCons_add]
    map_smul' := by
      intro c v
      rw [morseTail_smul, map_smul, smul_eq_mul]
      rw [morseCons_smul]
      rfl }

noncomputable def morseCriticalSection (φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)))
    (x' : MorseModel n) : ℝ :=
  morseHead (φ.symm (morseCons (0 : ℝ) x'))

end Completion

noncomputable def morseTaylorBilinDeriv (g : E → ℝ) (x : E) :
    E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  ∫ t in (0 : ℝ)..1, (1 - t) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (t • x)).comp
    (t • (1 : E →L[ℝ] E)))

noncomputable def morseSegmentPath (p : E × E) (t : ℝ) : E :=
  p.1 + t • (p.2 - p.1)

noncomputable def morseSegmentDeriv (t : ℝ) : (E × E) →L[ℝ] E :=
  (1 - t) • ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E

noncomputable def morseTaylorBilinAtDeriv (g : E → ℝ) (c x : E) :
    (E × E) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  ∫ t in (0 : ℝ)..1, (1 - t) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ g))
    (c + t • (x - c))).comp (morseSegmentDeriv t))

end DifferentialGeometry.Topology.Morse
