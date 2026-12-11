module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Multilinear.Alternating


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def oneFormToCLM : (V [⋀^Fin 1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (ι := Fin 1) (0 : Fin 1)).symm

def toSkewBilinear : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) where
  toFun f :=
    (oneFormToCLM (V := V)).toContinuousLinearEquiv.toContinuousLinearMap.comp f.curryLeft
  map_add' := by
    intro f _
    ext v w
    simp [oneFormToCLM]
  map_smul' := by
    intro _ f
    ext v w
    simp [oneFormToCLM]

private theorem oneFormToCLM_apply (g : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    oneFormToCLM g v = g ![v] := by
  change (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm g v = g ![v]
  simp only [ContinuousAlternatingMap.ofSubsingleton, ContinuousMultilinearMap.ofSubsingleton,
    MultilinearMap.ofSubsingleton, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  change g.toMultilinearMap (fun _ => v) = g ![v]
  apply congrArg (fun m : Fin 1 → V => g.toMultilinearMap m)
  funext i
  fin_cases i
  rfl

@[simp] theorem toSkewBilinear_apply (f : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    toSkewBilinear f u v = f ![u, v] := by
  change oneFormToCLM (f.curryLeft u) v = f ![u, v]
  rw [oneFormToCLM_apply, ContinuousAlternatingMap.curryLeft_apply_apply]

theorem toSkewBilinear_skew (f : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    toSkewBilinear f u v = - toSkewBilinear f v u := by
  rw [toSkewBilinear_apply, toSkewBilinear_apply]
  have h := f.map_swap (v := ![u, v]) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by decide)
  have hcomp : (![u, v] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![v, u] := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp] at h
  exact neg_eq_iff_eq_neg.mp h.symm

theorem toSkewBilinear_injective :
    Function.Injective (toSkewBilinear (V := V)) := by
  intro _ _ h
  ext m
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hm]
  have h' := congrArg (fun (B : V →L[ℝ] V →L[ℝ] ℝ) => B (m 0) (m 1)) h
  simpa [toSkewBilinear_apply] using h'

def equivSkewBilinear :
    (V [⋀^Fin 2]→L[ℝ] ℝ) ≃ₗ[ℝ] LinearMap.range (toSkewBilinear (V := V)) :=
  LinearEquiv.ofInjective _ (toSkewBilinear_injective (V := V))


end DifferentialGeometry.Analysis.Multilinear.Alternating
