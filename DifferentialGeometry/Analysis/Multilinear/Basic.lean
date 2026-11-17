module

public import DifferentialGeometry.Analysis.Calculus.Derivative.TrilinearBasis
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.TensorField.OutputLowering

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem triple_apply_eq_sum_basis {ι : Type*} [Fintype ι] {x : M}
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (b : Module.Basis ι Real (TangentSpace I x)) (X Y Z : TangentSpace I x) :
    ((A X) Y) Z =
      ∑ i, ∑ j, ∑ k, (b.repr X i * b.repr Y j * b.repr Z k) • ((A (b i)) (b j)) (b k) := by
  classical
  have hX : (∑ i, b.repr X i • b i) = X := b.sum_repr X
  have hY : (∑ j, b.repr Y j • b j) = Y := b.sum_repr Y
  have hZ : (∑ k, b.repr Z k • b k) = Z := b.sum_repr Z
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : AddMonoidHomClass (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (TangentSpace I x) (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    (SemilinearMapClass.distribMulActionSemiHomClass
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)).toAddMonoidHomClass
  have step1 : ((A X) Y) Z = ∑ i, b.repr X i • (((A (b i)) Y) Z) := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step2 : ∀ i : ι, ((A (b i)) Y) Z = ∑ j, b.repr Y j • (((A (b i)) (b j)) Z) := by
    intro i
    conv_lhs => rw [← hY]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step3 : ∀ i j : ι, ((A (b i)) (b j)) Z =
      ∑ k, b.repr Z k • (((A (b i)) (b j)) (b k)) := by
    intro i j
    conv_lhs => rw [← hZ]
    simp only [map_sum, map_smul]
  rw [step1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step2 i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [step3 i j, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem hasDerivAt_triple_apply_of_basis {Idx : Type*} [Finite Idx] {x : M}
    (F : Real -> (TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x))
    (b : Module.Basis Idx Real (TangentSpace I x))
    (Sdot : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    {t : Real}
    (hbasis : ∀ i j k : Idx,
      HasDerivAt (fun r : Real => ((F r (b i)) (b j)) (b k)) (((Sdot (b i)) (b j)) (b k)) t)
    (X Y Z : TangentSpace I x) :
    HasDerivAt (fun r : Real => ((F r X) Y) Z) (((Sdot X) Y) Z) t := by
  exact hasDerivAt_of_hasDerivAt_basis
    (V := TangentSpace I x) (F := F) (Sdot := Sdot) (b := b) (t := t) hbasis X Y Z

section LowerTri

variable {x : M}

omit [FiniteDimensional ℝ E] in
private theorem lowerTri02_add_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (u₁ u₂ Z : TangentSpace I x) :
    q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z) =
      q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
        q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by
  classical
  set m : Fin 2 → TangentSpace I x := fun a => if a = 0 then u₁ else Z with hm
  have hupd : ∀ u : TangentSpace I x,
      Function.update m 0 u = (fun a : Fin 2 => if a = 0 then u else Z) := by
    intro u
    funext a
    fin_cases a <;> simp [hm]
  calc
    q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z) =
        q (Function.update m 0 (u₁ + u₂)) := by rw [hupd]
    _ = q (Function.update m 0 u₁) + q (Function.update m 0 u₂) :=
      q.map_update_add m 0 u₁ u₂
    _ = q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
        q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by rw [hupd, hupd]

omit [FiniteDimensional ℝ E] in
private theorem lowerTri02_sub_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (u₁ u₂ Z : TangentSpace I x) :
    q (fun a : Fin 2 => if a = 0 then u₁ - u₂ else Z) =
      q (fun a : Fin 2 => if a = 0 then u₁ else Z) -
        q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by
  have h := lowerTri02_add_left (I := I) q (u₁ - u₂) u₂ Z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem lowerTri_sub
    (q₁ q₂ : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A₁ A₂ : TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x →L[Real] TangentSpace I x) :
    lowerTri (I := I) q₁ A₁ - lowerTri (I := I) q₂ A₂ =
      lowerTri (I := I) (q₁ - q₂) A₁ + lowerTri (I := I) q₂ (A₁ - A₂) := by
  refine tensor0SSpace_ext (𝕜 := Real) 4 x fun v => ?_
  change Tensor0SSpace.eval (lowerTri (I := I) q₁ A₁ - lowerTri (I := I) q₂ A₂) v =
    Tensor0SSpace.eval
      (lowerTri (I := I) (q₁ - q₂) A₁ + lowerTri (I := I) q₂ (A₁ - A₂)) v
  rw [Tensor0SSpace.eval_sub, Tensor0SSpace.eval_add,
    lowerTri_apply, lowerTri_apply, lowerTri_apply, lowerTri_apply,
    Tensor0SSpace.eval_sub]
  have hA :
      (((A₁ - A₂) (v 0)) (v 1)) (v 2) =
        ((A₁ (v 0)) (v 1)) (v 2) - ((A₂ (v 0)) (v 1)) (v 2) := rfl
  rw [hA]
  have hsub := lowerTri02_sub_left (I := I) q₂
    (((A₁ (v 0)) (v 1)) (v 2)) (((A₂ (v 0)) (v 1)) (v 2)) (v 3)
  change Tensor0SSpace.eval q₂
      (fun a : Fin 2 => if a = 0 then
        ((A₁ (v 0)) (v 1)) (v 2) - ((A₂ (v 0)) (v 1)) (v 2) else v 3) =
    Tensor0SSpace.eval q₂
        (fun a : Fin 2 => if a = 0 then ((A₁ (v 0)) (v 1)) (v 2) else v 3) -
      Tensor0SSpace.eval q₂
        (fun a : Fin 2 => if a = 0 then ((A₂ (v 0)) (v 1)) (v 2) else v 3) at hsub
  rw [hsub]
  ring

end LowerTri

end DifferentialGeometry.Analysis
