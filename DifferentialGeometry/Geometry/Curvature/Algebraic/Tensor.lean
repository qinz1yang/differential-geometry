module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.TensorField.Functoriality.Pullback

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

section

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W]

noncomputable def algebraicCurvatureSubmodule (V : Type*)
    [NormedAddCommGroup V] [NormedSpace Real V] :
    Submodule Real (V [×4]→L[Real] Real) where
  carrier := {A | IsAlgCurvForm (fun a b c d => A ![a, b, c, d])}
  zero_mem' := by
    simpa using IsAlgCurvForm.zero (V := V)
  add_mem' := by
    intro A B hA hB
    simpa using hA.add hB
  smul_mem' := by
    intro c A hA
    simpa [smul_eq_mul] using hA.smul c

@[simp]
theorem mem_algebraicCurvatureSubmodule {A : V [×4]→L[Real] Real} :
    A ∈ algebraicCurvatureSubmodule V ↔
      IsAlgCurvForm (fun a b c d => A ![a, b, c, d]) :=
  Iff.rfl

noncomputable def pullbackCurvatureForm (e : V ≃L[Real] W) :
    (W [×4]→L[Real] Real) ≃L[Real] (V [×4]→L[Real] Real) :=
  ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Real (fun _ : Fin 4 => e)

@[simp]
theorem pullbackCurvatureForm_apply (e : V ≃L[Real] W)
    (A : W [×4]→L[Real] Real) (v : Fin 4 → V) :
    pullbackCurvatureForm e A v = A (fun i => e (v i)) :=
  rfl

theorem pullbackCurvatureForm_mem_algebraicCurvatureSubmodule_iff
    (e : V ≃L[Real] W) (A : W [×4]→L[Real] Real) :
    pullbackCurvatureForm e A ∈ algebraicCurvatureSubmodule V ↔
      A ∈ algebraicCurvatureSubmodule W := by
  rw [mem_algebraicCurvatureSubmodule, mem_algebraicCurvatureSubmodule]
  constructor
  · intro h
    have h' := IsAlgCurvForm.compContinuousLinearMap h (e.symm : W →L[Real] V)
    simpa [pullbackCurvatureForm] using h'
  · intro h
    exact IsAlgCurvForm.compContinuousLinearMap h (e : V →L[Real] W)

theorem algebraicCurvatureSubmodule_map_pullback (e : V ≃L[Real] W) :
    (algebraicCurvatureSubmodule W).map (pullbackCurvatureForm e).toLinearMap =
      algebraicCurvatureSubmodule V := by
  apply Submodule.ext
  intro A
  rw [Submodule.mem_map_equiv]
  exact pullbackCurvatureForm_mem_algebraicCurvatureSubmodule_iff e.symm A

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem tensor04StandardAt_add_left {x : M}
    (A : Tensor04At (I := I) (M := M) x)
    (x₁ x₂ y z w : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A (x₁ + x₂) y z w =
      tensor04StandardAt (I := I) (M := M) A x₁ y z w +
        tensor04StandardAt (I := I) (M := M) A x₂ y z w := by
  have h := A.map_update_add (vec4 (I := I) 0 y z w) (0 : Fin 4) x₁ x₂
  have hupdate (v : TangentSpace I x) :
      Function.update (vec4 (I := I) 0 y z w) (0 : Fin 4) v =
        vec4 (I := I) v y z w := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hupdate (x₁ + x₂), hupdate x₁, hupdate x₂] at h
  exact h

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem tensor04StandardAt_smul_left {x : M}
    (A : Tensor04At (I := I) (M := M) x)
    (a : Real) (v y z w : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A (a • v) y z w =
      a * tensor04StandardAt (I := I) (M := M) A v y z w := by
  have h := A.map_update_smul (vec4 (I := I) 0 y z w) (0 : Fin 4) a v
  have hupdate (u : TangentSpace I x) :
      Function.update (vec4 (I := I) 0 y z w) (0 : Fin 4) u =
        vec4 (I := I) u y z w := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hupdate (a • v), hupdate v] at h
  change A (vec4 (I := I) (a • v) y z w) =
    a * A (vec4 (I := I) v y z w)
  exact h

noncomputable def algebraicCurvatureTensorSubmodule (x : M) :
    Submodule Real (Tensor04At (I := I) (M := M) x) where
  carrier := {A | IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) A)}
  zero_mem' := by
    change IsAlgCurvForm (fun _ _ _ _ : TangentSpace I x => 0)
    exact IsAlgCurvForm.zero
  add_mem' := by
    intro A B hA hB
    change IsAlgCurvForm (fun x y z w =>
      tensor04StandardAt A x y z w + tensor04StandardAt B x y z w)
    exact hA.add hB
  smul_mem' := by
    intro c A hA
    change IsAlgCurvForm (fun x y z w => c * tensor04StandardAt A x y z w)
    exact hA.smul c

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
@[simp]
theorem mem_algebraicCurvatureTensorSubmodule {x : M}
    {A : Tensor04At (I := I) (M := M) x} :
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) A) :=
  Iff.rfl

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem mem_algebraicCurvatureTensorSubmodule_iff_algebraicCurvatureSubmodule
    {x : M} (A : Tensor04At (I := I) (M := M) x) :
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      A ∈ algebraicCurvatureSubmodule (V := TangentSpace I x) := by
  rw [mem_algebraicCurvatureTensorSubmodule]
  change IsAlgCurvForm (fun a b c d =>
      tensor04StandardAt (I := I) (M := M) A a b c d) ↔
    IsAlgCurvForm (fun a b c d => A ![a, b, c, d])
  have h : (fun a b c d => tensor04StandardAt (I := I) (M := M) A a b c d) =
      (fun a b c d => A ![a, b, c, d]) := by
    funext a b c d
    rw [tensor04StandardAt_apply]
    congr 1
    funext i
    fin_cases i <;> simp [vec4]
  rw [h]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem mem_algebraicCurvatureTensorSubmodule_iff_symmetries {x : M}
    {A : Tensor04At (I := I) (M := M) x} :
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W =
          -tensor04StandardAt (I := I) (M := M) A Y X Z W) ∧
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W =
          -tensor04StandardAt (I := I) (M := M) A X Y W Z) ∧
      (∀ X Y Z W : TangentSpace I x,
        tensor04StandardAt (I := I) (M := M) A X Y Z W +
          tensor04StandardAt (I := I) (M := M) A Y Z X W +
          tensor04StandardAt (I := I) (M := M) A Z X Y W = 0) := by
  constructor
  · intro hA
    have hForm := mem_algebraicCurvatureTensorSubmodule.mp hA
    exact ⟨hForm.anti_first, hForm.anti_last, hForm.bianchi⟩
  · rintro ⟨hFirst, hLast, hBianchi⟩
    apply mem_algebraicCurvatureTensorSubmodule.mpr
    exact
      { add_left := tensor04StandardAt_add_left (I := I) (M := M) A
        smul_left := tensor04StandardAt_smul_left (I := I) (M := M) A
        anti_first := hFirst
        anti_last := hLast
        bianchi := hBianchi }

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem tensor04StandardAt_compContinuousLinearMap
    {x : M} (A : Tensor04At (I := I) (M := M) x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M)
        (A.compContinuousLinearMap (fun _ : Fin 4 => L)) X Y Z W =
      tensor04StandardAt (I := I) (M := M) A (L X) (L Y) (L Z) (L W) := by
  change (A : ContinuousMultilinearMap Real (fun _ : Fin 4 => TangentSpace I x) Real)
      (fun i : Fin 4 => L (vec4 X Y Z W i)) =
    (A : ContinuousMultilinearMap Real (fun _ : Fin 4 => TangentSpace I x) Real)
      (vec4 (L X) (L Y) (L Z) (L W))
  congr 1
  funext i
  fin_cases i <;> simp [vec4]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule
    {x : M} (L : TangentSpace I x →L[Real] TangentSpace I x)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => L) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  have hA : IsAlgCurvForm
      (tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)) :=
    mem_algebraicCurvatureTensorSubmodule.mp A.2
  change IsAlgCurvForm (fun X Y Z W =>
    tensor04StandardAt (I := I) (M := M)
      ((A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => L)) X Y Z W)
  simp_rw [tensor04StandardAt_compContinuousLinearMap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y Z W
    rw [map_add]
    exact hA.add_left _ _ _ _ _
  · intro a X Y Z W
    rw [map_smul]
    exact hA.smul_left _ _ _ _ _
  · exact fun X Y Z W => hA.anti_first _ _ _ _
  · exact fun X Y Z W => hA.anti_last _ _ _ _
  · exact fun X Y Z W => hA.bianchi _ _ _ _

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule
    {x : M} {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) A X Y Z W =
      tensor04StandardAt (I := I) (M := M) A Z W X Y :=
  (mem_algebraicCurvatureTensorSubmodule.mp hA).pair_swap X Y Z W

theorem tensor04StandardAt_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor04At (I := I) (M := M) y)
    (v₀ v₁ v₂ v₃ : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M)
        (tensor0SPullbackCLE (I := I) (M := M) 4 e A) v₀ v₁ v₂ v₃ =
      tensor04StandardAt (I := I) (M := M) A (e v₀) (e v₁) (e v₂) (e v₃) := by
  unfold tensor04StandardAt
  rw [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  congr 1
  funext i
  fin_cases i <;> simp [vec4]

theorem tensor0SPullbackCLE_eq_pullbackCurvatureForm {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor04At (I := I) (M := M) y) :
    tensor0SPullbackCLE (I := I) (M := M) 4 e A =
      pullbackCurvatureForm e.toContinuousLinearEquiv A := by
  ext v
  rw [tensor0SPullbackCLE_apply]
  rfl

theorem tensor0SPullbackCLE_mem_algebraicCurvatureTensorSubmodule_iff
    {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor04At (I := I) (M := M) y) :
    tensor0SPullbackCLE (I := I) (M := M) 4 e A ∈
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) y := by
  rw [mem_algebraicCurvatureTensorSubmodule_iff_algebraicCurvatureSubmodule (x := x),
    mem_algebraicCurvatureTensorSubmodule_iff_algebraicCurvatureSubmodule (x := y)]
  change (tensor0SPullbackCLE (I := I) (M := M) 4 e A :
      TangentSpace I x [×4]→L[Real] Real) ∈
        algebraicCurvatureSubmodule (V := TangentSpace I x) ↔
    (A : TangentSpace I y [×4]→L[Real] Real) ∈
      algebraicCurvatureSubmodule (V := TangentSpace I y)
  rw [tensor0SPullbackCLE_eq_pullbackCurvatureForm e A]
  exact pullbackCurvatureForm_mem_algebraicCurvatureSubmodule_iff
    e.toContinuousLinearEquiv A

theorem algebraicCurvatureTensorSubmodule_map_pullback {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) y).map
        (tensor0SPullbackCLE (I := I) (M := M) 4 e).toLinearMap =
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  apply Submodule.ext
  intro A
  rw [Submodule.mem_map_equiv]
  change tensor0SPullbackCLE (I := I) (M := M) 4 e.symm A ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) y ↔
    A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x
  exact tensor0SPullbackCLE_mem_algebraicCurvatureTensorSubmodule_iff e.symm A

noncomputable def algebraicCurvatureTensorPullbackCLE {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    algebraicCurvatureTensorSubmodule (I := I) (M := M) y ≃L[Real]
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
  (tensor0SPullbackCLE (I := I) (M := M) 4 e).ofSubmodules
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) y)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (algebraicCurvatureTensorSubmodule_map_pullback (I := I) (M := M) e)

@[simp]
theorem algebraicCurvatureTensorPullbackCLE_apply {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
    (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A :
      Tensor04At (I := I) (M := M) x) =
        tensor0SPullbackCLE (I := I) (M := M) 4 e A :=
  rfl

@[simp]
theorem algebraicCurvatureTensorPullbackCLE_symm {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y) :
    (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e).symm =
      algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e.symm := by
  apply ContinuousLinearEquiv.ext
  funext A
  apply Subtype.ext
  rfl

end DifferentialGeometry.Geometry.Curvature
