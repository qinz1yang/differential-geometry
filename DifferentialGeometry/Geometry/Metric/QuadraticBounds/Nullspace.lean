module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
public import DifferentialGeometry.Analysis.InnerProductSpace.BilinearForm.Nullspace
public import DifferentialGeometry.Geometry.TensorField.Functoriality.Pullback

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [IsManifold I 1 M]

noncomputable def twoTensorLeftKernel
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Submodule Real (TangentSpace I x) :=
  LinearMap.ker ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x A).toLinearMap)

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private noncomputable def tensor02BilinForm
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w => A (fun i : Fin 2 => if i = 0 then v else w))
    (by
      intro v₁ v₂ w
      let m : Fin 2 → TangentSpace I x := fun i => if i = 0 then 0 else w
      have h := A.map_update_add m (0 : Fin 2) v₁ v₂
      have h0 : Function.update m 0 (v₁ + v₂) =
          (fun i : Fin 2 => if i = 0 then v₁ + v₂ else w) := by
        funext i
        fin_cases i <;> simp [m]
      have h1 : Function.update m 0 v₁ =
          (fun i : Fin 2 => if i = 0 then v₁ else w) := by
        funext i
        fin_cases i <;> simp [m]
      have h2 : Function.update m 0 v₂ =
          (fun i : Fin 2 => if i = 0 then v₂ else w) := by
        funext i
        fin_cases i <;> simp [m]
      simpa [h0, h1, h2] using h)
    (by
      intro c v w
      let m : Fin 2 → TangentSpace I x := fun i => if i = 0 then 0 else w
      have h := A.map_update_smul m (0 : Fin 2) c v
      have h0 : Function.update m 0 (c • v) =
          (fun i : Fin 2 => if i = 0 then c • v else w) := by
        funext i
        fin_cases i <;> simp [m]
      have h1 : Function.update m 0 v =
          (fun i : Fin 2 => if i = 0 then v else w) := by
        funext i
        fin_cases i <;> simp [m]
      simpa [h0, h1, smul_eq_mul] using h)
    (by
      intro v w₁ w₂
      let m : Fin 2 → TangentSpace I x := fun i => if i = 0 then v else 0
      have h := A.map_update_add m (1 : Fin 2) w₁ w₂
      have h0 : Function.update m 1 (w₁ + w₂) =
          (fun i : Fin 2 => if i = 0 then v else w₁ + w₂) := by
        funext i
        fin_cases i <;> simp [m]
      have h1 : Function.update m 1 w₁ =
          (fun i : Fin 2 => if i = 0 then v else w₁) := by
        funext i
        fin_cases i <;> simp [m]
      have h2 : Function.update m 1 w₂ =
          (fun i : Fin 2 => if i = 0 then v else w₂) := by
        funext i
        fin_cases i <;> simp [m]
      simpa [h0, h1, h2] using h)
    (by
      intro c v w
      let m : Fin 2 → TangentSpace I x := fun i => if i = 0 then v else 0
      have h := A.map_update_smul m (1 : Fin 2) c w
      have h0 : Function.update m 1 (c • w) =
          (fun i : Fin 2 => if i = 0 then v else c • w) := by
        funext i
        fin_cases i <;> simp [m]
      have h1 : Function.update m 1 w =
          (fun i : Fin 2 => if i = 0 then v else w) := by
        funext i
        fin_cases i <;> simp [m]
      simpa [h0, h1, smul_eq_mul] using h)

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] in
@[simp] private theorem tensor02BilinForm_apply
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (v w : TangentSpace I x) :
    tensor02BilinForm (I := I) (M := M) A v w =
      A (fun i : Fin 2 => if i = 0 then v else w) := rfl

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M] in
private theorem tensor02BilinForm_self
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (v : TangentSpace I x) :
    tensor02BilinForm (I := I) (M := M) A v v =
      A (fun _ : Fin 2 => v) := by
  rw [tensor02BilinForm_apply]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem twoTensorLeftKernel_eq_ker_tensor02BilinForm
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    twoTensorLeftKernel (I := I) (M := M) A =
      LinearMap.ker (tensor02BilinForm (I := I) (M := M) A) := by
  ext v
  change v ∈ LinearMap.ker ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x A).toLinearMap) ↔
    v ∈ LinearMap.ker (tensor02BilinForm (I := I) (M := M) A)
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hv
    ext w
    have h := congrArg
      (fun B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 1 x ↦ B (fun _ : Fin 1 ↦ w)) hv
    change
      ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x A) v)
          (fun _ : Fin 1 ↦ w) = 0 at h
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_one_apply] at h
    rw [tensor02BilinForm_apply]
    exact h
  · intro hv
    apply tensor0SSpace_ext 1 x
    intro m
    have hm : m = fun _ : Fin 1 ↦ m 0 := by
      funext i
      fin_cases i
      rfl
    rw [hm]
    change ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x A) v)
      (fun _ : Fin 1 => m 0) = 0
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_one_apply]
    have h := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (m 0)) hv
    rw [tensor02BilinForm_apply] at h
    exact h

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem mem_twoTensorLeftKernel_iff
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (v : TangentSpace I x) :
    v ∈ twoTensorLeftKernel (I := I) (M := M) A ↔
      ∀ w : TangentSpace I x, tensorBilinearEval (I := I) (M := M) A v w = 0 := by
  rw [twoTensorLeftKernel_eq_ker_tensor02BilinForm, LinearMap.mem_ker]
  constructor
  · intro hv w
    have h := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L w) hv
    rw [tensor02BilinForm_apply] at h
    change A (fun i : Fin 2 => if i = 0 then v else w) = 0
    exact h
  · intro hv
    ext w
    have h := hv w
    change A (fun i : Fin 2 => if i = 0 then v else w) = 0 at h
    rw [tensor02BilinForm_apply]
    exact h

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem eq_zero_iff_mem_twoTensorLeftKernel
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {v : TangentSpace I x}
    (hsym : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w = tensorBilinearEval (I := I) (M := M) A w u)
    (hpsd : ∀ u : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A u) :
    tensorQuadraticForm (I := I) (M := M) A v = 0 ↔
      v ∈ twoTensorLeftKernel (I := I) (M := M) A := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    tensor02BilinForm (I := I) (M := M) A
  have hsymB : ∀ u w, B u w = B w u := by
    intro u w
    have h := hsym u w
    change A (fun i : Fin 2 => if i = 0 then u else w) =
      A (fun i : Fin 2 => if i = 0 then w else u) at h
    rw [show B u w = A (fun i : Fin 2 => if i = 0 then u else w) from rfl,
      show B w u = A (fun i : Fin 2 => if i = 0 then w else u) from rfl]
    exact h
  have hpsdB : ∀ u, 0 ≤ B u u := by
    intro u
    have h := hpsd u
    change 0 ≤ A (fun _ : Fin 2 => u) at h
    rw [tensor02BilinForm_self]
    exact h
  have hb := BilinForm.quadratic_eq_zero_iff_mem_ker B hsymB hpsdB v
  rw [tensor02BilinForm_self] at hb
  rw [twoTensorLeftKernel_eq_ker_tensor02BilinForm]
  change A (fun _ : Fin 2 => v) = 0 ↔ v ∈ LinearMap.ker B
  exact hb

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem twoTensorLeftKernel_eq_bot_iff_positive_definite
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hsym : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w = tensorBilinearEval (I := I) (M := M) A w u)
    (hpsd : ∀ u : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A u) :
    twoTensorLeftKernel (I := I) (M := M) A = ⊥ ↔
      ∀ v : TangentSpace I x, v ≠ 0 → 0 < tensorQuadraticForm (I := I) (M := M) A v := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    tensor02BilinForm (I := I) (M := M) A
  have hsymB : ∀ u w, B u w = B w u := by
    intro u w
    have h := hsym u w
    change A (fun i : Fin 2 => if i = 0 then u else w) =
      A (fun i : Fin 2 => if i = 0 then w else u) at h
    rw [show B u w = A (fun i : Fin 2 => if i = 0 then u else w) from rfl,
      show B w u = A (fun i : Fin 2 => if i = 0 then w else u) from rfl]
    exact h
  have hpsdB : ∀ u, 0 ≤ B u u := by
    intro u
    have h := hpsd u
    change 0 ≤ A (fun _ : Fin 2 => u) at h
    rw [tensor02BilinForm_self]
    exact h
  have hb := BilinForm.ker_eq_bot_iff_posDef B hsymB hpsdB
  rw [twoTensorLeftKernel_eq_ker_tensor02BilinForm]
  constructor
  · intro hker v hv
    have hp := hb.mp hker v hv
    rw [tensor02BilinForm_self] at hp
    change 0 < A (fun _ : Fin 2 => v)
    exact hp
  · intro hpos
    apply hb.mpr
    intro v hv
    have hp := hpos v hv
    change 0 < A (fun _ : Fin 2 => v) at hp
    rw [tensor02BilinForm_self]
    exact hp

namespace Geometry.Metric

omit [IsManifold I ∞ M] in
theorem twoTensorLeftKernel_map_linearEquiv
    {x y : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y) :
    Submodule.map e.toLinearMap (twoTensorLeftKernel (I := I) (M := M) A) =
      twoTensorLeftKernel (I := I) (M := M)
        (tensor02PullbackCLE (I := I) (M := M) e.symm A) := by
  apply Submodule.ext
  intro w
  rw [Submodule.mem_map_equiv]
  rw [mem_twoTensorLeftKernel_iff, mem_twoTensorLeftKernel_iff]
  constructor
  · intro hw z
    have heval : tensorBilinearEval (I := I) (M := M)
        (tensor02PullbackCLE (I := I) (M := M) e.symm A)
          w (e (e.symm z)) =
        tensorBilinearEval (I := I) (M := M) A (e.symm w) (e.symm z) := by
      rw [← e.apply_symm_apply w]
      rw [tensor02PullbackCLE_apply, tensor02PullbackCLM_eval]
      simp
    rw [show z = e (e.symm z) by simp, heval]
    exact hw (e.symm z)
  · intro hw z
    have h := hw (e z)
    have heval : tensorBilinearEval (I := I) (M := M)
        (tensor02PullbackCLE (I := I) (M := M) e.symm A) w (e z) =
        tensorBilinearEval (I := I) (M := M) A (e.symm w) z := by
      rw [← e.apply_symm_apply w]
      rw [tensor02PullbackCLE_apply, tensor02PullbackCLM_eval]
      simp
    rw [heval] at h
    exact h

omit [IsManifold I ∞ M] in
theorem twoTensorLeftKernel_map_linearIsometryEquiv
    {x y : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y) :
    Submodule.map e.toLinearMap (twoTensorLeftKernel (I := I) (M := M) A) =
      twoTensorLeftKernel (I := I) (M := M)
        (tensor02PullbackCLE (I := I) (M := M) e.symm A) :=
  twoTensorLeftKernel_map_linearEquiv (I := I) (M := M) A e.toLinearEquiv

end Geometry.Metric

end DifferentialGeometry
