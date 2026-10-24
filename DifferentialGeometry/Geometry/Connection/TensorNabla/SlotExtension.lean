import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.TensorSectionMDifferentiability
import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla DifferentialGeometry.HomConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

noncomputable def tensorRSSlotExtend (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) : TensorRSSpace (r + 1) (s + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (r + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
          (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D))
      map_add' := fun D₁ D₂ => by
        rw [map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_add,
          map_add (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
      map_smul' := fun c D => by
        rw [map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x),
          ContinuousLinearMap.comp_smul,
          map_smul (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm]
        rfl }

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem tensorRSSlotExtend_apply (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) (D : Tensor0SSpace (r + 1) I x) :
    tensorRSSlotExtend r s x A D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        (A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D)) := by
  rw [tensorRSSlotExtend, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem tensor0SCurry_tensorRSSlotExtend (r s : ℕ) (x : M)
    (A : TensorRSSpace r s I x) (D : Tensor0SSpace (r + 1) I x) :
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x (tensorRSSlotExtend r s x A D) =
      A.comp (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D) := by
  rw [tensorRSSlotExtend_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [CompleteSpace E] in
private lemma curriedSection_covariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (s : ℕ) (W : Π x : M, Tensor0SSpace (s + 1) I x) {x : M}
    (hW : TensorSectionMDiffAt (I := I) (s + 1) W x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M s cov
        (fun y : M => curriedSection I M W y (Y y)) x v =
      tensor0SCurry (I := I) (M := M) s x
          (tensor0SCovariantDerivative I M (s + 1) cov W x v)
          (Y x) +
        curriedSection I M W x (cov (fun y => Y y) x v) := by
  classical
  have hC := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s W hW
  obtain ⟨Vfield, hVx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hVfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vfield y)) x :=
    Vfield.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hHom := HomConnection.homBundleCovariantDerivativeFun_apply_eq
    (I := I) (M := M) (E_U := E) (U := TangentSpace I) (F := Tensor0SModel s ℝ E)
    (V := fun x : M => Tensor0SSpace s I x)
    (cov_U := cov)
    (cov_V := tensor0SCovariantDerivative I M s cov)
    (τ := curriedSection I M W) (x := x) hC
    (V_field := fun y => Vfield y) (Y := fun y => Y y) hVfield hYfield
  have hsucc : tensor0SCurry (I := I) (M := M) s x
      (tensor0SCovariantDerivative I M (s + 1) cov W x v) =
      HomConnection.homBundleCovariantDerivativeFun (I := I) (M := M) (E_U := E) (U := TangentSpace I)
        (F := Tensor0SModel s ℝ E)
        (V := fun x : M => Tensor0SSpace s I x)
        (cov_U := cov)
        (cov_V := tensor0SCovariantDerivative I M s cov)
        (τ := curriedSection I M W) x v := by
    rw [tensor0SCovariantDerivative_succ_eq, tensor0SCovariantDerivative_succ_apply]
    exact (tensor0SCurry (I := I) (M := M) s x).apply_symm_apply _
  rw [hsucc]
  rw [show v = Vfield x from hVx.symm]
  rw [hHom]
  abel

omit [CompleteSpace E] in
theorem covariantDerivative_slotExtend (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (r s : ℕ) (τ : Π x : M, TensorRSSpace r s I x) {x : M} (v : TangentSpace I x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun y => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (τ y)) x)
    (hτ' : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel (r + 1) (s + 1) ℝ E))
      (fun y => TotalSpace.mk' (TensorRSModel (r + 1) (s + 1) ℝ E)
        (E := fun z : M => TensorRSSpace (r + 1) (s + 1) I z) y
        (tensorRSSlotExtend r s y (τ y))) x) :
    tensorRSCovariantDerivative I M (r + 1) (s + 1) cov
        (fun y => tensorRSSlotExtend r s y (τ y)) x v =
      tensorRSSlotExtend r s x
        (tensorRSCovariantDerivative I M r s cov τ x v) := by
  classical
  obtain ⟨V, hVx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (V y)) x :=
    V.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro D
  obtain ⟨Dsec, hDx⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel (r + 1) ℝ E)
    (V := fun y => Tensor0SSpace (r + 1) I y) (n := (⊤ : ℕ∞)) x D
  have hDsec_at : TensorSectionMDiffAt (I := I) (r + 1) (fun y => Dsec y) x :=
    (Dsec.contMDiff x).mdifferentiableAt (by norm_num)
  have hDsec : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel (r + 1) ℝ E))
      (fun y => TotalSpace.mk' (Tensor0SModel (r + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (r + 1) I z) y (Dsec y)) x := hDsec_at
  apply (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨W, hWx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  have hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (W y)) x :=
    W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  let T : Π y : M, Tensor0SSpace (s + 1) I y :=
    fun y => tensorRSSlotExtend r s y (τ y) (Dsec y)
  have hT : TensorSectionMDiffAt (I := I) (s + 1) T x :=
    hτ'.clm_bundle_apply (b := id) hDsec
  have hcurT : (fun y : M => curriedSection I M T y (W y)) =
      (fun y : M => τ y ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (Dsec y)) (W y))) := by
    funext y
    rw [curriedSection_apply, tensor0SCurry_tensorRSSlotExtend]
    rfl
  have hcur := curriedSection_covariantDerivative (I := I) (M := M) cov s T hT W v
  rw [hcurT] at hcur
  rw [curriedSection_apply, tensor0SCurry_tensorRSSlotExtend,
    ContinuousLinearMap.comp_apply, hWx] at hcur
  have hcurD := curriedSection_covariantDerivative (I := I) (M := M) cov r
    (fun y => Dsec y) hDsec_at W v
  rw [curriedSection_apply, hWx] at hcurD
  have hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel r ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel r ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace r I z) y
        (curriedSection I M (fun y => Dsec y) y)) x :=
    mdifferentiableAt_curriedSection_of_section (I := I) (M := M) r
      (fun y => Dsec y) hDsec_at
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
      (fun y => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) y
        ((curriedSection I M (fun y => Dsec y) y) (W y))) x :=
    hZ.clm_bundle_apply (b := id) hW
  have hR := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    r s cov τ (fun y => (curriedSection I M (fun y => Dsec y) y) (W y))
    (fun y => V y) (x := x) hτ hY hV
  rw [hVx, hWx] at hR
  have hL := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    (r + 1) (s + 1) cov (fun y => tensorRSSlotExtend r s y (τ y))
    (fun y => Dsec y) (fun y => V y) (x := x) hτ' hDsec hV
  rw [hVx, hDx] at hL
  have hC : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (tensor0SCovariantDerivative I M (s + 1) cov T x v) w =
      tensor0SCovariantDerivative I M s cov
        (fun y => τ y ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (Dsec y)) (W y))) x v -
      τ x ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x (Dsec x))
        (cov (fun y => W y) x v)) := by
    rw [hcur]
    abel
  have hDcur : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (tensorRSSlotExtend r s x (τ x)
        (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)) =
      (τ x).comp (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x
        (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)) :=
    tensor0SCurry_tensorRSSlotExtend r s x (τ x) _
  calc
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((tensorRSCovariantDerivative I M (r + 1) (s + 1) cov
          (fun y => tensorRSSlotExtend r s y (τ y)) x v) D) w
        = tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
            (tensor0SCovariantDerivative I M (s + 1) cov T x v -
              tensorRSSlotExtend r s x (τ x)
                (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)) w := by
          rw [hL]
    _ = tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
            (tensor0SCovariantDerivative I M (s + 1) cov T x v) w -
          tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
            (tensorRSSlotExtend r s x (τ x)
              (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)) w := by
          rw [map_sub, sub_apply]
    _ = (tensor0SCovariantDerivative I M s cov
          (fun y => τ y ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (Dsec y)) (W y))) x v -
          τ x ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x (Dsec x))
            (cov (fun y => W y) x v))) -
          τ x ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x
            (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)) w) := by
          rw [hC, hDcur, ContinuousLinearMap.comp_apply]
    _ = tensor0SCovariantDerivative I M s cov
          (fun y => τ y ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (Dsec y)) (W y))) x v -
          τ x (tensor0SCovariantDerivative I M r cov
            (fun y => (curriedSection I M (fun y => Dsec y) y) (W y)) x v) := by
          rw [hcurD, map_add]
          abel
    _ = (tensorRSCovariantDerivative I M r s cov τ x v)
          ((curriedSection I M (fun y => Dsec y) x) w) := by
          exact hR.symm
    _ = tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          (tensorRSSlotExtend r s x (tensorRSCovariantDerivative I M r s cov τ x v) D) w := by
          rw [tensor0SCurry_tensorRSSlotExtend, ContinuousLinearMap.comp_apply,
            ← hDx, curriedSection_apply]


end Connection
end Geometry
end DifferentialGeometry
