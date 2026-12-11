module

public import DifferentialGeometry.Geometry.Connection.OperatorField.SlotInsertion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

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
  have hcurT : (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M T y (W y)) =
      (fun y : M => τ y ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r y (Dsec y)) (W y))) := by
    funext y
    dsimp only [T]
    rw [Connection.Realization.curriedSection_apply, tensorRSSlotExtend_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hcur := tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection (I := I) (M := M) cov s T hT W v
  rw [hcurT] at hcur
  dsimp only [T] at hcur
  rw [Connection.Realization.curriedSection_apply, tensorRSSlotExtend_apply,
    ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, hWx] at hcur
  have hcurD := tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection (I := I) (M := M) cov r
    (fun y => Dsec y) hDsec_at W v
  rw [Connection.Realization.curriedSection_apply, hWx] at hcurD
  have hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel r ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel r ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace r I z) y
        (Connection.Realization.Tensor0SBridge.curriedSection I M (fun y => Dsec y) y)) x :=
    mdifferentiableAt_curriedSection_of_section (I := I) (M := M) r
      (fun y => Dsec y) hDsec_at
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
      (fun y => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) y
        ((Connection.Realization.Tensor0SBridge.curriedSection I M (fun y => Dsec y) y) (W y))) x :=
    hZ.clm_bundle_apply (b := id) hW
  have hR := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    r s cov τ (fun y => (Connection.Realization.Tensor0SBridge.curriedSection I M (fun y => Dsec y) y) (W y))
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
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).apply_symm_apply
      ((τ x).comp (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x
        (tensor0SCovariantDerivative I M (r + 1) cov (fun y => Dsec y) x v)))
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
            (fun y => (Connection.Realization.Tensor0SBridge.curriedSection I M (fun y => Dsec y) y) (W y)) x v) := by
          rw [hcurD, map_add]
          abel
    _ = (tensorRSCovariantDerivative I M r s cov τ x v)
          ((Connection.Realization.Tensor0SBridge.curriedSection I M (fun y => Dsec y) x) w) := by
          exact hR.symm
    _ = tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          (tensorRSSlotExtend r s x (tensorRSCovariantDerivative I M r s cov τ x v) D) w := by
          rw [tensorRSSlotExtend_apply, ContinuousLinearEquiv.apply_symm_apply,
            ContinuousLinearMap.comp_apply, ← hDx, Connection.Realization.curriedSection_apply]

end Connection
end Geometry
end DifferentialGeometry
