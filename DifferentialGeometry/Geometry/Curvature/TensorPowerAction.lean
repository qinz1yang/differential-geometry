module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.HomBundleLeibniz
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.TensorSectionMDifferentiability

@[expose] public section


noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature



open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

abbrev tensorPowerSmooth (t : ℕ) (A : Π b : M, Tensor0SSpace t I b) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel t ℝ E)) ∞
    (fun b => TotalSpace.mk' (Tensor0SModel t ℝ E)
      (E := fun z : M => Tensor0SSpace t I z) b (A b))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma scalarFn_covApply_tensor0SCov_zero_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (A : Π b : M, Tensor0SSpace 0 I b)
    (W : Π b : M, TangentSpace I b) (b : M) :
    Connection.Realization.Tensor0SBridge.scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 cov) W A) b =
      mvfderiv (I := I) (Connection.Realization.Tensor0SBridge.scalarFn I M A) b (W b) := by
  rw [Connection.Realization.scalarFn_apply, covApply_apply, tensor0SCovariantDerivative_apply_zero]
  exact (Connection.Realization.Tensor0SBridge.tensor0Iso I M b).apply_symm_apply _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem riemannSec_tensor0SCov_zero_eq_zero_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace 0 I b) (hA : tensorPowerSmooth (I := I) 0 A) (x : M) :
    riemannSec (tensor0SCovariantDerivative I M 0 cov)
      (fun b => X b) (fun b => W b) A x = 0 := by
  classical
  apply tensor0SSpace_ext (𝕜 := ℝ) 0 x
  intro u
  rw [show u = (fun i : Fin 0 => i.elim0) from funext (fun i => i.elim0)]
  have hval : riemannSec (tensor0SCovariantDerivative I M 0 cov)
        (fun b => X b) (fun b => W b) A x (fun i : Fin 0 => i.elim0) =
      Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun y => riemannSec (tensor0SCovariantDerivative I M 0 cov)
          (fun b => X b) (fun b => W b) A y) x := by
    rw [Connection.Realization.scalarFn_eq_apply_zero]
    rfl
  rw [show ((0 : Tensor0SSpace 0 I x) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace I x) ℝ)
      (fun i : Fin 0 => i.elim0) = 0 from rfl]
  rw [hval]
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (Connection.Realization.Tensor0SBridge.scalarFn I M A) x := by
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Connection.Realization.Tensor0SBridge.scalarFn I M A) :=
      (Connection.Realization.contMDiff_scalarFn_iff_section I M A).mpr hA
    have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by
      have h1 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
      exact h1
    exact (hsm.contMDiffAt).of_le h2le
  have hint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) x (mem_extChartAt_target (I := I) x)
  have hXm : MDiffAt (T% fun b => X b) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hWm : MDiffAt (T% fun b => W b) x :=
    W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hschwarz := Connection.mvfderiv_apply_mlieBracket (I := I) (x := x)
    (X := fun b => X b) (Y := fun b => W b) hXm hWm
    (f := Connection.Realization.Tensor0SBridge.scalarFn I M A) hf hint
  rw [Connection.Realization.scalarFn_apply, riemannSec_def, map_sub, map_sub]
  rw [show (Connection.Realization.Tensor0SBridge.tensor0Iso I M x)
        ((tensor0SCovariantDerivative I M 0 cov).toFun
          (covApply (tensor0SCovariantDerivative I M 0 cov)
            (fun b => W b) A) x (X x)) =
      mvfderiv (I := I)
        (Connection.Realization.Tensor0SBridge.scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 cov)
          (fun b => W b) A)) x (X x) from by
    rw [tensor0SCovariantDerivative_apply_zero]
    exact (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).apply_symm_apply _]
  rw [show (Connection.Realization.Tensor0SBridge.tensor0Iso I M x)
        ((tensor0SCovariantDerivative I M 0 cov).toFun
          (covApply (tensor0SCovariantDerivative I M 0 cov)
            (fun b => X b) A) x (W x)) =
      mvfderiv (I := I)
        (Connection.Realization.Tensor0SBridge.scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 cov)
          (fun b => X b) A)) x (W x) from by
    rw [tensor0SCovariantDerivative_apply_zero]
    exact (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).apply_symm_apply _]
  rw [show (Connection.Realization.Tensor0SBridge.tensor0Iso I M x)
        ((tensor0SCovariantDerivative I M 0 cov).toFun
          A x (VectorField.mlieBracket I (fun b => X b) (fun b => W b) x)) =
      mvfderiv (I := I) (Connection.Realization.Tensor0SBridge.scalarFn I M A) x
        (VectorField.mlieBracket I (fun b => X b) (fun b => W b) x) from by
    rw [tensor0SCovariantDerivative_apply_zero]
    exact (Connection.Realization.Tensor0SBridge.tensor0Iso I M x).apply_symm_apply _]
  have hW_eq : Connection.Realization.Tensor0SBridge.scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 cov)
        (fun b => W b) A) =
      fun b => mvfderiv (I := I) (Connection.Realization.Tensor0SBridge.scalarFn I M A) b (W b) :=
    funext (fun b => scalarFn_covApply_tensor0SCov_zero_of_connection (I := I) cov A (fun b => W b) b)
  have hX_eq : Connection.Realization.Tensor0SBridge.scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 cov)
        (fun b => X b) A) =
      fun b => mvfderiv (I := I) (Connection.Realization.Tensor0SBridge.scalarFn I M A) b (X b) :=
    funext (fun b => scalarFn_covApply_tensor0SCov_zero_of_connection (I := I) cov A (fun b => X b) b)
  rw [hW_eq, hX_eq, hschwarz]
  ring

open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (s : ℕ)
    (W : Π x : M, Tensor0SSpace (s + 1) I x) {x : M}
    (hW : Connection.TensorSectionMDiffAt (I := I) (s + 1) W x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M s cov
        (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M W y (Y y)) x v =
      tensor0SCurry (I := I) (M := M) s x
          (tensor0SCovariantDerivative I M (s + 1) cov W x v)
          (Y x) +
        Connection.Realization.Tensor0SBridge.curriedSection I M W x
          (cov.toFun (fun y => Y y) x v) := by
  classical
  have hC := Connection.mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s W hW
  obtain ⟨Vfield, hVx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hVfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vfield y)) x :=
    Vfield.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hHom := DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivativeFun_apply_eq
    (I := I) (M := M) (E_U := E) (U := TangentSpace I) (F := Tensor0SModel s ℝ E)
    (V := fun x : M => Tensor0SSpace s I x)
    (cov_U := cov)
    (cov_V := tensor0SCovariantDerivative I M s cov)
    (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) (x := x) hC
    (V_field := fun y => Vfield y) (Y := fun y => Y y) hVfield hYfield
  have hsucc : tensor0SCurry (I := I) (M := M) s x
      (tensor0SCovariantDerivative I M (s + 1) cov W x v) =
      DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivativeFun (I := I) (M := M) (E_U := E) (U := TangentSpace I)
        (F := Tensor0SModel s ℝ E)
        (V := fun x : M => Tensor0SSpace s I x)
        (cov_U := cov)
        (cov_V := tensor0SCovariantDerivative I M s cov)
        (τ := Connection.Realization.Tensor0SBridge.curriedSection I M W) x v := by
    rw [tensor0SCovariantDerivative_succ_eq, tensor0SCovariantDerivative_succ_apply]
    exact (tensor0SCurry (I := I) (M := M) s x).apply_symm_apply _
  rw [hsucc]
  rw [show v = Vfield x from hVx.symm]
  rw [hHom]
  abel

def baseSlotCurvOf
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  riemannSec cov (fun b => X b) (fun b => W b)
    (fun b => smoothExtensionTangent (I := I) x u b) x

noncomputable def tangentHomTensorCovariantDerivativeOf
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ) :
    CovariantDerivative I (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace s I x) :=
  Connection.HomBundle.Basic.homBundleCovariantDerivative I M E
    (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x) cov
    (tensor0SCovariantDerivative I M s cov)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ)
    (S : Π b : M, Tensor0SSpace (s + 1) I b)
    {x : M} (hS : Connection.TensorSectionMDiffAt (I := I) (s + 1) S x) (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        (tensor0SCovariantDerivative I M (s + 1) cov S x v) =
      tangentHomTensorCovariantDerivativeOf (I := I) (M := M) cov s (Connection.Realization.Tensor0SBridge.curriedSection I M S) x v := by
  classical
  have hC := Connection.mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s S hS
  apply ContinuousLinearMap.ext
  intro w
  set Vext : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent_contMDiff (I := I) x v) with hVext_def
  have hVx : (Vext : Π b : M, TangentSpace I b) x = v := smoothExtensionTangent_eq (I := I) x v
  have hVat : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vext y)) x :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent_contMDiff (I := I) x w) with hY_def
  have hYx : (Y : Π b : M, TangentSpace I b) x = w := smoothExtensionTangent_eq (I := I) x w
  have hYat : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hgen := Connection.HomBundle.Basic.homBundleCovariantDerivative_apply_of_mdifferentiableAt
    I M E (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x)
    cov (tensor0SCovariantDerivative I M s cov)
    (Connection.Realization.Tensor0SBridge.curriedSection I M S) (x := x) hC
    (V_field := (Vext : Π b : M, TangentSpace I b)) (Y := (Y : Π b : M, TangentSpace I b))
    hVat hYat
  have hleib := tensor0SCovariantDerivative_curriedSection_hom_leibniz_of_connection
    (I := I) (M := M) cov s S hS Y v
  have hgoal : tensor0SCurry (I := I) (M := M) s x
        (tensor0SCovariantDerivative I M (s + 1) cov S x
          ((Vext : Π b : M, TangentSpace I b) x))
        ((Y : Π b : M, TangentSpace I b) x) =
      (Connection.HomBundle.Basic.homBundleCovariantDerivative I M E
          (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
          (fun x : M => Tensor0SSpace s I x)
          cov (tensor0SCovariantDerivative I M s cov)
          (Connection.Realization.Tensor0SBridge.curriedSection I M S) x ((Vext : Π b : M, TangentSpace I b) x))
        ((Y : Π b : M, TangentSpace I b) x) := by
    rw [hgen, eq_sub_iff_add_eq, hVx]
    exact hleib.symm
  rw [hVx, hYx] at hgoal
  exact hgoal

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma tensor0S_curry_riemannSec_tensor0SCov_succ_eq_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace (s + 1) I b) (hA : tensorPowerSmooth (I := I) (s + 1) A) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        (riemannSec (tensor0SCovariantDerivative I M (s + 1) cov)
          (fun b => X b) (fun b => W b) A x) =
      riemannSec (tangentHomTensorCovariantDerivativeOf (I := I) (M := M) cov s)
        (fun b => X b) (fun b => W b) (Connection.Realization.Tensor0SBridge.curriedSection I M A) x := by
  classical
  have hA1 : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ((∞ : WithTop ℕ∞) + 1)
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (A b)) := by
    rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from by simp]; exact hA
  have hAatAll : ∀ b : M, Connection.TensorSectionMDiffAt (I := I) (s + 1) A b := fun b =>
    (hA b).mdifferentiableAt (by simp)
  have hcovApply_at : ∀ (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      Connection.TensorSectionMDiffAt (I := I) (s + 1)
        (covApply (tensor0SCovariantDerivative I M (s + 1) cov)
          (fun b => Z b) A) x := by
    intro Z
    have hsm := covApply_contMDiffOn (cov := tensor0SCovariantDerivative I M (s + 1) cov)
      Z.contMDiff hA1
    exact (hsm.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by simp)
  have hcurry_covApply : ∀ (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      Connection.Realization.Tensor0SBridge.curriedSection I M
          (covApply (tensor0SCovariantDerivative I M (s + 1) cov)
            (fun b => Z b) A) =
        covApply (tangentHomTensorCovariantDerivativeOf (I := I) (M := M) cov s)
          (fun b => Z b) (Connection.Realization.Tensor0SBridge.curriedSection I M A) := by
    intro Z
    funext b
    rw [Connection.Realization.curriedSection_apply, covApply_apply, covApply_apply,
      tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative_of_connection
        (I := I) (M := M) cov s A (hAatAll b) (Z b)]
  rw [riemannSec_def, riemannSec_def, map_sub, map_sub]
  rw [tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative_of_connection (I := I) (M := M) cov s
      (covApply (tensor0SCovariantDerivative I M (s + 1) cov)
        (fun b => W b) A) (hcovApply_at W) (X x),
    tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative_of_connection (I := I) (M := M) cov s
      (covApply (tensor0SCovariantDerivative I M (s + 1) cov)
        (fun b => X b) A) (hcovApply_at X) (W x),
    tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative_of_connection (I := I) (M := M) cov s A (hAatAll x)
      (VectorField.mlieBracket I (fun b => X b) (fun b => W b) x)]
  rw [hcurry_covApply W, hcurry_covApply X]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem riemannSec_tensor0SCov_succ_consEval_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace (s + 1) I b) (hA : tensorPowerSmooth (I := I) (s + 1) A)
    (x : M) (u₀ : TangentSpace I x) (u' : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        (riemannSec (tensor0SCovariantDerivative I M (s + 1) cov)
          (fun b => X b) (fun b => W b) A x) (Fin.cons u₀ u') =
      Tensor0SSpace.eval
          (riemannSec (tensor0SCovariantDerivative I M s cov)
            (fun b => X b) (fun b => W b)
            (fun b => Connection.Realization.Tensor0SBridge.curriedSection I M A b
              (smoothExtensionTangent (I := I) x u₀ b)) x) u' -
        Tensor0SSpace.eval (A x)
          (Fin.cons (baseSlotCurvOf (I := I) cov X W x u₀) u') := by
  classical
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x u₀)
      (smoothExtensionTangent_contMDiff (I := I) x u₀) with hY_def
  have hYx : (Y : Π b : M, TangentSpace I b) x = u₀ := smoothExtensionTangent_eq (I := I) x u₀
  set Acurry : Cₛ^∞⟮I; E →L[ℝ] Tensor0SModel s ℝ E,
      (fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)⟯ :=
    ContMDiffSection.mk (Connection.Realization.Tensor0SBridge.curriedSection I M A)
      ((Connection.Realization.contMDiff_curriedSection_iff_section I M A).mp hA) with hAcurry_def
  rw [← Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := riemannSec (tensor0SCovariantDerivative I M (s + 1) cov)
      (fun b => X b) (fun b => W b) A x) (v0 := u₀) (vs := u')]
  rw [tensor0S_curry_riemannSec_tensor0SCov_succ_eq_of_connection (I := I) (M := M) cov s X W A hA x]
  rw [show (u₀ : TangentSpace I x) = (Y : Π b : M, TangentSpace I b) x from hYx.symm]
  rw [show riemannSec (tangentHomTensorCovariantDerivativeOf (I := I) (M := M) cov s)
        (fun b => X b) (fun b => W b) (Connection.Realization.Tensor0SBridge.curriedSection I M A) x =
      riemannSec (Connection.HomBundle.Basic.homBundleCovariantDerivative I M E
          (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
          (fun x : M => Tensor0SSpace s I x)
          cov (tensor0SCovariantDerivative I M s cov))
        (fun b => X b) (fun b => W b) (fun b => Acurry b) x from rfl]
  rw [CurvatureOperator.TensorAction.riemannSec_homBundle_apply_eq I M E
    (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x)
    cov (tensor0SCovariantDerivative I M s cov) X W
    Acurry Y x]
  rw [Tensor0SSpace.eval_sub]
  rw [hYx]
  congr 1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem CovariantDerivative.riemannSec_tensorPower_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (t : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ (A : Π b : M, Tensor0SSpace t I b), tensorPowerSmooth (I := I) t A →
      ∀ (x : M) (u : Fin t → TangentSpace I x),
      Tensor0SSpace.eval
          (riemannSec (tensor0SCovariantDerivative I M t cov)
            (fun b => X b) (fun b => W b) A x) u =
        - ∑ k : Fin t,
            Tensor0SSpace.eval (A x)
              (Function.update u k (baseSlotCurvOf (I := I) cov X W x (u k))) := by
  induction t with
  | zero =>
      intro A hA x u
      rw [riemannSec_tensor0SCov_zero_eq_zero_of_connection (I := I) cov X W A hA x]
      simp
  | succ s ih =>
      intro A hA x u
      classical
      have hpaired_smooth : tensorPowerSmooth (I := I) s
          (fun b => Connection.Realization.Tensor0SBridge.curriedSection I M A b (smoothExtensionTangent (I := I) x (u 0) b)) :=
        ContMDiff.clm_bundle_apply (b := id)
          ((Connection.Realization.contMDiff_curriedSection_iff_section I M A).mp hA)
          (smoothExtensionTangent_contMDiff (I := I) x (u 0))
      rw [show u = Fin.cons (u 0) (Fin.tail u) from (Fin.cons_self_tail u).symm]
      have hsucc :=
        riemannSec_tensor0SCov_succ_consEval_of_connection (I := I) cov s X W A hA x (u 0) (Fin.tail u)
      rw [hsucc]
      have hih := ih (fun b => Connection.Realization.Tensor0SBridge.curriedSection I M A b (smoothExtensionTangent (I := I) x (u 0) b))
        hpaired_smooth x (Fin.tail u)
      rw [hih]
      have hpx : ∀ v : Fin s → TangentSpace I x,
          Tensor0SSpace.eval
              (Connection.Realization.Tensor0SBridge.curriedSection I M A x (smoothExtensionTangent (I := I) x (u 0) x)) v =
            Tensor0SSpace.eval (A x) (Fin.cons (u 0) v) := by
        intro v
        rw [Connection.Realization.curriedSection_apply, smoothExtensionTangent_eq (I := I) x (u 0),
          Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
            (T := A x) (v0 := u 0) (vs := v)]
      rw [Finset.sum_congr rfl (fun k _ => by
        rw [hpx (Function.update (Fin.tail u) k (baseSlotCurvOf (I := I) cov X W x (Fin.tail u k)))])]
      have hcons_lead :
          Fin.cons (baseSlotCurvOf (I := I) cov X W x (u 0)) (Fin.tail u) =
            Function.update u 0 (baseSlotCurvOf (I := I) cov X W x (u 0)) := by
        rw [← Fin.update_cons_zero (x := u 0) (p := Fin.tail u)
          (z := baseSlotCurvOf (I := I) cov X W x (u 0)), Fin.cons_self_tail]
      have hcons_succ : ∀ (k : Fin s),
          Fin.cons (u 0) (Function.update (Fin.tail u) k
              (baseSlotCurvOf (I := I) cov X W x (Fin.tail u k))) =
            Function.update u k.succ (baseSlotCurvOf (I := I) cov X W x (u k.succ)) := by
        intro k
        have htk : Fin.tail u k = u k.succ := rfl
        rw [htk, Fin.cons_update (x := u 0) (p := Fin.tail u) (i := k)
          (y := baseSlotCurvOf (I := I) cov X W x (u k.succ)), Fin.cons_self_tail]
      rw [Finset.sum_congr rfl (fun k _ => by rw [hcons_succ k]), hcons_lead]
      rw [show (- ∑ k : Fin s,
            Tensor0SSpace.eval (A x)
              (Function.update u k.succ (baseSlotCurvOf (I := I) cov X W x (u k.succ)))) -
          Tensor0SSpace.eval (A x) (Function.update u 0 (baseSlotCurvOf (I := I) cov X W x (u 0))) =
          - (Tensor0SSpace.eval (A x) (Function.update u 0 (baseSlotCurvOf (I := I) cov X W x (u 0)))
            +
              ∑ k : Fin s,
                Tensor0SSpace.eval (A x)
                  (Function.update u k.succ (baseSlotCurvOf (I := I) cov X W x (u k.succ)))) from by
        ring]
      rw [Fin.cons_self_tail]
      congr 1
      rw [Fin.sum_univ_succ
        (f := fun k : Fin (s + 1) =>
          Tensor0SSpace.eval (A x)
            (Function.update u k (baseSlotCurvOf (I := I) cov X W x (u k))))]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem riemannSec_tensorRSCov_apply_eval_of_connection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (r s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (τ : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (Y : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun x : M => Tensor0SSpace r I x)⟯)
    (x : M) (u : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            riemannSec (Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s cov)
              (fun b => X b) (fun b => W b) (fun b => τ b) x) (Y x)) u =
      Tensor0SSpace.toModel
          (riemannSec (tensor0SCovariantDerivative I M s cov)
            (fun b => X b) (fun b => W b)
            (fun b => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from τ b) (Y b)) x) u -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from τ x)
            (riemannSec (tensor0SCovariantDerivative I M r cov)
              (fun b => X b) (fun b => W b) (fun b => Y b) x)) u := by
  classical
  have hkey :=
    CurvatureOperator.TensorAction.riemannSec_homBundle_apply_eq I M
      (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x)
      (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
      (tensor0SCovariantDerivative I M r cov)
      (tensor0SCovariantDerivative I M s cov)
      X W τ Y x
  have heq :
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          riemannSec (Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s cov)
            (fun b => X b) (fun b => W b) (fun b => τ b) x) (Y x) =
        riemannSec (tensor0SCovariantDerivative I M s cov)
            (fun b => X b) (fun b => W b)
            (CurvatureOperator.TensorAction.pairedSection (M := M)
              (U := fun x : M => Tensor0SSpace r I x) (V := fun x : M => Tensor0SSpace s I x)
              (fun b => τ b) (fun b => Y b)) x -
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from τ x)
            (riemannSec (tensor0SCovariantDerivative I M r cov)
              (fun b => X b) (fun b => W b) (fun b => Y b) x) := hkey
  rw [heq, Tensor0SSpace.toModel_sub, sub_apply]
  rfl



end DifferentialGeometry.Geometry.Curvature

end
