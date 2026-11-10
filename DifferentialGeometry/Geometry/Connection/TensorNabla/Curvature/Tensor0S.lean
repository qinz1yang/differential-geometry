module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
public import DifferentialGeometry.Geometry.Curvature.TensorPowerAction

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
local instance leviCivitaConnection_isContMDiff_tensor0S (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

abbrev TensorSmooth (t : ℕ) (A : Π b : M, Tensor0SSpace t I b) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel t ℝ E)) ∞
    (fun b => TotalSpace.mk' (Tensor0SModel t ℝ E)
      (E := fun z : M => Tensor0SSpace t I z) b (A b))

omit [CompleteSpace E] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma scalarFn_covApply_tensor0SCov_zero
    (g : SmoothRiemannianMetric I M) (A : Π b : M, Tensor0SSpace 0 I b)
    (W : Π b : M, TangentSpace I b) (b : M) :
    scalarFn I M (covApply (tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)) W A) b =
      mvfderiv (I := I) (scalarFn I M A) b (W b) := by
  rw [scalarFn_apply, covApply_apply, tensor0SCovariantDerivative_apply_zero]
  exact (tensor0Iso I M b).apply_symm_apply _

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannSec_tensor0SCov_zero_eq_zero
    (g : SmoothRiemannianMetric I M)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace 0 I b) (hA : TensorSmooth (I := I) 0 A) (x : M) :
    riemannSec (tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g))
      (fun b => X b) (fun b => W b) A x = 0 := by
  classical
  apply tensor0SSpace_ext (𝕜 := ℝ) 0 x
  intro u
  change Tensor0SSpace.eval
    (riemannSec (tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g))
      (fun b => X b) (fun b => W b) A x) u = 0
  simpa using
    CovariantDerivative.riemannSec_tensorPower_apply (I := I) (M := M)
      (cov := leviCivitaConnection (I := I) g) 0 X W A hA x u

def baseSlotCurv
    (g : SmoothRiemannianMetric I M)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  riemannSec (leviCivitaConnection (I := I) g) (fun b => X b) (fun b => W b)
    (fun b => smoothExtensionTangent (I := I) x u b) x

noncomputable def tangentHomTensorCovariantDerivative (g : SmoothRiemannianMetric I M) (s : ℕ) :
    CovariantDerivative I (E →L[ℝ] Tensor0SModel s ℝ E)
      (fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace s I x) :=
  HomConnection.homBundleCovariantDerivative I M E
    (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x)
    (leviCivitaConnection (I := I) g)
    (tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))

omit [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : Π b : M, Tensor0SSpace (s + 1) I b)
    {x : M} (hS : TensorSectionMDiffAt (I := I) (s + 1) S x) (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g) S x v) =
      tangentHomTensorCovariantDerivative (I := I) (M := M) g s (curriedSection I M S) x v := by
  classical
  have hC := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s S hS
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
  have hgen := HomConnection.homBundleCovariantDerivative_apply_of_mdifferentiableAt
    I M E (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x)
    (leviCivitaConnection (I := I) g)
    (tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
    (curriedSection I M S) (x := x) hC
    (V_field := (Vext : Π b : M, TangentSpace I b)) (Y := (Y : Π b : M, TangentSpace I b))
    hVat hYat
  have hleib := tensor0SCovariantDerivative_curriedSection_hom_leibniz
    (I := I) (M := M) g s S hS Y v
  have hgoal : tensor0SCurry (I := I) (M := M) s x
        (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g) S x
          ((Vext : Π b : M, TangentSpace I b) x))
        ((Y : Π b : M, TangentSpace I b) x) =
      (HomConnection.homBundleCovariantDerivative I M E
          (TangentSpace I : M → Type _) (Tensor0SModel s ℝ E)
          (fun x : M => Tensor0SSpace s I x)
          (leviCivitaConnection (I := I) g)
          (tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
          (curriedSection I M S) x ((Vext : Π b : M, TangentSpace I b) x))
        ((Y : Π b : M, TangentSpace I b) x) := by
    rw [hgen, eq_sub_iff_add_eq, hVx]
    exact hleib.symm
  rw [hVx, hYx] at hgoal
  exact hgoal

omit [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma tensor0S_curry_riemannSec_tensor0SCov_succ_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace (s + 1) I b) (hA : TensorSmooth (I := I) (s + 1) A) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
          (fun b => X b) (fun b => W b) A x) =
      riemannSec (tangentHomTensorCovariantDerivative (I := I) (M := M) g s) (fun b => X b) (fun b => W b)
        (curriedSection I M A) x := by
  classical
  have hA1 : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ((∞ : WithTop ℕ∞) + 1)
      (fun b => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) b (A b)) := by
    rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from by simp]; exact hA
  have hAatAll : ∀ b : M, TensorSectionMDiffAt (I := I) (s + 1) A b := fun b =>
    (hA b).mdifferentiableAt (by simp)
  have hcovApply_at : ∀ (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      TensorSectionMDiffAt (I := I) (s + 1)
        (covApply (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
          (fun b => Z b) A) x := by
    intro Z
    have hsm := covApply_contMDiffOn (cov := tensor0SCovariantDerivative I M (s + 1)
      (leviCivitaConnection (I := I) g)) Z.contMDiff hA1
    exact (hsm.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by simp)
  have hcurry_covApply : ∀ (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      curriedSection I M
          (covApply (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
            (fun b => Z b) A) =
        covApply (tangentHomTensorCovariantDerivative (I := I) (M := M) g s) (fun b => Z b) (curriedSection I M A) := by
    intro Z
    funext b
    rw [curriedSection_apply, covApply_apply, covApply_apply,
      tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative (I := I) (M := M) g s A (hAatAll b) (Z b)]
  rw [riemannSec_def, riemannSec_def, map_sub, map_sub]
  rw [tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative (I := I) (M := M) g s
      (covApply (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
        (fun b => W b) A) (hcovApply_at W) (X x),
    tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative (I := I) (M := M) g s
      (covApply (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
        (fun b => X b) A) (hcovApply_at X) (W x),
    tensor0S_curry_tensor0SCov_succ_eq_tangentHomTensorCovariantDerivative (I := I) (M := M) g s A (hAatAll x)
      (VectorField.mlieBracket I (fun b => X b) (fun b => W b) x)]
  rw [hcurry_covApply W, hcurry_covApply X]

omit [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannSec_tensor0SCov_succ_consEval
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace (s + 1) I b) (hA : TensorSmooth (I := I) (s + 1) A)
    (x : M) (u₀ : TangentSpace I x) (u' : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        (riemannSec (tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g))
          (fun b => X b) (fun b => W b) A x) (Fin.cons u₀ u') =
      Tensor0SSpace.eval
          (riemannSec (tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b)
            (fun b => curriedSection I M A b
              (smoothExtensionTangent (I := I) x u₀ b)) x) u' -
        Tensor0SSpace.eval (A x)
          (Fin.cons (baseSlotCurv (I := I) g X W x u₀) u') := by
  simpa [baseSlotCurv, baseSlotCurvOf] using
    riemannSec_tensor0SCov_succ_consEval_of_connection (I := I) (M := M)
      (cov := leviCivitaConnection (I := I) g) s X W A hA x u₀ u'

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannSec_tensor0SCov_apply_eval
    (g : SmoothRiemannianMetric I M) (t : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ (A : Π b : M, Tensor0SSpace t I b), TensorSmooth (I := I) t A →
      ∀ (x : M) (u : Fin t → TangentSpace I x),
      Tensor0SSpace.eval
          (riemannSec (tensor0SCovariantDerivative I M t (leviCivitaConnection (I := I) g))
            (fun b => X b) (fun b => W b) A x) u =
        - ∑ k : Fin t,
            Tensor0SSpace.eval (A x)
              (Function.update u k (baseSlotCurv (I := I) g X W x (u k))) := by
  intro A hA x u
  simpa [baseSlotCurv, baseSlotCurvOf] using
    CovariantDerivative.riemannSec_tensorPower_apply (I := I) (M := M)
      (cov := leviCivitaConnection (I := I) g) t X W A hA x u

end Connection
end Geometry
end DifferentialGeometry

end
