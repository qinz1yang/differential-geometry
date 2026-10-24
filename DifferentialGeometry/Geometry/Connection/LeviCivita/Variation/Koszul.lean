import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Geometry.Connection.LeviCivita.Comparison

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def covGradTensorAt
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) :
    Tensor0SBundle.Tensor0SSpace 3 I x :=
  Tensor0SBundle.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    2 (leviCivitaConnectionOfMetric (I := I) g) S x

noncomputable def koszulCovGradRaw
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) :
    Tensor0SBundle.Tensor0SSpace 3 I x :=
  (1 / 2 : ℝ) •
    ((covGradTensorAt (I := I) (M := M) g S x).domDomCongr
        (Equiv.swap (0 : Fin 3) 2)
      + (covGradTensorAt (I := I) (M := M) g S x).domDomCongr
        (finRotate 3)
      - (covGradTensorAt (I := I) (M := M) g S x).domDomCongr
        (Equiv.swap (1 : Fin 3) 2))
private lemma vec3_update_zero {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 0 z = ![z, b, c] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec3_update_two {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 2 z = ![a, b, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

theorem koszulCovGradRaw_apply
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) (a b c : TangentSpace I x) :
    koszulCovGradRaw (I := I) (M := M) g S x ![c, a, b] =
      (1 / 2 : ℝ) *
        (covGradTensorAt (I := I) (M := M) g S x ![b, a, c] +
          covGradTensorAt (I := I) (M := M) g S x ![a, b, c] -
          covGradTensorAt (I := I) (M := M) g S x ![c, b, a]) := by
  rw [koszulCovGradRaw]
  have e1 : (fun i : Fin 3 => (![c, a, b] : Fin 3 → TangentSpace I x)
      ((Equiv.swap (0 : Fin 3) 2) i)) = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i : Fin 3 => (![c, a, b] : Fin 3 → TangentSpace I x)
      ((finRotate 3) i)) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (fun i : Fin 3 => (![c, a, b] : Fin 3 → TangentSpace I x)
      ((Equiv.swap (1 : Fin 3) 2) i)) = ![c, b, a] := by
    funext i
    fin_cases i <;> rfl
  simp only [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.domDomCongr_apply,
    smul_apply, add_apply, sub_apply, smul_eq_mul, e1, e2, e3]

noncomputable def linearizedKoszulCovec
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) (u ζ : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ :=
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let A := Tensor0SBundle.Tensor0SSpace.toModel
    (covGradTensorAt (I := I) (M := M) g S x)
  (1 / 2 : ℝ) •
    (((A.toContinuousLinearMap ![e ζ, e u, 0] 2).toLinearMap
        + (A.toContinuousLinearMap ![e u, e ζ, 0] 2).toLinearMap
        - (A.toContinuousLinearMap ![0, e ζ, e u] 0).toLinearMap).comp
      e.toLinearMap)

theorem linearizedKoszulCovec_apply
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) (u ζ c : TangentSpace I x) :
    linearizedKoszulCovec (I := I) (M := M) g S x u ζ c =
      (1 / 2 : ℝ) *
        (covGradTensorAt (I := I) (M := M) g S x ![ζ, u, c] +
          covGradTensorAt (I := I) (M := M) g S x ![u, ζ, c] -
          covGradTensorAt (I := I) (M := M) g S x ![c, ζ, u]) := by
  unfold linearizedKoszulCovec
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  rw [vec3_update_two, vec3_update_two, vec3_update_zero]
  change (1 / 2 : ℝ) •
      ((covGradTensorAt (I := I) (M := M) g S x).toModel
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![ζ, u, c] i)) +
        (covGradTensorAt (I := I) (M := M) g S x).toModel
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![u, ζ, c] i)) -
        (covGradTensorAt (I := I) (M := M) g S x).toModel
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![c, ζ, u] i))) =
    1 / 2 *
      (covGradTensorAt (I := I) (M := M) g S x ![ζ, u, c] +
        covGradTensorAt (I := I) (M := M) g S x ![u, ζ, c] -
        covGradTensorAt (I := I) (M := M) g S x ![c, ζ, u])
  simp only [Tensor0SBundle.Tensor0SSpace.toModel_apply_tangent,
    Tensor0SBundle.Tensor0SSpace.eval_eq]
  ring

theorem koszulCovariantDerivative_eq_linearizedKoszulCovec
    (g : SmoothRiemannianMetric I M)
    (S : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) (a b c : TangentSpace I x) :
    koszulCovGradRaw (I := I) (M := M) g S x ![c, a, b] =
      linearizedKoszulCovec (I := I) (M := M) g S x a b c := by
  rw [koszulCovGradRaw_apply, linearizedKoszulCovec_apply]


noncomputable def connectionDiffLowered
    {Idx : Type*}
    (g : SmoothRiemannianMetric I M)
    (nabla nabla' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (frame : Idx → (x : M) → TangentSpace I x)
    (x : M) (i j l : Idx) : ℝ :=
  g.inner x
    ((nabla (frame j) x) (frame i x) - (nabla' (frame j) x) (frame i x))
    (frame l x)

section Derivative

variable [CompleteSpace E]

theorem two_mul_hasDerivAt_connectionDiffLowered_eq_cyclic_metricCovDeriv
    {D : Set ℝ} {t : ℝ}
    {g_s : ℝ → SmoothRiemannianMetric I M}
    {nabla_s : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {Idx : Type*}
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (i j l : Idx)
    (hLC : ∀ s ∈ D, IsLeviCivita (nabla_s s) (g_s s))
    (htf : IsTorsionFree (nabla_s t)) (htD : t ∈ D)
    (hunique : UniqueDiffWithinAt ℝ D t)
    {P H : Idx → Idx → Idx → ℝ}
    (hL : HasDerivWithinAt
      (fun s => connectionDiffLowered (I := I) (g_s s) (nabla_s s) (nabla_s t)
        frame x i j l) (P i j l) D t)
    (hHijl : HasDerivWithinAt
      (fun s => metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x i j l)
      (H i j l) D t)
    (hHjil : HasDerivWithinAt
      (fun s => metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x j i l)
      (H j i l) D t)
    (hHlij : HasDerivWithinAt
      (fun s => metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x l i j)
      (H l i j) D t) :
    2 * P i j l = H i j l + H j i l - H l i j := by
  have hEq : ∀ s ∈ D,
      2 * connectionDiffLowered (I := I) (g_s s) (nabla_s s) (nabla_s t)
          frame x i j l =
        metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x i j l +
          metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x j i l -
            metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x l i j := by
    intro s hs
    simpa [connectionDiffLowered] using
      two_mul_leviCivita_sub_connection_inner_eq_metricCovDeriv_sum
        (I := I) (g := g_s s) (nabla := nabla_s s) (nabla' := nabla_s t)
        (hLC s hs) htf frame hframe hu hx i j l
  have hLeft : HasDerivWithinAt
      (fun s => 2 * connectionDiffLowered (I := I) (g_s s) (nabla_s s) (nabla_s t)
        frame x i j l) (2 * P i j l) D t := by
    simpa using HasDerivWithinAt.const_mul (2 : ℝ) hL
  have hLeft' : HasDerivWithinAt
      (fun s => metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x i j l +
          metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x j i l -
            metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x l i j)
      (2 * P i j l) D t :=
    hLeft.congr (fun s hs => (hEq s hs).symm) ((hEq t htD).symm)
  have hRight : HasDerivWithinAt
      (fun s => metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x i j l +
          metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x j i l -
            metricCovDerivComp (I := I) (g_s s) (nabla_s t) frame x l i j)
      (H i j l + H j i l - H l i j) D t :=
    (hHijl.add hHjil).sub hHlij
  exact (hLeft'.derivWithin hunique).symm.trans (hRight.derivWithin hunique)

end Derivative

end Connection
end Geometry
end DifferentialGeometry
