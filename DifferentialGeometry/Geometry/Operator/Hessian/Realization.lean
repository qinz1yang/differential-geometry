module

public import DifferentialGeometry.Geometry.Connection.RicciIdentity.OneForm.Realization
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.Smoothness
public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

@[expose] public section

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def differential1FormFun (u : M -> Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  dualToCotangent (I := I) (mvfderiv (I := I) u x).toLinearMap

def duField (u : M -> Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  differential1FormFun (I := I) u x

def DuFieldRealizes (u : M -> Real)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1) : Prop :=
  ∀ x : M, du x = duField (I := I) u x

theorem duFun_contMDiff
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 1
    letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞))
    ContMDiff I (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, differential1FormFun (I := I) u p⟩ :
          TotalSpace (Tensor0SModel 1 Real E)
            (fun p : M => Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
              (I := I) (M := M) 1 p))) := by
  let _ := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  let _ := TangentBundle.contMDiffVectorBundle (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞))
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 p :=
    fun p : M => differential1FormFun (I := I) u p
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  let j : CoordinateIdx (𝕜 := Real) E := σ 0
  have hframe :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, coordinateFrameAt (I := I) x₀ j p⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀)
      (coordinateFrameAt_mem (I := I) x₀) j
  have hderiv :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun p : M =>
          mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)) x₀ :=
    mvfderiv_apply_contMDiffAt_of_section (I := I)
      (f := u) (X := coordinateFrameAt (I := I) x₀ j)
      hu.contMDiffAt hframe
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with p hp
  have hslot :
      (fun a : Fin 1 =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p
            (b (σ a))) =
        fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ j p := by
    funext a
    fin_cases a
    have hp_source : p ∈ (chartAt H x₀).source := by
      simpa [coordinateFrameSet, coordinateTrivializationAt] using hp
    rw [coordinateFrameAt_apply_of_mem (I := I) (x₀ := x₀) (x := p) hp j]
    convert congrArg
      (fun L : E →L[Real] TangentSpace I p => L (b j))
      (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real) hp_source) using 1
    all_goals rfl
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 1 Real E)
      (Bundle.continuousMultilinearMap Real 1 E (TangentSpace I : M -> Type _)) x₀
      ⟨p, F p⟩).2)
      (fun a : Fin 1 => b (σ a)) =
    mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)
  change (tensor0SSpaceFiberContinuousLinearEquiv
      (I := I) (M := M) 1 p (F p)).compContinuousLinearMap
      (fun _ : Fin 1 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p)
      (fun a : Fin 1 => b (σ a)) =
    mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hslot]
  simp [F, differential1FormFun, mvfderiv, NormedSpace.fromTangentSpace]
  rfl

noncomputable def duSec
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    OneFormSection (I := I) (M := M) := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  exact ⟨fun x : M => differential1FormFun (I := I) u x,
    duFun_contMDiff (I := I) u hu⟩

@[simp]
theorem duSec_apply
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    duSec (I := I) u hu x = differential1FormFun (I := I) u x := by
  rfl

theorem duSec_realizes
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    DuFieldRealizes (I := I) u (duSec (I := I) u hu) := by
  intro x
  simp [duField]

theorem differential1FormFun_apply_eq_mvfderiv
    (u : M -> Real) (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) u x (fun _ : Fin 1 => v) =
      mvfderiv (I := I) u x v := by
  simp [differential1FormFun, mvfderiv, NormedSpace.fromTangentSpace]

theorem dphi_apply_smooth
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _)) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : M => mvfderiv (I := I) u p (Y p)) := by
  let du : OneFormSection (I := I) (M := M) := duSec (I := I) u hu
  let Slots : Fin 1 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun _ => Y
  have hraw :=
    TensorMultilinear.contMDiff_tensor0SField_apply (I := I) (M := M) du Slots
  have hfun :
      (fun p : M => du p (fun i : Fin 1 => Slots i p)) =
        fun p : M => mvfderiv (I := I) u p (Y p) := by
    funext p
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) u p (Y p)
  simpa [hfun] using hraw

theorem dphi_apply_mdiffAt
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => mvfderiv (I := I) u p (Y p)) x :=
  (dphi_apply_smooth (I := I) u hu Y).contMDiffAt.mdifferentiableAt (by simp)

theorem differential1FormFun_apply_eq_inner_gradientFun
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) u x (fun _ : Fin 1 => v) =
      g.inner x (gradientFun (I := I) g u x) v := by
  rw [differential1FormFun_apply_eq_mvfderiv]
  exact (inner_gradientFun (I := I) g u x v).symm

noncomputable def nablaDuAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 cov X du x

def hessianAt
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  Hess x

def HessianRealizesNablaDuAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M) : Prop :=
  ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
      (Y : TangentSpace I x),
    Hess x (vec2 (X x) Y) =
      nablaDuAt (I := I) cov X du x (fun _ : Fin 1 => Y)

theorem nablaDu_eq_hessian
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du Hess x)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (Y : TangentSpace I x) :
    nablaDuAt (I := I) cov X du x (fun _ : Fin 1 => Y) =
      Hess x (vec2 (X x) Y) :=
  (hHess X Y).symm

theorem hessianRealizesNablaDuAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → D σ x = C σ x)
    (du : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 1)
    (Hess : (y : M) → Tensor0SSpace (𝕜 := ℝ) (I := I) 2 y) :
    HessianRealizesNablaDuAt (I := I) D du Hess x ↔
      HessianRealizesNablaDuAt (I := I) C du Hess x := by
  have hNabla (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
      nablaDuAt (I := I) D X du x = nablaDuAt (I := I) C X du x := by
    have hΓ : DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChart
        (I := I) D X x (extChartAt I x x) =
        DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChart
          (I := I) C X x (extChartAt I x x) := by
      ext v
      rw [DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChart_apply_of_mem
        D X x (mem_extChartAt_target x),
        DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChart_apply_of_mem
          C X x (mem_extChartAt_target x)]
      rw [extChartAt_to_inv (I := I) x]
      rw [hDC _ (DifferentialGeometry.TensorLieDeriv.mdifferentiableAt_tangentConstInChart_of_mem
        v (mem_baseSet_trivializationAt E (TangentSpace I) x))]
    unfold nablaDuAt nabla0SFun
      DifferentialGeometry.TensorLieDeriv.mcovariantDerivTensor0SFromConnection
      DifferentialGeometry.TensorLieDeriv.mcovariantDerivTensor0SWithinFromConnection
      DifferentialGeometry.TensorLieDeriv.mcovariantDerivTensor0SWithin
      DifferentialGeometry.TensorLieDeriv.covariantDerivTensor0SModelWithin
    rw [hΓ]
  unfold HessianRealizesNablaDuAt
  simp_rw [hNabla]

theorem hess_of_nabla
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M)
    (h : NablaOneFormRealizesAt (I := I) cov du Hess x) :
    HessianRealizesNablaDuAt (I := I) cov du Hess x := by
  intro X Y
  simpa [nablaDuAt] using h X Y

noncomputable def hessianSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    TwoTensorSection (I := I) (M := M) :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 cov (duSec (I := I) u hu)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 cov hcov (duSec (I := I) u hu))

@[simp]
theorem hessianSec_apply
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    hessianSec (I := I) cov hcov u hu x =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu) x := by
  rfl

theorem hessianSec_nabla
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    NablaOneFormRealizes (I := I) cov (duSec (I := I) u hu)
      (hessianSec (I := I) cov hcov u hu) := by
  intro x X Y
  have hreal :=
    totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 cov (duSec (I := I) u hu)
      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        1 cov hcov (duSec (I := I) u hu))
  have h := TotalNabla0SRealizes.apply (I := I) hreal X x (fun _ : Fin 1 => Y)
  have hslots :
      Fin.cons (X x) (fun _ : Fin 1 => Y) = vec2 (I := I) (X x) Y := by
    funext a
    fin_cases a <;> rfl
  rw [← hslots]
  simpa [hessianSec, nablaDuAt] using h

theorem hessianSec_congr
    [T2Space M]
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞) {x : M}
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → D σ x = C σ x)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    hessianSec (I := I) D hD u hu x = hessianSec (I := I) C hC u hu x := by
  have hΓ : DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL
      (I := I) D x (extChartAt I x x) =
      DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL
        (I := I) C x (extChartAt I x x) := by
    ext X v
    rw [DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_mem
      D x (mem_extChartAt_target x),
      DifferentialGeometry.TensorLieDeriv.connectionEndomorphismInChartL_apply_of_mem
        C x (mem_extChartAt_target x)]
    rw [extChartAt_to_inv (I := I) x]
    rw [hDC _ (DifferentialGeometry.TensorLieDeriv.mdifferentiableAt_tangentConstInChart_of_mem
      v (mem_baseSet_trivializationAt E (TangentSpace I) x))]
  change totalNabla0SFun 1 D (duSec (I := I) u hu) x =
    totalNabla0SFun 1 C (duSec (I := I) u hu) x
  unfold totalNabla0SFun
  rw [hΓ]

theorem hessSec_inner_cov
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov g)
    (f : M -> Real) (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (x : M) (v w : TangentSpace I x) :
    hessianSec (I := I) cov hcov f hf x (vec2 (I := I) v w) =
      g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) v) w := by
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w).choose
  let G : (y : M) -> TangentSpace I y :=
    fun y => gradientFun (I := I) g f y
  have hX : X x = v :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v).choose_spec
  have hY : Y x = w :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w).choose_spec
  have hYm : MDiffAt (T% fun y : M => Y y) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hGm : MDiffAt (T% fun y : M => G y) x :=
    gradientFun_mdiffAt (I := I) g hf x
  have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X x) hGm hYm
  have hmetric_ext :
      mvfderiv (I := I) (fun y : M => g.inner y (G y) (Y y)) x (X x) =
        g.inner x (cov G x (X x)) (Y x) +
          g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
    exact hmetric
  have hnabla_eval :
      nablaDuAt (I := I) cov X (duSec (I := I) f hf) x
          (fun _ : Fin 1 => Y x) =
        mvfderiv (I := I)
            (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) x
            (X x) -
          duSec (I := I) f hf x
            (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) := by
    simpa [nablaDuAt] using
      nabla0SFun_one_eval_smooth_slots (I := I) cov X Y
        (duSec (I := I) f hf) x
  have hdu :
      (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) =
        fun y : M => g.inner y (G y) (Y y) := by
    funext y
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g f y (Y y)
  have hcorr :
      duSec (I := I) f hf x
          (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) =
        g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun
      (I := I) g f x ((cov (fun y : M => Y y) x) (X x))
  calc
    hessianSec (I := I) cov hcov f hf x (vec2 (I := I) v w) =
        hessianSec (I := I) cov hcov f hf x
          (vec2 (I := I) (X x) (Y x)) := by rw [hX, hY]
    _ = nablaDuAt (I := I) cov X (duSec (I := I) f hf) x
          (fun _ : Fin 1 => Y x) :=
      (hessianSec_nabla (I := I) cov hcov f hf) x X (Y x)
    _ = mvfderiv (I := I)
          (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) x
          (X x) -
        duSec (I := I) f hf x
          (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) := hnabla_eval
    _ = mvfderiv (I := I) (fun y : M => g.inner y (G y) (Y y)) x (X x) -
        g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
      rw [hdu, hcorr]
    _ = g.inner x (cov G x (X x)) (Y x) := by
      rw [hmetric_ext]
      ring
    _ = g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) v) w := by
      rw [hX, hY]


variable [T2Space M]

theorem laplacian_eq_metricTrace_hessian
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible cov g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f) (x : M) :
    laplacian (I := I) cov g f x =
      metricTracePair0SAt (I := I) g
        (hessianSec (I := I) cov hcov f hf x) := by
  classical
  let basis :
      Module.Basis (CoordinateIdx (𝕜 := Real) E) Real (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) g x basis gInv :=
    DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x
  unfold laplacian divergence
  rw [linearMap_trace_eq_sum_inv_inner_apply (I := I) g x basis gInv hinv
    ((cov (fun y : M => gradientFun (I := I) g f y) x).toLinearMap)]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv
    (hessianSec (I := I) cov hcov f hf x)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessSec_inner_cov (I := I) cov hcov g hmc f hf x (basis i) (basis j)]
  rfl

end DifferentialGeometry.Geometry.Operator
