module

public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.TimeDerivative
public import DifferentialGeometry.Geometry.Connection.AlongCurveHom
public import DifferentialGeometry.Geometry.Connection.HomBundle.Basic
public import DifferentialGeometry.Geometry.Connection.Trivial
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.Smoothness
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.Basic
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion

@[expose] public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

def hessian (cov : CovariantDerivative I F V)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (σ : ∀ x, V x) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
    I M E (TangentSpace I) F V base cov (cov σ) x

theorem hessian_apply (cov : CovariantDerivative I F V)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : ∀ x, V x} {Y : ∀ x, TangentSpace I x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (X : TangentSpace I x) :
    cov.hessian base σ x X (Y x) =
      cov (fun y => cov σ y (Y y)) x X - cov σ x (base Y x X) := by
  let W := FiberBundle.extend E X
  have hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% W) x :=
    FiberBundle.mdifferentiableAt_extend ..
  have hWx : W x = X := by simp [W]
  rw [hessian, ← hWx]
  exact
    DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
      I M E (TangentSpace I) F V base cov (cov σ) hDσ hW hY

theorem hessian_congr
    (D C : CovariantDerivative I F V)
    (B A : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hDC : ∀ (σ : (y : M) → V y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    (hBA : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → B σ x = A σ x)
    {σ : (y : M) → V y}
    (hσ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y) :
    D.hessian B σ x = C.hessian A σ x := by
  classical
  have hEq : ∀ᶠ y in 𝓝 x, D σ y = C σ y := hσ.mono fun y hy => hDC σ y hy
  have hTotal :
      (fun y => (⟨y, D σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) =ᶠ[𝓝 x]
      (fun y => (⟨y, C σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) :=
    hEq.mono fun y hy => congrArg (fun L => TotalSpace.mk' (E →L[ℝ] F) y L) hy
  by_cases hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, D σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x
  · have hCσ := hTotal.mdifferentiableAt_iff.mp hDσ
    ext X Y
    let Z := FiberBundle.extend E Y
    have hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Z) x :=
      FiberBundle.mdifferentiableAt_extend ..
    have hZx : Z x = Y := by simp [Z]
    rw [← hZx, hessian_apply D B hDσ hZ, hessian_apply C A hCσ hZ]
    have hDZ := hDσ.clm_bundle_apply hZ
    have hCZ := hCσ.clm_bundle_apply hZ
    have hEqZ : ∀ᶠ y in 𝓝 x, D σ y (Z y) = C σ y (Z y) :=
      hEq.mono fun y hy => congrArg (fun L => L (Z y)) hy
    rw [hDC _ x hDZ,
      C.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hDZ hCZ Filter.univ_mem hEqZ,
      hEq.self_of_nhds, hBA Z hZ]
  · have hCσ : ¬ MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
        (fun y => (⟨y, C σ y⟩ : TotalSpace (E →L[ℝ] F)
          (fun y => TangentSpace I y →L[ℝ] V y))) x :=
      fun h => hDσ (hTotal.mdifferentiableAt_iff.mpr h)
    change DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGenFun
        I M E (TangentSpace I) F V B D (D σ) x =
      DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGenFun
        I M E (TangentSpace I) F V A C (C σ) x
    simp only [DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGenFun,
      DifferentialGeometry.HomConnectionGen.MDiffAtHom, hDσ, hCσ, dite_false]

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

theorem hessian_apply_of_contMDiffAt (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : ∀ x, V x} {Y : ∀ x, TangentSpace I x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (X : TangentSpace I x) :
    cov.hessian base σ x X (Y x) =
      cov (fun y => cov σ y (Y y)) x X - cov σ x (base Y x X) := by
  exact cov.hessian_apply base
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)) hY X

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem hessian_mem_of_isCovariantlyInvariant
    (cov : CovariantDerivative I F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : ∀ x, Submodule ℝ (V x))
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S)
    (s : Cₛ^∞⟮I; F, V⟯) {x : M} {U : Set M}
    (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ y ∈ U, s y ∈ S y)
    (X Y : TangentSpace I x) : cov.hessian base s x X Y ∈ S x := by
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  have hcovs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, cov s y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) :=
    contMDiffOn_univ.mp
      (hcov.contMDiff.contMDiff (by simpa using s.contMDiff.contMDiffOn))
  let u : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y => cov s y (Z y), hcovs.clm_bundle_apply Z.contMDiff⟩
  have hu : ∀ y ∈ U, u y ∈ S y := by
    intro y hy
    exact hS.covariantDerivative_mem s hU hs hy (Z y)
  rw [← hZ, cov.hessian_apply base (hcovs.mdifferentiableAt (by simp)) Z.mdifferentiableAt]
  exact (S x).sub_mem
    (hS.covariantDerivative_mem u hU hu hxU X)
    (hS.covariantDerivative_mem s hU hs hxU (base Z x X))

theorem derivAlongWithin_derivAlongWithin_section
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {γ : ℝ → M} {σ : ∀ x, V x} {J : Set ℝ} {t : ℝ}
    (hJ : J ∈ 𝓝 t)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) (γ t)) :
    let velocity := fun r => mfderivWithin 𝓘(ℝ, ℝ) I γ J r
      ((NormedSpace.fromTangentSpace r).symm 1)
    cov.derivAlongWithin γ
        (fun r => cov.derivAlongWithin γ (fun u => σ (γ u)) J r) J t =
      cov.hessian base σ (γ t) (velocity t) (velocity t) +
        cov σ (γ t) (base.derivAlongWithin γ velocity J t) := by
  dsimp only
  let velocity := fun r => mfderivWithin 𝓘(ℝ, ℝ) I γ J r
    ((NormedSpace.fromTangentSpace r).symm 1)
  have hDσ := (hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)
  have hDγ := hγ.mdifferentiableAt (by norm_num)
  have hA : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun r => (⟨γ r, cov σ (γ r)⟩ : TotalSpace (E →L[ℝ] F)
        (fun x => TangentSpace I x →L[ℝ] V x))) J t :=
    (hDσ.comp t hDγ).mdifferentiableWithinAt
  have hv : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun r => (⟨γ r, velocity r⟩ : TangentBundle I M)) J t := by
    have h := hγ.time_mfderiv (m := 1) (by norm_num)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (h.mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [eventually_mem_nhds_iff.mpr hJ] with r hr
    simp only [velocity, mfderivWithin_of_mem_nhds hr]
  have hσnear : ∀ᶠ y in 𝓝 (γ t), MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have hγnear : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hr => hr.mdifferentiableAt (by simp))
  have heq : ∀ᶠ r in 𝓝 t,
      cov.derivAlongWithin γ (fun u => σ (γ u)) J r = cov σ (γ r) (velocity r) := by
    filter_upwards [hγ.continuousAt hσnear, hγnear] with r hσr hγr
    exact cov.derivAlongWithin_section hγr.mdifferentiableWithinAt hσr
  rw [cov.derivAlongWithin_congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds)
    (cov.derivAlongWithin_section hDγ.mdifferentiableWithinAt
      (hσ.mdifferentiableAt (by norm_num)))]
  rw [derivAlongWithin_clm_apply base cov γ (fun r => cov σ (γ r)) velocity hA hv]
  rw [derivAlongWithin_section _ hDγ.mdifferentiableWithinAt hDσ]
  rfl

end CovariantDerivative

namespace DifferentialGeometry.HomConnectionGen

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem homBundleCovariantDerivativeGen_hessian_isSymmetric_of_eventually
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    {x : M} (hA : ∀ᶠ y in 𝓝 x, (A y : V y →ₗ[ℝ] V y).IsSymmetric)
    (X Y : TangentSpace I x) :
    (((homBundleCovariantDerivativeGen I M F V F V cov cov).hessian base A x X Y :
      V x →L[ℝ] V x) : V x →ₗ[ℝ] V x).IsSymmetric := by
  let : ∀ y, FiniteDimensional ℝ (V y) :=
    fun y => VectorBundle.finiteDimensional ℝ F V y
  let : ∀ y, CompleteSpace (V y) := fun y => FiniteDimensional.complete ℝ (V y)
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hA
  have h := CovariantDerivative.hessian_mem_of_isCovariantlyInvariant
    (homBundleCovariantDerivativeGen I M F V F V cov cov) base
    (fun y => selfAdjoint.submodule ℝ (V y →L[ℝ] V y))
    (homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint cov hcov)
    A hUopen hxU
    (fun y hy => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hU hy)) X Y
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h

end DifferentialGeometry.HomConnectionGen

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem hessian_add_apply_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ} {x : M}
    (h₁ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f₁ x)
    (h₂ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f₂ x) (u w : TangentSpace I x) :
    (CovariantDerivative.trivial I M ℝ).hessian (leviCivitaConnection g)
        (fun y => f₁ y + f₂ y) x u w =
      (CovariantDerivative.trivial I M ℝ).hessian (leviCivitaConnection g) f₁ x u w +
        (CovariantDerivative.trivial I M ℝ).hessian (leviCivitaConnection g) f₂ x u w := by
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend ..
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have h₁₂ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => f₁ y + f₂ y) x := h₁.add h₂
  have hD₁ := mdiffAtCotangent_mvfderiv_of_contMDiffAt h₁
  have hD₂ := mdiffAtCotangent_mvfderiv_of_contMDiffAt h₂
  have hD₁₂ := mdiffAtCotangent_mvfderiv_of_contMDiffAt h₁₂
  have hpair₁ : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (I := I) f₁ y (W y)) x :=
    mdifferentiableAt_pairing hD₁ hW
  have hpair₂ : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (I := I) f₂ y (W y)) x :=
    mdifferentiableAt_pairing hD₂ hW
  have hpair₁₂ : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (I := I) (fun z => f₁ z + f₂ z) y (W y)) x :=
    mdifferentiableAt_pairing hD₁₂ hW
  have houter :
      (fun y => mvfderiv (I := I) (fun z => f₁ z + f₂ z) y (W y)) =ᶠ[𝓝 x]
        (fun y => mvfderiv (I := I) f₁ y (W y) + mvfderiv (I := I) f₂ y (W y)) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h₁,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h₂] with y hy₁ hy₂
    exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (W y))
      (mvfderiv_fun_add (hy₁.mdifferentiableAt (by simp))
        (hy₂.mdifferentiableAt (by simp)))
  rw [← hWx]
  rw [CovariantDerivative.hessian_apply (cov := CovariantDerivative.trivial I M ℝ)
        (base := leviCivitaConnection g) (σ := fun y => f₁ y + f₂ y) hD₁₂ hW u,
    CovariantDerivative.hessian_apply (cov := CovariantDerivative.trivial I M ℝ)
        (base := leviCivitaConnection g) (σ := f₁) hD₁ hW u,
    CovariantDerivative.hessian_apply (cov := CovariantDerivative.trivial I M ℝ)
        (base := leviCivitaConnection g) (σ := f₂) hD₂ hW u]
  simp only [CovariantDerivative.trivial_apply]
  rw [DifferentialGeometry.Tensor.Coordinates.oneForm_mvfderiv_congr_eventually u houter]
  change (mvfderiv (I := I)
      ((fun y => mvfderiv (I := I) f₁ y (W y)) +
        (fun y => mvfderiv (I := I) f₂ y (W y))) x) u -
      mvfderiv (I := I) (fun y => f₁ y + f₂ y) x ((leviCivitaConnection g) W x u) =
    ((mvfderiv (I := I) (fun y => mvfderiv (I := I) f₁ y (W y)) x) u -
      mvfderiv (I := I) f₁ x ((leviCivitaConnection g) W x u)) +
    ((mvfderiv (I := I) (fun y => mvfderiv (I := I) f₂ y (W y)) x) u -
      mvfderiv (I := I) f₂ x ((leviCivitaConnection g) W x u))
  rw [mvfderiv_add hpair₁ hpair₂,
    show (fun y => f₁ y + f₂ y) = f₁ + f₂ from rfl,
    mvfderiv_add (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))]
  simp only [add_apply]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma fin_cons_vec2 {x : M} (U V : TangentSpace I x) :
    Fin.cons U (fun _ : Fin 1 => V) = vec2 (I := I) U V := by
  funext i
  fin_cases i
  · rfl
  · change V = V
    rfl

theorem hessian_symm_of_torsionFree
    [h1 : IsManifold I 1 M] [h2 : IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hTF : IsTorsionFree (I := I) cov) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M} (U V : TangentSpace I x) :
    totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov (DifferentialGeometry.Geometry.Operator.duSec (I := I) u hu) x
        (vec2 (I := I) U V) =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov (DifferentialGeometry.Geometry.Operator.duSec (I := I) u hu) x
        (vec2 (I := I) V U) := by
  classical
  let du := DifferentialGeometry.Geometry.Operator.duSec (I := I) (M := M) u hu
  obtain ⟨X, hXx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Y, hYx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have hXmd : MDiffAt (T% (fun p : M => X p)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYmd : MDiffAt (T% (fun p : M => Y p)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hX2 :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (minSmoothness ℝ 2)
        (T% (fun p : M => X p)) x := by
    exact X.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hY2 :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (minSmoothness ℝ 2)
        (T% (fun p : M => Y p)) x := by
    exact Y.contMDiff.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hu2 : ContMDiffAt I 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) u x := by
    exact hu.contMDiffAt.of_le (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  let covYX : TangentSpace I x := (cov (fun p : M => Y p) x) (X x)
  let covXY : TangentSpace I x := (cov (fun p : M => X p) x) (Y x)
  let bracket : TangentSpace I x :=
    VectorField.mlieBracket I (fun p : M => X p) (fun p : M => Y p) x
  have hvecUV : Fin.cons U (fun _ : Fin 1 => V) = vec2 (I := I) U V :=
    fin_cons_vec2 U V
  have hvecVU : Fin.cons V (fun _ : Fin 1 => U) = vec2 (I := I) V U :=
    fin_cons_vec2 V U
  have hleft :
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          1 cov du x (vec2 (I := I) U V) =
        nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          1 cov X du x (fun _ : Fin 1 => Y x) := by
    simpa [du, hXx, hYx, hvecUV] using
      (totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) 1 cov X du x (fun _ : Fin 1 => Y x))
  have hright :
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          1 cov du x (vec2 (I := I) V U) =
        nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          1 cov Y du x (fun _ : Fin 1 => X x) := by
    simpa [du, hXx, hYx, hvecVU] using
      (totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) 1 cov Y du x (fun _ : Fin 1 => X x))
  have hleft_eval :
      nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov X du x (fun _ : Fin 1 => Y x) =
        mvfderiv (I := I) (fun p : M => du p (fun _ : Fin 1 => Y p)) x (X x) -
          du x (fun _ : Fin 1 => covYX) := by
    simpa [covYX] using
      DifferentialGeometry.Tensor.Coordinates.nabla0SFun_one_eval_smooth_slots
        (I := I) cov X Y du x
  have hright_eval :
      nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov Y du x (fun _ : Fin 1 => X x) =
        mvfderiv (I := I) (fun p : M => du p (fun _ : Fin 1 => X p)) x (Y x) -
          du x (fun _ : Fin 1 => covXY) := by
    simpa [covXY] using
      DifferentialGeometry.Tensor.Coordinates.nabla0SFun_one_eval_smooth_slots
        (I := I) cov Y X du x
  have hdu : DuFieldRealizes (I := I) u du := by
    simpa [du] using
      DifferentialGeometry.Geometry.Operator.duSec_realizes (I := I) (M := M) u hu
  have hduY_fun :
      (fun p : M => du p (fun _ : Fin 1 => Y p)) =
        fun p : M => mvfderiv (I := I) u p (Y p) := by
    funext p
    rw [hdu p]
    simp [duField, differential1FormFun_apply_eq_mvfderiv]
  have hduX_fun :
      (fun p : M => du p (fun _ : Fin 1 => X p)) =
        fun p : M => mvfderiv (I := I) u p (X p) := by
    funext p
    rw [hdu p]
    simp [duField, differential1FormFun_apply_eq_mvfderiv]
  have hscalar :
      mvfderiv (I := I) (fun p : M => du p (fun _ : Fin 1 => Y p)) x (X x) -
          mvfderiv (I := I) (fun p : M => du p (fun _ : Fin 1 => X p)) x (Y x) =
        mvfderiv (I := I) u x bracket := by
    rw [hduY_fun, hduX_fun]
    exact (DifferentialGeometry.mvfderiv_apply_mlieBracket
      (I := I) (fun p : M => X p) (fun p : M => Y p) u x hX2 hY2 hu2).symm
  have htorsion : covYX - covXY = bracket := by
    simpa [covYX, covXY, bracket] using
      torsion_free_apply (I := I) hTF (x := x)
        (X := fun p : M => X p) (Y := fun p : M => Y p) hXmd hYmd
  have hcorr :
      du x (fun _ : Fin 1 => covYX) -
          du x (fun _ : Fin 1 => covXY) =
        mvfderiv (I := I) u x bracket := by
    rw [hdu x]
    simp only [duField, differential1FormFun_apply_eq_mvfderiv]
    unfold mvfderiv
    rw [← map_sub, htorsion]
  rw [hleft, hright, hleft_eval, hright_eval]
  linarith

theorem hessian_symm_apply_of_torsionFree
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hTF : IsTorsionFree (I := I) cov) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M}
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov X (DifferentialGeometry.Geometry.Operator.duSec (I := I) u hu) x
        (fun _ : Fin 1 => Y x) =
      nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        1 cov Y (DifferentialGeometry.Geometry.Operator.duSec (I := I) u hu) x
        (fun _ : Fin 1 => X x) := by
  let du := DifferentialGeometry.Geometry.Operator.duSec (I := I) (M := M) u hu
  have h := hessian_symm_of_torsionFree cov hTF hu (X x) (Y x)
  rw [← fin_cons_vec2 (I := I) (X x) (Y x),
      ← fin_cons_vec2 (I := I) (Y x) (X x)] at h
  rw [totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) 1 cov X du x (fun _ : Fin 1 => Y x),
      totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) 1 cov Y du x (fun _ : Fin 1 => X x)] at h
  exact h

theorem hessian_symm_of_torsionFree_at
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hTF : IsTorsionFree (I := I) cov) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) 2 u x)
    (hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (U V : TangentSpace I x) :
    ((cotangentCov cov).toFun (mvfderiv (I := I) u) x U) V =
      ((cotangentCov cov).toFun (mvfderiv (I := I) u) x V) U := by
  classical
  obtain ⟨X, hX⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Y, hY⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have hθ : MDiffAtCotangent (mvfderiv (I := I) u) x :=
    mdiffAtCotangent_mvfderiv_of_contMDiffAt hu
  have hXmd : MDiffAt (T% (fun y : M => X y)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYmd : MDiffAt (T% (fun y : M => Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpX := cotangentCov_dualPairing (cov := cov) hθ hYmd (X x)
  have hpY := cotangentCov_dualPairing (cov := cov) hθ hXmd (Y x)
  have hfound := DifferentialGeometry.Geometry.Connection.mvfderiv_apply_mlieBracket
    (I := I) (x := x) (X := fun y : M => X y) (Y := fun y : M => Y y)
    hXmd hYmd hu hx_int
  have hbr : cov (fun y : M => Y y) x (X x) - cov (fun y : M => X y) x (Y x) =
      VectorField.mlieBracket I (fun y : M => X y) (fun y : M => Y y) x :=
    torsion_free_apply (I := I) hTF (x := x)
      (X := fun y : M => X y) (Y := fun y : M => Y y) hXmd hYmd
  have hcovdiff :
      mvfderiv (I := I) u x (cov (fun y : M => Y y) x (X x)) -
        mvfderiv (I := I) u x (cov (fun y : M => X y) x (Y x)) =
      mvfderiv (I := I) u x
        (VectorField.mlieBracket I (fun y : M => X y) (fun y : M => Y y) x) := by
    rw [← map_sub, hbr]
  rw [← hX, ← hY]
  linarith [hpX, hpY, hfound, hcovdiff]

end DifferentialGeometry.Geometry.Connection
