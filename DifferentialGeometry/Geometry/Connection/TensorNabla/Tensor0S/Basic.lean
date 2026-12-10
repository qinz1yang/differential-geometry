module

public import DifferentialGeometry.Geometry.Connection.HomBundle.Basic
public import DifferentialGeometry.Geometry.Connection.Realization.Tensor0SCurriedSection
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Multilinear

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S


variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def tensor0SCovariantDerivativeZeroFun
    (T : Π x : M, Tensor0SSpace 0 I x) (x : M) :
    TangentSpace I x →L[ℝ] Tensor0SSpace 0 I x :=
  ((Tensor0SBridge.tensor0Iso I M x).symm.toContinuousLinearMap).comp
    (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem tensor0SCovariantDerivative_zero_fun_apply
    (T : Π x : M, Tensor0SSpace 0 I x) (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivativeZeroFun I M T x v =
      (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x v) := rfl

noncomputable def tensor0SCovariantDerivativeSuccFun {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x : M) :
    TangentSpace I x →L[ℝ] Tensor0SSpace (s+1) I x :=
  ((tensor0SCurry (I := I) (M := M) s x).symm.toContinuousLinearMap).comp
    (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
      (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
      cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem tensor0SCovariantDerivative_succ_fun_apply {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivativeSuccFun I M cov_TM cov_s T x v =
      (tensor0SCurry (I := I) (M := M) s x).symm
        (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
          (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
          cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x v) := rfl
noncomputable def tensor0SCovariantDerivativeZero
    :
    CovariantDerivative I (Tensor0SModel 0 ℝ E) (fun x : M => Tensor0SSpace 0 I x) where
  toFun := tensor0SCovariantDerivativeZeroFun I M
  isCovariantDerivativeOnUniv := {
    add := by
      intro T₁ T₂ x hT₁ hT₂ _hx
      have hT₁_scalar : MDifferentiableAt I 𝓘(ℝ, ℝ) (Tensor0SBridge.scalarFn I M T₁) x :=
        (mdifferentiableAt_scalarFn_iff_section I M T₁).mpr hT₁
      have hT₂_scalar : MDifferentiableAt I 𝓘(ℝ, ℝ) (Tensor0SBridge.scalarFn I M T₂) x :=
        (mdifferentiableAt_scalarFn_iff_section I M T₂).mpr hT₂
      refine ContinuousLinearMap.ext (fun v => ?_)
      change (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M (T₁ + T₂)) x v) =
        (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T₁) x v) +
        (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T₂) x v)
      rw [scalarFn_add I M T₁ T₂, mvfderiv_add hT₁_scalar hT₂_scalar]
      change (Tensor0SBridge.tensor0Iso I M x).symm
        ((mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T₁) x v +
         mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T₂) x v : ℝ)) = _
      exact map_add (Tensor0SBridge.tensor0Iso I M x).symm _ _
    leibniz := by
      intro T g x hT hg _hx
      have hT_scalar : MDifferentiableAt I 𝓘(ℝ, ℝ) (Tensor0SBridge.scalarFn I M T) x :=
        (mdifferentiableAt_scalarFn_iff_section I M T).mpr hT
      refine ContinuousLinearMap.ext (fun v => ?_)
      change (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M (g • T)) x v) =
        (g x • tensor0SCovariantDerivativeZeroFun I M T x +
          (mvfderiv (I := I) g x).smulRight (T x)) v
      rw [show Tensor0SBridge.scalarFn I M (g • T) = g • Tensor0SBridge.scalarFn I M T by
        funext y
        exact ContinuousLinearEquiv.map_smul (Tensor0SBridge.tensor0Iso I M y) (g y) (T y)]
      rw [mvfderiv_smul hg hT_scalar]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [map_add, map_smul, map_smul]
      rw [show (Tensor0SBridge.tensor0Iso I M x).symm (Tensor0SBridge.scalarFn I M T x) = T x by
        change (Tensor0SBridge.tensor0Iso I M x).symm (Tensor0SBridge.tensor0Iso I M x (T x)) = T x
        exact (Tensor0SBridge.tensor0Iso I M x).symm_apply_apply (T x)]
      rfl
  }

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SCov_zero_scalar_at_Y
    (T : Π x : M, Tensor0SSpace 0 I x)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun y => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun x : M => Tensor0SSpace 0 I x) y (T y)))
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x (Y x)) := by
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Tensor0SBridge.scalarFn I M T) :=
    (contMDiff_scalarFn_iff_section I M T).mpr hT
  let fscalar : C^∞⟮I, M; ℝ⟯ := ⟨Tensor0SBridge.scalarFn I M T, fun x => hscalar.contMDiffAt⟩
  have h_extDeriv_section :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => (TangentSpace I x →L[ℝ] (Bundle.Trivial M ℝ) x))
        x (mvfderiv (I := I) fscalar x)) :=
    contMDiff_mvfderiv_section I M fscalar
  let d_fscalar : Cₛ^∞⟮I; E →L[ℝ] ℝ, (Bundle.dual ℝ (TangentSpace I : M → Type _))⟯ :=
    ⟨fun x => mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x, h_extDeriv_section⟩
  have := contMDiff_dual_apply_section I M d_fscalar Y
  simpa [d_fscalar] using this

noncomputable instance tensor0SCovariantDerivative_zero_contMDiff
    :
    ContMDiffCovariantDerivative (tensor0SCovariantDerivativeZero I M) ∞ where
  contMDiff := {
    contMDiff := by
      intro T hT
      have hT_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
          (fun x => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
            (E := fun x : M => Tensor0SSpace 0 I x) x (T x)) := by
        rw [show (∞ : WithTop ℕ∞) = ∞ + 1 from by simp] at hT
        rwa [← contMDiffOn_univ]
      rw [contMDiffOn_univ]
      apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
        (V₁ := TangentSpace I)
        (V₂ := fun x : M => Tensor0SSpace 0 I x)
        (φ := fun x => tensor0SCovariantDerivativeZeroFun I M T x)
      intro Y
      have h_scalar_at_Y := tensor0SCov_zero_scalar_at_Y I M T hT_smooth Y
      let f : C^∞⟮I, M; ℝ⟯ :=
        ⟨fun x => mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x (Y x),
         fun x => h_scalar_at_Y.contMDiffAt⟩
      have h_iso_scalar : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
          (fun x => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
            (E := fun x : M => Tensor0SSpace 0 I x) x
            (tensor0SCovariantDerivativeZeroFun I M T x (Y x))) := by
        let S : Π x : M, Tensor0SSpace 0 I x :=
          fun x => tensor0SCovariantDerivativeZeroFun I M T x (Y x)
        have h_scalarFn_eq : Tensor0SBridge.scalarFn I M S = (f : M → ℝ) := by
          funext x
          change Tensor0SBridge.tensor0Iso I M x ((Tensor0SBridge.tensor0Iso I M x).symm
            (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x (Y x))) = _
          exact (Tensor0SBridge.tensor0Iso I M x).apply_symm_apply
            (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x (Y x))
        have h_scalarFn_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Tensor0SBridge.scalarFn I M S) := by
          rw [h_scalarFn_eq]; exact f.contMDiff
        exact (contMDiff_scalarFn_iff_section (I := I) (M := M) S).mp h_scalarFn_smooth
      exact h_iso_scalar
  }

noncomputable def tensor0SCovariantDerivativeSucc {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    :
    letI _h_top : TopologicalSpace (TotalSpace (Tensor0SModel (s + 1) ℝ E)
        (fun x : M => Tensor0SSpace (s + 1) I x)) :=
      tensor0SBundleTopology (s + 1)
    letI _h_fib : FiberBundle (Tensor0SModel (s + 1) ℝ E)
        (fun x : M => Tensor0SSpace (s + 1) I x) :=
      tensor0SBundleFiber (s + 1)
    CovariantDerivative I (Tensor0SModel (s+1) ℝ E)
      (fun x : M => Tensor0SSpace (s+1) I x) :=
  { toFun := tensor0SCovariantDerivativeSuccFun I M cov_TM cov_s
    isCovariantDerivativeOnUniv := {
    add := by
      intro T₁ T₂ x hT₁ hT₂ _hx
      have hC₁ := (mdifferentiableAt_curriedSection_iff_section I M T₁).mp hT₁
      have hC₂ := (mdifferentiableAt_curriedSection_iff_section I M T₂).mp hT₂
      have h_curried_add : Tensor0SBridge.curriedSection I M (T₁ + T₂) =
          Tensor0SBridge.curriedSection I M T₁ + Tensor0SBridge.curriedSection I M T₂ :=
        curriedSection_add (I := I) (M := M) T₁ T₂
      have h_homAdd := (HomBundle.Basic.homBundleCovariantDerivative I M E (TangentSpace I)
        (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
        cov_TM cov_s).isCovariantDerivativeOnUniv.add hC₁ hC₂
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp only [tensor0SCovariantDerivative_succ_fun_apply, add_apply]
      rw [h_curried_add]
      have h_hom_add_apply :
          HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (Tensor0SBridge.curriedSection I M T₁ + Tensor0SBridge.curriedSection I M T₂) x =
          HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (Tensor0SBridge.curriedSection I M T₁) x +
          HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (Tensor0SBridge.curriedSection I M T₂) x := h_homAdd
      rw [h_hom_add_apply]
      rw [add_apply]
      exact map_add (tensor0SCurry (I := I) (M := M) s x).symm _ _
    leibniz := by
      intro T g x hT hg _hx
      have hC := (mdifferentiableAt_curriedSection_iff_section I M T).mp hT
      have h_homLeib := (HomBundle.Basic.homBundleCovariantDerivative I M E (TangentSpace I)
        (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
        cov_TM cov_s).isCovariantDerivativeOnUniv.leibniz hC hg
      have h_curried_smul : Tensor0SBridge.curriedSection I M (g • T) = g • Tensor0SBridge.curriedSection I M T := by
        funext y
        exact ContinuousLinearEquiv.map_smul (tensor0SCurry (I := I) (M := M) s y) (g y) (T y)
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp only [tensor0SCovariantDerivative_succ_fun_apply]
      rw [h_curried_smul]
      have h_hom_leib_apply :
          HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (g • Tensor0SBridge.curriedSection I M T) x =
          g x • HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x +
          (mvfderiv (I := I) g x).smulRight (Tensor0SBridge.curriedSection I M T x) := h_homLeib
      rw [h_hom_leib_apply]
      rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [map_add, map_smul]
      rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      congr 1
      rw [map_smul]
      congr 1
      change (tensor0SCurry (I := I) (M := M) s x).symm
          (tensor0SCurry (I := I) (M := M) s x (T x)) = T x
      exact (tensor0SCurry (I := I) (M := M) s x).symm_apply_apply (T x)
  } }

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem contMDiff_tensor0SCov_succ_section {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov_TM ∞]
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    [ContMDiffCovariantDerivative cov_s ∞]
    (T : Π x : M, Tensor0SSpace (s+1) I x)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s+1) ℝ E)) ∞
      (fun y => TotalSpace.mk' (Tensor0SModel (s+1) ℝ E)
        (E := fun x : M => Tensor0SSpace (s+1) I x) y (T y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel (s+1) ℝ E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] Tensor0SModel (s+1) ℝ E)
        (E := fun x : M => (TangentSpace I x →L[ℝ] Tensor0SSpace (s+1) I x))
        x (tensor0SCovariantDerivativeSuccFun I M cov_TM cov_s T x)) := by
  have hCurried : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        y (Tensor0SBridge.curriedSection I M T y)) :=
    (contMDiff_curriedSection_iff_section I M T).mp hT
  have h_hom_smooth :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] Tensor0SSpace s I x))
        x (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
          (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
          cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x)) := by
    have hτ_plus : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) (∞ + 1)
        (fun x => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
          (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
          x (Tensor0SBridge.curriedSection I M T x)) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from by simp]
      exact hCurried
    have hHom :=
      HomBundle.Basic.homBundleCovariantDerivative_contMDiff I M E (TangentSpace I)
        (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) cov_TM cov_s
    exact contMDiffOn_univ.mp (hHom.contMDiff.contMDiff hτ_plus.contMDiffOn)
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := TangentSpace I)
    (V₂ := fun x : M => Tensor0SSpace (s+1) I x)
    (φ := fun x => tensor0SCovariantDerivativeSuccFun I M cov_TM cov_s T x)
  intro Y
  have h_hom_at_Y :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace s I x)
        x (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
            (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
            cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id) h_hom_smooth Y.contMDiff
  let S : Π x : M, Tensor0SSpace (s+1) I x :=
    fun x => tensor0SCovariantDerivativeSuccFun I M cov_TM cov_s T x (Y x)
  refine (contMDiff_curriedSection_iff_section I M S).mpr (h_hom_at_Y.congr ?_)
  intro x
  exact congrArg
    (fun A : TangentSpace I x →L[ℝ] Tensor0SSpace s I x =>
      TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace s I x) x A)
    ((tensor0SCurry (I := I) (M := M) s x).apply_symm_apply
      (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
        (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
        cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x (Y x)))

noncomputable instance tensor0SCovariantDerivative_succ_contMDiff {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov_TM ∞]
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    [ContMDiffCovariantDerivative cov_s ∞] :
    ContMDiffCovariantDerivative
      (tensor0SCovariantDerivativeSucc I M cov_TM cov_s) ∞ where
  contMDiff := {
    contMDiff := by
      intro T hT
      have hT_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s+1) ℝ E)) ∞
          (fun x => TotalSpace.mk' (Tensor0SModel (s+1) ℝ E)
            (E := fun x : M => Tensor0SSpace (s+1) I x) x (T x)) := by
        rw [show (∞ : WithTop ℕ∞) = ∞ + 1 from by simp] at hT
        rwa [← contMDiffOn_univ]
      rw [contMDiffOn_univ]
      exact contMDiff_tensor0SCov_succ_section I M cov_TM cov_s T hT_smooth
  }

omit [SigmaCompactSpace M] in
structure SmoothCov (s : ℕ)
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  toCov : CovariantDerivative I (Tensor0SModel s ℝ E)
    (fun x : M => Tensor0SSpace s I x)
  smooth : ContMDiffCovariantDerivative toCov ∞

omit [SigmaCompactSpace M] in
noncomputable def tensor0SSmoothCov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    (s : ℕ) → SmoothCov (E := E) s I M
  | 0 => ⟨tensor0SCovariantDerivativeZero I M, inferInstance⟩
  | n + 1 =>
    let prev := tensor0SSmoothCov cov n
    haveI : ContMDiffCovariantDerivative prev.toCov ∞ := prev.smooth
    ⟨tensor0SCovariantDerivativeSucc I M cov prev.toCov, inferInstance⟩

omit [SigmaCompactSpace M] in
noncomputable def tensor0SCovariantDerivative (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x) :=
  (tensor0SSmoothCov I M cov s).toCov

omit [SigmaCompactSpace M] in
noncomputable instance tensor0SCovariantDerivative_contMDiff (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (tensor0SCovariantDerivative I M s cov) ∞ :=
  (tensor0SSmoothCov I M cov s).smooth

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_zero_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    tensor0SCovariantDerivative I M 0 cov =
      tensor0SCovariantDerivativeZero I M := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_succ_eq {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    tensor0SCovariantDerivative I M (s+1) cov =
      tensor0SCovariantDerivativeSucc I M cov
        (tensor0SCovariantDerivative I M s cov) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor0SCovariantDerivative_zero_apply
    (T : Π x : M, Tensor0SSpace 0 I x) (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivativeZero I M T x v =
      (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x v) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_succ_apply {s : ℕ}
    (cov_TM : CovariantDerivative I E (TangentSpace I : M → Type _))
    (cov_s : CovariantDerivative I (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x))
    (T : Π x : M, Tensor0SSpace (s+1) I x) (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivativeSucc I M cov_TM cov_s T x v =
      (tensor0SCurry (I := I) (M := M) s x).symm
        (HomBundle.Basic.homBundleCovariantDerivativeFun I M E (TangentSpace I)
          (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
          cov_TM cov_s (Tensor0SBridge.curriedSection I M T) x v) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_apply_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (T : Π x : M, Tensor0SSpace 0 I x) (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M 0 cov T x v =
      (Tensor0SBridge.tensor0Iso I M x).symm (mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x v) := by
  rw [tensor0SCovariantDerivative_zero_eq]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem scalarFn_unitZero :
    Tensor0SBridge.scalarFn I M
        (fun _ : M => Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))) =
      fun _ : M => (1 : ℝ) := by
  funext y
  rw [scalarFn_apply]
  change (tensor0SSpaceContinuousLinearEquiv (I := I) 0 y).trans
      (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv
      ((tensor0SSpaceContinuousLinearEquiv (I := I) 0 y).symm
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))) = (1 : ℝ)
  rw [ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  change (continuousMultilinearCurryFin0 ℝ E ℝ)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) = (1 : ℝ)
  rw [continuousMultilinearCurryFin0_apply, ContinuousMultilinearMap.constOfIsEmpty_apply]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_unitZero_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M 0 cov
        (fun _ : M => Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))
        x v = 0 := by
  rw [tensor0SCovariantDerivative_apply_zero, scalarFn_unitZero]
  have hext : mvfderiv (I := I) (fun _ : M => (1 : ℝ)) x = 0 := by
    unfold mvfderiv
    simp [mfderiv_const]
  rw [hext]
  simp

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_eq_multilinear (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    tensor0SCovariantDerivative I M s cov = cov.multilinear s := by
  induction s with
  | zero =>
    ext T x X v
    change mvfderiv (I := I) (Tensor0SBridge.scalarFn I M T) x X =
      mvfderiv (I := I) (fun y => T y 0) x X
    congr 2
  | succ s ih =>
    rw [tensor0SCovariantDerivative_succ_eq, ih]
    rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensor0SCovariantDerivative_congr (s : ℕ)
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞] {x : M}
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → D σ x = C σ x)
    (T : (y : M) → Tensor0SSpace s I y)
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E))
      (fun y => (⟨y, T y⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun z => Tensor0SSpace s I z))) x) :
    tensor0SCovariantDerivative I M s D T x =
      tensor0SCovariantDerivative I M s C T x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hHom := HomBundle.Basic.homBundleCovariantDerivative_congr
      I M E (TangentSpace I) (Tensor0SModel s ℝ E) (fun y : M => Tensor0SSpace s I y)
      D C (tensor0SCovariantDerivative I M s D) (tensor0SCovariantDerivative I M s C)
      hDC ih (Tensor0SBridge.curriedSection I M T)
      ((mdifferentiableAt_curriedSection_iff_section I M T).mp hT)
    rw [tensor0SCovariantDerivative_succ_eq, tensor0SCovariantDerivative_succ_eq]
    apply ContinuousLinearMap.ext
    intro v
    rw [tensor0SCovariantDerivative_succ_apply, tensor0SCovariantDerivative_succ_apply]
    apply congrArg (tensor0SCurry (I := I) (M := M) s x).symm
    exact DFunLike.congr_fun hHom v



end DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
end
