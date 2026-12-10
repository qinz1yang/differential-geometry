module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Basic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Covariant





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_curvAlong
    (g : SmoothRiemannianMetric I M) (γ : Real → M)
    (X Y Z : ∀ s : Real, TangentSpace I (γ s)) (t : Real) :
    covDerivAlong (I := I) g γ
        (fun s : Real => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t +
        TwoParameterFields.curvAlong (I := I) g γ
          (fun s : Real => covDerivAlong (I := I) g γ X s) Y Z t +
        TwoParameterFields.curvAlong (I := I) g γ X
          (fun s : Real => covDerivAlong (I := I) g γ Y s) Z t +
        TwoParameterFields.curvAlong (I := I) g γ X Y
          (fun s : Real => covDerivAlong (I := I) g γ Z s) t := by
  unfold TwoParameterFields.curvDerivAlong
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvAlong_smooth
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Z : ∀ s, TangentSpace I (γ s))
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (TwoParameterFields.curvAlong (I := I) g γ X Y Z s) : TangentBundle I M)) := by
  let _ : NormedAddCommGroup (E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[Real] E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E × (E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real (E × (E →L[Real] E)) :=
    Prod.normedSpace
  let _ : NormedAddCommGroup (E × (E →L[Real] E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real (E × (E →L[Real] E →L[Real] E)) :=
    Prod.normedSpace
  let _ : NormedAddCommGroup
      (E × (E →L[Real] E →L[Real] E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real
      (E × (E →L[Real] E →L[Real] E →L[Real] E)) :=
    Prod.normedSpace
  have hR0 :=
    (riemannOp_section_contMDiff (I := I) (M := M) g).comp hγ
  have hR1 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[Real] E →L[Real] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
      (b := γ)
      (ϕ := fun s =>
        riemannOp (leviCivitaConnection (I := I) g) (γ s))
      (v := X) hR0 hX
  have hR2 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[Real] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[Real] TangentSpace I x)
      (b := γ)
      (ϕ := fun s => (riemannOp (leviCivitaConnection (I := I) g) (γ s)) (X s))
      (v := Y) hR1 hY
  have hR3 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := γ)
      (ϕ := fun s =>
        (riemannOp (leviCivitaConnection (I := I) g) (γ s)) (X s) (Y s))
      (v := Z) hR2 hZ
  simpa only [TwoParameterFields.curvAlong] using hR3

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem jacobianCurv_smooth
    (g : SmoothRiemannianMetric I M) (f : Real -> Real -> M)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (hT : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f q.1 q.2) (TwoParameterFields.varSnd (I := I) f q.1 q.2) : TangentBundle I M))) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f q.1 q.2) (TwoParameterFields.jacobianCurv (I := I) g f V q.1 q.2) :
            TangentBundle I M)) := by
  let _ : NormedAddCommGroup (E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[Real] E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace Real (E →L[Real] E →L[Real] E →L[Real] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E × (E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real (E × (E →L[Real] E)) :=
    Prod.normedSpace
  let _ : NormedAddCommGroup (E × (E →L[Real] E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real (E × (E →L[Real] E →L[Real] E)) :=
    Prod.normedSpace
  let _ : NormedAddCommGroup
      (E × (E →L[Real] E →L[Real] E →L[Real] E)) :=
    Prod.normedAddCommGroup
  let _ : NormedSpace Real
      (E × (E →L[Real] E →L[Real] E →L[Real] E)) :=
    Prod.normedSpace
  let F : Real × Real -> M := fun q => f q.1 q.2
  let T : ∀ q : Real × Real, TangentSpace I (F q) :=
    fun q => TwoParameterFields.varSnd (I := I) f q.1 q.2
  have hF :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ F := by
    intro q
    exact (Bundle.contMDiffAt_totalSpace_iff.mp hV.contMDiffAt).1
  have hR0 :=
    (riemannOp_section_contMDiff (I := I) (M := M) g).comp hF
  have hR1 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[Real] E →L[Real] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
      (b := F)
      (ϕ := fun q =>
        riemannOp (leviCivitaConnection (I := I) g) (F q))
      (v := fun q => V q.1 q.2) hR0 hV
  have hR2 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[Real] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[Real] TangentSpace I x)
      (b := F)
      (ϕ := fun q =>
        (riemannOp (leviCivitaConnection (I := I) g) (F q)) (V q.1 q.2))
      (v := T) hR1 hT
  have hR3 :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := F)
      (ϕ := fun q =>
        (riemannOp (leviCivitaConnection (I := I) g) (F q))
          (V q.1 q.2) (T q))
      (v := T) hR2 hT
  simpa only [F, T, TwoParameterFields.jacobianCurv, TwoParameterFields.curvAlong] using hR3

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_smul_left
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (f : Real -> Real) (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hf : DifferentiableAt Real f t)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ (fun s => f s • X s) Y Z t =
      f t • TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t := by
  have hXdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ X hX t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ (fun r => f r • X r) Y Z s) =
        fun s : Real => f s • TwoParameterFields.curvAlong (I := I) g γ X Y Z s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_smul, smul_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) t
    hf hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f X t
    hf hXdiff]
  simp only [map_add, map_smul,
    add_apply, smul_apply]
  module

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_smul_mid
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (f : Real -> Real) (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hf : DifferentiableAt Real f t)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X (fun s => f s • Y s) Z t =
      f t • TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t := by
  have hYdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Y hY t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X (fun r => f r • Y r) Z s) =
        fun s : Real => f s • TwoParameterFields.curvAlong (I := I) g γ X Y Z s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_smul, smul_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) t
    hf hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f Y t
    hf hYdiff]
  simp only [map_add, map_smul,
    add_apply, smul_apply]
  module

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_smul_right
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (f : Real -> Real) (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hf : DifferentiableAt Real f t)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y (fun s => f s • Z s) t =
      f t • TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t := by
  have hZdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Z hZ t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X Y (fun r => f r • Z r) s) =
        fun s : Real => f s • TwoParameterFields.curvAlong (I := I) g γ X Y Z s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_smul]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) t
    hf hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ f Z t
    hf hZdiff]
  simp only [map_add, map_smul]
  module

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_add_left
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X X' Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hX' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X' s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ (fun s => X s + X' s) Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t +
        TwoParameterFields.curvDerivAlong (I := I) g γ X' Y Z t := by
  have hXdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ X hX t
  have hX'diff := ParallelTransport.Derivative.chartRep_diff (I := I) γ X' hX' t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRsm' := curvAlong_smooth (I := I) g γ X' Y Z hγ hX' hY hZ
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hRdiff' :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X' Y Z s) hRsm' t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ (fun r => X r + X' r) Y Z s) =
        fun s : Real =>
          TwoParameterFields.curvAlong (I := I) g γ X Y Z s +
            TwoParameterFields.curvAlong (I := I) g γ X' Y Z s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_add, add_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s)
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X' Y Z s) t hRdiff hRdiff']
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ X X' t hXdiff hX'diff]
  simp only [map_add, add_apply]
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_add_mid
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Y' Z : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hY' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y' s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X (fun s => Y s + Y' s) Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t +
        TwoParameterFields.curvDerivAlong (I := I) g γ X Y' Z t := by
  have hYdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Y hY t
  have hY'diff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Y' hY' t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRsm' := curvAlong_smooth (I := I) g γ X Y' Z hγ hX hY' hZ
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hRdiff' :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y' Z s) hRsm' t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X (fun r => Y r + Y' r) Z s) =
        fun s : Real =>
          TwoParameterFields.curvAlong (I := I) g γ X Y Z s +
            TwoParameterFields.curvAlong (I := I) g γ X Y' Z s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_add, add_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s)
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y' Z s) t hRdiff hRdiff']
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ Y Y' t hYdiff hY'diff]
  simp only [map_add, add_apply]
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_add_right
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (X Y Z Z' : ∀ s, TangentSpace I (γ s)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z s) : TangentBundle I M)))
    (hZ' : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ s) (Z' s) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y (fun s => Z s + Z' s) t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t +
        TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z' t := by
  have hZdiff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Z hZ t
  have hZ'diff := ParallelTransport.Derivative.chartRep_diff (I := I) γ Z' hZ' t
  have hRsm := curvAlong_smooth (I := I) g γ X Y Z hγ hX hY hZ
  have hRsm' := curvAlong_smooth (I := I) g γ X Y Z' hγ hX hY hZ'
  have hRdiff :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) hRsm t
  have hRdiff' :=
    ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z' s) hRsm' t
  have hlead :
      (fun s : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X Y (fun r => Z r + Z' r) s) =
        fun s : Real =>
          TwoParameterFields.curvAlong (I := I) g γ X Y Z s +
            TwoParameterFields.curvAlong (I := I) g γ X Y Z' s := by
    funext s
    simp only [TwoParameterFields.curvAlong, map_add]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s)
    (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z' s) t hRdiff hRdiff']
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_add (I := I) g γ Z Z' t hZdiff hZ'diff]
  simp only [map_add]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvDeriv_congr
    (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    {X X' Y Y' Z Z' : ∀ s, TangentSpace I (γ s)} {t : Real}
    (hX : X =ᶠ[𝓝 t] X') (hY : Y =ᶠ[𝓝 t] Y') (hZ : Z =ᶠ[𝓝 t] Z') :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y Z t =
      TwoParameterFields.curvDerivAlong (I := I) g γ X' Y' Z' t := by
  have hR :
      (fun s => TwoParameterFields.curvAlong (I := I) g γ X Y Z s) =ᶠ[𝓝 t]
        fun s => TwoParameterFields.curvAlong (I := I) g γ X' Y' Z' s := by
    filter_upwards [hX, hY, hZ] with s hXs hYs hZs
    simp only [TwoParameterFields.curvAlong]
    rw [hXs, hYs, hZs]
  have hDX :=
    ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g γ hX
  have hDY :=
    ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g γ hY
  have hDZ :=
    ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g γ hZ
  have hXt : X t = X' t := hX.self_of_nhds
  have hYt : Y t = Y' t := hY.self_of_nhds
  have hZt : Z t = Z' t := hZ.self_of_nhds
  unfold TwoParameterFields.curvDerivAlong
  rw [ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g γ hR]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [hDX, hDY, hDZ, hXt, hYt, hZt]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_sum_left
    {ι : Type*} (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (s : Finset ι) (X : ι -> ∀ u, TangentSpace I (γ u))
    (Y Z : ∀ u, TangentSpace I (γ u)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ∀ i ∈ s, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (X i u) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Y u) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Z u) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ (fun u => ∑ i ∈ s, X i u) Y Z t =
      ∑ i ∈ s, TwoParameterFields.curvDerivAlong (I := I) g γ (X i) Y Z t := by
  classical
  let _ (u : Real) : NormedAddCommGroup
      (TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (u : Real) : NormedSpace Real
      (TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedSpace
  let _ (u : Real) : NormedAddCommGroup
      (TangentSpace I (γ u) →L[Real]
        TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (u : Real) : NormedSpace Real
      (TangentSpace I (γ u) →L[Real]
        TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedSpace
  have hXdiff :
      ∀ i ∈ s, DifferentiableAt Real (chartRepAt (I := I) γ (X i) t) t :=
    fun i hi => ParallelTransport.Derivative.chartRep_diff (I := I) γ (X i) (hX i hi) t
  have hRdiff :
      ∀ i ∈ s, DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun u => TwoParameterFields.curvAlong (I := I) g γ (X i) Y Z u) t) t := by
    intro i hi
    exact ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun u => TwoParameterFields.curvAlong (I := I) g γ (X i) Y Z u)
      (curvAlong_smooth (I := I) g γ (X i) Y Z hγ (hX i hi) hY hZ) t
  have hlead :
      (fun u : Real =>
        TwoParameterFields.curvAlong (I := I) g γ (fun v => ∑ i ∈ s, X i v) Y Z u) =
        fun u : Real => ∑ i ∈ s, TwoParameterFields.curvAlong (I := I) g γ (X i) Y Z u := by
    funext u
    simp only [TwoParameterFields.curvAlong, map_sum, sum_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s
    (fun i u => TwoParameterFields.curvAlong (I := I) g γ (X i) Y Z u) t hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s X t hXdiff]
  simp only [map_sum, sum_apply,
    Finset.sum_sub_distrib]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_sum_mid
    {ι : Type*} (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (s : Finset ι) (X : ∀ u, TangentSpace I (γ u))
    (Y : ι -> ∀ u, TangentSpace I (γ u))
    (Z : ∀ u, TangentSpace I (γ u)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (X u) : TangentBundle I M)))
    (hY : ∀ i ∈ s, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Y i u) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Z u) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X (fun u => ∑ i ∈ s, Y i u) Z t =
      ∑ i ∈ s, TwoParameterFields.curvDerivAlong (I := I) g γ X (Y i) Z t := by
  classical
  let _ (u : Real) : NormedAddCommGroup
      (TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (u : Real) : NormedSpace Real
      (TangentSpace I (γ u) →L[Real] TangentSpace I (γ u)) :=
    ContinuousLinearMap.toNormedSpace
  have hYdiff :
      ∀ i ∈ s, DifferentiableAt Real (chartRepAt (I := I) γ (Y i) t) t :=
    fun i hi => ParallelTransport.Derivative.chartRep_diff (I := I) γ (Y i) (hY i hi) t
  have hRdiff :
      ∀ i ∈ s, DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun u => TwoParameterFields.curvAlong (I := I) g γ X (Y i) Z u) t) t := by
    intro i hi
    exact ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun u => TwoParameterFields.curvAlong (I := I) g γ X (Y i) Z u)
      (curvAlong_smooth (I := I) g γ X (Y i) Z hγ hX (hY i hi) hZ) t
  have hlead :
      (fun u : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X (fun v => ∑ i ∈ s, Y i v) Z u) =
        fun u : Real => ∑ i ∈ s, TwoParameterFields.curvAlong (I := I) g γ X (Y i) Z u := by
    funext u
    simp only [TwoParameterFields.curvAlong, map_sum, sum_apply]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s
    (fun i u => TwoParameterFields.curvAlong (I := I) g γ X (Y i) Z u) t hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s Y t hYdiff]
  simp only [map_sum, sum_apply,
    Finset.sum_sub_distrib]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curvDeriv_sum_right
    {ι : Type*} (g : SmoothRiemannianMetric I M) (γ : Real -> M)
    (s : Finset ι) (X Y : ∀ u, TangentSpace I (γ u))
    (Z : ι -> ∀ u, TangentSpace I (γ u)) (t : Real)
    (hγ : ContMDiff 𝓘(Real, Real) I ∞ γ)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (X u) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Y u) : TangentBundle I M)))
    (hZ : ∀ i ∈ s, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun u : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (γ u) (Z i u) : TangentBundle I M))) :
    TwoParameterFields.curvDerivAlong (I := I) g γ X Y (fun u => ∑ i ∈ s, Z i u) t =
      ∑ i ∈ s, TwoParameterFields.curvDerivAlong (I := I) g γ X Y (Z i) t := by
  classical
  have hZdiff :
      ∀ i ∈ s, DifferentiableAt Real (chartRepAt (I := I) γ (Z i) t) t :=
    fun i hi => ParallelTransport.Derivative.chartRep_diff (I := I) γ (Z i) (hZ i hi) t
  have hRdiff :
      ∀ i ∈ s, DifferentiableAt Real
        (chartRepAt (I := I) γ
          (fun u => TwoParameterFields.curvAlong (I := I) g γ X Y (Z i) u) t) t := by
    intro i hi
    exact ParallelTransport.Derivative.chartRep_diff (I := I) γ
      (fun u => TwoParameterFields.curvAlong (I := I) g γ X Y (Z i) u)
      (curvAlong_smooth (I := I) g γ X Y (Z i) hγ hX hY (hZ i hi)) t
  have hlead :
      (fun u : Real =>
        TwoParameterFields.curvAlong (I := I) g γ X Y (fun v => ∑ i ∈ s, Z i v) u) =
        fun u : Real => ∑ i ∈ s, TwoParameterFields.curvAlong (I := I) g γ X Y (Z i) u := by
    funext u
    simp only [TwoParameterFields.curvAlong, map_sum]
  unfold TwoParameterFields.curvDerivAlong
  rw [hlead]
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s
    (fun i u => TwoParameterFields.curvAlong (I := I) g γ X Y (Z i) u) t hRdiff]
  unfold TwoParameterFields.curvAlong
  simp only
  rw [ParallelTransport.Derivative.covDerivAlong_sum (I := I) g γ s Z t hZdiff]
  simp only [map_sum, Finset.sum_sub_distrib]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma covDeriv_coord_at
    (g : SmoothRiemannianMetric I M) (γ : Real → M)
    (V : ∀ s, TangentSpace I (γ s)) (t : Real) (β : M)
    (hγ : MDifferentiableAt (modelWithCornersSelf Real Real) I γ t)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt Real (chartRepAt (I := I) γ V t) t) :
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt Real (γ t)
        (covDerivAlong (I := I) g γ V t) =
      chartCovDerivAlong (I := I) g β γ
        (chartRepAtBase (I := I) β γ V) t := by
  have hinv := ParallelTransport.Derivative.covDeriv_chartAt (I := I) g γ V t β hγ hβ hV
  rw [← hinv]
  have hmem :
      γ t ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hβ
  exact
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt_symmL
      (R := Real) hmem _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fieldCoord_contDiffAt
    (f : Real × Real → M)
    (V : ∀ q : Real × Real, TangentSpace I (f q))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q) (V q) : TangentBundle I M)))
    (q₀ : Real × Real) :
    ContDiffAt Real ∞
      (fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt
          Real (f q) (V q))
      q₀ := by
  let S : Real × Real → TangentBundle I M := fun q =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (f q) (V q)
  have hAt :
      ContMDiffAt
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞ S q₀ := by
    simpa only [S] using hV.contMDiffAt
  rw [Bundle.contMDiffAt_totalSpace_iff] at hAt
  have hbase := hAt.1
  have hfiber := hAt.2
  have hmem :
      f q₀ ∈ (trivializationAt E (TangentSpace I) (f q₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f q₀)
  have hpre :
      f ⁻¹' (trivializationAt E (TangentSpace I) (f q₀)).baseSet ∈ 𝓝 q₀ :=
    hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (f q₀)).open_baseSet.mem_nhds hmem)
  have heq :
      (fun q : Real × Real =>
        ((trivializationAt E (TangentSpace I) (f q₀)) (S q)).2)
        =ᶠ[𝓝 q₀]
      fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt
          Real (f q) (V q) := by
    filter_upwards [hpre] with q hq
    simp only [S, TotalSpace.mk']
    rw [(trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) (f q₀)).coe_linearMapAt_of_mem hq]
  have hfiber' := hfiber.congr_of_eventuallyEq heq.symm
  rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact hfiber'

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma fieldCoord_contDiffAt_at
    {n : WithTop ℕ∞}
    (f : Real × Real → M)
    (V : ∀ q : Real × Real, TangentSpace I (f q))
    (q₀ : Real × Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent n
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q) (V q) : TangentBundle I M)) q₀) :
    ContDiffAt Real n
      (fun q : Real × Real ↦
        (trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt
          Real (f q) (V q)) q₀ := by
  let S : Real × Real → TangentBundle I M := fun q ↦
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (f q) (V q)
  have hAt : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent n S q₀ := by
    simpa only [S] using hV
  rw [Bundle.contMDiffAt_totalSpace_iff] at hAt
  have hbase := hAt.1
  have hfiber := hAt.2
  have hmem :
      f q₀ ∈ (trivializationAt E (TangentSpace I) (f q₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f q₀)
  have hpre :
      f ⁻¹' (trivializationAt E (TangentSpace I) (f q₀)).baseSet ∈ 𝓝 q₀ :=
    hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (f q₀)).open_baseSet.mem_nhds hmem)
  have heq :
      (fun q : Real × Real ↦
        ((trivializationAt E (TangentSpace I) (f q₀)) (S q)).2)
        =ᶠ[𝓝 q₀]
      fun q : Real × Real ↦
        (trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt
          Real (f q) (V q) := by
    filter_upwards [hpre] with q hq
    simp only [S, TotalSpace.mk']
    rw [(trivializationAt E (TangentSpace I) (f q₀)).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) (f q₀)).coe_linearMapAt_of_mem hq]
  have hfiber' := hfiber.congr_of_eventuallyEq heq.symm
  rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact hfiber'

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartRep_snd_diff
    (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (s t : Real) :
    DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f s v)
        (fun v : Real => V s v) t) t := by
  have hcoord :=
    fieldCoord_contDiffAt (I := I)
      (fun q : Real × Real => f q.1 q.2)
      (fun q : Real × Real => V q.1 q.2) hV (s, t)
  have hincl : ContDiffAt Real ∞ (fun v : Real => (s, v)) t :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hs := hcoord.comp t hincl
  rw [show chartRepAt (I := I) (fun v : Real => f s v)
      (fun v : Real => V s v) t =
    (fun q : Real × Real =>
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
        Real (f q.1 q.2) (V q.1 q.2)) ∘ Prod.mk s by
      funext v
      rfl]
  exact hs.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gammaContr_contDiffAt
    {n : Nat}
    (g : SmoothRiemannianMetric I M) (α : M)
    (P Q R : Real × Real → E) (q₀ : Real × Real)
    (hP : ContDiffAt Real (n : WithTop ℕ∞) P q₀)
    (hQ : ContDiffAt Real (n : WithTop ℕ∞) Q q₀)
    (hR : ContDiffAt Real (n : WithTop ℕ∞) R q₀)
    (hRint : R q₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt Real (n : WithTop ℕ∞)
      (fun q : Real × Real =>
        chartChristoffelContraction (I := I) g α (P q) (Q q) (R q))
      q₀ := by
  classical
  unfold chartChristoffelContraction
  refine ContDiffAt.sum (fun k _ => ?_)
  refine (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_))).smul
    contDiffAt_const
  have hΓbase :
      ContDiffAt Real ∞
        (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel
          (I := I) g α i j k)
        (R q₀) :=
    (DifferentialGeometry.Geometry.Operator.chartChristoffel_contDiffOn_interior
      (I := I) g α i j k).contDiffAt
        (isOpen_interior.mem_nhds hRint)
  have hΓ :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real =>
          DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel
            (I := I) g α i j k (R q))
        q₀ :=
    (hΓbase.of_le
      (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)).comp q₀ hR
  have hPi :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real => chartCoord (E := E) i (P q)) q₀ := by
    rw [show (fun q : Real × Real => chartCoord (E := E) i (P q)) =
      Coordinates.chartCoordCLM (E := E) i ∘ P by
        funext q
        rfl]
    exact (Coordinates.chartCoordCLM (E := E) i).contDiff.contDiffAt.comp q₀ hP
  have hQj :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real => chartCoord (E := E) j (Q q)) q₀ := by
    rw [show (fun q : Real × Real => chartCoord (E := E) j (Q q)) =
      Coordinates.chartCoordCLM (E := E) j ∘ Q by
        funext q
        rfl]
    exact (Coordinates.chartCoordCLM (E := E) j).contDiff.contDiffAt.comp q₀ hQ
  exact (hΓ.mul hPi).mul hQj

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem centeredChartTangentEquiv_riemannOp
    (g : SmoothRiemannianMetric I M) (x : M) (S T V : E) :
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x
        ((riemannOp (leviCivitaConnection (I := I) g) x)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm S)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm T)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm V)) =
      (riemannOp (leviCivitaConnection (I := I) g) x) S T V := by
  rw [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply]
  simp only [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_commute_curv
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : Coordinates.IsSmoothVariation (I := I) f)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real)
    (hV2 : ContDiffAt Real 2
      (fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f 0 t)).continuousLinearMapAt
          Real (f q.1 q.2) (V q.1 q.2))
      (0, t))
    (hinnerL : ∀ s : Real, DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f s v)
        (fun v : Real => V s v) t) t)
    (hinnerR : ∀ v : Real, DifferentiableAt Real
      (chartRepAt (I := I) (fun s : Real => f s v)
        (fun s : Real => V s v) 0) 0)
    (houterL : DifferentiableAt Real
      (chartRepAt (I := I) (fun s : Real => f s t)
        (fun s : Real =>
          covDerivAlong (I := I) g (fun v : Real => f s v)
            (fun v : Real => V s v) t) 0) 0)
    (houterR : DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f 0 v)
        (fun v : Real =>
          covDerivAlong (I := I) g (fun s : Real => f s v)
            (fun s : Real => V s v) 0) t) t) :
    covDerivAlong (I := I) g (fun s : Real => f s t)
        (fun s : Real =>
          covDerivAlong (I := I) g (fun v : Real => f s v)
            (fun v : Real => V s v) t) 0 -
      covDerivAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real =>
          covDerivAlong (I := I) g (fun s : Real => f s v)
            (fun s : Real => V s v) 0) t =
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f 0 t))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real => f s t) 0 (1 : Real))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun v : Real => f 0 v) t (1 : Real))
        (V 0 t) := by
  classical
  set β : M := f 0 t with hβ
  set Y : Real → Real → E := fun s v =>
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
      Real (f s v) (V s v) with hY
  have hY2 :
      ContDiffAt Real 2 (fun q : Real × Real => Y q.1 q.2) (0, t) := by
    simpa only [Y, β] using hV2
  have hfixed :=
    Coordinates.chartCovDerivAlong_commutator_eq_riemannOp_on_variation
      (I := I) g f hf Y 0 t hY2
  have hsliceL : ∀ s : Real,
      ContMDiff (modelWithCornersSelf Real Real) I (8 : Nat)
        (fun v : Real => f s v) := by
    intro s
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (8 : Nat) (fun v : Real => (s, v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hsliceR : ∀ v : Real,
      ContMDiff (modelWithCornersSelf Real Real) I (8 : Nat)
        (fun s : Real => f s v) := by
    intro v
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (8 : Nat) (fun s : Real => (s, v)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have htransverse : ContMDiff
      (modelWithCornersSelf Real Real) I (8 : Nat)
      (fun s : Real => f s t) :=
    hsliceR t
  have hcentral : ContMDiff
      (modelWithCornersSelf Real Real) I (8 : Nat)
      (fun v : Real => f 0 v) :=
    hsliceL 0
  have hsrcβ : f 0 t ∈ (chartAt H β).source := by
    rw [hβ]
    exact mem_chart_source H (f 0 t)
  have hrepL : ∀ s : Real,
      chartRepAtBase (I := I) β (fun v : Real => f s v)
          (fun v : Real => V s v) =
        fun v : Real => Y s v := by
    intro s
    funext v
    rw [chartRepAtBase_apply, hY]
  have hrepR : ∀ v : Real,
      chartRepAtBase (I := I) β (fun s : Real => f s v)
          (fun s : Real => V s v) =
        fun s : Real => Y s v := by
    intro v
    funext s
    rw [chartRepAtBase_apply, hY]
  have hinnerCoordL : ∀ s : Real,
      f s t ∈ (chartAt H β).source →
        (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
            Real (f s t)
            (covDerivAlong (I := I) g (fun v : Real => f s v)
              (fun v : Real => V s v) t) =
          chartCovDerivAlong (I := I) g β (fun v : Real => f s v)
            (fun v : Real => Y s v) t := by
    intro s hs
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun v : Real => f s v) (fun v : Real => V s v)
        t β (hsliceL s) hs (hinnerL s)
    rw [hrepL s] at hcoord
    exact hcoord
  have hinnerCoordR : ∀ v : Real,
      f 0 v ∈ (chartAt H β).source →
        (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
            Real (f 0 v)
            (covDerivAlong (I := I) g (fun s : Real => f s v)
              (fun s : Real => V s v) 0) =
          chartCovDerivAlong (I := I) g β (fun s : Real => f s v)
            (fun s : Real => Y s v) 0 := by
    intro v hv
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun s : Real => f s v) (fun s : Real => V s v)
        0 β (hsliceR v) hv (hinnerR v)
    rw [hrepR v] at hcoord
    exact hcoord
  let innerL : ∀ s : Real, TangentSpace I (f s t) := fun s =>
    covDerivAlong (I := I) g (fun v : Real => f s v)
      (fun v : Real => V s v) t
  let innerR : ∀ v : Real, TangentSpace I (f 0 v) := fun v =>
    covDerivAlong (I := I) g (fun s : Real => f s v)
      (fun s : Real => V s v) 0
  have hopenL : IsOpen {s : Real | f s t ∈ (chartAt H β).source} :=
    htransverse.continuous.isOpen_preimage _
      (chartAt H β).open_source
  have hopenR : IsOpen {v : Real | f 0 v ∈ (chartAt H β).source} :=
    hcentral.continuous.isOpen_preimage _ (chartAt H β).open_source
  have hrepOuterL :
      chartRepAt (I := I) (fun s : Real => f s t) innerL 0
        =ᶠ[nhds (0 : Real)]
          fun s : Real =>
            chartCovDerivAlong (I := I) g β (fun v : Real => f s v)
              (fun v : Real => Y s v) t := by
    filter_upwards [hopenL.mem_nhds hsrcβ] with s hs
    rw [chartRepAt_apply]
    rw [← hβ]
    exact hinnerCoordL s hs
  have hrepOuterR :
      chartRepAt (I := I) (fun v : Real => f 0 v) innerR t
        =ᶠ[nhds t]
          fun v : Real =>
            chartCovDerivAlong (I := I) g β (fun s : Real => f s v)
              (fun s : Real => Y s v) 0 := by
    filter_upwards [hopenR.mem_nhds hsrcβ] with v hv
    rw [chartRepAt_apply]
    rw [← hβ]
    exact hinnerCoordR v hv
  have hbaseL :
      chartRepAtBase (I := I) β (fun s : Real => f s t) innerL =
        chartRepAt (I := I) (fun s : Real => f s t) innerL 0 := by
    rw [hβ]
    exact ParallelTransport.Derivative.chartRepAtBase_foot (I := I)
      (fun s : Real => f s t) innerL 0
  have hbaseR :
      chartRepAtBase (I := I) β (fun v : Real => f 0 v) innerR =
        chartRepAt (I := I) (fun v : Real => f 0 v) innerR t := by
    rw [hβ]
    exact ParallelTransport.Derivative.chartRepAtBase_foot (I := I)
      (fun v : Real => f 0 v) innerR t
  have houterCoordL :
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f 0 t)
          (covDerivAlong (I := I) g (fun s : Real => f s t)
            innerL 0) =
        chartCovDerivAlong (I := I) g β (fun s : Real => f s t)
          (fun s : Real =>
            chartCovDerivAlong (I := I) g β (fun v : Real => f s v)
              (fun v : Real => Y s v) t) 0 := by
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun s : Real => f s t) innerL 0 β htransverse hsrcβ
        houterL
    rw [hbaseL, ParallelTransport.chartCovDerivAlong_def, hrepOuterL.deriv_eq,
      hrepOuterL.eq_of_nhds] at hcoord
    exact hcoord
  have houterCoordR :
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f 0 t)
          (covDerivAlong (I := I) g (fun v : Real => f 0 v)
            innerR t) =
        chartCovDerivAlong (I := I) g β (fun v : Real => f 0 v)
          (fun v : Real =>
            chartCovDerivAlong (I := I) g β (fun s : Real => f s v)
              (fun s : Real => Y s v) 0) t := by
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun v : Real => f 0 v) innerR t β hcentral hsrcβ
        houterR
    rw [hbaseR, ParallelTransport.chartCovDerivAlong_def, hrepOuterR.deriv_eq,
      hrepOuterR.eq_of_nhds] at hcoord
    exact hcoord
  have hfootCLM : ∀ x : TangentSpace I (f 0 t),
      (trivializationAt E (TangentSpace I) (f 0 t)).continuousLinearMapAt
          Real (f 0 t) x = x := by
    intro x
    have hsrc : f 0 t ∈ (chartAt H (f 0 t)).source :=
      mem_chart_source H (f 0 t)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (I := I) hsrc]
    exact (tangentBundleCore I M).coordChange_self
      (achart H (f 0 t)) (f 0 t) (mem_achart_source H (f 0 t)) x
  rw [hβ, hfootCLM] at houterCoordL houterCoordR
  have hslotL :
      fderiv Real (fun s : Real => extChartAt I (f 0 t) (f s t))
          0 (1 : Real) =
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real => f s t) 0 (1 : Real) : E) := by
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun s : Real => f s t)
        (htransverse.mdifferentiableAt (by norm_num))
        (f 0 t) (mem_chart_source H (f 0 t))
    have hcomp :
        (extChartAt I (f 0 t) ∘ fun s : Real => f s t) =
          fun s : Real => extChartAt I (f 0 t) (f s t) :=
      rfl
    rw [hcomp, hfootCLM] at hbridge
    exact hbridge.symm
  have hslotR :
      fderiv Real (fun v : Real => extChartAt I (f 0 t) (f 0 v))
          t (1 : Real) =
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun v : Real => f 0 v) t (1 : Real) : E) := by
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun v : Real => f 0 v)
        (hcentral.mdifferentiableAt (by norm_num))
        (f 0 t) (mem_chart_source H (f 0 t))
    have hcomp :
        (extChartAt I (f 0 t) ∘ fun v : Real => f 0 v) =
          fun v : Real => extChartAt I (f 0 t) (f 0 v) :=
      rfl
    rw [hcomp, hfootCLM] at hbridge
    exact hbridge.symm
  have hYft : Y 0 t = V 0 t := by
    rw [hY]
    change
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f 0 t) (V 0 t) = V 0 t
    rw [hβ]
    exact hfootCLM (V 0 t)
  rw [hslotL, hslotR, hYft] at hfixed
  have hcurv := centeredChartTangentEquiv_riemannOp (I := I) g (f 0 t)
    (mfderiv (modelWithCornersSelf Real Real) I (fun s : Real => f s t) 0 (1 : Real) : E)
    (mfderiv (modelWithCornersSelf Real Real) I (fun v : Real => f 0 v) t (1 : Real) : E)
    (V 0 t : E)
  have hfixedRaw := hfixed.trans hcurv
  change
    covDerivAlong (I := I) g (fun s : Real => f s t) innerL 0 -
      covDerivAlong (I := I) g (fun v : Real => f 0 v) innerR t = _
  rw [houterCoordL, houterCoordR]
  rw [hβ]
  exact hfixedRaw

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem cov_snd_mdiff_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) (s, t)) :
    ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 1
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (covDerivAlong (I := I) g (fun v : Real ↦ f q.1 v)
            (fun v : Real ↦ V q.1 v) q.2) : TangentBundle I M)) (s, t) := by
  classical
  let F : Real × Real → M := fun q ↦ f q.1 q.2
  let W : ∀ q : Real × Real, TangentSpace I (F q) :=
    fun q ↦ V q.1 q.2
  have hW : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F q) (W q) : TangentBundle I M)) (s, t) := by
    simpa only [F, W] using hV
  have hF : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)) I 2 F (s, t) :=
    (Bundle.contMDiffAt_totalSpace_iff.mp hW).1
  set β : M := F (s, t) with hβ
  let Y : Real × Real → E := fun q ↦
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
      Real (F q) (W q)
  let U : Real × Real → E := fun q ↦ extChartAt I β (F q)
  let dY : Real × Real → E := fun q ↦
    fderiv Real (fun v : Real ↦ Y (q.1, v)) q.2 (1 : Real)
  let dU : Real × Real → E := fun q ↦
    fderiv Real (fun v : Real ↦ U (q.1, v)) q.2 (1 : Real)
  let Z : Real × Real → E := fun q ↦
    chartCovDerivAlong (I := I) g β (fun v : Real ↦ f q.1 v)
      (fun v : Real ↦ Y (q.1, v)) q.2
  have hY2 : ContDiffAt Real 2 Y (s, t) := by
    simpa only [Y, β] using
      fieldCoord_contDiffAt_at (I := I) F W (s, t) hW
  have hsrcβ : F (s, t) ∈ (chartAt H β).source := by
    rw [hβ]
    exact mem_chart_source H (F (s, t))
  have hU2 : ContDiffAt Real 2 U (s, t) := by
    have hext : ContMDiffAt I (modelWithCornersSelf Real E) 2
        (extChartAt I β) (F (s, t)) :=
      contMDiffAt_extChartAt' (I := I) (n := 2) (x := β) hsrcβ
    have hcomp := hext.comp (s, t) hF
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    simpa only [U, Function.comp_def] using hcomp
  have hYunc : ContDiffAt Real 2
      (Function.uncurry
        (fun q : Real × Real ↦ fun v : Real ↦ Y (q.1, v)))
      ((s, t), t) := by
    have hproj : ContDiffAt Real 2
        (fun z : (Real × Real) × Real ↦ (z.1.1, z.2)) ((s, t), t) := by
      fun_prop
    exact hY2.comp ((s, t), t) hproj
  have hUunc : ContDiffAt Real 2
      (Function.uncurry
        (fun q : Real × Real ↦ fun v : Real ↦ U (q.1, v)))
      ((s, t), t) := by
    have hproj : ContDiffAt Real 2
        (fun z : (Real × Real) × Real ↦ (z.1.1, z.2)) ((s, t), t) := by
      fun_prop
    exact hU2.comp ((s, t), t) hproj
  have htime : ContDiffAt Real 1 (fun q : Real × Real ↦ q.2) (s, t) :=
    contDiffAt_snd
  have hpartialY : ContDiffAt Real 1
      (fun q : Real × Real ↦
        fderiv Real (fun v : Real ↦ Y (q.1, v)) q.2) (s, t) :=
    ContDiffAt.fderiv (𝕜 := Real)
      (f := fun q : Real × Real ↦ fun v : Real ↦ Y (q.1, v))
      (g := fun q : Real × Real ↦ q.2) hYunc htime le_rfl
  have hpartialU : ContDiffAt Real 1
      (fun q : Real × Real ↦
        fderiv Real (fun v : Real ↦ U (q.1, v)) q.2) (s, t) :=
    ContDiffAt.fderiv (𝕜 := Real)
      (f := fun q : Real × Real ↦ fun v : Real ↦ U (q.1, v))
      (g := fun q : Real × Real ↦ q.2) hUunc htime le_rfl
  have hdY : ContDiffAt Real 1 dY (s, t) := by
    have heval :=
      (ContinuousLinearMap.apply Real E (1 : Real)).contDiff.contDiffAt.comp
        (s, t) hpartialY
    simpa only [dY, Function.comp_def, ContinuousLinearMap.apply_apply] using heval
  have hdU : ContDiffAt Real 1 dU (s, t) := by
    have heval :=
      (ContinuousLinearMap.apply Real E (1 : Real)).contDiff.contDiffAt.comp
        (s, t) hpartialU
    simpa only [dU, Function.comp_def, ContinuousLinearMap.apply_apply] using heval
  have hUint : U (s, t) ∈ interior (extChartAt I β).target := by
    have htarget : extChartAt I β (F (s, t)) ∈ (extChartAt I β).target :=
      (extChartAt I β).map_source (by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
          (I := I)]
        exact hsrcβ)
    rw [(isOpen_extChartAt_target (I := I) β).interior_eq]
    simpa only [U] using htarget
  have hGamma : ContDiffAt Real 1
      (fun q : Real × Real ↦
        chartChristoffelContraction (I := I) g β
          (dU q) (Y q) (U q)) (s, t) :=
    gammaContr_contDiffAt (I := I) (n := 1) g β dU Y U (s, t) hdU
      (hY2.of_le (by norm_num)) (hU2.of_le (by norm_num)) hUint
  have hZ : ContDiffAt Real 1 Z (s, t) := by
    have hadd := hdY.add hGamma
    have hchartCurve : ∀ q : Real × Real,
        chartCurve (I := I) β (fun v : Real ↦ f q.1 v) =
          fun v : Real ↦ extChartAt I β (f q.1 v) := by
      intro q
      rfl
    simpa only [Z, dY, dU, U, Y, F, ParallelTransport.chartCovDerivAlong_def,
      hchartCurve, Function.comp_def, fderiv_apply_one_eq_deriv] using hadd
  have hWev : ∀ᶠ q in 𝓝 (s, t), ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun p : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F p) (W p) : TangentBundle I M)) q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hW
  have hsrc : {q : Real × Real | F q ∈ (chartAt H β).source} ∈ 𝓝 (s, t) :=
    hF.continuousAt.preimage_mem_nhds
      ((chartAt H β).open_source.mem_nhds hsrcβ)
  have heq :
      (fun q : Real × Real ↦
        ((trivializationAt E (TangentSpace I) β)
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (F q)
            (covDerivAlong (I := I) g (fun v : Real ↦ f q.1 v)
              (fun v : Real ↦ V q.1 v) q.2))).2)
        =ᶠ[𝓝 (s, t)] Z := by
    filter_upwards [hsrc, hWev] with q hqSource hqW
    have hqF : ContMDiffAt
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) I 2 F q :=
      (Bundle.contMDiffAt_totalSpace_iff.mp hqW).1
    have hincl : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) 2
        (fun v : Real ↦ (q.1, v)) q.2 :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hslice : ContMDiffAt (modelWithCornersSelf Real Real) I 2
        (fun v : Real ↦ f q.1 v) q.2 := by
      simpa only [F, Function.comp_def] using hqF.comp q.2 hincl
    have hcoord := fieldCoord_contDiffAt_at (I := I) F W q hqW
    have hcoordSlice := hcoord.comp q.2
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hfield : DifferentiableAt Real
        (chartRepAt (I := I) (fun v : Real ↦ f q.1 v)
          (fun v : Real ↦ V q.1 v) q.2) q.2 := by
      rw [show chartRepAt (I := I) (fun v : Real ↦ f q.1 v)
          (fun v : Real ↦ V q.1 v) q.2 =
        fun v : Real ↦
          (trivializationAt E (TangentSpace I) (f q.1 q.2)).continuousLinearMapAt
            Real (f q.1 v) (V q.1 v) by
          funext v
          rw [chartRepAt_apply]]
      simpa only [F, W, Function.comp_def, id_eq] using
        hcoordSlice.differentiableAt (by norm_num)
    have hcov := covDeriv_coord_at (I := I) g
      (fun v : Real ↦ f q.1 v) (fun v : Real ↦ V q.1 v) q.2 β
      (hslice.mdifferentiableAt (by norm_num)) hqSource hfield
    have hrep :
        chartRepAtBase (I := I) β (fun v : Real ↦ f q.1 v)
            (fun v : Real ↦ V q.1 v) =
          fun v : Real ↦ Y (q.1, v) := by
      funext v
      rw [chartRepAtBase_apply]
    rw [hrep] at hcov
    have hbase : F q ∈
        (trivializationAt E (TangentSpace I) β).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hqSource
    dsimp only [Z]
    rw [← hcov]
    simp only [TotalSpace.mk']
    rw [(trivializationAt E (TangentSpace I) β).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) β).coe_linearMapAt_of_mem hbase]
  rw [Bundle.contMDiffAt_totalSpace_iff]
  constructor
  · simpa only [F] using hF.of_le (by norm_num)
  · have hfiberCD := hZ.congr_of_eventuallyEq heq
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at hfiberCD
    simpa only [F, β] using hfiberCD

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma cov_snd_coord_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) (s, t)) :
    ContDiffAt Real 1
      (fun q : Real × Real ↦
        (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
          Real (f q.1 q.2)
          (covDerivAlong (I := I) g (fun v : Real ↦ f q.1 v)
            (fun v : Real ↦ V q.1 v) q.2)) (s, t) := by
  exact fieldCoord_contDiffAt_at (I := I)
    (fun q : Real × Real ↦ f q.1 q.2)
    (fun q : Real × Real ↦
      covDerivAlong (I := I) g (fun v : Real ↦ f q.1 v)
        (fun v : Real ↦ V q.1 v) q.2)
    (s, t) (cov_snd_mdiff_at (I := I) g f V s t hV)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem cov_snd_diff_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) (s, t)) :
    DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real ↦ f s v)
        (fun v : Real ↦ covDerivAlong (I := I) g (fun w : Real ↦ f s w)
          (fun w : Real ↦ V s w) v) t) t := by
  have hcoord := cov_snd_coord_at (I := I) g f V s t hV
  have hslice := hcoord.comp t
    (contDiff_const.prodMk contDiff_id).contDiffAt
  rw [show chartRepAt (I := I) (fun v : Real ↦ f s v)
      (fun v : Real ↦ covDerivAlong (I := I) g (fun w : Real ↦ f s w)
        (fun w : Real ↦ V s w) v) t =
    fun v : Real ↦
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
        Real (f s v)
        (covDerivAlong (I := I) g (fun w : Real ↦ f s w)
          (fun w : Real ↦ V s w) v) by
      funext v
      rw [chartRepAt_apply]]
  simpa only [Function.comp_def, id_eq] using
    hslice.differentiableAt (by norm_num)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem cov_snd_fst_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) (s, t)) :
    DifferentiableAt Real
      (chartRepAt (I := I) (fun u : Real ↦ f u t)
        (fun u : Real ↦ covDerivAlong (I := I) g (fun v : Real ↦ f u v)
          (fun v : Real ↦ V u v) t) s) s := by
  have hcoord := cov_snd_coord_at (I := I) g f V s t hV
  have hslice := hcoord.comp s
    (contDiff_id.prodMk contDiff_const).contDiffAt
  rw [show chartRepAt (I := I) (fun u : Real ↦ f u t)
      (fun u : Real ↦ covDerivAlong (I := I) g (fun v : Real ↦ f u v)
        (fun v : Real ↦ V u v) t) s =
    fun u : Real ↦
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
        Real (f u t)
        (covDerivAlong (I := I) g (fun v : Real ↦ f u v)
          (fun v : Real ↦ V u v) t) by
      funext u
      rw [chartRepAt_apply]]
  simpa only [Function.comp_def, id_eq] using
    hslice.differentiableAt (by norm_num)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem cov_snd_smooth
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M))) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (covDerivAlong (I := I) g (fun v : Real => f q.1 v)
            (fun v : Real => V q.1 v) q.2) : TangentBundle I M)) := by
  classical
  let F : Real × Real → M := fun q => f q.1 q.2
  let W : ∀ q : Real × Real, TangentSpace I (F q) :=
    fun q => V q.1 q.2
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (F q) (W q) : TangentBundle I M)) := by
    simpa only [F, W] using hV
  have hF :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ F := by
    intro q
    exact (Bundle.contMDiffAt_totalSpace_iff.mp hW.contMDiffAt).1
  rw [contMDiff_infty]
  intro n q₀
  set β : M := F q₀ with hβ
  let Y : Real × Real → E := fun q =>
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
      Real (F q) (W q)
  let U : Real × Real → E := fun q => extChartAt I β (F q)
  let dY : Real × Real → E := fun q =>
    fderiv Real (fun v : Real => Y (q.1, v)) q.2 (1 : Real)
  let dU : Real × Real → E := fun q =>
    fderiv Real (fun v : Real => U (q.1, v)) q.2 (1 : Real)
  let Z : Real × Real → E := fun q =>
    chartCovDerivAlong (I := I) g β (fun v : Real => f q.1 v)
      (fun v : Real => Y (q.1, v)) q.2
  have hYinf : ContDiffAt Real ∞ Y q₀ := by
    simpa only [Y, β] using fieldCoord_contDiffAt (I := I) F W hW q₀
  have hsrcβ : F q₀ ∈ (chartAt H β).source := by
    rw [hβ]
    exact mem_chart_source H (F q₀)
  have hUinf : ContDiffAt Real ∞ U q₀ := by
    have hext :
        ContMDiffAt I (modelWithCornersSelf Real E) ∞
          (extChartAt I β) (F q₀) :=
      contMDiffAt_extChartAt' (I := I) (n := ∞) (x := β) hsrcβ
    have hcomp := hext.comp q₀ hF.contMDiffAt
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    rw [show U = (extChartAt I β) ∘ F by
      funext q
      rfl]
    exact hcomp
  have hY3 :
      ContDiffAt Real ((n : WithTop ℕ∞) + 1)
        (Function.uncurry (fun q : Real × Real => fun v : Real => Y (q.1, v)))
        (q₀, q₀.2) := by
    have hproj :
        ContDiffAt Real ∞
          (fun z : (Real × Real) × Real => (z.1.1, z.2))
          (q₀, q₀.2) := by
      fun_prop
    have hcomp := hYinf.comp (q₀, q₀.2) hproj
    exact hcomp.of_le
      (by exact_mod_cast le_top :
        ((n : WithTop ℕ∞) + 1) ≤ ∞)
  have hU3 :
      ContDiffAt Real ((n : WithTop ℕ∞) + 1)
        (Function.uncurry (fun q : Real × Real => fun v : Real => U (q.1, v)))
        (q₀, q₀.2) := by
    have hproj :
        ContDiffAt Real ∞
          (fun z : (Real × Real) × Real => (z.1.1, z.2))
          (q₀, q₀.2) := by
      fun_prop
    have hcomp := hUinf.comp (q₀, q₀.2) hproj
    exact hcomp.of_le
      (by exact_mod_cast le_top :
        ((n : WithTop ℕ∞) + 1) ≤ ∞)
  have htime :
      ContDiffAt Real (n : WithTop ℕ∞) (fun q : Real × Real => q.2) q₀ :=
    contDiffAt_snd
  have hpartialY :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real =>
          fderiv Real (fun v : Real => Y (q.1, v)) q.2)
        q₀ :=
    ContDiffAt.fderiv (𝕜 := Real)
      (f := fun q : Real × Real => fun v : Real => Y (q.1, v))
      (g := fun q : Real × Real => q.2) hY3 htime le_rfl
  have hpartialU :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real =>
          fderiv Real (fun v : Real => U (q.1, v)) q.2)
        q₀ :=
    ContDiffAt.fderiv (𝕜 := Real)
      (f := fun q : Real × Real => fun v : Real => U (q.1, v))
      (g := fun q : Real × Real => q.2) hU3 htime le_rfl
  have hdY : ContDiffAt Real (n : WithTop ℕ∞) dY q₀ := by
    have heval :=
      (ContinuousLinearMap.apply Real E (1 : Real)).contDiff.contDiffAt.comp
        q₀ hpartialY
    rw [show dY = (ContinuousLinearMap.apply Real E (1 : Real)) ∘
      (fun q : Real × Real => fderiv Real (fun v : Real => Y (q.1, v)) q.2) by
        funext q
        rfl]
    exact heval
  have hdU : ContDiffAt Real (n : WithTop ℕ∞) dU q₀ := by
    have heval :=
      (ContinuousLinearMap.apply Real E (1 : Real)).contDiff.contDiffAt.comp
        q₀ hpartialU
    rw [show dU = (ContinuousLinearMap.apply Real E (1 : Real)) ∘
      (fun q : Real × Real => fderiv Real (fun v : Real => U (q.1, v)) q.2) by
        funext q
        rfl]
    exact heval
  have hUint : U q₀ ∈ interior (extChartAt I β).target := by
    have htarget :
        extChartAt I β (F q₀) ∈ (extChartAt I β).target :=
      (extChartAt I β).map_source
        (by
          rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
            (I := I)]
          exact hsrcβ)
    rw [(isOpen_extChartAt_target (I := I) β).interior_eq]
    simpa only [U] using htarget
  have hGamma :
      ContDiffAt Real (n : WithTop ℕ∞)
        (fun q : Real × Real =>
          chartChristoffelContraction (I := I) g β
            (dU q) (Y q) (U q))
        q₀ :=
    gammaContr_contDiffAt (I := I) (n := n) g β dU Y U q₀ hdU
      (hYinf.of_le
        (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞))
      (hUinf.of_le
        (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞))
      hUint
  have hZ : ContDiffAt Real (n : WithTop ℕ∞) Z q₀ := by
    have hadd := hdY.add hGamma
    rw [show Z = (fun q : Real × Real =>
        dY q + chartChristoffelContraction (I := I) g β (dU q) (Y q) (U q)) by
      funext q
      rcases q with ⟨s, t⟩
      simp only [Z, dY, dU, U, F, ParallelTransport.chartCovDerivAlong_def,
        fderiv_apply_one_eq_deriv]
      rw [show chartCurve (I := I) β (fun v : Real => f s v) =
        (fun v : Real => extChartAt I β (f s v)) by rfl]]
    exact hadd
  have hslice : ∀ s : Real,
      ContMDiff (modelWithCornersSelf Real Real) I (8 : Nat)
        (fun v : Real => f s v) := by
    intro s
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        ∞ (fun v : Real => (s, v)) :=
      contMDiff_const.prodMk contMDiff_id
    have h8le : ((8 : Nat) : WithTop ℕ∞) ≤ ∞ := by
      show ((8 : Nat) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr (le_top : ((8 : Nat) : ℕ∞) ≤ ⊤)
    exact (hF.comp hincl).of_le h8le
  have hinner : ∀ q : Real × Real, DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f q.1 v)
        (fun v : Real => V q.1 v) q.2) q.2 := by
    intro q
    have hcoord := fieldCoord_contDiffAt (I := I) F W hW q
    have hincl : ContDiffAt Real ∞ (fun v : Real => (q.1, v)) q.2 :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hs := hcoord.comp q.2 hincl
    rw [show chartRepAt (I := I) (fun v : Real => f q.1 v)
        (fun v : Real => V q.1 v) q.2 =
      (fun p : Real × Real =>
        (trivializationAt E (TangentSpace I) (f q.1 q.2)).continuousLinearMapAt
          Real (F p) (W p)) ∘ fun v : Real => (q.1, v) by
        funext v
        rfl]
    exact hs.differentiableAt (by simp)
  have hopen : IsOpen {q : Real × Real | F q ∈ (chartAt H β).source} :=
    hF.continuous.isOpen_preimage _ (chartAt H β).open_source
  have heq :
      (fun q : Real × Real =>
        ((trivializationAt E (TangentSpace I) β)
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (F q)
            (covDerivAlong (I := I) g (fun v : Real => f q.1 v)
              (fun v : Real => V q.1 v) q.2))).2)
        =ᶠ[𝓝 q₀] Z := by
    filter_upwards [hopen.mem_nhds hsrcβ] with q hq
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun v : Real => f q.1 v) (fun v : Real => V q.1 v)
        q.2 β (hslice q.1) hq (hinner q)
    have hrep :
        chartRepAtBase (I := I) β (fun v : Real => f q.1 v)
            (fun v : Real => V q.1 v) =
          fun v : Real => Y (q.1, v) := by
      funext v
      rw [chartRepAtBase_apply]
    rw [hrep] at hcoord
    have hbase :
        F q ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hq
    dsimp only [Z]
    rw [← hcoord]
    simp only [TotalSpace.mk']
    rw [(trivializationAt E (TangentSpace I) β).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) β).coe_linearMapAt_of_mem hbase]
  rw [Bundle.contMDiffAt_totalSpace_iff]
  constructor
  · simpa only [F] using
      (hF.contMDiffAt.of_le
        (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞))
  · have hfiberCD := hZ.congr_of_eventuallyEq heq
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at hfiberCD
    simpa only [F, β] using hfiberCD

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem cov_fst_smooth
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M))) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (covDerivAlong (I := I) g (fun s : Real => f s q.2)
            (fun s : Real => V s q.2) q.1) : TangentBundle I M)) := by
  let swap : Real × Real → Real × Real := fun q => (q.2, q.1)
  have hswap : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ∞ swap := by
    simpa only [swap] using contMDiff_snd.prodMk contMDiff_fst
  have hVswap :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.2 q.1) (V q.2 q.1) : TangentBundle I M)) := by
    rw [show (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.2 q.1) (V q.2 q.1) : TangentBundle I M)) =
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) ∘ swap by
        funext q
        rfl]
    exact hV.comp hswap
  have hsnd :=
    cov_snd_smooth (I := I) g (fun s t : Real => f t s)
      (fun s t : Real => V t s) hVswap
  have hcomp := hsnd.comp hswap
  rw [show (fun q : Real × Real =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f q.1 q.2)
        (covDerivAlong (I := I) g (fun s : Real => f s q.2)
          (fun s : Real => V s q.2) q.1) : TangentBundle I M)) =
    (fun q : Real × Real =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f q.2 q.1)
        (covDerivAlong (I := I) g (fun v : Real => f v q.1)
          (fun v : Real => V v q.1) q.2) : TangentBundle I M)) ∘ swap by
      funext q
      rfl]
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_commute_at
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real)
    (hV : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)) (s, t)) :
    covDerivAlong (I := I) g (fun u : Real ↦ f u t)
        (fun u : Real ↦
          covDerivAlong (I := I) g (fun v : Real ↦ f u v)
            (fun v : Real ↦ V u v) t) s -
      covDerivAlong (I := I) g (fun v : Real ↦ f s v)
        (fun v : Real ↦
          covDerivAlong (I := I) g (fun u : Real ↦ f u v)
            (fun u : Real ↦ V u v) s) t =
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f s t))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun u : Real ↦ f u t) s (1 : Real))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun v : Real ↦ f s v) t (1 : Real))
        (V s t) := by
  classical
  let F : Real × Real → M := fun q ↦ f q.1 q.2
  let W : ∀ q : Real × Real, TangentSpace I (F q) :=
    fun q ↦ V q.1 q.2
  have hW : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F q) (W q) : TangentBundle I M)) (s, t) := by
    simpa only [F, W] using hV
  have hF : ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)) I 2 F (s, t) :=
    (Bundle.contMDiffAt_totalSpace_iff.mp hW).1
  set β : M := f s t with hβ
  let Y : Real → Real → E := fun u v ↦
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
      Real (f u v) (V u v)
  have hsrcβ : f s t ∈ (chartAt H β).source := by
    rw [hβ]
    exact mem_chart_source H (f s t)
  have hY2 :
      ContDiffAt Real 2 (fun q : Real × Real ↦ Y q.1 q.2) (s, t) := by
    simpa only [F, W, Y, β] using
      fieldCoord_contDiffAt_at (I := I) F W (s, t) hW
  have hF2 : ContDiffAt Real 2
      (fun q : Real × Real ↦ extChartAt I β (f q.1 q.2)) (s, t) := by
    have hext : ContMDiffAt I (modelWithCornersSelf Real E) 2
        (extChartAt I β) (F (s, t)) :=
      contMDiffAt_extChartAt' (I := I) (n := 2) (x := β) hsrcβ
    have hcomp : ContMDiffAt
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real E) 2
        (fun q : Real × Real ↦ extChartAt I β (f q.1 q.2)) (s, t) := by
      simpa only [F, Function.comp_def] using hext.comp (s, t) hF
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hcomp
  have hfixed :=
    Coordinates.commutator_eq_chartRiemannCLM (I := I) g f Y s t hF2 hY2
  rw [← DifferentialGeometry.Geometry.Connection.riemannOp_eq_chartRiemannCLM_apply_of_basis_identity
        (I := I) g (f s t)
        (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
          (I := I) g (f s t))] at hfixed
  have hWev : ∀ᶠ q in 𝓝 (s, t), ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun p : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F p) (W p) : TangentBundle I M)) q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hW
  have hlineL : Tendsto (fun u : Real ↦ (u, t)) (𝓝 s) (𝓝 (s, t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hlineR : Tendsto (fun v : Real ↦ (s, v)) (𝓝 t) (𝓝 (s, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hWevL : ∀ᶠ u in 𝓝 s, ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun p : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F p) (W p) : TangentBundle I M)) (u, t) :=
    hlineL.eventually hWev
  have hWevR : ∀ᶠ v in 𝓝 t, ContMDiffAt
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent 2
      (fun p : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (F p) (W p) : TangentBundle I M)) (s, v) :=
    hlineR.eventually hWev
  have hcurveL : ContMDiffAt (modelWithCornersSelf Real Real) I 2
      (fun u : Real ↦ f u t) s := by
    have hincl : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) 2
        (fun u : Real ↦ (u, t)) s :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    simpa only [F, Function.comp_def] using hF.comp s hincl
  have hcurveR : ContMDiffAt (modelWithCornersSelf Real Real) I 2
      (fun v : Real ↦ f s v) t := by
    have hincl : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) 2
        (fun v : Real ↦ (s, v)) t :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    simpa only [F, Function.comp_def] using hF.comp t hincl
  have hsrcL : {u : Real | f u t ∈ (chartAt H β).source} ∈ 𝓝 s :=
    hcurveL.continuousAt.preimage_mem_nhds
      ((chartAt H β).open_source.mem_nhds hsrcβ)
  have hsrcR : {v : Real | f s v ∈ (chartAt H β).source} ∈ 𝓝 t :=
    hcurveR.continuousAt.preimage_mem_nhds
      ((chartAt H β).open_source.mem_nhds hsrcβ)
  let innerL : ∀ u : Real, TangentSpace I (f u t) := fun u ↦
    covDerivAlong (I := I) g (fun v : Real ↦ f u v)
      (fun v : Real ↦ V u v) t
  let innerR : ∀ v : Real, TangentSpace I (f s v) := fun v ↦
    covDerivAlong (I := I) g (fun u : Real ↦ f u v)
      (fun u : Real ↦ V u v) s
  have hrepOuterL :
      chartRepAt (I := I) (fun u : Real ↦ f u t) innerL s
        =ᶠ[𝓝 s]
          fun u : Real ↦
            chartCovDerivAlong (I := I) g β (fun v : Real ↦ f u v)
              (fun v : Real ↦ Y u v) t := by
    filter_upwards [hsrcL, hWevL] with u huSource huW
    have huF : ContMDiffAt
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) I 2 F (u, t) :=
      (Bundle.contMDiffAt_totalSpace_iff.mp huW).1
    have hincl : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) 2
        (fun v : Real ↦ (u, v)) t :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hslice : ContMDiffAt (modelWithCornersSelf Real Real) I 2
        (fun v : Real ↦ f u v) t := by
      simpa only [F, Function.comp_def] using huF.comp t hincl
    have hcoord := fieldCoord_contDiffAt_at (I := I) F W (u, t) huW
    have hcoordSlice := hcoord.comp t
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hfield : DifferentiableAt Real
        (chartRepAt (I := I) (fun v : Real ↦ f u v)
          (fun v : Real ↦ V u v) t) t := by
      rw [show chartRepAt (I := I) (fun v : Real ↦ f u v)
          (fun v : Real ↦ V u v) t =
        fun v : Real ↦
          (trivializationAt E (TangentSpace I) (f u t)).continuousLinearMapAt
            Real (f u v) (V u v) by
          funext v
          rw [chartRepAt_apply]]
      simpa only [F, W, Function.comp_def, id_eq] using
        hcoordSlice.differentiableAt (by norm_num)
    have hcov := covDeriv_coord_at (I := I) g
      (fun v : Real ↦ f u v) (fun v : Real ↦ V u v) t β
      (hslice.mdifferentiableAt (by norm_num)) huSource hfield
    have hrep :
        chartRepAtBase (I := I) β (fun v : Real ↦ f u v)
            (fun v : Real ↦ V u v) =
          fun v : Real ↦ Y u v := by
      funext v
      rw [chartRepAtBase_apply]
    rw [hrep] at hcov
    rw [chartRepAt_apply]
    change
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
          Real (f u t) (innerL u) = _
    rw [← hβ]
    exact hcov
  have hrepOuterR :
      chartRepAt (I := I) (fun v : Real ↦ f s v) innerR t
        =ᶠ[𝓝 t]
          fun v : Real ↦
            chartCovDerivAlong (I := I) g β (fun u : Real ↦ f u v)
              (fun u : Real ↦ Y u v) s := by
    filter_upwards [hsrcR, hWevR] with v hvSource hvW
    have hvF : ContMDiffAt
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) I 2 F (s, v) :=
      (Bundle.contMDiffAt_totalSpace_iff.mp hvW).1
    have hincl : ContMDiffAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real)) 2
        (fun u : Real ↦ (u, v)) s :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    have hslice : ContMDiffAt (modelWithCornersSelf Real Real) I 2
        (fun u : Real ↦ f u v) s := by
      simpa only [F, Function.comp_def] using hvF.comp s hincl
    have hcoord := fieldCoord_contDiffAt_at (I := I) F W (s, v) hvW
    have hcoordSlice := hcoord.comp s
      (contDiff_id.prodMk contDiff_const).contDiffAt
    have hfield : DifferentiableAt Real
        (chartRepAt (I := I) (fun u : Real ↦ f u v)
          (fun u : Real ↦ V u v) s) s := by
      rw [show chartRepAt (I := I) (fun u : Real ↦ f u v)
          (fun u : Real ↦ V u v) s =
        fun u : Real ↦
          (trivializationAt E (TangentSpace I) (f s v)).continuousLinearMapAt
            Real (f u v) (V u v) by
          funext u
          rw [chartRepAt_apply]]
      simpa only [F, W, Function.comp_def, id_eq] using
        hcoordSlice.differentiableAt (by norm_num)
    have hcov := covDeriv_coord_at (I := I) g
      (fun u : Real ↦ f u v) (fun u : Real ↦ V u v) s β
      (hslice.mdifferentiableAt (by norm_num)) hvSource hfield
    have hrep :
        chartRepAtBase (I := I) β (fun u : Real ↦ f u v)
            (fun u : Real ↦ V u v) =
          fun u : Real ↦ Y u v := by
      funext u
      rw [chartRepAtBase_apply]
    rw [hrep] at hcov
    rw [chartRepAt_apply]
    change
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
          Real (f s v) (innerR v) = _
    rw [← hβ]
    exact hcov
  have hΓ : ∀ i j k : Fin (Module.finrank Real E),
      DifferentiableAt Real
        (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel
          (I := I) g β i j k)
        (extChartAt I β (f s t)) := by
    intro i j k
    rw [hβ]
    exact Coordinates.chartChristoffel_differentiableAt_self (I := I) g β i j k
  have houterL : DifferentiableAt Real
      (chartRepAt (I := I) (fun u : Real ↦ f u t) innerL s) s := by
    refine hrepOuterL.differentiableAt_iff.mpr ?_
    exact
      (Coordinates.hasDerivAt_innerW (I := I) g β f Y s t hF2 hY2 hΓ).differentiableAt
  have houterR : DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real ↦ f s v) innerR t) t := by
    refine hrepOuterR.differentiableAt_iff.mpr ?_
    exact
      (Coordinates.hasDerivAt_innerW_snd (I := I) g β f Y s t hF2 hY2 hΓ).differentiableAt
  have hbaseL :
      chartRepAtBase (I := I) β (fun u : Real ↦ f u t) innerL =
        chartRepAt (I := I) (fun u : Real ↦ f u t) innerL s := by
    rw [hβ]
    exact ParallelTransport.Derivative.chartRepAtBase_foot (I := I) (fun u : Real ↦ f u t) innerL s
  have hbaseR :
      chartRepAtBase (I := I) β (fun v : Real ↦ f s v) innerR =
        chartRepAt (I := I) (fun v : Real ↦ f s v) innerR t := by
    rw [hβ]
    exact ParallelTransport.Derivative.chartRepAtBase_foot (I := I) (fun v : Real ↦ f s v) innerR t
  have houterCoordL :
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f s t)
          (covDerivAlong (I := I) g (fun u : Real ↦ f u t) innerL s) =
        chartCovDerivAlong (I := I) g β (fun u : Real ↦ f u t)
          (fun u : Real ↦
            chartCovDerivAlong (I := I) g β (fun v : Real ↦ f u v)
              (fun v : Real ↦ Y u v) t) s := by
    have hcoord := covDeriv_coord_at (I := I) g
      (fun u : Real ↦ f u t) innerL s β
      (hcurveL.mdifferentiableAt (by norm_num)) hsrcβ houterL
    rw [hbaseL, ParallelTransport.chartCovDerivAlong_def, hrepOuterL.deriv_eq,
      hrepOuterL.eq_of_nhds] at hcoord
    exact hcoord
  have houterCoordR :
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f s t)
          (covDerivAlong (I := I) g (fun v : Real ↦ f s v) innerR t) =
        chartCovDerivAlong (I := I) g β (fun v : Real ↦ f s v)
          (fun v : Real ↦
            chartCovDerivAlong (I := I) g β (fun u : Real ↦ f u v)
              (fun u : Real ↦ Y u v) s) t := by
    have hcoord := covDeriv_coord_at (I := I) g
      (fun v : Real ↦ f s v) innerR t β
      (hcurveR.mdifferentiableAt (by norm_num)) hsrcβ houterR
    rw [hbaseR, ParallelTransport.chartCovDerivAlong_def, hrepOuterR.deriv_eq,
      hrepOuterR.eq_of_nhds] at hcoord
    exact hcoord
  have hfootCLM : ∀ x : TangentSpace I (f s t),
      (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
          Real (f s t) x = x := by
    intro x
    have hsrc : f s t ∈ (chartAt H (f s t)).source :=
      mem_chart_source H (f s t)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (I := I) hsrc]
    exact (tangentBundleCore I M).coordChange_self
      (achart H (f s t)) (f s t) (mem_achart_source H (f s t)) x
  rw [hβ, hfootCLM] at houterCoordL houterCoordR
  have hslotL :
      fderiv Real (fun u : Real ↦ extChartAt I (f s t) (f u t))
          s (1 : Real) =
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun u : Real ↦ f u t) s (1 : Real) : E) := by
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun u : Real ↦ f u t)
        (hcurveL.mdifferentiableAt (by norm_num))
        (f s t) (mem_chart_source H (f s t))
    have hcomp :
        (extChartAt I (f s t) ∘ fun u : Real ↦ f u t) =
          fun u : Real ↦ extChartAt I (f s t) (f u t) := rfl
    rw [hcomp, hfootCLM] at hbridge
    exact hbridge.symm
  have hslotR :
      fderiv Real (fun v : Real ↦ extChartAt I (f s t) (f s v))
          t (1 : Real) =
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun v : Real ↦ f s v) t (1 : Real) : E) := by
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun v : Real ↦ f s v)
        (hcurveR.mdifferentiableAt (by norm_num))
        (f s t) (mem_chart_source H (f s t))
    have hcomp :
        (extChartAt I (f s t) ∘ fun v : Real ↦ f s v) =
          fun v : Real ↦ extChartAt I (f s t) (f s v) := rfl
    rw [hcomp, hfootCLM] at hbridge
    exact hbridge.symm
  have hYst : Y s t = V s t := by
    change
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
          Real (f s t) (V s t) = V s t
    rw [hβ]
    exact hfootCLM (V s t)
  rw [hslotL, hslotR, hYst] at hfixed
  have hcurv := centeredChartTangentEquiv_riemannOp (I := I) g (f s t)
    (mfderiv (modelWithCornersSelf Real Real) I
      (fun u : Real ↦ f u t) s (1 : Real) : E)
    (mfderiv (modelWithCornersSelf Real Real) I
      (fun v : Real ↦ f s v) t (1 : Real) : E)
    (V s t : E)
  have hfixedRaw := hfixed.trans hcurv
  change
    covDerivAlong (I := I) g (fun u : Real ↦ f u t) innerL s -
      covDerivAlong (I := I) g (fun v : Real ↦ f s v) innerR t = _
  rw [houterCoordL, houterCoordR]
  rw [hβ]
  exact hfixedRaw

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_commute_smooth
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : Coordinates.IsSmoothVariation (I := I) f)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real)
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M))) :
    covDerivAlong (I := I) g (fun s : Real => f s t)
        (fun s : Real =>
          covDerivAlong (I := I) g (fun v : Real => f s v)
            (fun v : Real => V s v) t) 0 -
      covDerivAlong (I := I) g (fun v : Real => f 0 v)
        (fun v : Real =>
          covDerivAlong (I := I) g (fun s : Real => f s v)
            (fun s : Real => V s v) 0) t =
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f 0 t))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real => f s t) 0 (1 : Real))
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun v : Real => f 0 v) t (1 : Real))
        (V 0 t) := by
  classical
  let F : Real × Real → M := fun q => f q.1 q.2
  let W : ∀ q : Real × Real, TangentSpace I (F q) :=
    fun q => V q.1 q.2
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (F q) (W q) : TangentBundle I M)) := by
    simpa only [F, W] using hV
  have hV2 : ContDiffAt Real 2
      (fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f 0 t)).continuousLinearMapAt
          Real (f q.1 q.2) (V q.1 q.2))
      (0, t) := by
    simpa only [F, W] using
      (fieldCoord_contDiffAt (I := I) F W hW (0, t)).of_le
        (by norm_cast)
  have hinnerL : ∀ s : Real, DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f s v)
        (fun v : Real => V s v) t) t := by
    intro s
    have hcoord := fieldCoord_contDiffAt (I := I) F W hW (s, t)
    have hincl : ContDiffAt Real ∞ (fun v : Real => (s, v)) t :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hslice := hcoord.comp t hincl
    rw [show chartRepAt (I := I) (fun v : Real => f s v)
        (fun v : Real => V s v) t =
      (fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f s t)).continuousLinearMapAt
          Real (F q) (W q)) ∘ fun v : Real => (s, v) by
        funext v
        rfl]
    exact hslice.differentiableAt (by simp)
  have hinnerR : ∀ v : Real, DifferentiableAt Real
      (chartRepAt (I := I) (fun s : Real => f s v)
        (fun s : Real => V s v) 0) 0 := by
    intro v
    have hcoord := fieldCoord_contDiffAt (I := I) F W hW (0, v)
    have hincl : ContDiffAt Real ∞ (fun s : Real => (s, v)) 0 :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    have hslice := hcoord.comp 0 hincl
    rw [show chartRepAt (I := I) (fun s : Real => f s v)
        (fun s : Real => V s v) 0 =
      (fun q : Real × Real =>
        (trivializationAt E (TangentSpace I) (f 0 v)).continuousLinearMapAt
          Real (F q) (W q)) ∘ fun s : Real => (s, v) by
        funext s
        rfl]
    exact hslice.differentiableAt (by simp)
  set β : M := f 0 t with hβ
  set Y : Real → Real → E := fun s v =>
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
      Real (f s v) (V s v) with hY
  have hY2 :
      ContDiffAt Real 2 (fun q : Real × Real => Y q.1 q.2) (0, t) := by
    simpa only [Y, β] using hV2
  have hsliceL : ∀ s : Real,
      ContMDiff (modelWithCornersSelf Real Real) I (8 : Nat)
        (fun v : Real => f s v) := by
    intro s
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (8 : Nat) (fun v : Real => (s, v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hsliceR : ∀ v : Real,
      ContMDiff (modelWithCornersSelf Real Real) I (8 : Nat)
        (fun s : Real => f s v) := by
    intro v
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (8 : Nat) (fun s : Real => (s, v)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have htransverse : ContMDiff
      (modelWithCornersSelf Real Real) I (8 : Nat)
      (fun s : Real => f s t) :=
    hsliceR t
  have hcentral : ContMDiff
      (modelWithCornersSelf Real Real) I (8 : Nat)
      (fun v : Real => f 0 v) :=
    hsliceL 0
  have hsrcβ : f 0 t ∈ (chartAt H β).source := by
    rw [hβ]
    exact mem_chart_source H (f 0 t)
  have hrepL : ∀ s : Real,
      chartRepAtBase (I := I) β (fun v : Real => f s v)
          (fun v : Real => V s v) =
        fun v : Real => Y s v := by
    intro s
    funext v
    rw [chartRepAtBase_apply, hY]
  have hrepR : ∀ v : Real,
      chartRepAtBase (I := I) β (fun s : Real => f s v)
          (fun s : Real => V s v) =
        fun s : Real => Y s v := by
    intro v
    funext s
    rw [chartRepAtBase_apply, hY]
  have hinnerCoordL : ∀ s : Real,
      f s t ∈ (chartAt H β).source →
        (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
            Real (f s t)
            (covDerivAlong (I := I) g (fun v : Real => f s v)
              (fun v : Real => V s v) t) =
          chartCovDerivAlong (I := I) g β (fun v : Real => f s v)
            (fun v : Real => Y s v) t := by
    intro s hs
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun v : Real => f s v) (fun v : Real => V s v)
        t β (hsliceL s) hs (hinnerL s)
    rw [hrepL s] at hcoord
    exact hcoord
  have hinnerCoordR : ∀ v : Real,
      f 0 v ∈ (chartAt H β).source →
        (trivializationAt E (TangentSpace I) β).continuousLinearMapAt
            Real (f 0 v)
            (covDerivAlong (I := I) g (fun s : Real => f s v)
              (fun s : Real => V s v) 0) =
          chartCovDerivAlong (I := I) g β (fun s : Real => f s v)
            (fun s : Real => Y s v) 0 := by
    intro v hv
    have hcoord :=
      chartCoord_covDerivAlong_eq_chartCovDerivAlong_chartRepAtBase (I := I) (n := (8 : Nat)) (by norm_num)
        g (fun s : Real => f s v) (fun s : Real => V s v)
        0 β (hsliceR v) hv (hinnerR v)
    rw [hrepR v] at hcoord
    exact hcoord
  let innerL : ∀ s : Real, TangentSpace I (f s t) := fun s =>
    covDerivAlong (I := I) g (fun v : Real => f s v)
      (fun v : Real => V s v) t
  let innerR : ∀ v : Real, TangentSpace I (f 0 v) := fun v =>
    covDerivAlong (I := I) g (fun s : Real => f s v)
      (fun s : Real => V s v) 0
  have hopenL : IsOpen {s : Real | f s t ∈ (chartAt H β).source} :=
    htransverse.continuous.isOpen_preimage _ (chartAt H β).open_source
  have hopenR : IsOpen {v : Real | f 0 v ∈ (chartAt H β).source} :=
    hcentral.continuous.isOpen_preimage _ (chartAt H β).open_source
  have hrepOuterL :
      chartRepAt (I := I) (fun s : Real => f s t) innerL 0
        =ᶠ[𝓝 (0 : Real)]
          fun s : Real =>
            chartCovDerivAlong (I := I) g β (fun v : Real => f s v)
              (fun v : Real => Y s v) t := by
    filter_upwards [hopenL.mem_nhds hsrcβ] with s hs
    rw [chartRepAt_apply]
    rw [← hβ]
    exact hinnerCoordL s hs
  have hrepOuterR :
      chartRepAt (I := I) (fun v : Real => f 0 v) innerR t
        =ᶠ[𝓝 t]
          fun v : Real =>
            chartCovDerivAlong (I := I) g β (fun s : Real => f s v)
              (fun s : Real => Y s v) 0 := by
    filter_upwards [hopenR.mem_nhds hsrcβ] with v hv
    rw [chartRepAt_apply]
    rw [← hβ]
    exact hinnerCoordR v hv
  have hF2 :
      ContDiffAt Real 2
        (fun q : Real × Real => extChartAt I β (f q.1 q.2)) (0, t) :=
    (FirstVariation.chartPulled_contDiffAt_infty (I := I) f hf β 0 t hsrcβ).of_le
      (by norm_cast)
  have hΓ : ∀ i j k : Fin (Module.finrank Real E),
      DifferentiableAt Real
        (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel
          (I := I) g β i j k)
        (extChartAt I β (f 0 t)) := by
    intro i j k
    rw [hβ]
    exact Coordinates.chartChristoffel_differentiableAt_self (I := I) g β i j k
  have houterL : DifferentiableAt Real
      (chartRepAt (I := I) (fun s : Real => f s t) innerL 0) 0 := by
    refine hrepOuterL.differentiableAt_iff.mpr ?_
    exact
      (Coordinates.hasDerivAt_innerW (I := I) g β f Y 0 t hF2 hY2 hΓ).differentiableAt
  have houterR : DifferentiableAt Real
      (chartRepAt (I := I) (fun v : Real => f 0 v) innerR t) t := by
    refine hrepOuterR.differentiableAt_iff.mpr ?_
    exact
      (Coordinates.hasDerivAt_innerW_snd (I := I) g β f Y 0 t hF2 hY2 hΓ).differentiableAt
  exact
    cov_commute_curv (I := I) g f hf V t hV2 hinnerL hinnerR
      houterL houterR

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_snd2_commute
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : Coordinates.IsSmoothVariation (I := I) f)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (t : Real) :
    TwoParameterFields.covFst (I := I) g f (fun s v => TwoParameterFields.covSnd2 (I := I) g f V s v) 0 t =
      TwoParameterFields.covSnd (I := I) g f
          (fun s v =>
            TwoParameterFields.covSndFst (I := I) g f V s v +
              TwoParameterFields.varCurv (I := I) g f V s v) 0 t +
        TwoParameterFields.varCurv (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t := by
  have hDt :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2)
            (TwoParameterFields.covSnd (I := I) g f V q.1 q.2) : TangentBundle I M)) := by
    simpa only [TwoParameterFields.covSnd] using cov_snd_smooth (I := I) g f V hV
  have hcomm1 : ∀ v : Real,
      TwoParameterFields.covFstSnd (I := I) g f V 0 v -
        TwoParameterFields.covSndFst (I := I) g f V 0 v =
      TwoParameterFields.varCurv (I := I) g f V 0 v := by
    intro v
    simpa only [TwoParameterFields.covFstSnd, TwoParameterFields.covSndFst, TwoParameterFields.varCurv, TwoParameterFields.covFst, TwoParameterFields.covSnd,
      TwoParameterFields.varFst, TwoParameterFields.varSnd, TwoParameterFields.curvAlong] using
      cov_commute_smooth (I := I) g f hf V v hV
  have hfield :
      (fun v : Real => TwoParameterFields.covFstSnd (I := I) g f V 0 v) =
      fun v : Real =>
        TwoParameterFields.covSndFst (I := I) g f V 0 v +
          TwoParameterFields.varCurv (I := I) g f V 0 v := by
    funext v
    have hv := hcomm1 v
    linear_combination (norm := module) hv
  have hcomm2 :
      TwoParameterFields.covFstSnd (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t -
        TwoParameterFields.covSndFst (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t =
      TwoParameterFields.varCurv (I := I) g f
        (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t := by
    simpa only [TwoParameterFields.covFstSnd, TwoParameterFields.covSndFst, TwoParameterFields.varCurv, TwoParameterFields.covFst, TwoParameterFields.covSnd,
      TwoParameterFields.varFst, TwoParameterFields.varSnd, TwoParameterFields.curvAlong] using
      cov_commute_smooth (I := I) g f hf
        (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) t hDt
  have houter :
      TwoParameterFields.covSndFst (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t =
        TwoParameterFields.covSnd (I := I) g f
          (fun s v =>
            TwoParameterFields.covSndFst (I := I) g f V s v +
              TwoParameterFields.varCurv (I := I) g f V s v) 0 t := by
    change
      covDerivAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.covFstSnd (I := I) g f V 0 v) t =
        covDerivAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real =>
            TwoParameterFields.covSndFst (I := I) g f V 0 v +
              TwoParameterFields.varCurv (I := I) g f V 0 v) t
    rw [hfield]
  rw [houter] at hcomm2
  change
    TwoParameterFields.covFstSnd (I := I) g f
        (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t =
      TwoParameterFields.covSnd (I := I) g f
          (fun s v =>
            TwoParameterFields.covSndFst (I := I) g f V s v +
              TwoParameterFields.varCurv (I := I) g f V s v) 0 t +
        TwoParameterFields.varCurv (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t
  linear_combination (norm := module) hcomm2

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_varCurv
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TwoParameterFields.covSnd (I := I) g f
        (fun r v => TwoParameterFields.varCurv (I := I) g f V r v) s t =
      TwoParameterFields.curvDerivAlong (I := I) g (fun v : Real => f s v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f s v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f s v)
          (fun v : Real => V s v) t +
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f s v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun r w => TwoParameterFields.varFst (I := I) f r w) s v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f s v)
          (fun v : Real => V s v) t +
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f s v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f s v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun r w => TwoParameterFields.varSnd (I := I) f r w) s v)
          (fun v : Real => V s v) t +
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f s v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f s v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f s v)
          (fun v : Real => TwoParameterFields.covSnd (I := I) g f V s v) t := by
  simpa only [TwoParameterFields.covSnd, TwoParameterFields.varCurv] using
    cov_curvAlong (I := I) g (fun v : Real => f s v)
      (fun v : Real => TwoParameterFields.varFst (I := I) f s v)
      (fun v : Real => TwoParameterFields.varSnd (I := I) f s v)
      (fun v : Real => V s v) t

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_jacobianCurv
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (s t : Real) :
    TwoParameterFields.covFst (I := I) g f
        (fun r v => TwoParameterFields.jacobianCurv (I := I) g f V r v) s t =
      TwoParameterFields.curvDerivAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => V r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) s +
        TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => TwoParameterFields.covFst (I := I) g f V r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) s +
        TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => V r t)
          (fun r : Real =>
            TwoParameterFields.covFst (I := I) g f
              (fun a v => TwoParameterFields.varSnd (I := I) f a v) r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) s +
        TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => V r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
          (fun r : Real =>
            TwoParameterFields.covFst (I := I) g f
              (fun a v => TwoParameterFields.varSnd (I := I) f a v) r t) s := by
  simpa only [TwoParameterFields.covFst, TwoParameterFields.jacobianCurv] using
    cov_curvAlong (I := I) g (fun r : Real => f r t)
      (fun r : Real => V r t)
      (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
      (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) s

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem cov_snd2_expand
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : Coordinates.IsSmoothVariation (I := I) f)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (t : Real) :
    TwoParameterFields.covFst (I := I) g f (fun s v => TwoParameterFields.covSnd2 (I := I) g f V s v) 0 t =
      TwoParameterFields.covSnd2 (I := I) g f
          (fun s v => TwoParameterFields.covFst (I := I) g f V s v) 0 t +
        TwoParameterFields.curvDerivAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
          (fun v : Real => V 0 v) t +
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
          (fun v : Real => V 0 v) t +
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun s w => TwoParameterFields.varSnd (I := I) f s w) 0 v)
          (fun v : Real => V 0 v) t +
        (2 : Real) •
          TwoParameterFields.varCurv (I := I) g f
            (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t := by
  have hDt :=
    cov_snd_smooth (I := I) g f V hV
  have hDr :=
    cov_fst_smooth (I := I) g f V hV
  have hFstSnd :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2)
            (TwoParameterFields.covFstSnd (I := I) g f V q.1 q.2) :
              TangentBundle I M)) := by
    rw [show (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (TwoParameterFields.covFstSnd (I := I) g f V q.1 q.2) : TangentBundle I M)) =
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (covDerivAlong (I := I) g (fun s : Real => f s q.2)
            (fun s : Real => TwoParameterFields.covSnd (I := I) g f V s q.2) q.1) :
              TangentBundle I M)) by
        funext q
        rfl]
    exact cov_fst_smooth (I := I) g f
      (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) hDt
  have hSndFst :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f q.1 q.2)
            (TwoParameterFields.covSndFst (I := I) g f V q.1 q.2) :
              TangentBundle I M)) := by
    rw [show (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (TwoParameterFields.covSndFst (I := I) g f V q.1 q.2) : TangentBundle I M)) =
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2)
          (covDerivAlong (I := I) g (fun v : Real => f q.1 v)
            (fun v : Real => TwoParameterFields.covFst (I := I) g f V q.1 v) q.2) :
              TangentBundle I M)) by
        funext q
        rfl]
    exact cov_snd_smooth (I := I) g f
      (fun s v => TwoParameterFields.covFst (I := I) g f V s v) hDr
  have hFSdiff :
      DifferentiableAt Real
        (chartRepAt (I := I) (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.covFstSnd (I := I) g f V 0 v) t) t :=
    chartRep_snd_diff (I := I) f
      (fun s v => TwoParameterFields.covFstSnd (I := I) g f V s v) hFstSnd 0 t
  have hSFdiff :
      DifferentiableAt Real
        (chartRepAt (I := I) (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.covSndFst (I := I) g f V 0 v) t) t :=
    chartRep_snd_diff (I := I) f
      (fun s v => TwoParameterFields.covSndFst (I := I) g f V s v) hSndFst 0 t
  have hcomm1 : ∀ v : Real,
      TwoParameterFields.covFstSnd (I := I) g f V 0 v -
        TwoParameterFields.covSndFst (I := I) g f V 0 v =
      TwoParameterFields.varCurv (I := I) g f V 0 v := by
    intro v
    simpa only [TwoParameterFields.covFstSnd, TwoParameterFields.covSndFst, TwoParameterFields.varCurv, TwoParameterFields.covFst, TwoParameterFields.covSnd,
      TwoParameterFields.varFst, TwoParameterFields.varSnd, TwoParameterFields.curvAlong] using
      cov_commute_smooth (I := I) g f hf V v hV
  have hRfield :
      (fun v : Real => TwoParameterFields.varCurv (I := I) g f V 0 v) =
        fun v : Real =>
          TwoParameterFields.covFstSnd (I := I) g f V 0 v -
            TwoParameterFields.covSndFst (I := I) g f V 0 v := by
    funext v
    exact (hcomm1 v).symm
  have hRdiff :
      DifferentiableAt Real
        (chartRepAt (I := I) (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.varCurv (I := I) g f V 0 v) t) t := by
    rw [hRfield]
    have hrepSub :
        chartRepAt (I := I) (fun v : Real => f 0 v)
            (fun v : Real =>
              TwoParameterFields.covFstSnd (I := I) g f V 0 v -
                TwoParameterFields.covSndFst (I := I) g f V 0 v) t =
          fun v : Real =>
            chartRepAt (I := I) (fun w : Real => f 0 w)
                (fun w : Real => TwoParameterFields.covFstSnd (I := I) g f V 0 w) t v -
              chartRepAt (I := I) (fun w : Real => f 0 w)
                (fun w : Real => TwoParameterFields.covSndFst (I := I) g f V 0 w) t v := by
      funext v
      rw [chartRepAt_apply, chartRepAt_apply, chartRepAt_apply, map_sub]
    rw [hrepSub]
    exact hFSdiff.sub hSFdiff
  have hsplit :
      TwoParameterFields.covSnd (I := I) g f
          (fun s v =>
            TwoParameterFields.covSndFst (I := I) g f V s v +
              TwoParameterFields.varCurv (I := I) g f V s v) 0 t =
        TwoParameterFields.covSnd (I := I) g f
            (fun s v => TwoParameterFields.covSndFst (I := I) g f V s v) 0 t +
          TwoParameterFields.covSnd (I := I) g f
            (fun s v => TwoParameterFields.varCurv (I := I) g f V s v) 0 t := by
    simpa only [TwoParameterFields.covSnd] using
      ParallelTransport.Derivative.covDerivAlong_add (I := I) g (fun v : Real => f 0 v)
        (fun v : Real => TwoParameterFields.covSndFst (I := I) g f V 0 v)
        (fun v : Real => TwoParameterFields.varCurv (I := I) g f V 0 v)
        t hSFdiff hRdiff
  have hraw := cov_snd2_commute (I := I) g f hf V hV t
  rw [hsplit, cov_varCurv (I := I) g f V 0 t] at hraw
  have hlead :
      TwoParameterFields.covSnd (I := I) g f
          (fun s v => TwoParameterFields.covSndFst (I := I) g f V s v) 0 t =
        TwoParameterFields.covSnd2 (I := I) g f
          (fun s v => TwoParameterFields.covFst (I := I) g f V s v) 0 t := rfl
  have hlast :
      TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
          (fun v : Real => TwoParameterFields.covSnd (I := I) g f V 0 v) t =
        TwoParameterFields.varCurv (I := I) g f
          (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t := rfl
  rw [hlead, hlast] at hraw
  linear_combination (norm := module) hraw

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem jacobi_var_eq
    (g : SmoothRiemannianMetric I M) (f : Real → Real → M)
    (hf : Coordinates.IsSmoothVariation (I := I) f)
    (V : ∀ s t : Real, TangentSpace I (f s t))
    (hV : ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (V q.1 q.2) : TangentBundle I M)))
    (hJacobian : ∀ s : Real,
      Variation.Jacobi.IsJacobiAlong (I := I) g (fun v : Real => f s v)
        (fun v : Real => V s v))
    (hGeo : ∀ s : Real, IsGeodesic (I := I) g (fun v : Real => f s v))
    (t : Real) :
    TwoParameterFields.covSnd2 (I := I) g f
          (fun s v => TwoParameterFields.covFst (I := I) g f V s v) 0 t +
        TwoParameterFields.jacobianCurv (I := I) g f
          (fun s v => TwoParameterFields.covFst (I := I) g f V s v) 0 t =
      TwoParameterFields.jacobianVarForce (I := I) g f V t := by
  have hJacobianEq : ∀ s : Real,
      TwoParameterFields.covSnd2 (I := I) g f V s t =
        - TwoParameterFields.jacobianCurv (I := I) g f V s t := by
    intro s
    have hj :=
      Variation.Jacobi.jacobi_d2_eq (I := I) g (fun v : Real => f s v)
        (fun v : Real => V s v) ((hJacobian s) t)
    simpa only [TwoParameterFields.covSnd2, TwoParameterFields.covSnd, TwoParameterFields.jacobianCurv, TwoParameterFields.curvAlong, TwoParameterFields.varSnd,
      ParallelTransport.curveVelocity] using hj
  have hJacobianField :
      (fun s : Real => TwoParameterFields.covSnd2 (I := I) g f V s t) =
        fun s : Real => - TwoParameterFields.jacobianCurv (I := I) g f V s t := by
    funext s
    exact hJacobianEq s
  have hJacobianDeriv :
      TwoParameterFields.covFst (I := I) g f
          (fun s v => TwoParameterFields.covSnd2 (I := I) g f V s v) 0 t =
        - TwoParameterFields.covFst (I := I) g f
          (fun s v => TwoParameterFields.jacobianCurv (I := I) g f V s v) 0 t := by
    change
      covDerivAlong (I := I) g (fun s : Real => f s t)
          (fun s : Real => TwoParameterFields.covSnd2 (I := I) g f V s t) 0 =
        - covDerivAlong (I := I) g (fun s : Real => f s t)
          (fun s : Real => TwoParameterFields.jacobianCurv (I := I) g f V s t) 0
    rw [hJacobianField]
    have hneg :=
      ParallelTransport.Derivative.covDerivAlong_smul (I := I) g (fun s : Real => f s t)
        (-1 : Real) (fun s : Real => TwoParameterFields.jacobianCurv (I := I) g f V s t) 0
    simpa only [neg_one_smul] using hneg
  have hAcomm :
      TwoParameterFields.covFst (I := I) g f
          (fun s v => TwoParameterFields.varSnd (I := I) f s v) 0 t =
        TwoParameterFields.covSnd (I := I) g f
          (fun s v => TwoParameterFields.varFst (I := I) f s v) 0 t := by
    simpa only [TwoParameterFields.covFst, TwoParameterFields.covSnd, TwoParameterFields.varFst, TwoParameterFields.varSnd] using
      FirstVariation.commute_ds_dt_intrinsic (I := I) g f hf t
  have hcentral2 :
      ContMDiffAt (modelWithCornersSelf Real Real) I 2
        (fun v : Real => f 0 v) t := by
    have hincl : ContMDiff
        (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        (8 : Nat) (fun v : Real => ((0 : Real), v)) :=
      contMDiff_const.prodMk contMDiff_id
    have hjoint : ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I (8 : Nat) (fun q : Real × Real => f q.1 q.2) :=
      hf
    exact (hjoint.comp hincl).contMDiffAt.of_le (by norm_num)
  have hTzero :
      TwoParameterFields.covSnd (I := I) g f
          (fun s v => TwoParameterFields.varSnd (I := I) f s v) 0 t = 0 := by
    simpa only [TwoParameterFields.covSnd, TwoParameterFields.varSnd] using
      ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
        (I := I) g (fun v : Real => f 0 v) t hcentral2
          ((hGeo 0).hasGeodesicEquationAt t)
  have hExp := cov_snd2_expand (I := I) g f hf V hV t
  have hzeroTerm :
      TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun s w => TwoParameterFields.varSnd (I := I) f s w) 0 v)
          (fun v : Real => V 0 v) t = 0 := by
    unfold TwoParameterFields.curvAlong
    change
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (f 0 t))
          (TwoParameterFields.varFst (I := I) f 0 t)
          (TwoParameterFields.covSnd (I := I) g f
            (fun s v => TwoParameterFields.varSnd (I := I) f s v) 0 t)
          (V 0 t) = 0
    rw [hTzero, map_zero]
    rfl
  rw [hzeroTerm] at hExp
  simp only [add_zero] at hExp
  have hJcurv := cov_jacobianCurv (I := I) g f V 0 t
  have hKterm :
      TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => TwoParameterFields.covFst (I := I) g f V r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) 0 =
        TwoParameterFields.jacobianCurv (I := I) g f
          (fun s v => TwoParameterFields.covFst (I := I) g f V s v) 0 t := rfl
  have hslot2 :
      TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => V r t)
          (fun r : Real =>
            TwoParameterFields.covFst (I := I) g f
              (fun a v => TwoParameterFields.varSnd (I := I) f a v) r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t) 0 =
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => V 0 v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v) t := by
    unfold TwoParameterFields.curvAlong
    change
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (f 0 t))
          (V 0 t)
          (TwoParameterFields.covFst (I := I) g f
            (fun a v => TwoParameterFields.varSnd (I := I) f a v) 0 t)
          (TwoParameterFields.varSnd (I := I) f 0 t) =
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (f 0 t))
          (V 0 t)
          (TwoParameterFields.covSnd (I := I) g f
            (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 t)
          (TwoParameterFields.varSnd (I := I) f 0 t)
    rw [hAcomm]
  have hslot3 :
      TwoParameterFields.curvAlong (I := I) g (fun r : Real => f r t)
          (fun r : Real => V r t)
          (fun r : Real => TwoParameterFields.varSnd (I := I) f r t)
          (fun r : Real =>
            TwoParameterFields.covFst (I := I) g f
              (fun a v => TwoParameterFields.varSnd (I := I) f a v) r t) 0 =
        TwoParameterFields.curvAlong (I := I) g (fun v : Real => f 0 v)
          (fun v : Real => V 0 v)
          (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
          (fun v : Real =>
            TwoParameterFields.covSnd (I := I) g f
              (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v) t := by
    unfold TwoParameterFields.curvAlong
    change
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (f 0 t))
          (V 0 t)
          (TwoParameterFields.varSnd (I := I) f 0 t)
          (TwoParameterFields.covFst (I := I) g f
            (fun a v => TwoParameterFields.varSnd (I := I) f a v) 0 t) =
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (f 0 t))
          (V 0 t)
          (TwoParameterFields.varSnd (I := I) f 0 t)
          (TwoParameterFields.covSnd (I := I) g f
            (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 t)
    rw [hAcomm]
  rw [hKterm, hslot2, hslot3] at hJcurv
  rw [hExp, hJcurv] at hJacobianDeriv
  unfold TwoParameterFields.jacobianVarForce
  linear_combination (norm := module) hJacobianDeriv




end DifferentialGeometry.Geometry.Comparison.Variation.Covariant
