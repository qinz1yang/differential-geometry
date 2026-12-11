module

public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Regularity
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Comparison.Variation.Curve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem covDerivAlong_mfderiv_curveAt_leviCivita
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurve γ (fun y : M ↦ X y))
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    covDerivAlong (I := I) g
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
      (fun s ↦ mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v) t =
      (leviCivitaConnection (I := I) g).toFun (fun y : M ↦ X y)
        (curveAt (fun y : M ↦ X y) hcomplete x t)
        (mfderiv I I (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y t) x v) := by
  classical
  obtain ⟨η, hηsm, _hηmem, hη0, hηv⟩ :=
    exists_smooth_curve (I := I) x v Set.univ isOpen_univ (Set.mem_univ x)
  subst x
  let f : ℝ → ℝ → M := fun r s ↦
    curveAt (fun y : M ↦ X y) hcomplete (η r) s
  have hflow :
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × M ↦
          curveAt (fun y : M ↦ X y) hcomplete p.2 p.1) :=
    contMDiff_curveAt (I := I) (fun y : M ↦ X y) X.contMDiff hcomplete
  have hf_smooth :
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : ℝ × ℝ ↦ f p.1 p.2) := by
    have hin :
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × ℝ ↦ (p.2, η p.1)) :=
      contMDiff_snd.prodMk (hηsm.comp contMDiff_fst)
    simpa only [f, Function.comp_def] using hflow.comp hin
  have hf : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hf_smooth.of_le
      (WithTop.coe_le_coe.2 (le_top : (8 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have htime (r s : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f r u) s : ℝ →L[ℝ] _) (1 : ℝ) =
        X (f r s) := by
    have hc := curveAt_integralCurve
      (fun y : M ↦ X y) hcomplete (η r)
    change (mfderiv 𝓘(ℝ, ℝ) I
      (fun u ↦ curveAt (fun y : M ↦ X y) hcomplete (η r) u) s :
        ℝ →L[ℝ] _) (1 : ℝ) =
        X (curveAt (fun y : M ↦ X y) hcomplete (η r) s)
    rw [(hc s).mfderiv]
    change (1 : ℝ) • X
      (curveAt (fun y : M ↦ X y) hcomplete (η r) s) = _
    exact one_smul ℝ _
  have htime_fun :
      (fun r ↦ (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f r u) t : ℝ →L[ℝ] _)
        (1 : ℝ)) =
        fun r ↦ X (f r t) :=
    funext fun r ↦ htime r t
  have htransverse : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r ↦ f r t) := by
    have hin :
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun r : ℝ ↦ (r, t)) :=
      contMDiff_id.prodMk contMDiff_const
    simpa only [Function.comp_def] using hf_smooth.comp hin
  have hXmd : MDiffAt (T% (fun y : M ↦ X y)) (f 0 t) :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hspace (s : ℝ) :
      (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r s) 0 : ℝ →L[ℝ] _) (1 : ℝ) =
        mfderiv I I
          (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) (η 0) v := by
    have hslice : ContMDiff I I ∞
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) := by
      have hin : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞
          (fun y : M ↦ (s, y)) :=
        contMDiff_const.prodMk contMDiff_id
      simpa only [Function.comp_def] using hflow.comp hin
    have hslice_md : MDifferentiableAt I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) (η 0) :=
      hslice.contMDiffAt.mdifferentiableAt (by simp)
    have hηmd : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 :=
      hηsm.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply
      (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I)
      (f := η)
      (g := fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s)
      (x := (0 : ℝ)) hslice_md hηmd (1 : ℝ)
    rw [hηv] at hcomp
    simpa only [f, Function.comp_def] using hcomp
  have hspace_fun :
      (fun s ↦ (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r s) 0 : ℝ →L[ℝ] _)
        (1 : ℝ)) =
        fun s ↦ mfderiv I I
          (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) (η 0) v :=
    funext hspace
  have hcommute := Comparison.Variation.FirstVariation.commute_ds_dt_intrinsic (I := I) g f hf t
  rw [htime_fun, Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
    (I := I) g (fun r ↦ f r t) (fun y : M ↦ X y) 0 htransverse hXmd] at hcommute
  have hright := hcommute.symm
  rw [hspace_fun, hspace t] at hright
  exact hright

theorem covDerivAlong_mfderiv_flow
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M}
    (hMC : IsMetricCompatible cov g)
    (hT : cov.torsion = 0)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurve γ (fun y : M ↦ X y))
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    cov.derivAlongWithin
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
      (fun s ↦ mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v)
      Set.univ t =
    cov (fun y : M ↦ X y)
      (curveAt (fun y : M ↦ X y) hcomplete x t)
      (mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y t) x v) := by
  classical
  let γ : ℝ → M := fun s ↦
    curveAt (fun y : M ↦ X y) hcomplete x s
  let Z : (s : ℝ) → TangentSpace I (γ s) := fun s ↦
    mfderiv I I
      (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v
  change cov.derivAlongWithin γ Z Set.univ t =
    cov (fun y : M ↦ X y) (γ t) (Z t)
  have hflow :
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × M ↦
          curveAt (fun y : M ↦ X y) hcomplete p.2 p.1) :=
    contMDiff_curveAt (I := I) (fun y : M ↦ X y) X.contMDiff hcomplete
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    have hin : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun s : ℝ ↦ (s, x)) :=
      contMDiff_id.prodMk contMDiff_const
    simpa only [γ, Function.comp_def] using hflow.comp hin
  have hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun s : ℝ ↦ (⟨γ s, Z s⟩ : TangentBundle I M)) := by
    simpa only [γ, Z, Function.comp_def] using
      _root_.ContMDiff.tangentMap_const_apply hflow
        (f := fun s y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v
        (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  have hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s : ℝ ↦ (⟨γ s, Z s⟩ : TangentBundle I M)) Set.univ t :=
    (hV.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hγmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    hγ.contMDiffAt.mdifferentiableAt (by simp)
  let e := trivializationAt E (TangentSpace I) (γ t)
  have he : γ t ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hform : cov.connectionForm e (γ t) =
      (leviCivitaConnection (I := I) g).connectionForm e (γ t) := by
    ext X w
    rw [cov.connectionForm_apply e he X w,
      (leviCivitaConnection (I := I) g).connectionForm_apply e he X w]
    have hsec : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y : M ↦ (⟨y, e.symmL ℝ y w⟩ : TangentBundle I M)) (γ t) := by
      have hcont : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
          (fun y : M ↦ (⟨y, e.symmL ℝ y w⟩ : TangentBundle I M)) (γ t) := by
        rw [e.contMDiffAt_section_iff he]
        exact (contMDiffAt_const (c := w)).congr_of_eventuallyEq (by
          filter_upwards [e.open_baseSet.mem_nhds he] with y hy
          rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy (e.symmL ℝ y w)]
          exact e.continuousLinearMapAt_symmL hy w)
      exact hcont.mdifferentiableAt (by simp)
    exact congrArg (fun q ↦ e.continuousLinearMapAt ℝ (γ t) q)
      (leviCivitaConnection_unique (I := I) g cov hT hMC
        (σ := fun y : M ↦ e.symmL ℝ y w) hsec X)
  have hcomp : cov.derivAlongWithin γ Z Set.univ t =
      (leviCivitaConnection (I := I) g).derivAlongWithin γ Z Set.univ t := by
    rw [cov.derivAlongWithin_eq e he hZ,
      (leviCivitaConnection (I := I) g).derivAlongWithin_eq e he hZ, hform]
  have hLC : (leviCivitaConnection (I := I) g).derivAlongWithin γ Z Set.univ t =
      covDerivAlong (I := I) g γ Z t :=
    derivAlongWithin_leviCivita_eq_covDerivAlong (I := I) g γ Z
      (J := Set.univ) (t := t) (by simp) hγmd
      BoundarylessManifold.isInteriorPoint
  have haux : covDerivAlong (I := I) g γ Z t =
      (leviCivitaConnection (I := I) g) (fun y : M ↦ X y) (γ t) (Z t) := by
    simpa only [γ, Z] using
      covDerivAlong_mfderiv_curveAt_leviCivita
        (I := I) g X hcomplete x v t
  have huniq : (leviCivitaConnection (I := I) g) (fun y : M ↦ X y) (γ t) (Z t) =
      cov (fun y : M ↦ X y) (γ t) (Z t) :=
    (leviCivitaConnection_unique (I := I) g cov hT hMC
      (X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Z t)).symm
  calc
    cov.derivAlongWithin γ Z Set.univ t
        = (leviCivitaConnection (I := I) g).derivAlongWithin γ Z Set.univ t := hcomp
    _ = covDerivAlong (I := I) g γ Z t := hLC
    _ = (leviCivitaConnection (I := I) g) (fun y : M ↦ X y) (γ t) (Z t) := haux
    _ = cov (fun y : M ↦ X y) (γ t) (Z t) := huniq

end DifferentialGeometry.Geometry.Connection
