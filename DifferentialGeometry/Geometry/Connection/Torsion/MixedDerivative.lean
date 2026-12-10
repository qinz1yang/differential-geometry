module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

noncomputable section

open Set Function Filter Manifold Bundle FiberBundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem extend_eq_symmL
    (x : M) (v : TangentSpace I x) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    FiberBundle.extend E v y =
      (trivializationAt E (TangentSpace I) x).symmL Real y
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  unfold FiberBundle.extend
  rw [e.symmL_apply hy, e.apply_eq_prod_continuousLinearEquivAt Real x hx v]
  apply congrArg (e.symm y)
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := Real) hx) v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem mlieBracket_extend_extend_eq_zero
    (x : M) (v w : TangentSpace I x) :
    VectorField.mlieBracket I (FiberBundle.extend E v) (FiberBundle.extend E w) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  let e := trivializationAt E (TangentSpace I) x
  let vE := e.continuousLinearMapAt Real x v
  let wE := e.continuousLinearMapAt Real x w
  have hleft :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => vE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x v hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) vE
  have hright :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => wE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x w hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) wE
  have hleft' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => vE := by
    simpa using hleft
  have hright' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => wE := by
    simpa using hright
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem hleft' hright' (by simp)]
  let Vc : (y : E) → TangentSpace 𝓘(Real, E) y := fun _ => vE
  let Wc : (y : E) → TangentSpace 𝓘(Real, E) y := fun _ => wE
  change (mfderiv I 𝓘(Real, E) (extChartAt I x) x).inverse
    (VectorField.lieBracketWithin (𝕜 := Real) (E := E) Vc Wc
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x)) = 0
  have hzero : VectorField.lieBracketWithin (𝕜 := Real) (E := E) Vc Wc
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x) = 0 := by
    rw [VectorField.lieBracketWithin_eq]
    simp
  rw [hzero]
  exact ContinuousLinearMap.map_zero _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem contMDiffAt_trivialization_symmL_tangent
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I) → M))
    [MemTrivializationAtlas e] (v : E) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TangentBundle I M)) x := by
  rw [e.contMDiffAt_section_iff hx]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact e.continuousLinearMapAt_symmL hy v

omit [NeZero (Module.finrank ℝ E)] in
private theorem connectionForm_symm_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I))
    (hT : cov.torsion = 0) (x : M) (X Y : TangentSpace I x) :
    cov.connectionForm (trivializationAt E (TangentSpace I) x) x X
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x Y)
      = cov.connectionForm (trivializationAt E (TangentSpace I) x) x Y
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x X) := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hX : MDiffAt (T% (FiberBundle.extend E X : (y : M) → TangentSpace I y)) x :=
    mdifferentiableAt_extend (I := I) (F := E) X
  have hY : MDiffAt (T% (FiberBundle.extend E Y : (y : M) → TangentSpace I y)) x :=
    mdifferentiableAt_extend (I := I) (F := E) Y
  have htor : cov (FiberBundle.extend E Y) x (FiberBundle.extend E X x) -
      cov (FiberBundle.extend E X) x (FiberBundle.extend E Y x) = 0 := by
    have h := congrArg
      (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x =>
        L X Y)
      (congrFun hT x)
    rw [cov.torsion_apply_eq_extend] at h
    rw [mlieBracket_extend_extend_eq_zero (I := I) x X Y] at h
    simpa using h
  have hXx : FiberBundle.extend E X x = X := FiberBundle.extend_apply_self (F := E) X
  have hYx : FiberBundle.extend E Y x = Y := FiberBundle.extend_apply_self (F := E) Y
  rw [hXx, hYx] at htor
  have hmain := congrArg (fun z : TangentSpace I x => e.continuousLinearMapAt ℝ x z) htor
  simp only [map_sub, map_zero, sub_eq_zero] at hmain
  have hYmd : MDiffAt
      (T% (fun y : M => e.symmL ℝ y (e.continuousLinearMapAt ℝ x Y) :
        (y : M) → TangentSpace I y)) x :=
    (contMDiffAt_trivialization_symmL_tangent (I := I) e
      (e.continuousLinearMapAt ℝ x Y) hx).mdifferentiableAt one_ne_zero
  have hXmd : MDiffAt
      (T% (fun y : M => e.symmL ℝ y (e.continuousLinearMapAt ℝ x X) :
        (y : M) → TangentSpace I y)) x :=
    (contMDiffAt_trivialization_symmL_tangent (I := I) e
      (e.continuousLinearMapAt ℝ x X) hx).mdifferentiableAt one_ne_zero
  have hYeq : cov (show (y : M) → TangentSpace I y from fun y => e.symmL ℝ y (e.continuousLinearMapAt ℝ x Y)) x =
      cov (FiberBundle.extend E Y) x := by
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYmd
      (mdifferentiableAt_extend (I := I) (F := E) Y) Filter.univ_mem ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (extend_eq_symmL (I := I) x Y hy).symm
  have hXeq : cov (show (y : M) → TangentSpace I y from fun y => e.symmL ℝ y (e.continuousLinearMapAt ℝ x X)) x =
      cov (FiberBundle.extend E X) x := by
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hXmd
      (mdifferentiableAt_extend (I := I) (F := E) X) Filter.univ_mem ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (extend_eq_symmL (I := I) x X hy).symm
  rw [cov.connectionForm_apply e hx X (e.continuousLinearMapAt ℝ x Y),
    cov.connectionForm_apply e hx Y (e.continuousLinearMapAt ℝ x X)]
  rw [show cov (show (y : M) → TangentSpace I y from fun y => e.symmL ℝ y (e.continuousLinearMapAt ℝ x Y)) x =
      cov (FiberBundle.extend E Y) x from hYeq,
    show cov (show (y : M) → TangentSpace I y from fun y => e.symmL ℝ y (e.continuousLinearMapAt ℝ x X)) x =
      cov (FiberBundle.extend E X) x from hXeq]
  exact hmain


omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_mixed_eq_of_torsion_free
    (cov : CovariantDerivative I E (TangentSpace I))
    (hT : cov.torsion = 0)
    {F : ℝ → ℝ → M} (s t : ℝ)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    cov.derivAlongWithin (fun r : ℝ => F r t)
        (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun v : ℝ => F r v) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) Set.univ s =
      cov.derivAlongWithin (fun r : ℝ => F s r)
        (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u r) s
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1)) Set.univ t := by
  classical
  let G : ℝ × ℝ → M := fun q => F q.1 q.2
  let p : M := F s t
  let os : TangentSpace 𝓘(ℝ, ℝ) s := (NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1
  let ot : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  let e := trivializationAt E (TangentSpace I) p
  let γL : ℝ → M := fun r => F r t
  let γR : ℝ → M := fun r => F s r
  let ZL : ∀ r : ℝ, TangentSpace I (γL r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) I (fun v : ℝ => F r v) t ot
  let ZR : ∀ r : ℝ, TangentSpace I (γR r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u r) s os
  let zL : ℝ → E := fun r => e.continuousLinearMapAt ℝ (γL r) (ZL r)
  let zR : ℝ → E := fun r => e.continuousLinearMapAt ℝ (γR r) (ZR r)
  let secL : ℝ → E := fun r => deriv (fun v : ℝ => extChartAt I p (F r v)) t
  let secR : ℝ → E := fun r => deriv (fun u : ℝ => extChartAt I p (F u r)) s
  have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2 G (s, t) := hF
  have hGev : ∀ᶠ q in 𝓝 (s, t), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2 G q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hG
  have hG_s : ∀ᶠ r in 𝓝 s, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2 G (r, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hGev
  have hG_t : ∀ᶠ r in 𝓝 t, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2 G (s, r) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hGev
  have hmemL : p ∈ (chartAt H p).source := mem_chart_source H p
  have hcontL : ContinuousAt γL s := by
    exact (hG.comp s ((contMDiff_id.prodMk contMDiff_const).contMDiffAt)).continuousAt
  have hcontR : ContinuousAt γR t := by
    exact (hG.comp t ((contMDiff_const.prodMk contMDiff_id).contMDiffAt)).continuousAt
  have hopenL : {r : ℝ | γL r ∈ (chartAt H p).source} ∈ 𝓝 s :=
    hcontL.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hmemL)
  have hopenR : {r : ℝ | γR r ∈ (chartAt H p).source} ∈ 𝓝 t :=
    hcontR.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hmemL)
  have hmdL : ∀ᶠ r in 𝓝 s, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun v : ℝ => F r v) t := by
    filter_upwards [hG_s] with r hr
    exact (hr.comp t ((contMDiff_const.prodMk contMDiff_id).contMDiffAt)).mdifferentiableAt
      (by simp)
  have hmdR : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => F u r) s := by
    filter_upwards [hG_t] with r hr
    exact (hr.comp s ((contMDiff_id.prodMk contMDiff_const).contMDiffAt)).mdifferentiableAt
      (by simp)
  have hZL : zL =ᶠ[𝓝 s] secL := by
    filter_upwards [hopenL, hmdL] with r hr hmd
    have h := ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) hmd p (t := t) hr
    have harg : (mfderiv 𝓘(ℝ, ℝ) I (fun v : ℝ => F r v) t) ot =
        (mfderiv 𝓘(ℝ, ℝ) I (fun v : ℝ => F r v) t)
          (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ)) := rfl
    simpa [e, γL, ZL, zL, secL, Function.comp_def, harg] using h
  have hZR : zR =ᶠ[𝓝 t] secR := by
    filter_upwards [hopenR, hmdR] with r hr hmd
    have h := ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) hmd p (t := s) hr
    have harg : (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u r) s) os =
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u r) s)
          (show TangentSpace 𝓘(ℝ, ℝ) s from (1 : ℝ)) := rfl
    simpa [e, γR, ZR, zR, secR, Function.comp_def, harg] using h
  have hchart2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => extChartAt I p (G q)) (s, t) := by
    have hext : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I p) p :=
      contMDiffAt_extChartAt (I := I) (x := p)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 2
        (fun q : ℝ × ℝ => extChartAt I p (G q)) (s, t) :=
      hext.comp (s, t) hG
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  have hLderiv : HasDerivAt secL
      (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I p (G q))) (s, t) (1, 0) (0, 1)) s := by
    simpa only [secL, fderiv_apply_one_eq_deriv] using
      (Comparison.Variation.Coordinates.hasDerivAt_partial_snd (F := fun r v => extChartAt I p (G (r, v)))
        s t (by simpa only [G] using hchart2))
  have hRderiv : HasDerivAt secR
      (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I p (G q))) (s, t) (0, 1) (1, 0)) t := by
    simpa only [secR, fderiv_apply_one_eq_deriv] using
      (Comparison.Variation.Coordinates.hasDerivAt_partial_fst (F := fun u v => extChartAt I p (G (u, v)))
        s t (by simpa only [G] using hchart2))
  have hsymm : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I p (G q))) (s, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I p (G q))) (s, t) (0, 1) (1, 0) := by
    have hs := hchart2.isSymmSndFDerivAt (𝕜 := ℝ)
      (by simp [minSmoothness_of_isRCLikeNormedField])
    exact hs (1, 0) (0, 1)
  have hconn : cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γL s) os) (zL s) =
      cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot) (zR t) := by
    have hsym := connectionForm_symm_of_torsion_eq_zero (I := I) cov hT p
      ((mfderiv 𝓘(ℝ, ℝ) I γL s) os)
      ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot)
    have hzLs : zL s = e.continuousLinearMapAt ℝ p
        ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot) := rfl
    have hzRt : zR t = e.continuousLinearMapAt ℝ p
        ((mfderiv 𝓘(ℝ, ℝ) I γL s) os) := rfl
    rw [hzLs, hzRt]
    exact hsym
  have harg : deriv zL s + cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γL s) os) (zL s) =
      deriv zR t + cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot) (zR t) := by
    have hd : deriv secL s = deriv secR t := by
      rw [hLderiv.deriv, hsymm, hRderiv.deriv]
    calc
      deriv zL s + cov.connectionForm e p
            ((mfderiv 𝓘(ℝ, ℝ) I γL s) os) (zL s)
          = deriv secL s + cov.connectionForm e p
              ((mfderiv 𝓘(ℝ, ℝ) I γL s) os)
              (e.continuousLinearMapAt ℝ p
                ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot)) := by
            rw [hZL.deriv_eq]
      _ = deriv secR t + cov.connectionForm e p
              ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot)
              (e.continuousLinearMapAt ℝ p
                ((mfderiv 𝓘(ℝ, ℝ) I γL s) os)) := by
            rw [hd, hconn]
      _ = deriv zR t + cov.connectionForm e p
              ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot) (zR t) := by
            rw [hZR.deriv_eq]
  unfold CovariantDerivative.derivAlongWithin
  simp only [derivWithin_univ, mfderivWithin_univ]
  change e.symmL ℝ p
      (deriv zL s + cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γL s) os) (zL s)) =
    e.symmL ℝ p
      (deriv zR t + cov.connectionForm e p
        ((mfderiv 𝓘(ℝ, ℝ) I γR t) ot) (zR t))
  rw [show (mfderiv 𝓘(ℝ, ℝ) I γL s) os =
      (mfderiv 𝓘(ℝ, ℝ) I γL s) os from rfl,
    show (mfderiv 𝓘(ℝ, ℝ) I γR t) ot =
      (mfderiv 𝓘(ℝ, ℝ) I γR t) ot from rfl,
    harg]


omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_mixed_eq_of_leviCivita
    (g : SmoothRiemannianMetric I M) {F : ℝ → ℝ → M} (t : ℝ)
    (hF2 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (F 0 t) (F p.1 p.2)) (0, t))
    (hslice_u : ∀ᶠ s in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => F s u) t)
    (hslice_v : ∀ᶠ v in 𝓝 t,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => F u v) 0)
    (htransverse_cont : ContinuousAt (fun s : ℝ => F s t) 0)
    (hcentral_cont : ContinuousAt (fun v : ℝ => F 0 v) t) :
    covDerivAlong (I := I) g (fun s : ℝ => F s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F s u) t (1 : ℝ)) 0
      = covDerivAlong (I := I) g (fun v : ℝ => F 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F u v) 0 (1 : ℝ)) t := by
  classical
  set α : M := F 0 t with hα
  rw [covDerivAlong_def, covDerivAlong_def]
  have hfootL : (fun s : ℝ => F s t) 0 = α := by rw [hα]
  have hfootR : (fun v : ℝ => F 0 v) t = α := by rw [hα]
  set repL : ℝ → E := chartRepAt (I := I) (fun s : ℝ => F s t)
    (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F s u) t (1 : ℝ)) 0 with hrepL
  set repR : ℝ → E := chartRepAt (I := I) (fun v : ℝ => F 0 v)
    (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F u v) 0 (1 : ℝ)) t with hrepR
  set secL : ℝ → E :=
    fun s : ℝ => fderiv ℝ (fun v : ℝ => extChartAt I α (F s v)) t (1 : ℝ) with hsecL
  set secR : ℝ → E :=
    fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (F u v)) 0 (1 : ℝ) with hsecR
  have hsrcL_nhds : {s : ℝ | F s t ∈ (chartAt H α).source} ∈ 𝓝 (0 : ℝ) := by
    refine htransverse_cont.preimage_mem_nhds ?_
    rw [hα]; exact (chartAt H α).open_source.mem_nhds (mem_chart_source H (F 0 t))
  have hrepL_eq : repL =ᶠ[𝓝 (0 : ℝ)] secL := by
    filter_upwards [hsrcL_nhds, hslice_u] with s hs hslice_u_s
    have hsrc : (fun u : ℝ => F s u) t ∈ (chartAt H α).source := hs
    have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t :=
      hslice_u_s.mdifferentiableAt (by decide)
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun u : ℝ => F s u) hmdiff α (t := t) hsrc
    change (trivializationAt E (TangentSpace I) ((fun s : ℝ => F s t) 0)).continuousLinearMapAt ℝ
        ((fun s : ℝ => F s t) s) (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F s u) t (1 : ℝ))
      = fderiv ℝ (fun v : ℝ => extChartAt I α (F s v)) t (1 : ℝ)
    rw [hfootL]
    have hcompfun : ((extChartAt I α) ∘ (fun u : ℝ => F s u))
        = (fun v : ℝ => extChartAt I α (F s v)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  have hsrcR_nhds : {v : ℝ | F 0 v ∈ (chartAt H α).source} ∈ 𝓝 t := by
    refine hcentral_cont.preimage_mem_nhds ?_
    rw [hα]; exact (chartAt H α).open_source.mem_nhds (mem_chart_source H (F 0 t))
  have hrepR_eq : repR =ᶠ[𝓝 t] secR := by
    filter_upwards [hsrcR_nhds, hslice_v] with v hv hslice_v_v
    have hsrc : (fun u : ℝ => F u v) 0 ∈ (chartAt H α).source := hv
    have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => F u v) 0 :=
      hslice_v_v.mdifferentiableAt (by decide)
    have hbridge :=
      ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (γ := fun u : ℝ => F u v) hmdiff α (t := 0) hsrc
    change (trivializationAt E (TangentSpace I) ((fun v : ℝ => F 0 v) t)).continuousLinearMapAt ℝ
        ((fun v : ℝ => F 0 v) v) (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => F u v) 0 (1 : ℝ))
      = fderiv ℝ (fun u : ℝ => extChartAt I α (F u v)) 0 (1 : ℝ)
    rw [hfootR]
    have hcompfun : ((extChartAt I α) ∘ (fun u : ℝ => F u v))
        = (fun u : ℝ => extChartAt I α (F u v)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  have hchartL : chartCovDerivAlong (I := I) g ((fun s : ℝ => F s t) 0) (fun s : ℝ => F s t) repL 0
      = chartCovDerivAlong (I := I) g α (fun s : ℝ => F s t) secL 0 := by
    rw [hfootL, ParallelTransport.chartCovDerivAlong_def, ParallelTransport.chartCovDerivAlong_def, hrepL_eq.deriv_eq,
      hrepL_eq.eq_of_nhds]
  have hchartR : chartCovDerivAlong (I := I) g ((fun v : ℝ => F 0 v) t) (fun v : ℝ => F 0 v) repR t
      = chartCovDerivAlong (I := I) g α (fun v : ℝ => F 0 v) secR t := by
    rw [hfootR, ParallelTransport.chartCovDerivAlong_def, ParallelTransport.chartCovDerivAlong_def, hrepR_eq.deriv_eq,
      hrepR_eq.eq_of_nhds]
  have hcommute := commute_ds_dt_fixed_chart_of_contDiffAt_two (I := I) g F 0 t (by rw [← hα]; exact hF2)
  rw [show F (0 : ℝ) t = α from hα] at hcommute
  have hcommute' :
      chartCovDerivAlong (I := I) g α (fun s : ℝ => F s t) secL 0
        = chartCovDerivAlong (I := I) g α (fun v : ℝ => F 0 v) secR t :=
    hcommute
  rw [hchartL, hchartR]
  rw [hcommute']


end DifferentialGeometry.Geometry.Connection
