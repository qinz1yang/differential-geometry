module

public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.Product
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

private def lineOne (x : Real) : TangentSpace (modelWithCornersSelf Real Real) x :=
  1

private theorem lineOne_parallel (s a : Real) :
    (Connection.leviCivitaConnection (I := modelWithCornersSelf Real Real)
      (euclideanMetric (E := Real))).toFun lineOne s a = 0 := by
  let U : (q : Real) → TangentSpace (modelWithCornersSelf Real Real) q := lineOne
  have hU : MDiffAt (T% U) s := by
    have hU' : CMDiff ∞ (T% U) := by
      simpa [U] using (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const :
  ContMDiff (modelWithCornersSelf Real Real)
    ((modelWithCornersSelf Real Real).prod
      (modelWithCornersSelf Real Real)) ∞
    (T% lineOne))
    exact hU'.mdifferentiableAt (by simp)
  have hmc := (Connection.leviCivitaConnection_isMetricCompatible
    (I := modelWithCornersSelf Real Real) (euclideanMetric (E := Real)))
    hU hU (Set.mem_univ s) a
  dsimp [U] at hmc ⊢
  let c : TangentSpace (modelWithCornersSelf Real Real) s :=
    (Connection.leviCivitaConnection (I := modelWithCornersSelf Real Real)
      (euclideanMetric (E := Real))).toFun lineOne s a
  have hfun : (fun b : Real =>
      (euclideanMetric (E := Real)).inner b (lineOne b) (lineOne b)) =
      fun _ : Real => (1 : Real) := by
    funext b
    rw [DifferentialGeometry.euclideanMetric_inner]
    change inner Real (1 : Real) (1 : Real) = 1
    rw [Real.inner_apply]
    norm_num
  have hinnerLeft : (euclideanMetric (E := Real)).inner s c (lineOne s) =
      tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c := by
    rw [DifferentialGeometry.euclideanMetric_inner]
    change inner Real (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real Real) s c) (1 : Real) =
      tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c
    rw [Real.inner_apply]
    ring
  have hinnerRight : (euclideanMetric (E := Real)).inner s (lineOne s) c =
      tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c := by
    rw [DifferentialGeometry.euclideanMetric_inner]
    change inner Real (1 : Real) (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real Real) s c) =
      tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c
    rw [Real.inner_apply]
    ring
  rw [hfun, mfderiv_const] at hmc
  rw [hinnerLeft, hinnerRight] at hmc
  change (0 : Real) =
    tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c +
      tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real Real) s c at hmc
  have hc : tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real Real) s c = 0 := by
    linarith
  apply (tangentSpaceModelContinuousLinearEquiv
    (I := modelWithCornersSelf Real Real) s).injective
  simpa [c] using hc

private def verticalUnit (p : M × Real) :
    TangentSpace (I.prod (modelWithCornersSelf Real Real)) p :=
  ((0 : TangentSpace I p.1), lineOne p.2)

omit [FiniteDimensional Real E] [T2Space M] [I.Boundaryless] in
private theorem verticalUnit_contMDiff :
    ContMDiff (I.prod (modelWithCornersSelf Real Real))
      ((I.prod (modelWithCornersSelf Real Real)).prod
        (modelWithCornersSelf Real (E × Real))) ∞
      (T% (verticalUnit (I := I) (M := M))) := by
  let W : (q : Real) → TangentSpace (modelWithCornersSelf Real Real) q := lineOne
  have hline : ContMDiff (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real)) ∞
      (T% W) := by
    simpa [W] using (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const :
  ContMDiff (modelWithCornersSelf Real Real)
    ((modelWithCornersSelf Real Real).prod
      (modelWithCornersSelf Real Real)) ∞
    (T% lineOne))
  have hpair : ContMDiff (I.prod (modelWithCornersSelf Real Real))
      ((I.prod (modelWithCornersSelf Real E)).prod
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))) ∞
      (fun p : M × Real =>
        (TotalSpace.mk' E p.1 (0 : TangentSpace I p.1),
          TotalSpace.mk' Real p.2
            (W p.2))) := by
    exact ((contMDiff_zeroSection Real (TangentSpace I)).comp contMDiff_fst).prodMk
      (hline.comp contMDiff_snd)
  exact (contMDiff_equivTangentBundleProd_symm.comp hpair).congr
    (fun p => rfl)

omit [I.Boundaryless] in
private theorem verticalUnit_parallel
    (g : SmoothRiemannianMetric I M)
    (x : M × Real)
    (v : TangentSpace (I.prod (modelWithCornersSelf Real Real)) x) :
    (Connection.leviCivitaConnection (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real)))).toFun
        (verticalUnit (I := I) (M := M)) x v = 0 := by
  let Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun _ => 0, contMDiff_zeroSection Real (TangentSpace I)⟩
  let W : ContMDiffSection (modelWithCornersSelf Real Real) Real ∞
      (TangentSpace (modelWithCornersSelf Real Real) : Real → Type _) :=
    ⟨lineOne, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  have hZ : (Connection.leviCivitaConnection (I := I) g).toFun
      (⇑Z) x.1 v.1 = 0 := by
    change (Connection.leviCivitaConnection (I := I) g).toFun
      (0 : (q : M) → TangentSpace I q) x.1 v.1 = 0
    rw [CovariantDerivative.zero]
    rfl
  have hW : (Connection.leviCivitaConnection
      (I := modelWithCornersSelf Real Real) (euclideanMetric (E := Real))).toFun
        (⇑W) x.2 v.2 = 0 := by
    change (Connection.leviCivitaConnection (I := modelWithCornersSelf Real Real)
      (euclideanMetric (E := Real))).toFun lineOne x.2 v.2 = 0
    exact lineOne_parallel x.2 v.2
  have h := Connection.leviCivita_productVectorField_apply
    (I := I) (J := modelWithCornersSelf Real Real)
    g (euclideanMetric (E := Real)) Z W x v
  change (Connection.leviCivitaConnection
    (I := I.prod (modelWithCornersSelf Real Real))
    (g.prod (euclideanMetric (E := Real)))).toFun
      (verticalUnit (I := I) (M := M)) x v = 0
  have h' : (Connection.leviCivitaConnection
      (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real)))).toFun
        (fun p : M × Real => (Z p.1, W p.2)) x v =
      ((0 : TangentSpace I x.1),
        (0 : TangentSpace (modelWithCornersSelf Real Real) x.2)) := by
    change (Connection.leviCivitaConnection
      (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real)))).toFun
        (⇑(VectorField.productVectorField Z W)) x v = _
    rw [h, hZ, hW]
  rw [show verticalUnit (I := I) (M := M) =
      (fun p : M × Real => (Z p.1, W p.2)) from by
    funext p
    rfl]
  exact h' 

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [T2Space M]
    [I.Boundaryless] in
private theorem lineDerivative_eq_mvfderiv
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (p : M × Real) :
    deriv (fun s : Real => u (p.1, s)) p.2 =
      mvfderiv (I := I.prod (modelWithCornersSelf Real Real)) u p
        (verticalUnit (I := I) (M := M) p) := by
  rcases p with ⟨y, s⟩
  have hu : MDiffAt u (y, s) :=
    u.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hemb : MDiffAt (fun t : Real => (y, t)) s :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcomp := mfderiv_comp_apply s hu hemb (1 : Real)
  rw [mfderiv_prod_right] at hcomp
  have hvel : (ContinuousLinearMap.inr Real
      (TangentSpace I y)
      (TangentSpace (modelWithCornersSelf Real Real) s)) (1 : Real) =
      verticalUnit (I := I) (M := M) (y, s) := by
    ext <;> rfl
  have hcomp' := hcomp.trans
    (congrArg (mfderiv (I.prod (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real Real) u (y, s)) hvel)
  have hcomp'' := congrArg
    (NormedSpace.fromTangentSpace (𝕜 := Real) (u (y, s))) hcomp'
  have hleft :
      (NormedSpace.fromTangentSpace (𝕜 := Real) (u (y, s)))
          ((fderiv Real (fun t : Real => u (y, t)) s) 1) =
        (fderiv Real (fun t : Real => u (y, t)) s) 1 := by
    rfl
  rw [mfderiv_eq_fderiv] at hcomp''
  change (NormedSpace.fromTangentSpace (𝕜 := Real) (u (y, s)))
      ((fderiv Real (fun t : Real => u (y, t)) s) 1) = _ at hcomp''
  rw [hleft] at hcomp''
  simpa only [deriv, DifferentialGeometry.mvfderiv_real_eq_mfderiv,
    mfderiv_eq_fderiv] using hcomp''

omit [FiniteDimensional Real E] [T2Space M] [I.Boundaryless] in
private theorem verticalDerivative_contMDiff
    (u : C^∞⟮I.prod 𝓘(Real, Real), M × Real; Real⟯) :
    ContMDiff (I.prod 𝓘(Real, Real))
      𝓘(Real, Real) ∞
      (fun p : M × Real => deriv (fun t : Real => u (p.1, t)) p.2) := by
  let uSwap : C^∞⟮𝓘(Real, Real).prod I, Real × M; Real⟯ :=
    ⟨fun p : Real × M => u (p.2, p.1),
      u.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)⟩
  have h := DifferentialGeometry.contMDiff_partial_deriv_fst I uSwap
  have hcomp := h.comp (contMDiff_snd.prodMk contMDiff_fst)
  convert hcomp using 1
  · ext x
    rfl

private theorem verticalDerivative_mvfderiv
    (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (p : M × Real)
    (v : TangentSpace (I.prod (modelWithCornersSelf Real Real)) p) :
    mvfderiv (I := I.prod (modelWithCornersSelf Real Real))
        (fun q : M × Real => deriv (fun t : Real => u (q.1, t)) q.2) p v =
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p v
          (verticalUnit (I := I) (M := M) p) := by
  let K := I.prod (modelWithCornersSelf Real Real)
  let metric := g.prod (euclideanMetric (E := Real))
  let theta : (q : M × Real) → TangentSpace K q →L[Real] Real :=
    mvfderiv (I := K) u
  let Y : (q : M × Real) → TangentSpace K q :=
    verticalUnit (I := I) (M := M)
  have htheta : MDiffAtCotangent theta p := by
    have h := cotangentCov_mvfderiv_smooth (I := K) u.contMDiff
    exact (h p).mdifferentiableAt (by simp)
  have hY : MDiffAt (T% Y) p :=
    verticalUnit_contMDiff (I := I) (M := M) |>.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing
    (Connection.leviCivitaConnection (I := K) metric) htheta hY v
  have hparallel :
      (Connection.leviCivitaConnection (I := K) metric).toFun Y p v = 0 := by
    exact verticalUnit_parallel (I := I) g p v
  rw [hparallel, map_zero, add_zero] at hpair
  have hpairing :
      (fun q : M × Real => theta q (Y q)) =
        fun q : M × Real => deriv (fun t : Real => u (q.1, t)) q.2 := by
    funext q
    exact (lineDerivative_eq_mvfderiv (I := I) u q).symm
  rw [hpairing] at hpair
  rw [Connection.hessFun_eq_abstract (I := K) metric u.contMDiff p v (Y p),
    Connection.abstractHessian_apply]
  exact hpair

private theorem verticalDerivative_mvfderiv_eq_of_hessian_splitting
    (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (sigma : Real)
    (hmix : ∀ (p : M × Real) (v : TangentSpace I p.1)
      (w : TangentSpace (modelWithCornersSelf Real Real) p.2),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (v, 0) (0, w) = 0)
    (hline : ∀ (p : M × Real) (a b : Real),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (0, a) (0, b) =
          (sigma / 2) * (a * b))
    (p : M × Real)
    (v : TangentSpace (I.prod (modelWithCornersSelf Real Real)) p) :
    mvfderiv (I := I.prod (modelWithCornersSelf Real Real))
        (fun q : M × Real => deriv (fun t : Real => u (q.1, t)) q.2) p v =
      (sigma / 2) * v.2 := by
  rw [verticalDerivative_mvfderiv (I := I) g u p v]
  change hessFun (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u p v (0, 1) = _
  let w : TangentSpace (I.prod (modelWithCornersSelf Real Real)) p := (v.1, 0)
  let z : TangentSpace (I.prod (modelWithCornersSelf Real Real)) p := (0, v.2)
  have hv : v = w + z := by
    apply Prod.ext
    · change v.1 = v.1 + 0
      rw [add_zero]
    · change v.2 = 0 + v.2
      rw [zero_add]
  let B := hessFun (I := I.prod (modelWithCornersSelf Real Real))
    (g.prod (euclideanMetric (E := Real))) u p
  have hw : B w (0, 1) = 0 := by
    change hessFun (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u p (v.1, 0) (0, 1) = 0
    exact hmix p v.1 1
  have hz : B z (0, 1) = (sigma / 2) * (v.2 * 1) := by
    change hessFun (I := I.prod (modelWithCornersSelf Real Real))
      (g.prod (euclideanMetric (E := Real))) u p (0, v.2) (0, 1) =
        (sigma / 2) * (v.2 * 1)
    exact hline p v.2 1
  calc
    B v (0, 1) = B (w + z) (0, 1) := by rw [hv]
    _ = (B w + B z) (0, 1) := by rw [map_add]
    _ = B w (0, 1) + B z (0, 1) := rfl
    _ = 0 + (sigma / 2) * (v.2 * 1) := by rw [hw, hz]
    _ = (sigma / 2) * v.2 := by ring

private theorem adjustedVerticalDerivative_mfderiv_eq_zero
    (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (sigma : Real)
    (hmix : ∀ (p : M × Real) (v : TangentSpace I p.1)
      (w : TangentSpace (modelWithCornersSelf Real Real) p.2),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (v, 0) (0, w) = 0)
    (hline : ∀ (p : M × Real) (a b : Real),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (0, a) (0, b) =
          (sigma / 2) * (a * b))
    (p : M × Real) :
    mfderiv (I.prod (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real Real)
        (fun q : M × Real =>
          deriv (fun t : Real => u (q.1, t)) q.2 - (sigma / 2) * q.2) p = 0 := by
  let K := I.prod (modelWithCornersSelf Real Real)
  let q : M × Real → Real :=
    fun z => deriv (fun t : Real => u (z.1, t)) z.2
  let ell : M × Real → Real := fun z => (sigma / 2) * z.2
  have hqSmooth : ContMDiff K (modelWithCornersSelf Real Real) ∞ q := by
    exact verticalDerivative_contMDiff (I := I) u
  have hqDiff : MDiffAt q p :=
    hqSmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hellSmooth : ContMDiff K (modelWithCornersSelf Real Real) ∞ ell := by
    exact contMDiff_const.mul contMDiff_snd
  have hellDiff : MDiffAt ell p :=
    hellSmooth.contMDiffAt.mdifferentiableAt (by simp)
  ext v
  apply (NormedSpace.fromTangentSpace (𝕜 := Real)
    (q p - ell p)).injective
  change mvfderiv (I := K) (q - ell) p v = 0
  rw [_root_.mvfderiv_sub hqDiff hellDiff]
  change mvfderiv (I := K) q p v - mvfderiv (I := K) ell p v = 0
  have hqv := verticalDerivative_mvfderiv_eq_of_hessian_splitting
    (I := I) g u sigma hmix hline p v
  have hellv := DifferentialGeometry.mvfderiv_const_mul K
    (sigma / 2) (f := fun z : M × Real => z.2) (x := p)
      mdifferentiableAt_snd
  change mvfderiv (I := K) ell p = _ at hellv
  rw [hellv]
  change mvfderiv (I := K) q p v -
      (sigma / 2) * mvfderiv (I := K) (fun z : M × Real => z.2) p v = 0
  rw [hqv, DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_snd]
  change (sigma / 2) * v.2 - (sigma / 2) * v.2 = 0
  ring

private theorem verticalDerivative_eq_affine
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (sigma : Real)
    (hmix : ∀ (p : M × Real) (v : TangentSpace I p.1)
      (w : TangentSpace (modelWithCornersSelf Real Real) p.2),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (v, 0) (0, w) = 0)
    (hline : ∀ (p : M × Real) (a b : Real),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (0, a) (0, b) =
          (sigma / 2) * (a * b)) :
    ∃ a : Real, ∀ p : M × Real,
      deriv (fun t : Real => u (p.1, t)) p.2 = (sigma / 2) * p.2 + a := by
  let K := I.prod (modelWithCornersSelf Real Real)
  let q : M × Real → Real :=
    fun z => deriv (fun t : Real => u (z.1, t)) z.2
  let ell : M × Real → Real := fun z => (sigma / 2) * z.2
  let r : M × Real → Real := fun z => q z - ell z
  have hrSmooth : ContMDiff K (modelWithCornersSelf Real Real) ∞ r := by
    exact (verticalDerivative_contMDiff (I := I) u).sub
      (contMDiff_const.mul contMDiff_snd)
  have hzero : ∀ p : M × Real,
      mfderiv K (modelWithCornersSelf Real Real) r p = 0 := by
    intro p
    exact adjustedVerticalDerivative_mfderiv_eq_zero
      (I := I) g u sigma hmix hline p
  have hlocal := DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero
    (hrSmooth.mdifferentiable (by simp)) hzero
  obtain ⟨a, ha⟩ := hlocal.exists_eq_const
  refine ⟨a, fun p => ?_⟩
  have hp := congrFun ha p
  change q p - ell p = a at hp
  change q p = ell p + a
  linarith

omit [FiniteDimensional Real E] [IsManifold I ∞ M] [T2Space M]
    [I.Boundaryless] in
theorem eq_add_quadratic_of_deriv_eq_affine
    (u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯)
    (sigma a : Real)
    (ha : ∀ p : M × Real,
      deriv (fun t : Real => u (p.1, t)) p.2 = (sigma / 2) * p.2 + a) :
    ∀ p : M × Real,
      u p = u (p.1, 0) + (sigma / 4) * p.2 ^ 2 + a * p.2 := by
  rintro ⟨y, s⟩
  let f : Real → Real := fun t => u (y, t)
  let P : Real → Real := fun t => (sigma / 4) * t ^ 2 + a * t
  have hfSmooth : ContDiff Real ∞ f := by
    exact (u.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).contDiff
  have hfDiff : Differentiable Real f :=
    hfSmooth.differentiable (by simp)
  have hPDiff : Differentiable Real P := by
    fun_prop
  have hzero : ∀ t : Real, deriv (f - P) t = 0 := by
    intro t
    have hfu : HasDerivAt f ((sigma / 2) * t + a) t := by
      have h := (hfDiff t).hasDerivAt
      rw [ha (y, t)] at h
      exact h
    have hP : HasDerivAt P ((sigma / 2) * t + a) t := by
      have hPderiv : deriv P t = (sigma / 2) * t + a := by
        change deriv (fun z : Real => (sigma / 4) * z ^ 2 + a * z) t = _
        rw [deriv_fun_add (by fun_prop) (by fun_prop),
          deriv_const_mul_field, deriv_pow_field, deriv_const_mul_id]
        ring
      have h := (hPDiff t).hasDerivAt
      rw [hPderiv] at h
      exact h
    have h := (hfu.sub hP).deriv
    rw [sub_self] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (hfDiff.sub hPDiff) hzero s 0
  change f s - P s = f 0 - P 0 at hconst
  dsimp only [f, P] at hconst ⊢
  ring_nf at hconst ⊢
  linarith

theorem exists_eq_slice_add_quadratic_of_hessian_splitting
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    {sigma : Real} (hsigma : 0 < sigma)
    {u : C^∞⟮I.prod (modelWithCornersSelf Real Real), M × Real; Real⟯}
    (hmix : ∀ (p : M × Real) (v : TangentSpace I p.1)
      (w : TangentSpace (modelWithCornersSelf Real Real) p.2),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (v, 0) (0, w) = 0)
    (hline : ∀ (p : M × Real) (a b : Real),
      hessFun (I := I.prod (modelWithCornersSelf Real Real))
        (g.prod (euclideanMetric (E := Real))) u p (0, a) (0, b) =
          (sigma / 2) * (a * b)) :
    ∃ s0 : Real, ∃ psi : C^∞⟮I, M; Real⟯,
      ∀ p : M × Real, u p = psi p.1 + (sigma / 4) * (p.2 - s0) ^ 2 := by
  obtain ⟨a, ha⟩ := verticalDerivative_eq_affine
    (I := I) g u sigma hmix hline
  have hu := eq_add_quadratic_of_deriv_eq_affine (I := I) u sigma a ha
  let s0 : Real := -2 * a / sigma
  let psi : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => u (y, 0) - a ^ 2 / sigma,
      (u.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).sub contMDiff_const⟩
  refine ⟨s0, psi, fun p => ?_⟩
  rw [hu p]
  change u (p.1, 0) + (sigma / 4) * p.2 ^ 2 + a * p.2 =
    (u (p.1, 0) - a ^ 2 / sigma) +
      (sigma / 4) * (p.2 - (-2 * a / sigma)) ^ 2
  field_simp [ne_of_gt hsigma]
  ring

end DifferentialGeometry.Geometry
