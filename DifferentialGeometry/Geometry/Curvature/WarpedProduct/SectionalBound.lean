module

public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Mixed
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Vertical
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Exponential
public import DifferentialGeometry.Geometry.Curvature.Algebraic.SplitPlane
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Operator.HessianComposition
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import DifferentialGeometry.Topology.Manifold.ProductOrientation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Curvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

private theorem euclidean_real_id_hessian (x : ℝ) :
    hessFun (DifferentialGeometry.euclideanMetric (E := ℝ)) id x = 0 := by
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro i
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro j
  rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def]
  have he : scalarOnE (I := 𝓘(ℝ, ℝ)) x id = id := by
    funext y
    rw [scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  rw [he]
  simp_rw [DifferentialGeometry.Geometry.Connection.chartChristoffel_euclideanMetric]
  have hd : partialDeriv (E := ℝ) j id = fun y : ℝ => chartModelBasis ℝ j := by
    funext y
    simp [partialDeriv]
  rw [hd]
  simp [partialDeriv]
  rfl

private theorem euclidean_real_hessian (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (x v w : ℝ) :
    hessFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f x v w =
      deriv (deriv f) x * v * w := by
  have hh := hessFun_comp (DifferentialGeometry.euclideanMetric (E := ℝ)) hf
    (contMDiff_id (I := 𝓘(ℝ, ℝ))) x v w
  have hi (z : ℝ) : mvfderiv 𝓘(ℝ, ℝ) id x z = z := by
    erw [mvfderiv_real_model_eq_fderiv]
    change fderiv ℝ id x z = z
    simp
  have hz : hessFun (DifferentialGeometry.euclideanMetric (E := ℝ)) id x v w = 0 := by
    rw [euclidean_real_id_hessian]
    rfl
  rw [hi, hi, hz] at hh
  simpa only [id_eq, mul_zero, add_zero] using hh

private theorem euclidean_real_gradient (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f x = deriv f x := by
  have hh := gradFun_metricDual_mvfderiv (DifferentialGeometry.euclideanMetric (E := ℝ)) f x 1
  rw [mvfderiv_real_model_eq_fderiv,
    ((hf.differentiable (by simp)) x).hasDerivAt.hasFDerivAt.fderiv] at hh
  let b : ℝ := gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f x
  erw [DifferentialGeometry.euclideanMetric_inner] at hh
  change inner ℝ b (1 : ℝ) = (1 : ℝ) * deriv f x at hh
  change b = deriv f x
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul] using hh

private theorem euclidean_real_hessian_one (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x (1 : ℝ)
      ((leviCivitaConnection (DifferentialGeometry.euclideanMetric (E := ℝ)))
        (fun b => gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f b) x 1) =
      deriv (deriv f) x := by
  erw [(DifferentialGeometry.euclideanMetric (E := ℝ)).symm,
    ← hessFun_eq_cov_grad (DifferentialGeometry.euclideanMetric (E := ℝ)) hf.contMDiff x 1 1]
  have h := euclidean_real_hessian f hf x 1 1
  rw [mul_one, mul_one] at h
  exact h

private theorem euclidean_real_hessian_one_grad (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x (1 : ℝ)
      ((leviCivitaConnection (DifferentialGeometry.euclideanMetric (E := ℝ)))
        (gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f) x 1) =
      deriv (deriv f) x := by
  exact euclidean_real_hessian_one f hf x

private theorem euclidean_real_gradient_inner (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x
      (gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f x)
      (gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) f x) =
      (deriv f x) ^ 2 := by
  rw [euclidean_real_gradient f hf x]
  erw [DifferentialGeometry.euclideanMetric_inner]
  change deriv f x * deriv f x = deriv f x ^ 2
  ring

theorem sectionalBoundedBelowAt_warpedProduct_of_log_derivative_bounds
    (gN : SmoothRiemannianMetric J N)
    (hflat : ∀ x (v w : TangentSpace J x), metricRm04StandardAt gN x v w w v = 0)
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hpos : ∀ r, 0 < w r)
    {C : ℝ}
    (hbd : ∀ r,
      (deriv (fun s => Real.log (w s)) r) ^ 2 ≤ C ∧
      deriv (deriv (fun s => Real.log (w s))) r +
        (deriv (fun s => Real.log (w s)) r) ^ 2 ≤ C) :
    ∀ p : ℝ × N,
      SectionalBoundedBelowAt
        ((DifferentialGeometry.euclideanMetric (E := ℝ)).warpedProduct gN w hw.contMDiff hpos)
        p (-C) := by
  intro p v W
  let g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ := DifferentialGeometry.euclideanMetric (E := ℝ)
  let G : SmoothRiemannianMetric (𝓘(ℝ, ℝ).prod J) (ℝ × N) :=
    g.warpedProduct gN w hw.contMDiff hpos
  let P : TangentSpace (𝓘(ℝ, ℝ).prod J) p ≃ₗ[ℝ] ℝ × TangentSpace J p.2 :=
    DifferentialGeometry.tangentProdEquiv 𝓘(ℝ, ℝ) J p
  let v' : ℝ × TangentSpace J p.2 := P v
  let W' : ℝ × TangentSpace J p.2 := P W
  let e : TangentSpace (𝓘(ℝ, ℝ).prod J) p := ((1 : ℝ), 0)
  let U : TangentSpace (𝓘(ℝ, ℝ).prod J) p := ((0 : ℝ), v'.2)
  let V : TangentSpace (𝓘(ℝ, ℝ).prod J) p := ((0 : ℝ), W'.2)
  let X : TangentSpace J p.2 := v'.1 • W'.2 - W'.1 • v'.2
  let Y : TangentSpace (𝓘(ℝ, ℝ).prod J) p := ((0 : ℝ), X)
  let vT : TangentSpace (𝓘(ℝ, ℝ).prod J) p := (v'.1, v'.2)
  let WT : TangentSpace (𝓘(ℝ, ℝ).prod J) p := (W'.1, W'.2)
  let R := metricRm04StandardAt G p
  let Z : ℝ := gN.inner p.2 X X
  let T : ℝ := gN.inner p.2 v'.2 v'.2 * gN.inner p.2 W'.2 W'.2 -
    gN.inner p.2 v'.2 W'.2 ^ 2
  let L : ℝ → ℝ := fun s => Real.log (w s)
  have hv : v = vT := by
    dsimp only [vT, v']
    rw [← P.symm_apply_apply v]
    rfl
  have hW : W = WT := by
    dsimp only [WT, W']
    rw [← P.symm_apply_apply W]
    rfl
  have hvT : v'.1 • e + U = vT := by
    let lhs : ℝ × TangentSpace J p.2 :=
      (v'.1 : ℝ) • (((1 : ℝ), (0 : TangentSpace J p.2)) : ℝ × TangentSpace J p.2) +
        (((0 : ℝ), v'.2) : ℝ × TangentSpace J p.2)
    change lhs = ((v'.1, v'.2) : ℝ × TangentSpace J p.2)
    exact Prod.ext
      (by dsimp only [lhs]; change (v'.1 : ℝ) * 1 + 0 = v'.1; simp)
      (by dsimp only [lhs]; change v'.1 • (0 : TangentSpace J p.2) + v'.2 = v'.2; simp)
  have hWT : W'.1 • e + V = WT := by
    let lhs : ℝ × TangentSpace J p.2 :=
      (W'.1 : ℝ) • (((1 : ℝ), (0 : TangentSpace J p.2)) : ℝ × TangentSpace J p.2) +
        (((0 : ℝ), W'.2) : ℝ × TangentSpace J p.2)
    change lhs = ((W'.1, W'.2) : ℝ × TangentSpace J p.2)
    exact Prod.ext
      (by dsimp only [lhs]; change (W'.1 : ℝ) * 1 + 0 = W'.1; simp)
      (by dsimp only [lhs]; change W'.1 • (0 : TangentSpace J p.2) + W'.2 = W'.2; simp)
  have hY : v'.1 • V - W'.1 • U = Y := by
    let lhs : ℝ × TangentSpace J p.2 :=
      (v'.1 : ℝ) • (((0 : ℝ), W'.2) : ℝ × TangentSpace J p.2) -
        (W'.1 : ℝ) • (((0 : ℝ), v'.2) : ℝ × TangentSpace J p.2)
    change lhs = ((0 : ℝ), v'.1 • W'.2 - W'.1 • v'.2)
    exact Prod.ext
      (by dsimp only [lhs]
          change (v'.1 • (((0 : ℝ), W'.2) : ℝ × TangentSpace J p.2)).1 -
            (W'.1 • (((0 : ℝ), v'.2) : ℝ × TangentSpace J p.2)).1 = 0
          simp)
      (by dsimp only [lhs]; rfl)
  have hR : IsAlgCurvForm R := by
    change IsAlgCurvForm (metricRm04StandardAt G p)
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule G p)
  have hzero (a b c : TangentSpace J p.2) :
      metricRm04StandardAt gN p.2 a b c (0 : TangentSpace J p.2) = 0 := by
    change tensor04StandardAt (I := J) (M := N) (metricRm04At gN p.2) a b c 0 = 0
    exact IsAlgCurvForm.apply_eq_zero_of_last_eq_zero
      (mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule gN p.2)) a b c
  have hUr : R U V U e = 0 := by
    have h := metricRm04StandardAt_warpedProduct_vertical g gN w hw.contMDiff hpos p
      v'.2 W'.2 v'.2 (0 : TangentSpace J p.2) (1 : ℝ)
    rw [hzero v'.2 W'.2 v'.2] at h
    simp only [map_zero, zero_apply, mul_zero, sub_zero, add_zero] at h
    dsimp only [R, G, U, V, e] at h ⊢
    exact h
  have hVr : R U V V e = 0 := by
    have h := metricRm04StandardAt_warpedProduct_vertical g gN w hw.contMDiff hpos p
      v'.2 W'.2 W'.2 (0 : TangentSpace J p.2) (1 : ℝ)
    rw [hzero v'.2 W'.2 W'.2] at h
    simp only [map_zero, zero_apply, mul_zero, sub_zero, add_zero] at h
    dsimp only [R, G, U, V, e] at h ⊢
    exact h
  have hs := IsAlgCurvForm.split_plane hR e U V v'.1 W'.1 hUr hVr
  rw [hvT, hWT, hY] at hs
  have hmixed : R e Y Y e = -(w p.1 * deriv (deriv w) p.1) * Z := by
    have h := metricRm04StandardAt_warpedProduct_mixed g gN w hw.contMDiff hpos p
      (1 : ℝ) (1 : ℝ) X X
    dsimp only [g] at h
    have hh : (DifferentialGeometry.euclideanMetric (E := ℝ)).inner p.1 (1 : ℝ)
        ((leviCivitaConnection (DifferentialGeometry.euclideanMetric (E := ℝ)))
          (gradFun (DifferentialGeometry.euclideanMetric (E := ℝ)) w) p.1 1) =
        deriv (deriv w) p.1 := euclidean_real_hessian_one_grad w hw p.1
    erw [hh] at h
    have h' : -(w p.1 * gN.inner p.2 X X) * deriv (deriv w) p.1 =
        -(w p.1 * deriv (deriv w) p.1) * Z := by
      rw [show Z = gN.inner p.2 X X from rfl]
      ring
    rw [h'] at h
    dsimp only [R, G, Z, e, Y] at h ⊢
    exact h
  have hvert : R U V V U = -w p.1 ^ 2 * (deriv w p.1) ^ 2 * T := by
    have h := metricRm04StandardAt_warpedProduct_vertical g gN w hw.contMDiff hpos p
      v'.2 W'.2 W'.2 v'.2 (0 : TangentSpace 𝓘(ℝ, ℝ) p.1)
    dsimp only [g] at h
    rw [hflat p.2 v'.2 W'.2, euclidean_real_gradient_inner w hw p.1] at h
    ring_nf at h
    have hT : -(w p.1 ^ 2 * gN.inner p.2 W'.2 W'.2 * deriv w p.1 ^ 2 *
        gN.inner p.2 v'.2 v'.2) +
        w p.1 ^ 2 * deriv w p.1 ^ 2 * gN.inner p.2 v'.2 W'.2 ^ 2 =
        -w p.1 ^ 2 * (deriv w p.1) ^ 2 * T := by
      dsimp only [T]
      ring
    dsimp only [R, G, g, U, V] at h ⊢
    exact h.trans hT
  have hcurv : metricRm04StandardAt G p vT WT WT vT =
      -(w p.1 * deriv (deriv w) p.1) * Z -
        w p.1 ^ 2 * (deriv w p.1) ^ 2 * T := by
    change R vT WT WT vT = -(w p.1 * deriv (deriv w) p.1) * Z -
      w p.1 ^ 2 * (deriv w p.1) ^ 2 * T
    rw [hs, hmixed, hvert]
    ring
  have hinner (x y : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
      G.inner p x y = x.1 * y.1 + w p.1 ^ 2 * gN.inner p.2 x.2 y.2 := by
    rw [show G = g.warpedProduct gN w hw.contMDiff hpos from rfl,
      SmoothRiemannianMetric.warpedProduct_inner]
    erw [DifferentialGeometry.euclideanMetric_inner]
    erw [Real.inner_apply]
  have hgram : G.inner p vT vT * G.inner p WT WT - G.inner p vT WT ^ 2 =
      w p.1 ^ 2 * Z + w p.1 ^ 4 * T := by
    have hvv : G.inner p vT vT =
        v'.1 * v'.1 + w p.1 ^ 2 * gN.inner p.2 v'.2 v'.2 := by
      simpa only [vT] using hinner vT vT
    have hWW : G.inner p WT WT =
        W'.1 * W'.1 + w p.1 ^ 2 * gN.inner p.2 W'.2 W'.2 := by
      simpa only [WT] using hinner WT WT
    have hVW : G.inner p vT WT =
        v'.1 * W'.1 + w p.1 ^ 2 * gN.inner p.2 v'.2 W'.2 := by
      simpa only [vT, WT] using hinner vT WT
    rw [hvv, hWW, hVW]
    dsimp only [Z, T]
    have hZexp : gN.inner p.2 X X =
        v'.1 ^ 2 * gN.inner p.2 W'.2 W'.2 -
        2 * v'.1 * W'.1 * gN.inner p.2 v'.2 W'.2 +
        W'.1 ^ 2 * gN.inner p.2 v'.2 v'.2 := by
      change gN.inner p.2 (v'.1 • W'.2 - W'.1 • v'.2)
        (v'.1 • W'.2 - W'.1 • v'.2) = _
      let M : TangentSpace J p.2 →L[ℝ] TangentSpace J p.2 →L[ℝ] ℝ := gN.inner p.2
      change M (v'.1 • W'.2 - W'.1 • v'.2) (v'.1 • W'.2 - W'.1 • v'.2) =
        v'.1 ^ 2 * M W'.2 W'.2 - 2 * v'.1 * W'.1 * M v'.2 W'.2 +
          W'.1 ^ 2 * M v'.2 v'.2
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      have he : M W'.2 v'.2 = M v'.2 W'.2 := gN.symm p.2 W'.2 v'.2
      rw [he]
      ring
    rw [hZexp]
    ring
  have hZ_nonneg : 0 ≤ Z := by
    dsimp only [Z]
    exact DifferentialGeometry.metric_inner_self_nonneg gN p.2 X
  have hT_nonneg : 0 ≤ T := by
    dsimp only [T]
    exact sub_nonneg.mpr
      (DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq gN p.2 v'.2 W'.2)
  have hL1 : deriv L p.1 = deriv w p.1 / w p.1 := by
    dsimp only [L]
    rw [deriv.log ((hw.differentiable (by simp)) p.1) (ne_of_gt (hpos p.1))]
  have hL1fun : deriv L = fun s => deriv w s / w s := by
    funext s
    dsimp only [L]
    rw [deriv.log ((hw.differentiable (by simp)) s) (ne_of_gt (hpos s))]
  have hL2 : deriv (deriv L) p.1 =
      deriv (deriv w) p.1 / w p.1 - (deriv w p.1 / w p.1) ^ 2 := by
    rw [hL1fun]
    change deriv (deriv w / w) p.1 =
      deriv (deriv w) p.1 / w p.1 - (deriv w p.1 / w p.1) ^ 2
    rw [deriv_div
      ((contDiff_infty_iff_deriv.mp hw).2.differentiable (by simp) p.1)
      ((hw.differentiable (by simp)) p.1) (ne_of_gt (hpos p.1))]
    field_simp [ne_of_gt (hpos p.1)]
  have hQ : deriv (deriv L) p.1 + (deriv L p.1) ^ 2 =
      deriv (deriv w) p.1 / w p.1 := by
    rw [hL2, hL1]
    field_simp [ne_of_gt (hpos p.1)]
    ring
  have hwQ : w p.1 * deriv (deriv w) p.1 =
      w p.1 ^ 2 * (deriv (deriv L) p.1 + (deriv L p.1) ^ 2) := by
    rw [hQ]
    field_simp [ne_of_gt (hpos p.1)]
  have hwP : (deriv w p.1) ^ 2 = w p.1 ^ 2 * (deriv L p.1) ^ 2 := by
    rw [hL1]
    field_simp [ne_of_gt (hpos p.1)]
  have hb1 : (deriv L p.1) ^ 2 ≤ C := (hbd p.1).1
  have hb2 : deriv (deriv L) p.1 + (deriv L p.1) ^ 2 ≤ C := (hbd p.1).2
  have hterm1 : 0 ≤ (C - (deriv (deriv L) p.1 + (deriv L p.1) ^ 2)) *
      (w p.1 ^ 2 * Z) :=
    mul_nonneg (sub_nonneg.mpr hb2) (mul_nonneg (sq_nonneg _) hZ_nonneg)
  have hterm2 : 0 ≤ (C - (deriv L p.1) ^ 2) * (w p.1 ^ 4 * T) :=
    mul_nonneg (sub_nonneg.mpr hb1)
      (mul_nonneg (pow_nonneg (le_of_lt (hpos p.1)) 4) hT_nonneg)
  have hmain : -C * (G.inner p vT vT * G.inner p WT WT - G.inner p vT WT ^ 2) ≤
      metricRm04StandardAt G p vT WT WT vT := by
    rw [hcurv, hgram, hwQ, hwP]
    nlinarith only [hterm1, hterm2]
  simpa [G, g, hv, hW] using hmain

theorem exists_sectionalBoundedBelowAt_warpedProduct_of_bounded_log_derivatives
    (gN : SmoothRiemannianMetric J N)
    (hflat : ∀ x (v w : TangentSpace J x), metricRm04StandardAt gN x v w w v = 0)
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hpos : ∀ r, 0 < w r)
    (hbd : ∃ C, 0 < C ∧ ∀ r,
      (deriv (fun s => Real.log (w s)) r) ^ 2 ≤ C ∧
      deriv (deriv (fun s => Real.log (w s))) r +
        (deriv (fun s => Real.log (w s)) r) ^ 2 ≤ C) :
    ∃ C, 0 < C ∧ ∀ p : ℝ × N,
      SectionalBoundedBelowAt
        ((DifferentialGeometry.euclideanMetric (E := ℝ)).warpedProduct gN w hw.contMDiff hpos)
        p (-C) := by
  obtain ⟨C, hC, hbd⟩ := hbd
  exact ⟨C, hC, sectionalBoundedBelowAt_warpedProduct_of_log_derivative_bounds
    gN hflat w hw hpos hbd⟩

end DifferentialGeometry.Geometry.Curvature
