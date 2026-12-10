module

public import DifferentialGeometry.Geometry.Hyperbolic.HorosphericalCoordinates
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.WarpedProduct

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Hyperboloid

open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere

theorem riemannianMetric_inner_horosphericalLogDiffeomorph_symm_affine
    (m : ℕ) (a b : ℝ) (p v w : Horizontal m × ℝ) :
    let F : Horizontal m × ℝ → Hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) :=
      fun x => (horosphericalLogDiffeomorph m).symm (x.1, a * x.2 + b)
    riemannianMetric.inner (F p)
      (mfderiv 𝓘(ℝ, Horizontal m × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) F p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
      (mfderiv 𝓘(ℝ, Horizontal m × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) F p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w)) =
      Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 + a ^ 2 * v.2 * w.2 := by
  let A : Horizontal m × ℝ → Horizontal m × ℝ := fun x => (x.1, a * x.2 + b)
  let L : Horizontal m × ℝ →L[ℝ] Horizontal m × ℝ :=
    (ContinuousLinearMap.fst ℝ (Horizontal m) ℝ).prod
      (a • ContinuousLinearMap.snd ℝ (Horizontal m) ℝ)
  have hA (x : Horizontal m × ℝ) : HasFDerivAt A L x := by
    exact (ContinuousLinearMap.fst ℝ (Horizontal m) ℝ).hasFDerivAt.prodMk
      (((ContinuousLinearMap.snd ℝ (Horizontal m) ℝ).hasFDerivAt.const_mul a).add_const b)
  have hd (x u : Horizontal m × ℝ) :
      mfderiv 𝓘(ℝ, Horizontal m × ℝ) 𝓘(ℝ, Horizontal m × ℝ) A x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A x)).symm (L u) := by
    rw [mfderiv_eq_fderiv, (hA x).fderiv]
    rfl
  change riemannianMetric.inner ((horosphericalLogDiffeomorph m).symm (A p))
    (mfderiv _ _ ((horosphericalLogDiffeomorph m).symm ∘ A) p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
    (mfderiv _ _ ((horosphericalLogDiffeomorph m).symm ∘ A) p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w)) = _
  rw [mfderiv_comp_apply p
      ((horosphericalLogDiffeomorph m).symm.contMDiff.mdifferentiableAt (by simp))
      (hA p).hasMFDerivAt.mdifferentiableAt,
    mfderiv_comp_apply p
      ((horosphericalLogDiffeomorph m).symm.contMDiff.mdifferentiableAt (by simp))
      (hA p).hasMFDerivAt.mdifferentiableAt,
    hd, hd, riemannianMetric_inner_horosphericalLogDiffeomorph_symm]
  let gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ := euclideanMetric
  let hH : SmoothRiemannianMetric 𝓘(ℝ, Horizontal m) (Horizontal m) := euclideanMetric
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    Real.contDiff_exp.contMDiff.comp contMDiff_id.neg
  have hpos : ∀ t : ℝ, 0 < f t := fun t => Real.exp_pos (-t)
  have hreal (x : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
      (euclideanMetric (E := ℝ)).inner x v w =
        (show ℝ from v) * (show ℝ from w) := by
    change innerSL ℝ (show ℝ from v) (show ℝ from w) =
      (show ℝ from v) * (show ℝ from w)
    rw [innerSL_apply_apply]
    exact Real.inner_apply _ _
  let v₁ : TangentSpace 𝓘(ℝ, Horizontal m) p.1 := v.1
  let w₁ : TangentSpace 𝓘(ℝ, Horizontal m) p.1 := w.1
  let v₂ : TangentSpace 𝓘(ℝ, ℝ) (a * p.2 + b) := v.2
  let w₂ : TangentSpace 𝓘(ℝ, ℝ) (a * p.2 + b) := w.2
  have hgen := SmoothRiemannianMetric.warpedProduct_affineReparametrization
    (V := ℝ) (J := 𝓘(ℝ, Horizontal m)) (N := Horizontal m) (F := Horizontal m)
    gR hH f hf hpos a b (p.2, p.1) v₂ v₁ w₂ w₁
  have hmetric : (gR.warpedProduct hH f hf hpos).inner
      (a * p.2 + b, p.1) (a • v₂, v₁) (a • w₂, w₁) =
      Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 +
        (a * v.2) * (a * w.2) := by
    refine (SmoothRiemannianMetric.warpedProduct_inner gR hH f hf hpos
      (a * p.2 + b, p.1) (a • v₂, v₁) (a • w₂, w₁)).trans ?_
    dsimp only [Prod.fst, Prod.snd, gR, hH, f]
    change ((euclideanMetric.inner (a * p.2 + b)) (a • v₂)) (a • w₂) +
        Real.exp (-(a * p.2 + b)) ^ 2 * ((euclideanMetric.inner p.1) v₁) w₁ =
      Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 +
        (a * v.2) * (a * w.2)
    rw [hreal (a * p.2 + b) (a • v₂) (a • w₂)]
    have hv₂ : (show ℝ from (a • v₂)) = a * (show ℝ from v₂) := rfl
    have hw₂ : (show ℝ from (a • w₂)) = a * (show ℝ from w₂) := rfl
    rw [hv₂, hw₂]
    change a * (show ℝ from v₂) * (a * (show ℝ from w₂)) +
        Real.exp (-(a * p.2 + b)) ^ 2 * inner ℝ v.1 w.1 =
      Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 +
        (a * v.2) * (a * w.2)
    have hv₂' : (show ℝ from v₂) = v.2 := rfl
    have hw₂' : (show ℝ from w₂) = w.2 := rfl
    rw [hv₂', hw₂']
    rw [show Real.exp (-(a * p.2 + b)) ^ 2 =
      Real.exp (-2 * (a * p.2 + b)) by
        rw [sq, ← Real.exp_add]
        congr 1
        ring]
    ring
  change Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 +
    (a * v.2) * (a * w.2) = _
  rw [← hmetric]
  refine hgen.trans ?_
  dsimp only [Prod.fst, Prod.snd, gR, hH, f]
  change a ^ 2 * ((euclideanMetric.inner (a * p.2 + b)) v₂) w₂ +
      Real.exp (-(a * p.2 + b)) ^ 2 * ((euclideanMetric.inner p.1) v₁) w₁ =
    Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 + a ^ 2 * v.2 * w.2
  rw [hreal (a * p.2 + b) v₂ w₂]
  have hv₂ : (show ℝ from v₂) = v.2 := rfl
  have hw₂ : (show ℝ from w₂) = w.2 := rfl
  rw [hv₂, hw₂]
  change a ^ 2 * (v.2 * w.2) +
      Real.exp (-(a * p.2 + b)) ^ 2 * inner ℝ v.1 w.1 =
    Real.exp (-2 * (a * p.2 + b)) * inner ℝ v.1 w.1 + a ^ 2 * v.2 * w.2
  rw [show Real.exp (-(a * p.2 + b)) ^ 2 =
    Real.exp (-2 * (a * p.2 + b)) by
      rw [sq, ← Real.exp_add]
      congr 1
      ring]
  ring
end DifferentialGeometry.Hyperboloid
