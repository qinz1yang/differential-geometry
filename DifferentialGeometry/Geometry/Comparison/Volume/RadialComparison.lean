module

public import DifferentialGeometry.Analysis.Calculus.MonotoneRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Pole

open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop

public section

section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem weightedModelMean_anti
    {m m' : ℝ → ℝ} {K b : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hadm : ∀ r ∈ Ioo (0 : ℝ) b, Volume.Model.modelRadiusAdmissible K r)
    (hm : ∀ r ∈ Ioo (0 : ℝ) b, HasDerivAt m (m' r) r)
    (hmle : ∀ r ∈ Ioo (0 : ℝ) b,
      m' r ≤ -((d : ℝ) * K) - m r ^ 2 / (d : ℝ)) :
    AntitoneOn
      (fun r => Volume.Model.modelRadius K r ^ 2 * (m r - Volume.Model.modelMeanCurv K d r))
      (Ioo (0 : ℝ) b) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let F : ℝ → ℝ := fun r =>
    Volume.Model.modelRadius K r ^ 2 * (m r - Volume.Model.modelMeanCurv K d r)
  let F' : ℝ → ℝ := fun r =>
    2 * Volume.Model.modelRadius K r * Volume.Model.modelRadiusDeriv K r *
        (m r - Volume.Model.modelMeanCurv K d r) +
      Volume.Model.modelRadius K r ^ 2 *
        (m' r - (-((d : ℝ) * K) - Volume.Model.modelMeanCurv K d r ^ 2 / (d : ℝ)))
  have hF (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) : HasDerivAt F (F' r) r := by
    have hs := (Volume.Model.hasDerivAt_modelRadius K r).pow 2
    have hz := (hm r hr).sub (Volume.Model.hasDerivAt_modelMeanCurv (hadm r hr) hd)
    refine (hs.mul hz).congr_deriv ?_
    simp only [F', Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.pow_apply]
  have hFle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) : F' r ≤ 0 := by
    let D : ℝ := d
    let S : ℝ := Volume.Model.modelRadius K r
    let SD : ℝ := Volume.Model.modelRadiusDeriv K r
    let mm : ℝ := m r
    let hh : ℝ := Volume.Model.modelMeanCurv K d r
    let mp : ℝ := m' r
    let hp : ℝ := -(D * K) - hh ^ 2 / D
    have hD : 0 < D := by simpa only [D] using hdR
    have hS : 0 < S := by simpa only [S] using Volume.Model.modelRadius_pos (hadm r hr)
    have hweight : D * (2 * S * SD) = 2 * S ^ 2 * hh := by
      dsimp only [D, S, SD, hh]
      rw [Volume.Model.modelMeanCurv]
      field_simp [ne_of_gt hS]
    have hmp : mp ≤ -(D * K) - mm ^ 2 / D := by
      simpa only [mp, D, mm] using hmle r hr
    have hmpD : D * mp ≤ -(D ^ 2 * K) - mm ^ 2 := by
      calc
        D * mp ≤ D * (-(D * K) - mm ^ 2 / D) :=
          mul_le_mul_of_nonneg_left hmp hD.le
        _ = -(D ^ 2 * K) - mm ^ 2 := by
          field_simp [ne_of_gt hD]
    have hdiffD : D * (mp - hp) ≤ hh ^ 2 - mm ^ 2 := by
      calc
        D * (mp - hp) = D * mp - (-(D ^ 2 * K) - hh ^ 2) := by
          dsimp only [hp]
          field_simp [ne_of_gt hD]
        _ ≤ (-(D ^ 2 * K) - mm ^ 2) - (-(D ^ 2 * K) - hh ^ 2) :=
          sub_le_sub_right hmpD _
        _ = hh ^ 2 - mm ^ 2 := by ring
    have hscaled : S ^ 2 * (D * (mp - hp)) ≤ S ^ 2 * (hh ^ 2 - mm ^ 2) :=
      mul_le_mul_of_nonneg_left hdiffD (sq_nonneg S)
    have hDderiv :
        D * (2 * S * SD * (mm - hh) + S ^ 2 * (mp - hp)) ≤ 0 := by
      calc
        D * (2 * S * SD * (mm - hh) + S ^ 2 * (mp - hp)) =
            (D * (2 * S * SD)) * (mm - hh) + S ^ 2 * (D * (mp - hp)) := by
          ring
        _ = 2 * S ^ 2 * hh * (mm - hh) + S ^ 2 * (D * (mp - hp)) := by
          rw [hweight]
        _ ≤ 2 * S ^ 2 * hh * (mm - hh) + S ^ 2 * (hh ^ 2 - mm ^ 2) := by
          linarith
        _ = -(S ^ 2 * (mm - hh) ^ 2) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (sq_nonneg S) (sq_nonneg (mm - hh)))
    change 2 * S * SD * (mm - hh) + S ^ 2 * (mp - hp) ≤ 0
    by_contra hpos
    have hprod := mul_pos hD (lt_of_not_ge hpos)
    linarith
  have hdiff : DifferentiableOn ℝ F (Ioo (0 : ℝ) b) := by
    intro r hr
    exact (hF r hr).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn F (Ioo (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 b) hdiff.continuousOn ?_ ?_
    · simpa using hdiff
    · intro r hr
      have hr' : r ∈ Ioo (0 : ℝ) b := by simpa using hr
      rw [(hF r hr').deriv]
      exact hFle r hr'
  simpa only [F] using hanti

theorem mean_le_model_of_ratio
    {m m' R : ℝ → ℝ} {K b : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hadm : ∀ r ∈ Ioo (0 : ℝ) b, Volume.Model.modelRadiusAdmissible K r)
    (hm : ∀ r ∈ Ioo (0 : ℝ) b, HasDerivAt m (m' r) r)
    (hmle : ∀ r ∈ Ioo (0 : ℝ) b,
      m' r ≤ -((d : ℝ) * K) - m r ^ 2 / (d : ℝ))
    (hR : ∀ r ∈ Ioo (0 : ℝ) b,
      HasDerivAt R (R r * (m r - Volume.Model.modelMeanCurv K d r)) r)
    (hRpos : ∀ r ∈ Ioo (0 : ℝ) b, 0 < R r)
    (hRlower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), C ≤ R r) :
    ∀ r ∈ Ioo (0 : ℝ) b, m r ≤ Volume.Model.modelMeanCurv K d r := by
  have hanti := weightedModelMean_anti hd hadm hm hmle
  intro r hr
  by_contra hle
  have hdiff : 0 < m r - Volume.Model.modelMeanCurv K d r := sub_pos.mpr (lt_of_not_ge hle)
  let c : ℝ := Volume.Model.modelRadius K r ^ 2 * (m r - Volume.Model.modelMeanCurv K d r)
  have hc : 0 < c := mul_pos
    (sq_pos_of_pos (Volume.Model.modelRadius_pos (hadm r hr))) hdiff
  have hweighted (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) :
      c ≤ Volume.Model.modelRadius K x ^ 2 * (m x - Volume.Model.modelMeanCurv K d x) := by
    dsimp only [c]
    have hxb : x ∈ Ioo (0 : ℝ) b := ⟨hx.1, hx.2.trans hr.2⟩
    exact hanti hxb hr hx.2.le
  let W : ℝ → ℝ := fun x => Volume.Model.modelRadiusDeriv K x / Volume.Model.modelRadius K x
  let G : ℝ → ℝ := fun x => R x * Real.exp (c * W x)
  let G' : ℝ → ℝ := fun x =>
    R x * (m x - Volume.Model.modelMeanCurv K d x) * Real.exp (c * W x) +
      R x * (Real.exp (c * W x) * (c * (-1 / Volume.Model.modelRadius K x ^ 2)))
  have hG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) : HasDerivAt G (G' x) x := by
    have hxb : x ∈ Ioo (0 : ℝ) b := ⟨hx.1, hx.2.trans hr.2⟩
    have hW := Volume.Model.hasDerivAt_modelLog (hadm x hxb)
    have hExp := (hW.const_mul c).exp
    refine ((hR x hxb).mul hExp).congr_deriv ?_
    simp only [G', W]
  have hGnonneg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) r) : 0 ≤ G' x := by
    have hxb : x ∈ Ioo (0 : ℝ) b := ⟨hx.1, hx.2.trans hr.2⟩
    have hS : 0 < Volume.Model.modelRadius K x ^ 2 :=
      sq_pos_of_pos (Volume.Model.modelRadius_pos (hadm x hxb))
    have hquot : c / Volume.Model.modelRadius K x ^ 2 ≤ m x - Volume.Model.modelMeanCurv K d x := by
      rw [div_le_iff₀ hS]
      simpa only [mul_comm] using hweighted x hx
    have heq : G' x =
        R x * Real.exp (c * W x) *
          ((m x - Volume.Model.modelMeanCurv K d x) - c / Volume.Model.modelRadius K x ^ 2) := by
      dsimp only [G']
      ring
    rw [heq]
    exact mul_nonneg
      (mul_nonneg (hRpos x hxb).le (Real.exp_pos _).le)
      (sub_nonneg.mpr hquot)
  have hGdiff : DifferentiableOn ℝ G (Ioo (0 : ℝ) r) := by
    intro x hx
    exact (hG x hx).differentiableAt.differentiableWithinAt
  have hGmono : MonotoneOn G (Ioo (0 : ℝ) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 r) hGdiff.continuousOn ?_ ?_
    · simpa using hGdiff
    · intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) r := by simpa using hx
      rw [(hG x hx').deriv]
      exact hGnonneg x hx'
  let y : ℝ := r / 2
  have hy : y ∈ Ioo (0 : ℝ) r := by
    dsimp only [y]
    constructor <;> linarith [hr.1]
  have hGbound : ∀ᶠ x in 𝓝[>] (0 : ℝ), G x ≤ G y := by
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    have hxr : x ∈ Ioo (0 : ℝ) r := ⟨hx.1, hx.2.trans hy.2⟩
    exact hGmono hxr hy hx.2.le
  obtain ⟨C, hC, hClower⟩ := hRlower
  have hWtop : Tendsto W (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [W] using Volume.Model.modelLog_tendsto K
  have hExpTop : Tendsto (fun x => Real.exp (c * W x))
      (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_exp_atTop.comp (hWtop.const_mul_atTop hc)
  have hGtop : Tendsto G (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro A
    filter_upwards [hClower, hExpTop.eventually_ge_atTop (A / C)] with x hxR hxE
    dsimp only [G]
    calc
      A = C * (A / C) := by field_simp [ne_of_gt hC]
      _ ≤ C * Real.exp (c * W x) := mul_le_mul_of_nonneg_left hxE hC.le
      _ ≤ R x * Real.exp (c * W x) :=
        mul_le_mul_of_nonneg_right hxR (Real.exp_pos _).le
  have hlarge := tendsto_atTop.1 hGtop (G y + 1)
  have hfalse : ∀ᶠ x in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hGbound, hlarge] with x hxBound hxLarge
    linarith
  exact hfalse.exists.elim fun _ hx => hx

theorem density_le_model_of_ratio_anti
    {j : ℝ → ℝ} {K b : ℝ} {d : ℕ}
    (hadm : ∀ t ∈ Ioo (0 : ℝ) b, Volume.Model.modelRadiusAdmissible K t)
    (hanti : AntitoneOn (fun t => j t / Volume.Model.modelDensity K d t) (Ioo (0 : ℝ) b))
    (hlim : Tendsto (fun t => j t / Volume.Model.modelDensity K d t)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∀ t ∈ Ioo (0 : ℝ) b, j t ≤ Volume.Model.modelDensity K d t :=
  DifferentialGeometry.Analysis.le_of_antitoneOn_div_of_tendsto_one
    (fun t ht => Volume.Model.modelDensity_pos (hadm t ht)) hanti hlim

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Comparison.Volume.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem hasDerivAt_modelDensityRatio
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (K t : ℝ) (d : ℕ)
    (ht : modelRadiusAdmissible K t)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hpos : 0 < (Gram.curveGram (I := I) g γ V t).det)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    HasDerivAt
      (fun r => Gram.curveDensity (I := I) g γ V r / modelDensity K d r)
      ((Gram.curveDensity (I := I) g γ V t / modelDensity K d t) *
        (curveMean (I := I) g γ V t - modelMeanCurv K d t)) t := by
  have hden : HasDerivAt (Gram.curveDensity (I := I) g γ V)
      (curveMean (I := I) g γ V t * Gram.curveDensity (I := I) g γ V t) t := by
    refine (hasDerivAt_symmDen (I := I) hn g γ V t hγ hVdiff hpos hW).congr_deriv ?_
    rw [curveMean, curveShape]
  have hmodel : modelDensity K d t ≠ 0 := (modelDensity_pos ht).ne'
  have h := hden.fun_div (hasDerivAt_modelDensity K d t) hmodel
  refine h.congr_deriv ?_
  rw [modelDensityDeriv_eq_mean ht]
  field_simp [hmodel]

omit [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem curveModelRatio_anti
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (K b : ℝ) (d : ℕ)
    (hadm : ∀ t ∈ Ioo (0 : ℝ) b, modelRadiusAdmissible K t)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hmean : ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤ modelMeanCurv K d t) :
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t / modelDensity K d t)
      (Ioo (0 : ℝ) b) := by
  let R : ℝ → ℝ := fun t =>
    Gram.curveDensity (I := I) g γ V t / modelDensity K d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - modelMeanCurv K d t)) t := by
    intro t ht
    simpa only [R] using
      hasDerivAt_modelDensityRatio (I := I) hn g γ V K t d (hadm t ht)
        (hγ t ht) (hVdiff t ht)
        (curveGram_det_pos (I := I) g γ V t (hLI t ht)) (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (modelDensity_pos (hadm t ht))
  have hdiff : DifferentiableOn ℝ R (Ioo (0 : ℝ) b) := by
    intro t ht
    exact (hR t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) b,
      R t * (curveMean (I := I) g γ V t - modelMeanCurv K d t) ≤ 0 := by
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hRpos t ht).le
      (sub_nonpos.mpr (hmean t ht))
  have hanti : AntitoneOn R (Ioo (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 b) hdiff.continuousOn ?_ ?_
    · simpa using hdiff
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) b := by simpa using ht
      rw [(hR t ht').deriv]
      exact hderiv t ht'
  simpa only [R] using hanti

omit [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem mean_riccati_const_on
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t K a : ℝ)
    (u : TangentSpace I (γ t))
    (huvel : Connection.ParallelTransport.curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (ha : 0 < a)
    (hu : g.inner (γ t) u u = a ^ 2)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0)
    (hRic :
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) *
          g.inner (γ t) u u ≤
        ricciTensor (I := I) g (γ t) u u) :
    HasDerivAt (curveMean (I := I) g γ V)
        (-Matrix.trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
            curveCurvGram (I := I) g γ V t) -
          Matrix.trace ((curveShape (I := I) g γ V t) ^ 2)) t ∧
      -Matrix.trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) ≤
      -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K * a ^ 2 -
        (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
  have hupos : 0 < g.inner (γ t) u u := by
    rw [hu]
    positivity
  have hderiv := hasDerivAt_mean_perp (I := I) hn g γ V t u hcard hupos
    hVperp hDVperp hγ hVdiff hDVdiff hLI hW hJ
  refine ⟨hderiv, ?_⟩
  have hcurv := curvTrace_eq_ricci (I := I) g γ V t u huvel hcard hupos
    hVperp hLI e hON hEperp
  have hshape := mean_sq_le_shape (I := I) g γ V t u hcard hupos hVperp
    hDVperp hLI hW e hON hEperp
  have hric := hRic
  rw [hu] at hric
  have hdR : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hshapeDiv :
      (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) := by
    rw [div_le_iff₀ hdR]
    simpa only [mul_comm] using hshape
  rw [hcurv]
  nlinarith

omit [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem curveMean_le_model_on
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (K a b : ℝ)
    (ha : 0 < a)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hadm : ∀ t ∈ Ioo (0 : ℝ) b,
      modelRadiusAdmissible (K * a ^ 2) t)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (Connection.ParallelTransport.curveVelocity (I := I) γ t) = a ^ 2)
    (hVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t) (V i t) = 0)
    (hDVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) b,
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) *
          g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t) ≤
        ricciTensor (I := I) g (γ t)
          (Connection.ParallelTransport.curveVelocity (I := I) γ t)
          (Connection.ParallelTransport.curveVelocity (I := I) γ t))
    (hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          modelDensity (K * a ^ 2) (Module.finrank ℝ E - 1) t) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤
        modelMeanCurv (K * a ^ 2) (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  let m' : ℝ → ℝ := fun t =>
    -Matrix.trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
      Matrix.trace ((curveShape (I := I) g γ V t) ^ 2)
  have hm : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (curveMean (I := I) g γ V) (m' t) t := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (Connection.ParallelTransport.curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (Connection.ParallelTransport.curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_const_on (I := I) hn g γ V t K a
      (Connection.ParallelTransport.curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp (hRic t ht)).1
  have hmle : ∀ t ∈ Ioo (0 : ℝ) b,
      m' t ≤ -((d : ℝ) * (K * a ^ 2)) -
        curveMean (I := I) g γ V t ^ 2 / (d : ℝ) := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (Connection.ParallelTransport.curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g (γ t)
      (Connection.ParallelTransport.curveVelocity (I := I) γ t) hupos
    have h := (mean_riccati_const_on (I := I) hn g γ V t K a
      (Connection.ParallelTransport.curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp (hRic t ht)).2
    change m' t ≤ -((d : ℝ) * (K * a ^ 2)) -
      curveMean (I := I) g γ V t ^ 2 / (d : ℝ)
    simpa only [m', d] using (show
      -Matrix.trace ((Gram.curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        Matrix.trace ((curveShape (I := I) g γ V t) ^ 2) ≤
          -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (K * a ^ 2)) -
            curveMean (I := I) g γ V t ^ 2 /
              ((Module.finrank ℝ E - 1 : ℕ) : ℝ) by
        convert h using 1
        ring)
  let R : ℝ → ℝ := fun t =>
    Gram.curveDensity (I := I) g γ V t / modelDensity (K * a ^ 2) d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t -
          modelMeanCurv (K * a ^ 2) d t)) t := by
    intro t ht
    simpa only [R, d] using
      hasDerivAt_modelDensityRatio (I := I) hn g γ V (K * a ^ 2) t d
        (hadm t ht) (hγ t ht) (hVdiff t ht)
        (curveGram_det_pos (I := I) g γ V t (hLI t ht)) (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (modelDensity_pos (hadm t ht))
  apply mean_le_model_of_ratio hd hadm hm hmle hR hRpos
  simpa only [R, d] using hRatioLower

omit [T2Space (TangentBundle I M)] in
theorem intrinsicJacobi_linearIndependent_of_not_conj
    {ι : Type*}
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (v : ι → TangentSpace I p)
    (hv : LinearIndependent ℝ v) {t : ℝ} (ht : t ≠ 0)
    (hno : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (t • (u : E))) :
    LinearIndependent ℝ fun i =>
      intrinsicJacobi (I := I) g hEnorm p u (v i) t := by
  let L : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) I
      (fun z : E => Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
        (show TangentSpace I p from z))
      (t • (u : E))
  have hLinj : Function.Injective L := by
    unfold ConjugatePoint.IsConjVec at hno
    exact Classical.not_not.mp hno
  let a : ℝˣ := Units.mk0 t ht
  let as : ι → ℝˣ := fun _ => a
  have hscaled : LinearIndependent ℝ fun i => t • v i := by
    have has : as • v = fun i => t • v i := by
      funext i
      rfl
    rw [← has]
    exact hv.units_smul as
  have hmapped : LinearIndependent ℝ fun i => L (t • (v i : E)) :=
    hscaled.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hLinj)
  have hfield :
      (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i) t) =
        fun i => L (t • (v i : E)) := by
    funext i
    unfold intrinsicJacobi
    dsimp only [L]
    apply eq_of_heq
    exact heq_of_eq
      (intrinsic_jacobi_at (I := I) g hEnorm p (u : E) (v i : E) t)
  rw [hfield]
  exact hmapped

omit [T2Space (TangentBundle I M)] in
theorem modelPoleLimit
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (K : ℝ)
    (v : Fin (Module.finrank ℝ E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => Gram.curveDensity (I := I) g
          (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        modelDensity K (Module.finrank ℝ E - 1) t)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcd :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.curveDensity_pole
      (I := I) g hEnorm p u v hON
  have hmd : Tendsto
      (fun t => modelDensity K (Module.finrank ℝ E - 1) t /
        t ^ (Module.finrank ℝ E - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [modelDensity, div_pow, one_pow] using
      (modelRadiusRatio_tendsto K).pow (Module.finrank ℝ E - 1)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [eventually_modelRadiusAdmissible K] with t ht
  have ht0 : (0 : ℝ) < t := ht.1
  have htpow : 0 < t ^ (Module.finrank ℝ E - 1) := pow_pos ht0 _
  have hmdpos : 0 < modelDensity K (Module.finrank ℝ E - 1) t :=
    modelDensity_pos ht
  simp only [Pi.div_apply]
  field_simp [htpow.ne', hmdpos.ne']

omit [T2Space (TangentBundle I M)] in
theorem intrModelRatioOfFrame_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (K b : ℝ)
    (hunit : g.inner p u u = 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hadm : ∀ t ∈ Set.Ioo (0 : ℝ) b, modelRadiusAdmissible K t)
    (v : Fin (Module.finrank ℝ E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic :
      let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Set.Ioo (0 : ℝ) b,
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) *
            g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
              (Connection.ParallelTransport.curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)) :
    let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t /
        modelDensity K (Module.finrank ℝ E - 1) t)
      (Set.Ioo (0 : ℝ) b) := by
  classical
  let d : ℕ := Module.finrank ℝ E - 1
  have hu : 0 < g.inner p u u := by rw [hunit]; norm_num
  have hv : LinearIndependent ℝ v :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.linIndep_of_ortho
      (I := I) g p v hON
  let γ : ℝ → M := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
    intrinsicJacobi (I := I) g hEnorm p u (v i)
  have hγInf : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (Connection.ParallelTransport.curveVelocity (I := I) γ t) = (1 : ℝ) ^ 2 := by
    intro t ht
    calc
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
          (Connection.ParallelTransport.curveVelocity (I := I) γ t) = g.inner p u u := by
        change g.inner (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (mfderiv 𝓘(ℝ, ℝ) I (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t 1)
          (mfderiv 𝓘(ℝ, ℝ) I (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
            g.inner p u u
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      _ = (1 : ℝ) ^ 2 := by rw [hunit]; norm_num
  have hVdiff : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hDVdiff : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
  have hVperp : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t) (V i t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi_perp_ne
        (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hDVperp : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi_dperp
        (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hLI : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t := by
    intro t ht
    simpa only [γ, V] using
      intrinsicJacobi_linearIndependent_of_not_conj
        (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
  have hW : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ (V i) (V j) (hγInf.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).2)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).2)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (intrinsicJacobi (I := I) g hEnorm p u (v i)) s
        exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) s)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (intrinsicJacobi (I := I) g hEnorm p u (v j)) s
        exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v j : E) s)
      (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
  have hJ : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t := by
    intro t ht i
    change IsJacobiAt (I := I) g
      (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
      (intrinsicJacobi (I := I) g hEnorm p u (v i)) t
    exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
  have hRatio : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t / modelDensity K d t := by
    have hlim := modelPoleLimit (I := I) g hEnorm p u K v hON
    have hevent := hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [hevent] with t ht
    simpa only [γ, V, d] using ht.le
  have hRatioScaled : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          modelDensity (K * 1 ^ 2) (Module.finrank ℝ E - 1) t := by
    simpa only [one_pow, mul_one, d] using hRatio
  have hmeanScaled := curveMean_le_model_on
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V K 1 b zero_lt_one (Fintype.card_fin d) hd
    (fun t ht => by simpa using hadm t ht) hγ hspeed hVperp hDVperp
    hVdiff hDVdiff hLI hW hJ hRic hRatioScaled
  have hmean : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤ modelMeanCurv K d t := by
    simpa only [one_pow, mul_one] using hmeanScaled
  exact curveModelRatio_anti (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V K b d hadm hγ hVdiff hLI hW hmean

omit [T2Space (TangentBundle I M)] in
theorem intrModelDensity_le_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (K b : ℝ)
    (hunit : g.inner p u u = 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hadm : ∀ t ∈ Set.Ioo (0 : ℝ) b, modelRadiusAdmissible K t)
    (v : Fin (Module.finrank ℝ E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic :
      let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Set.Ioo (0 : ℝ) b,
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) *
            g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
              (Connection.ParallelTransport.curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)) :
    let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
    ∀ t ∈ Set.Ioo (0 : ℝ) b,
      Gram.curveDensity (I := I) g γ V t ≤
        modelDensity K (Module.finrank ℝ E - 1) t := by
  have hanti := intrModelRatioOfFrame_on (I := I) g hEnorm p u K b hunit hd hadm
    v hON hperp hno hRic
  have hlim := modelPoleLimit (I := I) g hEnorm p u K v hON
  intro γ V t ht
  exact density_le_model_of_ratio_anti hadm hanti hlim t ht

theorem intrHypRatioOfFrame_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : ℝ)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hu : 0 < g.inner p u u)
    (v : Fin (Module.finrank ℝ E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hno : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic :
      let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Set.Ioo (0 : ℝ) b,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
            g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
              (Connection.ParallelTransport.curveVelocity (I := I) γ t) ≤
          ricciTensor (I := I) g (γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)
            (Connection.ParallelTransport.curveVelocity (I := I) γ t)) :
    let γ := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
    let ell := Real.sqrt (g.inner p u u)
    AntitoneOn
      (fun t => Gram.curveDensity (I := I) g γ V t /
        HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank ℝ E - 1) t)
      (Set.Ioo (0 : ℝ) b) := by
  classical
  let d : ℕ := Module.finrank ℝ E - 1
  have hv : LinearIndependent ℝ v :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.linIndep_of_ortho
      (I := I) g p v hON
  let γ : ℝ → M := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin d → ∀ t, TangentSpace I (γ t) := fun i =>
    intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : ℝ := Real.sqrt (g.inner p u u)
  have hell : 0 < ell := by
    simpa only [ell] using Real.sqrt_pos.2 hu
  have hγInf : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hγ : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I (2 : WithTop ℕ∞) γ t := by
    intro t ht
    exact hγInf.contMDiffAt.of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (Connection.ParallelTransport.curveVelocity (I := I) γ t) = ell ^ 2 := by
    intro t ht
    calc
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
          (Connection.ParallelTransport.curveVelocity (I := I) γ t) =
          g.inner p u u := by
        change g.inner (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (mfderiv 𝓘(ℝ, ℝ) I (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t 1)
          (mfderiv 𝓘(ℝ, ℝ) I (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t 1) =
            g.inner p u u
        exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
      _ = ell ^ 2 := (Real.sq_sqrt hu.le).symm
  have hVdiff : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).1
  have hDVdiff : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t := by
    intro t ht i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) t).2
  have hVperp : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t) (V i t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi_perp_ne
        (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hDVperp : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (Connection.ParallelTransport.curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0 := by
    intro t ht i
    simpa only [γ, V] using
      DifferentialGeometry.Geometry.Exponential.Variation.intrinsicJacobi_dperp
        (I := I) g hEnorm p u (v i) ht.1.ne' (hperp i)
  have hLI : ∀ t ∈ Set.Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t := by
    intro t ht
    simpa only [γ, V] using
      intrinsicJacobi_linearIndependent_of_not_conj
        (I := I) g hEnorm p u v hv ht.1.ne' (hno t ht)
  have hW : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 := by
    intro t ht i j
    exact wronskian_eq_zero (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
      g γ (V i) (V j) (hγInf.of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).1)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) s).2)
      (fun s _ => by simpa only [γ, V] using
        (intrinsicJacobi_diff (I := I) g hEnorm p u (v j) s).2)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (intrinsicJacobi (I := I) g hEnorm p u (v i)) s
        exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) s)
      (fun s _ => by
        change IsJacobiAt (I := I) g
          (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (intrinsicJacobi (I := I) g hEnorm p u (v j)) s
        exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v j : E) s)
      (by simp [V]) (by simp [V]) t ⟨ht.1.le, ht.2.le⟩
  have hJ : ∀ t ∈ Set.Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t := by
    intro t ht i
    change IsJacobiAt (I := I) g
      (Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
      (intrinsicJacobi (I := I) g hEnorm p u (v i)) t
    exact intrinsic_jacobi (I := I) g hEnorm p (u : E) (v i : E) t
  have hRatio : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ Gram.curveDensity (I := I) g γ V t /
          HyperbolicModel.hyperbolicDensity (q * ell) d t := by
    obtain ⟨C, hC, hraw⟩ :=
      radialRatio_auto (I := I) g p (u : E) (fun i => (v i : E))
        (q * ell) (mul_nonneg hq hell.le) hv
    have hcurve :
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          γ t = Exponential.radialCurve (I := I) g p (u : E) t := by
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (0 : E)]
        with t ht
      simpa only [γ] using ht.1
    have hfield_i : ∀ i,
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          (V i t : E) =
            (radialJacobiField (I := I) g p (u : E) (v i : E) t : E) := by
      intro i
      filter_upwards [
        intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p (u : E) (v i : E)] with t ht
      simpa only [V] using ht.2
    have hfields :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
          (V i t : E) =
            (radialJacobiField (I := I) g p (u : E) (v i : E) t : E) :=
      Filter.eventually_all.2 hfield_i
    refine ⟨C, hC, ?_⟩
    filter_upwards [hraw, hcurve, hfields] with t hrt hct hft
    have hgram :
        Gram.curveGram (I := I) g γ V t =
          Gram.curveGram (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => radialJacobiField (I := I) g p
              (u : E) (v i : E)) t := by
      ext i j
      simp only [Gram.curveGram, Matrix.of_apply]
      rw [hct, hft i, hft j]
    calc
      C ≤ Gram.curveDensity (I := I) g
            (Exponential.radialCurve (I := I) g p (u : E))
            (fun i => radialJacobiField (I := I) g p
              (u : E) (v i : E)) t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Fintype.card (Fin d)) t := hrt
      _ = Gram.curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) d t := by
        rw [Fintype.card_fin]
        simp only [Gram.curveDensity, hgram]
  have hmean := curveMean_le_on
    (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V q ell b hq hell (Fintype.card_fin d) hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatio
  exact curveRatio_anti (I := I) (n := (2 : WithTop ℕ∞)) (by norm_num)
    g γ V (q * ell) b d (mul_nonneg hq hell.le) hγ hVdiff hLI hW hmean

end DifferentialGeometry.Geometry.Comparison.Volume
