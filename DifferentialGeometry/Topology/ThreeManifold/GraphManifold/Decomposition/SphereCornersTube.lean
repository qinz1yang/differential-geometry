module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlimLabels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersRim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

def circHandleS : Bool → ℝ → ℝ
  | false, r => r - 1
  | true, r => 2 - 4 / r

def circHandleW : Bool → ℝ → Circle → E2
  | false, ψ, θ => ψ • planeOfCircle θ
  | true, ψ, θ => (4 / ψ) • planeOfCircle (circleAntipode θ)

private theorem abs_sixteen_mul_lt {s : ℝ} (h : |16 * s| < 2) : -(1 / 8) < s ∧ s < 1 / 8 := by
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

theorem circHandleS_mem (σ' : Bool) {r : ℝ} (hr : 0 < r) (h : |16 * circSlack true σ' r| < 2) :
    circHandleS σ' r ∈ Ioo (-1 / 2 : ℝ) (3 / 2) ∧ cycleHandleRadius (circHandleS σ' r) = r ∧
      (σ' = false → circHandleS σ' r ≤ 1 / 4) ∧ (σ' = true → 3 / 4 ≤ circHandleS σ' r) := by
  have hb := abs_sixteen_mul_lt h
  have hD : 0 < 5 * (r ^ 2 + 4) := by positivity
  cases σ'
  · simp only [circSlack] at hb
    rw [circHeight_add] at hb
    have h1 := hb.1
    have h2 := hb.2
    rw [lt_div_iff₀ hD] at h1
    rw [div_lt_iff₀ hD] at h2
    have hr1 : r < 5 / 4 := by nlinarith
    have hr2 : 1 / 2 < r := by nlinarith
    simp only [circHandleS]
    refine ⟨⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun h => absurd h (by decide)⟩
    rw [cycleHandleRadius_inner (by linarith)]
    ring
  · simp only [circSlack] at hb
    rw [circHeight_sub] at hb
    have h1 := hb.1
    have h2 := hb.2
    rw [lt_div_iff₀ hD] at h1
    rw [div_lt_iff₀ hD] at h2
    have hr1 : 16 / 5 < r := by nlinarith
    have hr2 : r < 6 := by nlinarith
    have hq1 : 4 / r < 5 / 4 := by rw [div_lt_iff₀ hr]; linarith
    have hq2 : 2 / 3 < 4 / r := by rw [lt_div_iff₀ hr]; linarith
    simp only [circHandleS]
    refine ⟨⟨by linarith, by linarith⟩, ?_, fun h => absurd h (by decide), fun _ => by linarith⟩
    rw [cycleHandleRadius_outer (by linarith)]
    field_simp
    ring

private theorem circHandleW_norm (b : Bool) {ψ : ℝ} (hψ : 0 < ψ) (θ : Circle) :
    ‖circHandleW b ψ θ‖ = if b then 4 / ψ else ψ := by
  cases b
  · exact norm_smul_planeOfCircle hψ θ
  · exact norm_smul_planeOfCircle (div_pos (by norm_num) hψ) _

theorem circHandleW_norm_sq (b : Bool) {ψ : ℝ} (hψ : 0 < ψ) (θ : Circle) :
    ‖circHandleW b ψ θ‖ ^ 2 = circSlack false b ψ + 1 := by
  rw [circHandleW_norm b hψ]
  cases b
  · simp [circSlack]
  · simp only [↓reduceIte, circSlack]
    rw [div_pow]
    norm_num

private theorem circHandleW_mem_ball (b : Bool) {ψ : ℝ} (hψ : 0 < ψ) (θ : Circle)
    (h : |16 * circSlack false b ψ| < 2) : circHandleW b ψ θ ∈ Metric.ball (0 : E2) 2 := by
  have hb := abs_sixteen_mul_lt h
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := circHandleW_norm_sq b hψ θ
  have hn := norm_nonneg (circHandleW b ψ θ)
  nlinarith

private theorem circTube_mem_edgeBox {b σ' : Bool} {u : ℝ × ℝ} (hu : u ∈ circPlaneTarget b σ')
    (θ : Circle) :
    (circHandleW b u.1 θ, handleRadiusParam b (circHandleS σ' u.2)) ∈ edgeBox :=
  ⟨circHandleW_mem_ball b hu.1 θ hu.2.2.1,
    handleRadiusParam_mem_Ioo b (circHandleS_mem σ' hu.2.1 hu.2.2.2).1⟩

theorem handleRadiusParam_involutive (b : Bool) (s : ℝ) :
    handleRadiusParam b (handleRadiusParam b s) = s := by
  cases b <;> simp [handleRadiusParam]

private theorem sphereCircleChart_eq_handle {b σ' : Bool} {u : ℝ × ℝ}
    (hu : u ∈ circPlaneTarget b σ') (θ : Circle) :
    sphereCircleChart (sphereCircleEquiv.symm u, θ) =
      cycleHandleChart b (circHandleW b u.1 θ, handleRadiusParam b (circHandleS σ' u.2)) := by
  have hr := (circHandleS_mem σ' hu.2.1 hu.2.2.2).2.1
  have hψ : 0 < u.1 := hu.1
  rw [show u = (u.1, u.2) from rfl, sphereCircleChart_equiv_symm, cycleHandleChart_eq]
  dsimp only
  cases b
  · simp only [handleRadiusParam, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, hr]
    rfl
  · simp only [handleRadiusParam, Bool.cond_true, ↓reduceIte, sub_sub_cancel, hr]
    have hs := sphereCircleChart_neg (div_pos (by norm_num : (0 : ℝ) < 4) hψ) u.2
      (circleAntipode θ)
    rw [circleAntipode_antipode] at hs
    rw [show 4 / (4 / u.1) = u.1 by field_simp] at hs
    rw [show circHandleW true u.1 θ = (4 / u.1) • planeOfCircle (circleAntipode θ) from rfl,
      hs, sphereCircleChart_equiv_symm]

theorem circDomain_eq_chart (x : sphereCircleDomain) :
    x.val = sphereCircleChart (sphereCircleEquiv.symm (sphereCircleEquiv (sphereCircleProj x).val),
      (sphereCircleChart.symm x.val).2) := by
  rw [ContinuousLinearEquiv.symm_apply_apply, sphereCircleProj_val]
  exact (sphereCircleChart.right_inv (mem_sphereCircleDomain_iff.1 x.2)).symm

theorem sphereHeight_circDomain (x : sphereCircleDomain) :
    sphereHeight x.val = circHeight (circCoordL true (sphereCircleProj x).val) := by
  have hr := circCoordL_pos true (sphereCircleProj x)
  rw [circDomain_eq_chart x, sphereCircleChart_apply, ContinuousLinearEquiv.apply_symm_apply,
    sphereHeight_ambient_false]
  have hθ : ‖((Handle.stereoChart northPole).symm
      ((sphereCircleEquiv (sphereCircleProj x).val).1 • planeOfCircle
        (sphereCircleChart.symm x.val).2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  rw [norm_smul, hθ, mul_one,
    show (sphereCircleEquiv (sphereCircleProj x).val).2 = circCoordL true (sphereCircleProj x).val
      from rfl, Real.norm_of_nonneg hr.le]
  rfl

theorem residualFn_circDomain (σ' : Bool) (x : sphereCircleDomain) :
    sphereSlimPieces.residualFn (sphereResidual σ') x.val =
      circSlack true σ' (circCoordL true (sphereCircleProj x).val) := by
  cases σ'
  · rw [residualFn_sphereResidual_false]
    change sphereHeight x.val + 3 / 5 = _
    rw [sphereHeight_circDomain]
    rfl
  · rw [residualFn_sphereResidual_true]
    change 3 / 5 - sphereHeight x.val = _
    rw [sphereHeight_circDomain]
    rfl

section Tube

variable {b σ' : Bool} {x : sphereCircleDomain}

private theorem circTube_eq_handle
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTarget b σ') :
    x.val = cycleHandleChart b
      (circHandleW b (circCoordL false (sphereCircleProj x).val) (sphereCircleChart.symm x.val).2,
        handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val))) :=
  (circDomain_eq_chart x).trans (sphereCircleChart_eq_handle hx _)

private theorem circTube_mem_box
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTarget b σ') :
    (circHandleW b (circCoordL false (sphereCircleProj x).val) (sphereCircleChart.symm x.val).2,
        handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val))) ∈
      edgeBox :=
  circTube_mem_edgeBox hx _

theorem circTube_mem_edgeSource
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTarget b σ') :
    x.val ∈ edgeSource := by
  rw [circTube_eq_handle hx]
  exact chart_mem_edgeSource (circTube_mem_box hx)

theorem circTube_height
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTarget b σ') :
    edgeHeightR x.val = circSlack false b (circCoordL false (sphereCircleProj x).val) + 1 := by
  rw [circTube_eq_handle hx, edgeHeightR_chart (circTube_mem_box hx)]
  exact circHandleW_norm_sq b (circCoordL_pos false _) _

theorem circTube_projE
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTarget b σ') :
    edgeProjE x.val = edgeLineEquiv
      (handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val)) +
        edgeShift b) := by
  rw [circTube_eq_handle hx, edgeProjE_chart (circTube_mem_box hx)]

end Tube

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section SphereCornersProduct

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc

private theorem hasDerivAt_circCornerInv (a σ : Bool) {s : ℝ} (hs : |s| < 2) :
    HasDerivAt (circCornerInv a σ) (1 / (16 * circSlackDeriv a σ (circCornerInv a σ s))) s := by
  have hd : DifferentiableAt ℝ (circCornerInv a σ) s :=
    (contDiffAt_circCornerInv a σ hs).differentiableAt (by simp)
  have h1 := (hasDerivAt_circSlack a σ (circCornerInv_pos a σ hs)).comp s hd.hasDerivAt
  have h2 : HasDerivAt (circSlack a σ ∘ circCornerInv a σ) (1 / 16) s := by
    have hl : HasDerivAt (fun s : ℝ => 1 / 16 * s) (1 / 16) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 16 : ℝ)
    refine hl.congr_of_eventuallyEq ?_
    have hU : ∀ᶠ s' in 𝓝 s, |s'| < 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [hU] with s' hs'
    exact circSlack_circCornerInv a σ hs'
  have huniq := h1.unique h2
  have hne := circSlackDeriv_ne_zero a σ (circCornerInv_pos a σ hs)
  have hval : deriv (circCornerInv a σ) s =
      1 / (16 * circSlackDeriv a σ (circCornerInv a σ s)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hne)]
    linear_combination 16 * huniq
  rw [← hval]
  exact hd.hasDerivAt

private def circClamp (y : ℝ) : ℝ :=
  y * Real.smoothTransition (3 - 2 * y) * Real.smoothTransition (3 + 2 * y)

private theorem contDiff_circClamp : ContDiff ℝ ∞ circClamp := by
  unfold circClamp
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  exact (contDiff_id.mul (hs.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).mul
    (hs.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private theorem circClamp_eq {y : ℝ} (hy : |y| ≤ 1) : circClamp y = y := by
  have hl := (abs_le.1 hy).1
  have hu := (abs_le.1 hy).2
  rw [circClamp, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

private theorem abs_circClamp_lt (y : ℝ) : |circClamp y| < 2 := by
  have h1 := Real.smoothTransition.nonneg (3 - 2 * y)
  have h2 := Real.smoothTransition.le_one (3 - 2 * y)
  have h3 := Real.smoothTransition.nonneg (3 + 2 * y)
  have h4 := Real.smoothTransition.le_one (3 + 2 * y)
  rw [circClamp]
  by_cases hy : |y| ≤ 3 / 2
  · rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
    have := abs_nonneg y
    calc |y| * Real.smoothTransition (3 - 2 * y) * Real.smoothTransition (3 + 2 * y)
        ≤ |y| * 1 * 1 := by gcongr
      _ < 2 := by linarith
  · rw [not_le] at hy
    rcases lt_abs.1 hy with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 2 * y ≤ 0)]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 + 2 * y ≤ 0)]
      simp

private theorem circClamp_eventuallyEq {y : ℝ} (hy : |y| < 1) : circClamp =ᶠ[𝓝 y] id := by
  have hU : ∀ᶠ y' in 𝓝 y, |y'| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hy
  filter_upwards [hU] with y' hy'
  exact circClamp_eq hy'.le

private def circRho (x : ℝ) : ℝ :=
  circCornerInv false false (circClamp x)

private def circTau : Bool → ℝ → ℝ
  | false, y => circCornerInv true false (circClamp y) - 1
  | true, y => 4 / circCornerInv true true (circClamp y) - 1

private theorem contDiff_circRho : ContDiff ℝ ∞ circRho :=
  contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_circCornerInv false false (abs_circClamp_lt x)).comp x
      contDiff_circClamp.contDiffAt

private theorem contDiff_circTau (σ : Bool) : ContDiff ℝ ∞ (circTau σ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hc := contDiff_circClamp.contDiffAt (x := y)
  cases σ
  · exact ((contDiffAt_circCornerInv true false (abs_circClamp_lt y)).comp y hc).sub
      contDiffAt_const
  · exact (contDiffAt_const.div
      ((contDiffAt_circCornerInv true true (abs_circClamp_lt y)).comp y hc)
      (circCornerInv_pos true true (abs_circClamp_lt y)).ne').sub contDiffAt_const

private theorem circRho_eq {x : ℝ} (hx : |x| ≤ 1) : circRho x = circCornerInv false false x := by
  rw [circRho, circClamp_eq hx]

private theorem circTau_false_eq {y : ℝ} (hy : |y| ≤ 1) :
    circTau false y = circCornerInv true false y - 1 := by
  rw [circTau, circClamp_eq hy]

private theorem circTau_true_eq {y : ℝ} (hy : |y| ≤ 1) :
    circTau true y = 4 / circCornerInv true true y - 1 := by
  rw [circTau, circClamp_eq hy]

private theorem circRho_zero : circRho 0 = 1 := by
  rw [circRho_eq (by norm_num), circCornerInv_zero]
  rfl

private theorem circTau_zero (σ : Bool) : circTau σ 0 = 0 := by
  cases σ
  · rw [circTau_false_eq (by norm_num), circCornerInv_zero]
    norm_num [circEndVal]
  · rw [circTau_true_eq (by norm_num), circCornerInv_zero]
    norm_num [circEndVal]

private theorem circRho_pos (x : ℝ) : 0 < circRho x :=
  circCornerInv_pos false false (abs_circClamp_lt x)

private theorem deriv_circRho_pos {x : ℝ} (hx : |x| < 1) : 0 < deriv circRho x := by
  have hx2 : |x| < 2 := by linarith
  have he : circRho =ᶠ[𝓝 x] circCornerInv false false := by
    have := (circClamp_eventuallyEq hx)
    filter_upwards [this] with x' hx'
    rw [circRho, hx']
    rfl
  rw [he.deriv_eq, (hasDerivAt_circCornerInv false false hx2).deriv]
  have hp := circCornerInv_pos false false hx2
  simp only [circSlackDeriv]
  positivity

private theorem deriv_circTau_pos (σ : Bool) {y : ℝ} (hy : |y| < 1) : 0 < deriv (circTau σ) y := by
  have hy2 : |y| < 2 := by linarith
  have hc := circClamp_eventuallyEq hy
  have hp := circCornerInv_pos true σ hy2
  cases σ
  · have he : circTau false =ᶠ[𝓝 y] fun y => circCornerInv true false y - 1 := by
      filter_upwards [hc] with y' hy'
      rw [circTau, hy']
      rfl
    rw [he.deriv_eq, ((hasDerivAt_circCornerInv true false hy2).sub_const 1).deriv]
    simp only [circSlackDeriv]
    positivity
  · have he : circTau true =ᶠ[𝓝 y] fun y => 4 / circCornerInv true true y - 1 := by
      filter_upwards [hc] with y' hy'
      rw [circTau, hy']
      rfl
    have hD := (((hasDerivAt_const y (4 : ℝ)).div (hasDerivAt_circCornerInv true true hy2)
      hp.ne').sub_const 1)
    rw [he.deriv_eq,
      (show HasDerivAt (fun y => 4 / circCornerInv true true y - 1) _ y from hD).deriv]
    simp only [circSlackDeriv]
    have hq : 0 < 16 * circCornerInv true true y / (circCornerInv true true y ^ 2 + 4) ^ 2 := by
      positivity
    have key : 1 / (16 * -(16 * circCornerInv true true y /
        (circCornerInv true true y ^ 2 + 4) ^ 2)) < 0 := by
      rw [one_div_neg]
      linarith
    have hden : 0 < circCornerInv true true y ^ 2 := by positivity
    rw [zero_mul, zero_sub, neg_div]
    rw [lt_neg, neg_zero]
    exact div_neg_of_neg_of_pos (by linarith) hden

theorem unitOf_smul_planeOfCircle {r : ℝ} (hr : 0 < r) (θ : Circle) :
    unitOf (Complex.orthonormalBasisOneI.repr.symm (r • planeOfCircle θ)) = θ := by
  rw [map_smul, planeOfCircle, LinearIsometryEquiv.symm_apply_apply]
  have hne : (r • (θ : ℂ)) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero θ)
  apply Circle.ext
  rw [coe_unitOf hne, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem unitOf_smul_neg_planeOfCircle {r : ℝ} (hr : 0 < r) (θ : Circle) :
    unitOf (Complex.orthonormalBasisOneI.repr.symm (r • -planeOfCircle θ)) =
      circleAntipode θ := by
  rw [smul_neg, map_neg, map_smul, planeOfCircle, LinearIsometryEquiv.symm_apply_apply]
  have hne : -(r • (θ : ℂ)) ≠ 0 := neg_ne_zero.2 (smul_ne_zero hr.ne' (Circle.coe_ne_zero θ))
  apply Circle.ext
  rw [coe_unitOf hne, coe_circleAntipode, norm_neg, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg hr.le, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem cycleHandleRadius_circTau (b e : Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    cycleHandleRadius (if b then 1 - endCoord e (circTau (b ^^ e) y) else
      endCoord e (circTau (b ^^ e) y)) = circCornerInv true (b ^^ e) y := by
  have hy : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1.le
  have hy2 : |y| < 2 := by linarith
  have hf := circCornerInv_mem_wide true false hy2
  have hf' := circSlack_circCornerInv true false hy2
  have ht := circCornerInv_mem_wide true true hy2
  have ht' := circSlack_circCornerInv true true hy2
  have hfp := circCornerInv_pos true false hy2
  have htp := circCornerInv_pos true true hy2
  have hτf : 0 ≤ circTau false y ∧ circTau false y ≤ 1 / 4 := by
    rw [circTau_false_eq hy]
    simp only [circSlack] at hf'
    rw [circHeight_add] at hf'
    set R := circCornerInv true false y
    have hR4 : 0 < R ^ 2 + 4 := by positivity
    have h1 : 8 * (R ^ 2 - 1) = 1 / 16 * y * (5 * (R ^ 2 + 4)) := by
      field_simp at hf' ⊢
      linarith
    constructor <;> nlinarith
  have hτt : 0 ≤ circTau true y ∧ circTau true y ≤ 1 / 4 := by
    rw [circTau_true_eq hy]
    simp only [circSlack] at ht'
    rw [circHeight_sub] at ht'
    set R := circCornerInv true true y
    have hR4 : 0 < R ^ 2 + 4 := by positivity
    have h1 : 2 * (16 - R ^ 2) = 1 / 16 * y * (5 * (R ^ 2 + 4)) := by
      field_simp at ht' ⊢
      linarith
    have hR2 : R ^ 2 ≤ 16 := by nlinarith
    have hR3 : (16 / 5) ^ 2 ≤ R ^ 2 := by nlinarith
    have hRle : R ≤ 4 := by nlinarith
    have hRge : 16 / 5 ≤ R := by nlinarith
    constructor
    · rw [sub_nonneg, le_div_iff₀ htp, one_mul]
      exact hRle
    · rw [sub_le_iff_le_add, div_le_iff₀ htp]
      linarith
  cases b <;> cases e <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, endCoord]
  · rw [cycleHandleRadius_inner hτf.2, circTau_false_eq hy]
    ring
  · rw [cycleHandleRadius_outer (by linarith [hτt.2]), circTau_true_eq hy]
    field_simp
    ring
  · rw [cycleHandleRadius_outer (by linarith [hτt.2]), circTau_true_eq hy]
    field_simp
    ring
  · rw [sub_sub_cancel, cycleHandleRadius_inner hτf.2, circTau_false_eq hy]
    ring

private def circRimIsometry (b : Bool) : E2 ≃ₗᵢ[ℝ] E2 :=
  if b then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ E2

private theorem circRim_rimProductAt (b e : Bool) :
    RimProductAt (W := sphereW) (circRim b e) (cycleS3Handle b) e := by
  refine ⟨1, by norm_num, by norm_num, circRimIsometry b, circRho, circTau (b ^^ e),
    contDiff_circRho, contDiff_circTau _, circRho_zero, circTau_zero _, ?_, ?_, ?_⟩
  · intro x hx
    have hxa : |x| < 1 := abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
    exact ⟨circRho_pos x, deriv_circRho_pos hxa⟩
  · intro y hy
    exact deriv_circTau_pos _ (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)
  · intro θ x y w t hx hx' hy hy' hw ht
    have hxa : |x| ≤ 1 := abs_le.2 ⟨hx.le, by linarith⟩
    have hx2 : |x| < 2 := by linarith
    have hy2 : |y| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hρ := circRho_pos x
    rw [circRim_apply, cycleS3Handle_map, cycleHandleChart_eq]
    dsimp only
    rw [hw, ht]
    simp only [circPlaneMap]
    rw [← cycleHandleRadius_circTau b e hy hy', circRho_eq hxa]
    cases b
    · rw [sphereCircleChart_equiv_symm]
      simp only [circRimIsometry, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.coe_refl,
        id_eq]
    · simp only [circRimIsometry, ↓reduceIte, LinearIsometryEquiv.coe_neg, smul_neg]
      have hs := sphereCircleChart_neg (circCornerInv_pos false false hx2)
        (cycleHandleRadius (1 - endCoord e (circTau (true ^^ e) y))) (circleAntipode θ)
      rw [circleAntipode_antipode, planeOfCircle_antipode] at hs
      simp only [smul_neg] at hs
      exact hs.symm

theorem sphereRimLayer_rimProduct (h : Fin sphereEdgeLayer.handleCount) (b : Bool) :
    RimProductAt (sphereRimLayer.rimChart h b) (sphereEdgeLayer.handle h) b :=
  circRim_rimProductAt (finTwoEquiv h) b

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SphereCornersProduct
