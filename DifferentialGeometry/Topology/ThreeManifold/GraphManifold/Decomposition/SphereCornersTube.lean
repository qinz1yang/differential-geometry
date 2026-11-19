module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlimLabels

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
