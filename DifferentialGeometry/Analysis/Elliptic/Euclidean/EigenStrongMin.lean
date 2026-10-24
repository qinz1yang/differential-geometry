import DifferentialGeometry.Analysis.Elliptic.Euclidean.LaplaceCoefficient
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Supersolution
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
import DifferentialGeometry.External.DeGiorgi.StrongMinimum
import DifferentialGeometry.Analysis.Elliptic.StrongMaximumPrinciple

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

def projL : E3 →L[ℝ] E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj (Fin.castSucc i))

theorem projL_apply (p : E3) (i : Fin 2) : projL p i = p (Fin.castSucc i) := rfl

theorem projL_single (i : Fin 2) :
    projL (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) = EuclideanSpace.single i 1 := by
  ext j
  simp [projL_apply, Fin.castSucc_inj]

theorem projL_single_two : projL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext j
  fin_cases j <;> simp [projL_apply]

def cosFac (k : ℝ) (p : E3) : ℝ := Real.cos (k * p 2)

theorem hasFDerivAt_cosFac (k : ℝ) (z : E3) :
    HasFDerivAt (cosFac k)
      ((-(k * Real.sin (k * z 2))) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) z := by
  have h1 : HasFDerivAt (fun p : E3 => k * p 2)
      (k • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) z :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).const_mul k
  have h2 := (Real.hasDerivAt_cos (k * z 2)).comp_hasFDerivAt z h1
  have h3 : (-(k * Real.sin (k * z 2))) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) =
      (-Real.sin (k * z 2)) • (k • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) := by
    rw [smul_smul]
    congr 1
    ring
  rw [h3]
  exact h2

def lift (v : E2 → ℝ) (k : ℝ) (p : E3) : ℝ := v (projL p) * Real.cos (k * p 2)

theorem fderiv_lift_apply {v : E2 → ℝ} {k : ℝ} {z : E3}
    (hv : DifferentiableAt ℝ v (projL z)) (w : E3) :
    fderiv ℝ (lift v k) z w =
      v (projL z) * (-(k * Real.sin (k * z 2)) * w 2) +
        Real.cos (k * z 2) * fderiv ℝ v (projL z) (projL w) := by
  have h1 : HasFDerivAt (fun p : E3 => v (projL p))
      ((fderiv ℝ v (projL z)).comp projL) z :=
    hv.hasFDerivAt.comp z projL.hasFDerivAt
  have h3 := h1.mul (hasFDerivAt_cosFac k z)
  have h5 : fderiv ℝ (lift v k) z =
      v (projL z) • (-(k * Real.sin (k * z 2))) •
          (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) +
        cosFac k z • (fderiv ℝ v (projL z)).comp projL := h3.fderiv
  rw [h5]
  simp [cosFac, mul_comm, add_comm]

theorem hasFDerivAt_fderiv_lift_apply {Ω : Set E2} (hΩ : IsOpen Ω) {v : E2 → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (k : ℝ) {x : E3} (hx : projL x ∈ Ω) (w : E3) :
    HasFDerivAt (fun z : E3 => fderiv ℝ (lift v k) z w)
      (v (projL x) • (-(k * (Real.cos (k * x 2) * k)) * w 2) •
          (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) +
        (-(k * Real.sin (k * x 2)) * w 2) • (fderiv ℝ v (projL x)).comp projL +
        (fderiv ℝ v (projL x) (projL w)) •
          ((-Real.sin (k * x 2)) • k • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) +
        Real.cos (k * x 2) • ((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)).comp
          projL) x := by
  have hvx : ContDiffAt ℝ 2 v (projL x) := hv.contDiffAt (hΩ.mem_nhds hx)
  have hdv : DifferentiableAt ℝ v (projL x) := hvx.differentiableAt (by norm_num)
  have hddv : DifferentiableAt ℝ (fderiv ℝ v) (projL x) :=
    (hvx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hN : IsOpen (projL ⁻¹' Ω) := hΩ.preimage projL.continuous
  have hev : (fun z : E3 => fderiv ℝ (lift v k) z w) =ᶠ[𝓝 x] fun z : E3 =>
      v (projL z) * (-(k * Real.sin (k * z 2)) * w 2) +
        Real.cos (k * z 2) * fderiv ℝ v (projL z) (projL w) := by
    filter_upwards [hN.mem_nhds hx] with z hz
    exact fderiv_lift_apply ((hv.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)) w
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let L₂ : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have h1 : HasFDerivAt (fun p : E3 => k * p 2) (k • L₂) x := L₂.hasFDerivAt.const_mul k
  have hs : HasFDerivAt (fun p : E3 => Real.sin (k * p 2)) (Real.cos (k * x 2) • (k • L₂)) x :=
    h1.sin
  have hc : HasFDerivAt (fun p : E3 => Real.cos (k * p 2)) ((-Real.sin (k * x 2)) • (k • L₂)) x :=
    h1.cos
  have hA : HasFDerivAt (fun p : E3 => v (projL p))
      ((fderiv ℝ v (projL x)).comp projL) x :=
    hdv.hasFDerivAt.comp x projL.hasFDerivAt
  have hT := (hs.const_mul k).neg.mul_const (w 2)
  have hS0 : HasFDerivAt (fun y : E2 => fderiv ℝ v y (projL w))
      ((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)) (projL x) := by
    have := hddv.hasFDerivAt.clm_apply (hasFDerivAt_const (projL w) (projL x))
    simpa using this
  have hS : HasFDerivAt (fun p : E3 => fderiv ℝ v (projL p) (projL w))
      (((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)).comp projL) x :=
    hS0.comp x projL.hasFDerivAt
  have h := (hA.mul hT).add (hc.mul hS)
  refine h.congr_fderiv ?_
  ext u
  simp [L₂]
  ring

theorem projL_single_zero :
    projL (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) 1 := by
  ext j
  fin_cases j <;> simp [projL_apply]

theorem projL_single_one :
    projL (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 2) 1 := by
  ext j
  fin_cases j <;> simp [projL_apply]

theorem fderiv_apply_const {v : E2 → ℝ} {y : E2}
    (hddv : DifferentiableAt ℝ (fderiv ℝ v) y) (c h : E2) :
    fderiv ℝ (fun z => fderiv ℝ v z c) y h = fderiv ℝ (fderiv ℝ v) y h c := by
  have h1 := hddv.hasFDerivAt.clm_apply (hasFDerivAt_const c y)
  have h3 : fderiv ℝ (fun z => fderiv ℝ v z c) y = (fderiv ℝ (fderiv ℝ v) y).flip c := by
    simpa using h1.fderiv
  rw [h3]
  rfl

theorem laplacian_lift {Ω : Set E2} (hΩ : IsOpen Ω) {v : E2 → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (k : ℝ) {x : E3} (hx : projL x ∈ Ω) :
    Laplacian.laplacian (lift v k) x =
      (Laplacian.laplacian v (projL x) - k ^ 2 * v (projL x)) * Real.cos (k * x 2) := by
  have hvx : ContDiffAt ℝ 2 v (projL x) := hv.contDiffAt (hΩ.mem_nhds hx)
  have hlift : ContDiffAt ℝ 2 (lift v k) x := by
    have h1 : ContDiffAt ℝ 2 (fun p : E3 => v (projL p)) x :=
      hvx.comp x projL.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p : E3 => Real.cos (k * p 2)) x :=
      Real.contDiff_cos.contDiffAt.comp x
        ((contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).contDiffAt)
    exact h1.mul h2
  rw [laplacian_eq_sum_euclidean_fderiv hlift, laplacian_eq_sum_euclidean_fderiv hvx,
    Fin.sum_univ_three, Fin.sum_univ_two]
  rw [(hasFDerivAt_fderiv_lift_apply hΩ hv k hx (EuclideanSpace.single 0 1)).fderiv,
    (hasFDerivAt_fderiv_lift_apply hΩ hv k hx (EuclideanSpace.single 1 1)).fderiv,
    (hasFDerivAt_fderiv_lift_apply hΩ hv k hx (EuclideanSpace.single 2 1)).fderiv]
  have hddv : DifferentiableAt ℝ (fderiv ℝ v) (projL x) :=
    (hvx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_apply_const hddv, fderiv_apply_const hddv]
  simp [projL_single_zero, projL_single_one, projL_single_two]
  ring

def incl (y : E2) : E3 := WithLp.toLp 2 ![y 0, y 1, 0]

theorem projL_incl (y : E2) : projL (incl y) = y := by
  ext j
  fin_cases j <;> simp [projL_apply, incl]

theorem incl_apply_two (y : E2) : incl y 2 = 0 := by
  simp [incl]

theorem dist_incl (y y' : E2) : dist (incl y) (incl y') = dist y y' := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two, incl]

theorem dist_projL_le (q q' : E3) : dist (projL q) (projL q') ≤ dist q q' := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two, projL_apply]
  apply Real.sqrt_le_sqrt
  simp

theorem local_zero {Ω : Set E2} (hΩ : IsOpen Ω) {v : E2 → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ x ∈ Ω, 0 ≤ v x) {c : E2 → ℝ} {M : ℝ} (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : E2} (hp : p ∈ Ω) (hz : v p = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ Ω ∧ ∀ x ∈ Metric.ball p r, v x = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ p hp
  refine ⟨r, hr, hsub, ?_⟩
  intro x hx
  exact eq_zero_of_nonneg_of_laplacian_eq_mul Metric.isOpen_ball Metric.isPreconnected_ball
    (hv.mono hsub) (fun y hy => hv0 y (hsub hy)) (fun y hy => hcM y (hsub hy))
    (fun y hy => hlap y (hsub hy)) (Metric.mem_ball_self hr) hz x hx

theorem eq_zero_of_nonneg {Ω : Set E2} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {v : E2 → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (hv0 : ∀ x ∈ Ω, 0 ≤ v x) {c : E2 → ℝ} {M : ℝ}
    (hcM : ∀ x ∈ Ω, c x ≤ M) (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : E2} (hp : p ∈ Ω) (hz : v p = 0) : ∀ x ∈ Ω, v x = 0 := by
  exact eq_zero_of_nonneg_of_laplacian_eq_mul hΩ hΩc hv hv0 hcM hlap hp hz

end DifferentialGeometry.Analysis.Sobolev.Euclidean
