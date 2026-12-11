module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenRegularity
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.RayleighQuotient
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.RayleighStab
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.PositivePart
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroTrace.Composition
public import DifferentialGeometry.External.DeGiorgi.StrongMinimum

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean.PositiveFirstEigenfunction

open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E1" => EuclideanSpace ℝ (Fin (d + 1))

private def projL : E1 →L[ℝ] E :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj (Fin.castSucc i))

private theorem projL_apply (p : E1) (i : Fin d) : projL p i = p (Fin.castSucc i) := rfl

private theorem projL_single (i : Fin d) :
    projL (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) = EuclideanSpace.single i 1 := by
  ext j
  simp [projL_apply, Fin.castSucc_inj]

private theorem projL_single_last :
    projL (EuclideanSpace.single (Fin.last d) (1 : ℝ)) = 0 := by
  ext j
  simp [projL_apply]

private def cosFac (k : ℝ) (p : E1) : ℝ := Real.cos (k * p (Fin.last d))

private theorem hasFDerivAt_cosFac (k : ℝ) (z : E1) :
    HasFDerivAt (cosFac k)
      ((-(k * Real.sin (k * z (Fin.last d)))) •
        (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ)) z := by
  have h1 : HasFDerivAt (fun p : E1 => k * p (Fin.last d))
      (k • (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ)) z :=
    ((EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ).hasFDerivAt).const_mul k
  have h2 := (Real.hasDerivAt_cos (k * z (Fin.last d))).comp_hasFDerivAt z h1
  have h3 : (-(k * Real.sin (k * z (Fin.last d)))) •
      (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ) =
      (-Real.sin (k * z (Fin.last d))) •
        (k • (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ)) := by
    rw [smul_smul]
    congr 1
    ring
  rw [h3]
  exact h2

private def lift (v : E → ℝ) (k : ℝ) (p : E1) : ℝ :=
  v (projL p) * Real.cos (k * p (Fin.last d))

private theorem fderiv_lift_apply {v : E → ℝ} {k : ℝ} {z : E1}
    (hv : DifferentiableAt ℝ v (projL z)) (w : E1) :
    fderiv ℝ (lift v k) z w =
      v (projL z) * (-(k * Real.sin (k * z (Fin.last d))) * w (Fin.last d)) +
        Real.cos (k * z (Fin.last d)) * fderiv ℝ v (projL z) (projL w) := by
  have h1 : HasFDerivAt (fun p : E1 => v (projL p))
      ((fderiv ℝ v (projL z)).comp projL) z :=
    hv.hasFDerivAt.comp z projL.hasFDerivAt
  have h3 := h1.mul (hasFDerivAt_cosFac k z)
  have h5 : fderiv ℝ (lift v k) z =
      v (projL z) • (-(k * Real.sin (k * z (Fin.last d)))) •
          (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ) +
        cosFac k z • (fderiv ℝ v (projL z)).comp projL := h3.fderiv
  rw [h5]
  simp [cosFac, mul_comm, add_comm]

private theorem hasFDerivAt_fderiv_lift_apply {Ω : Set E} (hΩ : IsOpen Ω) {v : E → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (k : ℝ) {x : E1} (hx : projL x ∈ Ω) (w : E1) :
    HasFDerivAt (fun z : E1 => fderiv ℝ (lift v k) z w)
      (v (projL x) • (-(k * (Real.cos (k * x (Fin.last d)) * k)) * w (Fin.last d)) •
          (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ) +
        (-(k * Real.sin (k * x (Fin.last d))) * w (Fin.last d)) •
          (fderiv ℝ v (projL x)).comp projL +
        (fderiv ℝ v (projL x) (projL w)) •
          ((-Real.sin (k * x (Fin.last d))) •
            k • (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ)) +
        Real.cos (k * x (Fin.last d)) •
          ((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)).comp projL) x := by
  have hvx : ContDiffAt ℝ 2 v (projL x) := hv.contDiffAt (hΩ.mem_nhds hx)
  have hdv : DifferentiableAt ℝ v (projL x) := hvx.differentiableAt (by norm_num)
  have hddv : DifferentiableAt ℝ (fderiv ℝ v) (projL x) :=
    (hvx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hN : IsOpen (projL ⁻¹' Ω) := hΩ.preimage projL.continuous
  have hev : (fun z : E1 => fderiv ℝ (lift v k) z w) =ᶠ[𝓝 x] fun z : E1 =>
      v (projL z) * (-(k * Real.sin (k * z (Fin.last d))) * w (Fin.last d)) +
        Real.cos (k * z (Fin.last d)) * fderiv ℝ v (projL z) (projL w) := by
    filter_upwards [hN.mem_nhds hx] with z hz
    exact fderiv_lift_apply ((hv.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)) w
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let L₂ : E1 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last d)
  have h1 : HasFDerivAt (fun p : E1 => k * p (Fin.last d)) (k • L₂) x := L₂.hasFDerivAt.const_mul k
  have hs : HasFDerivAt (fun p : E1 => Real.sin (k * p (Fin.last d)))
      (Real.cos (k * x (Fin.last d)) • (k • L₂)) x := h1.sin
  have hc : HasFDerivAt (fun p : E1 => Real.cos (k * p (Fin.last d)))
      ((-Real.sin (k * x (Fin.last d))) • (k • L₂)) x := h1.cos
  have hA : HasFDerivAt (fun p : E1 => v (projL p))
      ((fderiv ℝ v (projL x)).comp projL) x := hdv.hasFDerivAt.comp x projL.hasFDerivAt
  have hT := (hs.const_mul k).neg.mul_const (w (Fin.last d))
  have hS0 : HasFDerivAt (fun y : E => fderiv ℝ v y (projL w))
      ((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)) (projL x) := by
    have := hddv.hasFDerivAt.clm_apply (hasFDerivAt_const (projL w) (projL x))
    simpa using this
  have hS : HasFDerivAt (fun p : E1 => fderiv ℝ v (projL p) (projL w))
      (((fderiv ℝ (fderiv ℝ v) (projL x)).flip (projL w)).comp projL) x :=
    hS0.comp x projL.hasFDerivAt
  have h := (hA.mul hT).add (hc.mul hS)
  refine h.congr_fderiv ?_
  ext u
  simp [L₂]
  ring

private theorem fderiv_apply_const {v : E → ℝ} {y : E}
    (hddv : DifferentiableAt ℝ (fderiv ℝ v) y) (c h : E) :
    fderiv ℝ (fun z => fderiv ℝ v z c) y h = fderiv ℝ (fderiv ℝ v) y h c := by
  have h1 := hddv.hasFDerivAt.clm_apply (hasFDerivAt_const c y)
  have h3 : fderiv ℝ (fun z => fderiv ℝ v z c) y = (fderiv ℝ (fderiv ℝ v) y).flip c := by
    simpa using h1.fderiv
  rw [h3]
  rfl

private theorem laplacian_lift {Ω : Set E} (hΩ : IsOpen Ω) {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (k : ℝ) {x : E1} (hx : projL x ∈ Ω) :
    Laplacian.laplacian (lift v k) x =
      (Laplacian.laplacian v (projL x) - k ^ 2 * v (projL x)) *
        Real.cos (k * x (Fin.last d)) := by
  have hvx : ContDiffAt ℝ 2 v (projL x) := hv.contDiffAt (hΩ.mem_nhds hx)
  have hlift : ContDiffAt ℝ 2 (lift v k) x := by
    have h1 : ContDiffAt ℝ 2 (fun p : E1 => v (projL p)) x :=
      hvx.comp x projL.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p : E1 => Real.cos (k * p (Fin.last d))) x :=
      Real.contDiff_cos.contDiffAt.comp x
        ((contDiff_const.mul (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ).contDiff).contDiffAt)
    exact h1.mul h2
  have hddv : DifferentiableAt ℝ (fderiv ℝ v) (projL x) :=
    (hvx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hterm (i : Fin d) :
      fderiv ℝ (fun z => fderiv ℝ (lift v k) z
        (EuclideanSpace.single (Fin.castSucc i) 1)) x
          (EuclideanSpace.single (Fin.castSucc i) 1) =
        Real.cos (k * x (Fin.last d)) *
          fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single i 1)) (projL x)
            (EuclideanSpace.single i 1) := by
    rw [(hasFDerivAt_fderiv_lift_apply hΩ hv k hx
      (EuclideanSpace.single (Fin.castSucc i) 1)).fderiv]
    simp only [ne_eq, Fin.castSucc_ne_last, not_false_eq_true, PiLp.single_eq_of_ne',
      mul_zero, zero_smul, smul_zero, add_zero, neg_smul, smul_neg, zero_add, add_apply,
      neg_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, neg_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, projL_single]
    rw [fderiv_apply_const hddv]
  have hlast :
      fderiv ℝ (fun z => fderiv ℝ (lift v k) z (EuclideanSpace.single (Fin.last d) 1)) x
          (EuclideanSpace.single (Fin.last d) 1) =
        -k ^ 2 * Real.cos (k * x (Fin.last d)) * v (projL x) := by
    rw [(hasFDerivAt_fderiv_lift_apply hΩ hv k hx
      (EuclideanSpace.single (Fin.last d) 1)).fderiv]
    simp [projL_single_last]
    ring_nf
  rw [laplacian_eq_sum_euclidean_fderiv hlift, Fin.sum_univ_castSucc]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), hlast]
  rw [← Finset.mul_sum, ← laplacian_eq_sum_euclidean_fderiv hvx]
  ring

private def incl (y : E) : E1 := WithLp.toLp 2 (Fin.snoc y 0)

private theorem projL_incl (y : E) : projL (incl y) = y := by
  ext i
  simp [projL_apply, incl, Fin.snoc_castSucc]

private theorem incl_apply_last (y : E) : incl y (Fin.last d) = 0 := by
  simp [incl, Fin.snoc_last]

private theorem dist_incl (y y' : E) : dist (incl y) (incl y') = dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp [incl, Fin.snoc_castSucc, Fin.snoc_last]

private theorem dist_projL_le (q q' : E1) : dist (projL q) (projL q') ≤ dist q q' := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp [projL_apply]
  nlinarith [sq_nonneg ((q - q').ofLp (Fin.last d))]

private theorem contDiffOn_lift {Ω : Set E} {v : E → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (k : ℝ) :
    ContDiffOn ℝ 2 (lift (d := d) v k) ((projL (d := d)) ⁻¹' Ω) := by
  have h1 : ContDiffOn ℝ 2 (fun p : E1 => v (projL p)) ((projL (d := d)) ⁻¹' Ω) :=
    hv.comp projL.contDiff.contDiffOn (fun q hq => hq)
  have h2 : ContDiffOn ℝ 2 (fun p : E1 => Real.cos (k * p (Fin.last d)))
      ((projL (d := d)) ⁻¹' Ω) :=
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (Fin.last d) : E1 →L[ℝ] ℝ).contDiff)).contDiffOn
  exact h1.mul h2

local notation "E2" => EuclideanSpace ℝ (Fin (d + 2))

private def proj2 : E2 →L[ℝ] E :=
  (projL (d := d)).comp (projL (d := d + 1))

private def lift2 (v : E → ℝ) (k : ℝ) (p : E2) : ℝ :=
  lift (d := d + 1) (lift (d := d) v k) k p

private theorem laplacian_lift2 {Ω : Set E} (hΩ : IsOpen Ω) {v : E → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (k : ℝ) {x : E2} (hx : proj2 x ∈ Ω) :
    Laplacian.laplacian (lift2 v k) x =
      (Laplacian.laplacian v (proj2 x) - 2 * k ^ 2 * v (proj2 x)) *
        (Real.cos (k * (projL (d := d + 1) x) (Fin.last d)) *
          Real.cos (k * x (Fin.last (d + 1)))) := by
  have hw : ContDiffOn ℝ 2 (lift (d := d) v k) ((projL (d := d)) ⁻¹' Ω) :=
    contDiffOn_lift hv k
  have hΩw : IsOpen ((projL (d := d)) ⁻¹' Ω) := hΩ.preimage (projL (d := d)).continuous
  have hxw : projL (d := d + 1) x ∈ (projL (d := d)) ⁻¹' Ω := hx
  have hout := laplacian_lift (d := d + 1) hΩw hw k hxw
  have hin := laplacian_lift (d := d) hΩ hv k hx
  have hin' : Laplacian.laplacian (lift (d := d) v k) (projL (d := d + 1) x) =
      (Laplacian.laplacian v (projL (d := d) (projL (d := d + 1) x)) -
        k ^ 2 * v (projL (d := d) (projL (d := d + 1) x))) *
        Real.cos (k * (projL (d := d + 1) x) (Fin.last d)) := hin
  change Laplacian.laplacian (lift (d := d + 1) (lift (d := d) v k) k) x = _
  rw [hout, hin']
  simp [lift, proj2]
  ring

private def incl2 (y : E) : E2 := incl (d := d + 1) (incl (d := d) y)

private theorem proj2_incl2 (y : E) : proj2 (incl2 y) = y := by
  simp [proj2, incl2, projL_incl]

private theorem incl2_apply_last (y : E) : incl2 y (Fin.last (d + 1)) = 0 := by
  simp [incl2, incl_apply_last]

private theorem incl2_apply_last_inner (y : E) :
    incl2 y (Fin.castSucc (Fin.last d)) = 0 := by
  simp [incl2, incl, Fin.snoc_castSucc]

private theorem lift_incl (v : E → ℝ) (k : ℝ) (x : E) :
    lift (d := d) v k (incl (d := d) x) = v x := by
  simp [lift, projL_incl, incl_apply_last]

private theorem lift2_incl2 (v : E → ℝ) (k : ℝ) (x : E) : lift2 v k (incl2 x) = v x := by
  calc
    lift2 v k (incl2 x) =
        lift (d := d + 1) (lift (d := d) v k) k
          (incl (d := d + 1) (incl (d := d) x)) := rfl
    _ = lift (d := d) v k (incl (d := d) x) := lift_incl _ _ _
    _ = v x := lift_incl _ _ _

private theorem dist_incl2 (y y' : E) : dist (incl2 y) (incl2 y') = dist y y' := by
  have h1 := dist_incl (d := d + 1) (incl (d := d) y) (incl (d := d) y')
  have h2 := dist_incl (d := d) y y'
  simpa [incl2] using h1.trans h2

private theorem dist_proj2_le (q q' : E2) : dist (proj2 q) (proj2 q') ≤ dist q q' := by
  have h1 := dist_projL_le (d := d) (projL (d := d + 1) q) (projL (d := d + 1) q')
  have h2 := dist_projL_le (d := d + 1) q q'
  simpa [proj2] using h1.trans h2

private theorem local_zero [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω) {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ x ∈ Ω, 0 ≤ v x) {c : E → ℝ} {M : ℝ} (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : E} (hp : p ∈ Ω) (hz : v p = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ Ω ∧ ∀ x ∈ Metric.ball p r, v x = 0 := by
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp hΩ p hp
  set k : ℝ := Real.sqrt (max M 0 + 1) with hk
  have hk2 : k ^ 2 = max M 0 + 1 := Real.sq_sqrt (by positivity)
  have hkpos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hkM : M ≤ k ^ 2 := by rw [hk2]; linarith [le_max_left M 0]
  set R : ℝ := min (r₀ / 2) (Real.pi / (2 * k)) with hR
  have hRpos : 0 < R := lt_min (half_pos hr₀) (by positivity)
  have hRr : R < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hkR : k * R ≤ Real.pi / 2 := by
    calc k * R ≤ k * (Real.pi / (2 * k)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hkpos.le
      _ = Real.pi / 2 := by field_simp
  let c₁ : E2 := incl2 p
  let N : Set E2 := (projL (d := d + 1)) ⁻¹' ((projL (d := d)) ⁻¹' Ω)
  have hN : IsOpen N :=
    (hΩ.preimage (projL (d := d)).continuous).preimage (projL (d := d + 1)).continuous
  have hball : Metric.closedBall c₁ R ⊆ N := by
    intro q hq
    have h1 := dist_proj2_le q c₁
    rw [proj2_incl2] at h1
    have h2 : dist (proj2 q) p ≤ R := h1.trans (Metric.mem_closedBall.mp hq)
    change proj2 q ∈ Ω
    exact hsub (Metric.mem_ball.mpr (h2.trans_lt hRr))
  have hcosOuter : ∀ q ∈ Metric.closedBall c₁ R, 0 ≤ Real.cos (k * q (Fin.last (d + 1))) := by
    intro q hq
    have h1 : |q (Fin.last (d + 1))| ≤ R := by
      have h2 := PiLp.norm_apply_le (q - c₁) (Fin.last (d + 1))
      have h3 : ‖q - c₁‖ ≤ R := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hq
      have h4 : (q - c₁) (Fin.last (d + 1)) = q (Fin.last (d + 1)) := by
        simp [c₁, incl2_apply_last]
      rw [h4, Real.norm_eq_abs] at h2
      exact h2.trans h3
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [abs_le.mp h1, Real.pi_pos]
    · nlinarith [abs_le.mp h1, Real.pi_pos]
  have hcosInner : ∀ q ∈ Metric.closedBall c₁ R,
      0 ≤ Real.cos (k * (projL (d := d + 1) q) (Fin.last d)) := by
    intro q hq
    have h1 : |q (Fin.castSucc (Fin.last d))| ≤ R := by
      have h2 := PiLp.norm_apply_le (q - c₁) (Fin.castSucc (Fin.last d))
      have h3 : ‖q - c₁‖ ≤ R := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hq
      have h4 : (q - c₁) (Fin.castSucc (Fin.last d)) =
          q (Fin.castSucc (Fin.last d)) := by
        simp [c₁, incl2_apply_last_inner]
      rw [h4, Real.norm_eq_abs] at h2
      exact h2.trans h3
    have h5 : (projL (d := d + 1) q) (Fin.last d) = q (Fin.castSucc (Fin.last d)) :=
      projL_apply q (Fin.last d)
    rw [h5]
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [abs_le.mp h1, Real.pi_pos]
    · nlinarith [abs_le.mp h1, Real.pi_pos]
  have hGsm : ContDiffOn ℝ 2 (lift2 v k) N := by
    have hInner : ContDiffOn ℝ 2 (lift (d := d) v k) ((projL (d := d)) ⁻¹' Ω) :=
      contDiffOn_lift hv k
    have hOuter := contDiffOn_lift hInner k
    change ContDiffOn ℝ 2 (lift (d := d + 1) (lift (d := d) v k) k) N
    exact hOuter
  have hdiv : ∀ x ∈ Metric.ball c₁ R,
      (∑ i : Fin (d + 2), fderiv ℝ (fun y => DeGiorgi.matMulE
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
          (DeGiorgi.smoothGradField (lift2 v k) y) i) x
        (EuclideanSpace.single i 1)) ≤ 0 := by
    intro x hx
    have hxN : x ∈ N := hball (Metric.ball_subset_closedBall hx)
    have hxΩ : proj2 x ∈ Ω := hxN
    have hat : ContDiffAt ℝ 2 (lift2 v k) x := hGsm.contDiffAt (hN.mem_nhds hxN)
    have hlapx := laplacian_eq_sum_euclidean_fderiv hat
    have hsum : (∑ i : Fin (d + 2), fderiv ℝ (fun y => DeGiorgi.matMulE
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
          (DeGiorgi.smoothGradField (lift2 v k) y) i) x
        (EuclideanSpace.single i 1)) = Laplacian.laplacian (lift2 v k) x := by
      rw [hlapx]
      apply Finset.sum_congr rfl
      intro i _
      simp [DeGiorgi.matMulE_one, DeGiorgi.smoothGradField]
    rw [hsum, laplacian_lift2 hΩ hv k hxΩ, hlap _ hxΩ]
    have hc' : c (proj2 x) - 2 * k ^ 2 ≤ 0 := by
      nlinarith [hcM _ hxΩ, sq_nonneg k]
    have hcos := mul_nonneg (hcosInner x (Metric.ball_subset_closedBall hx))
      (hcosOuter x (Metric.ball_subset_closedBall hx))
    have h1 : (c (proj2 x) * v (proj2 x) - 2 * k ^ 2 * v (proj2 x)) =
        (c (proj2 x) - 2 * k ^ 2) * v (proj2 x) := by ring
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc' (hv0 _ hxΩ)) hcos
  have hsuper : DeGiorgi.IsSupersolution
      (DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₁ R)) (lift2 v k) :=
    DeGiorgi.isSupersolution_on_ball_of_divergence_nonpos hN hball
      (DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₁ R)) (fun _ => 1)
      (fun i j => contDiffOn_const) (fun x _ => rfl) hGsm hdiv
  have hGnonneg : ∀ q ∈ Metric.ball c₁ R, 0 ≤ lift2 v k q := by
    intro q hq
    exact mul_nonneg (mul_nonneg (hv0 _ (hball (Metric.ball_subset_closedBall hq)))
      (hcosInner q (Metric.ball_subset_closedBall hq)))
      (hcosOuter q (Metric.ball_subset_closedBall hq))
  have hGcont : ContinuousOn (lift2 v k) (Metric.ball c₁ R) :=
    (hGsm.continuousOn).mono ((Metric.ball_subset_closedBall).trans hball)
  have hG0 : lift2 v k c₁ = 0 := by
    change lift2 v k (incl2 p) = 0
    rw [lift2_incl2, hz]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd3 : (2 : ℝ) < (d + 2 : ℕ) := by
    exact_mod_cast (by omega : 2 < d + 2)
  have hquarter := DeGiorgi.IsSupersolution.eq_zero_on_quarter_ball (d := d + 2) hd3 hRpos
    ⟨DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₁ R), rfl⟩ hGcont hGnonneg hsuper
    (Metric.mem_ball_self (by positivity)) hG0
  refine ⟨R / 4, by positivity, ?_, ?_⟩
  · intro x hx
    apply hsub
    rw [Metric.mem_ball] at hx ⊢
    nlinarith [hRr, hRpos]
  · intro x hx
    have hmem : incl2 x ∈ Metric.ball c₁ (R / 4) := by
      rw [Metric.mem_ball, dist_incl2]
      exact Metric.mem_ball.mp hx
    have h := hquarter hmem
    rwa [lift2_incl2] at h

private theorem eq_zero_of_nonneg_of_laplacian_eq_mul [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ x ∈ Ω, 0 ≤ v x) {c : E → ℝ} {M : ℝ} (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : E} (hp : p ∈ Ω) (hz : v p = 0) : ∀ x ∈ Ω, v x = 0 := by
  let O : Set E := {x | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
    ∀ y ∈ Metric.ball x r, v y = 0}
  have hO : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨r, hr, hsub, hzero⟩
    refine ⟨Metric.ball x r, fun y hy => ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    refine ⟨r - dist y x, by linarith [Metric.mem_ball.mp hy], ?_, ?_⟩
    · intro z hz'
      apply hsub
      rw [Metric.mem_ball] at hz' ⊢
      linarith [dist_triangle z y x]
    · intro z hz'
      apply hzero
      rw [Metric.mem_ball] at hz' ⊢
      linarith [dist_triangle z y x]
  have hP : IsOpen (Ω ∩ v ⁻¹' {y | y ≠ 0}) :=
    hv.continuousOn.isOpen_inter_preimage hΩ isOpen_ne
  have hOz : ∀ y ∈ O, v y = 0 := by
    rintro y ⟨r, hr, _, hzero⟩
    exact hzero y (Metric.mem_ball_self hr)
  have hpO : p ∈ O := local_zero hΩ hv hv0 hcM hlap hp hz
  have hdisj : Disjoint O (Ω ∩ v ⁻¹' {y | y ≠ 0}) := by
    rw [Set.disjoint_left]
    intro x hxO hxP
    exact hxP.2 (hOz x hxO)
  have hsub : Ω ⊆ O := by
    refine IsPreconnected.subset_left_of_subset_union hO hP hdisj ?_ ⟨p, hp, hpO⟩ hΩc
    intro x hx
    by_cases hvx : v x = 0
    · exact Or.inl (local_zero hΩ hv hv0 hcM hlap hx hvx)
    · exact Or.inr ⟨hx, hvx⟩
  exact fun x hx => hOz x (hsub hx)

private theorem exists_positive_first_eigenfunction_core [NeZero d]
    {Ω U : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ρ W : E → ℝ}
    (hρm : Measurable ρ) (hWm : Measurable W)
    (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hρpos : ∀ x ∈ closure Ω, 0 < ρ x)
    (hstab : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      0 ≤ (∫ x in Ω, ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) +
        ∫ x in Ω, W x * φ x ^ 2) :
    ∃ (u : E → ℝ) (μ : ℝ), DeGiorgi.MemW01p 2 u Ω ∧ ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧
      (∀ x ∈ Ω, 0 < u x) ∧ 0 ≤ μ ∧ (∫ x in Ω, ρ x * u x ^ 2) = 1 ∧
      (∀ x ∈ Ω, -Laplacian.laplacian u x + W x * u x = μ * ρ x * u x) ∧
      ∀ v : E → ℝ, DeGiorgi.MemW01p 2 v Ω → ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        μ * (∫ x in Ω, ρ x * v x ^ 2) ≤
          (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * v x ^ 2 := by
  classical
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hρc : ContinuousOn ρ (closure Ω) := hρs.continuousOn.mono hΩU
  have hWc : ContinuousOn W (closure Ω) := hWs.continuousOn.mono hΩU
  obtain ⟨B₁, hB₁⟩ := hcpt.exists_bound_of_continuousOn hρc
  obtain ⟨B₂, hB₂⟩ := hcpt.exists_bound_of_continuousOn hWc
  obtain ⟨x₁, hx₁, hx₁min⟩ := hcpt.exists_isMinOn (hne.mono subset_closure) hρc
  have hc₀ : 0 < ρ x₁ := hρpos x₁ hx₁
  set B : ℝ := max B₁ B₂ with hB
  have hρ0 : ∀ x ∈ Ω, ρ x₁ ≤ ρ x := fun x hx => hx₁min (subset_closure hx)
  have hρB : ∀ x ∈ Ω, ρ x ≤ B := fun x hx => by
    have h := hB₁ x (subset_closure hx)
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self (ρ x)).trans h).trans (le_max_left _ _)
  have hWB : ∀ x ∈ Ω, |W x| ≤ B := fun x hx => by
    have h := hB₂ x (subset_closure hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  have hB0 : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hne
    exact (abs_nonneg _).trans (hWB x hx)
  have hρabs : ∀ x ∈ Ω, |ρ x| ≤ B := fun x hx => by
    rw [abs_of_nonneg (hc₀.le.trans (hρ0 x hx))]
    exact hρB x hx
  obtain ⟨u, hu0, hu, hN, hmin⟩ := exists_rayleigh_minimizer hΩ hΩb hne hρm hWm hc₀ hρ0 hρB hWB
  set μ : ℝ := (∫ x in Ω, ‖hu.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * u x ^ 2 with hμ
  have hμ0 : 0 ≤ μ := nonneg_h01_of_smooth_stab hΩ hWm hB0 hWB hstab hu0 hu
  obtain ⟨hab0, hab, habE⟩ := exists_abs_memW01p hΩ hΩb hu0 hu
  have hNab : (∫ x in Ω, ρ x * |u x| ^ 2) = 1 := by simpa only [sq_abs] using hN
  have hQab : (∫ x in Ω, ‖hab.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * |u x| ^ 2 = μ := by
    simp only [sq_abs, habE, hμ]
  have hweak : ∀ φ : E → ℝ, DeGiorgi.MemW01p 2 φ Ω → ∀ hφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪hab.weakGrad x, hφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, ((μ * ρ x - W x) * |u x|) * φ x := fun φ hφ0 hφ =>
    weak_euler_lagrange hΩ hρm hWm hρabs hWB hab0 hab hNab hQab hmin hφ0 hφ
  set ψ : E → ℝ := fun x => μ * ρ x - W x with hψdef
  have hψs : ContDiffOn ℝ (⊤ : ℕ∞) ψ U := (contDiffOn_const.mul hρs).sub hWs
  have hψm : Measurable ψ := (hρm.const_mul μ).sub hWm
  have hall := DeGiorgi.memWkp_all hΩ hU hΩU hψs hab hweak
  obtain ⟨ũ, hũ, huũ⟩ := DeGiorgi.exists_contDiffOn_rep hΩ hall
  have hψB : ∀ x ∈ Ω, |ψ x| ≤ |μ| * B + B := fun x hx => by
    have h1 : |μ * ρ x| ≤ |μ| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hρabs x hx) (abs_nonneg _)
    have h2 := hWB x hx
    calc |ψ x| = |μ * ρ x - W x| := rfl
      _ ≤ |μ * ρ x| + |W x| := abs_sub _ _
      _ ≤ |μ| * B + B := add_le_add h1 h2
  have hΔ := DeGiorgi.classical_equation hΩ hψm
    (hψs.continuousOn.mono (subset_closure.trans hΩU)) hψB hab hũ huũ.symm hweak
  have hae : ũ =ᵐ[volume.restrict Ω] fun x => |ũ x| := by
    filter_upwards [huũ] with x hx
    rw [← hx, abs_abs]
  have hũnn : ∀ x ∈ Ω, 0 ≤ ũ x := fun x hx => by
    have h := Measure.eqOn_open_of_ae_eq hae hΩ hũ.continuousOn
      (hũ.continuousOn.abs) hx
    rw [h]
    exact abs_nonneg _
  have hNũ : (∫ x in Ω, ρ x * ũ x ^ 2) = 1 := by
    rw [← hNab]
    apply integral_congr_ae
    filter_upwards [huũ] with x hx
    rw [← hx]
  have hũ2 : ContDiffOn ℝ 2 ũ Ω := hũ.of_le (by norm_cast)
  have hpos : ∀ x ∈ Ω, 0 < ũ x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, hp0⟩ := hcon
    have hz : ũ p = 0 := le_antisymm hp0 (hũnn p hp)
    have hall0 := eq_zero_of_nonneg_of_laplacian_eq_mul hΩ hΩc hũ2 hũnn
      (c := fun x => W x - μ * ρ x) (M := B + |μ| * B) (fun x hx => by
        have h1 : -(μ * ρ x) ≤ |μ| * B := by
          have := hψB x hx
          calc -(μ * ρ x) ≤ |μ * ρ x| := neg_le_abs _
            _ = |μ| * |ρ x| := abs_mul _ _
            _ ≤ |μ| * B := mul_le_mul_of_nonneg_left (hρabs x hx) (abs_nonneg _)
        have h2 := (le_abs_self (W x)).trans (hWB x hx)
        linarith)
      (fun x hx => by rw [hΔ x hx]; simp only [hψdef]; ring) hp hz
    have h1 : (∫ x in Ω, ρ x * ũ x ^ 2) = 0 := by
      rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ => (0 : ℝ))
        (fun x hx => by simp [hall0 x hx])]
      simp
    rw [h1] at hNũ
    exact zero_ne_one hNũ
  refine ⟨ũ, μ, hab0.congr huũ, hũ, hpos, hμ0, hNũ, ?_, hmin⟩
  intro x hx
  rw [hΔ x hx]
  simp only [hψdef]
  ring

theorem exists_positive_first_eigenfunction [NeZero d]
    {Ω U : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ρ W : E → ℝ}
    (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hWs : ContDiffOn ℝ (⊤ : ℕ∞) W U)
    (hρpos : ∀ x ∈ closure Ω, 0 < ρ x)
    (hstab : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      0 ≤ (∫ x in Ω, ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) +
        ∫ x in Ω, W x * φ x ^ 2) :
    ∃ (u : E → ℝ) (μ : ℝ), DeGiorgi.MemW01p 2 u Ω ∧ ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧
      (∀ x ∈ Ω, 0 < u x) ∧ 0 ≤ μ ∧ (∫ x in Ω, ρ x * u x ^ 2) = 1 ∧
      (∀ x ∈ Ω, -Laplacian.laplacian u x + W x * u x = μ * ρ x * u x) ∧
      ∀ v : E → ℝ, DeGiorgi.MemW01p 2 v Ω → ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        μ * (∫ x in Ω, ρ x * v x ^ 2) ≤
          (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * v x ^ 2 := by
  classical
  have hΩU' : Ω ⊆ U := subset_closure.trans hΩU
  let ρ' : E → ℝ := U.piecewise ρ (fun _ => 0)
  let W' : E → ℝ := U.piecewise W (fun _ => 0)
  have hρ'm : Measurable ρ' :=
    hρs.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hW'm : Measurable W' :=
    hWs.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hρ'e : ∀ x ∈ U, ρ' x = ρ x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hW'e : ∀ x ∈ U, W' x = W x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hρ's : ContDiffOn ℝ (⊤ : ℕ∞) ρ' U := hρs.congr hρ'e
  have hW's : ContDiffOn ℝ (⊤ : ℕ∞) W' U := hWs.congr hW'e
  have hint : ∀ f : E → ℝ, (∫ x in Ω, W' x * f x) = ∫ x in Ω, W x * f x := fun f =>
    setIntegral_congr_fun hΩ.measurableSet (fun x hx => by rw [hW'e x (hΩU' hx)])
  have hinr : ∀ f : E → ℝ, (∫ x in Ω, ρ' x * f x) = ∫ x in Ω, ρ x * f x := fun f =>
    setIntegral_congr_fun hΩ.measurableSet (fun x hx => by rw [hρ'e x (hΩU' hx)])
  obtain ⟨u, μ, hu0, hu, hpos, hμ, hN, hEq, hmin⟩ :=
    exists_positive_first_eigenfunction_core hΩ hΩb hΩc hne hU hΩU hρ'm hW'm hρ's hW's
      (fun x hx => by rw [hρ'e x (hΩU hx)]; exact hρpos x hx)
      (fun φ h1 h2 h3 => by
        have := hstab φ h1 h2 h3
        rwa [← hint] at this)
  refine ⟨u, μ, hu0, hu, hpos, hμ, by rw [← hinr]; exact hN, fun x hx => ?_, fun v hv0 hv => ?_⟩
  · have := hEq x hx
    rwa [hW'e x (hΩU' hx), hρ'e x (hΩU' hx)] at this
  · have := hmin v hv0 hv
    rwa [hinr, hint] at this

end DifferentialGeometry.Analysis.Elliptic.Euclidean.PositiveFirstEigenfunction
