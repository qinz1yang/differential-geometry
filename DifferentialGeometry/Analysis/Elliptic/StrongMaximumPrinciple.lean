module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.LaplaceCoefficient
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Supersolution
public import DifferentialGeometry.External.DeGiorgi.StrongMinimum

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter InnerProductSpace
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis

private def firstCoord (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d =>
      EuclideanSpace.proj (Fin.castSucc (Fin.castSucc i)))

private def lastCoord (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.castSucc (Fin.last d))

private def embed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  (EuclideanSpace.equiv (Fin (d + 2)) ℝ).symm
    (fun i => if h : i.val < d then x ⟨i.val, h⟩ else 0)

private theorem firstCoord_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 2)))
    (i : Fin d) : firstCoord d y i = y (Fin.castSucc (Fin.castSucc i)) := by
  simp [firstCoord]

private theorem lastCoord_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 2))) :
    lastCoord d y = y (Fin.castSucc (Fin.last d)) := by
  simp [lastCoord]

private theorem embed_apply_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    embed d x (Fin.castSucc (Fin.castSucc i)) = x i := by
  simp [embed]

private theorem embed_apply_cos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    embed d x (Fin.castSucc (Fin.last d)) = 0 := by
  simp [embed]

private theorem embed_apply_dummy (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    embed d x (Fin.last (d + 1)) = 0 := by
  simp [embed]

private theorem firstCoord_embed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    firstCoord d (embed d x) = x := by
  ext i
  rw [firstCoord_apply, embed_apply_coord]

private theorem lastCoord_embed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord d (embed d x) = 0 := by
  rw [lastCoord_apply, embed_apply_cos]


private theorem firstCoord_single_coord (d : ℕ) (i : Fin d) :
    firstCoord d (EuclideanSpace.single (Fin.castSucc (Fin.castSucc i)) 1) =
      EuclideanSpace.single i 1 := by
  ext j
  simp [firstCoord]

private theorem firstCoord_single_cos (d : ℕ) :
    firstCoord d (EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1) = 0 := by
  ext j
  simp [firstCoord]

private theorem firstCoord_single_dummy (d : ℕ) :
    firstCoord d (EuclideanSpace.single (Fin.last (d + 1)) 1) = 0 := by
  ext j
  simp [firstCoord]

private theorem lastCoord_single_coord (d : ℕ) (i : Fin d) :
    lastCoord d (EuclideanSpace.single (Fin.castSucc (Fin.castSucc i)) 1) = 0 := by
  rw [lastCoord_apply]
  simp

private theorem lastCoord_single_cos (d : ℕ) :
    lastCoord d (EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1) = 1 := by
  rw [lastCoord_apply]
  simp

private theorem lastCoord_single_dummy (d : ℕ) :
    lastCoord d (EuclideanSpace.single (Fin.last (d + 1)) 1) = 0 := by
  rw [lastCoord_apply]
  simp


private theorem fderiv_firstCoord_comp
    {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : ContDiffAt ℝ 2 v (firstCoord d y)) :
    fderiv ℝ (fun z => v (firstCoord d z)) y =
      (fderiv ℝ v (firstCoord d y)).comp (firstCoord d) := by
  have h := (hv.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (firstCoord d).hasFDerivAt
  simpa only [Function.comp_def] using h.fderiv

private theorem second_fderiv_firstCoord_coord
    {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : ContDiffAt ℝ 2 v (firstCoord d y)) (i : Fin d) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single (Fin.castSucc (Fin.castSucc i)) 1)) y
      (EuclideanSpace.single (Fin.castSucc (Fin.castSucc i)) 1) =
    fderiv ℝ (fderiv ℝ v) (firstCoord d y)
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 v (firstCoord d z) :=
    (firstCoord d).continuous.continuousAt.preimage_mem_nhds (hv.eventually (by norm_num))
  have hnear : (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single (Fin.castSucc (Fin.castSucc i)) 1)) =ᶠ[𝓝 y]
      fun z => fderiv ℝ v (firstCoord d z) (EuclideanSpace.single i 1) := by
    filter_upwards [hev] with z hz
    rw [fderiv_firstCoord_comp hz]
    simp only [ContinuousLinearMap.comp_apply, firstCoord_single_coord]
  rw [hnear.fderiv_eq]
  have hdd : DifferentiableAt ℝ (fderiv ℝ v) (firstCoord d y) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun z => fderiv ℝ v (firstCoord d z))
      ((fderiv ℝ (fderiv ℝ v) (firstCoord d y)).comp (firstCoord d)) y :=
    hdd.hasFDerivAt.comp y (firstCoord d).hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) y)
  rw [h2.fderiv]
  simp [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    firstCoord_single_coord]

private theorem second_fderiv_firstCoord_eq_zero
    {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : ContDiffAt ℝ 2 v (firstCoord d y)) {j : Fin (d + 2)}
    (hj : firstCoord d (EuclideanSpace.single j 1) = 0) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single j 1)) y (EuclideanSpace.single j 1) = 0 := by
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 v (firstCoord d z) :=
    (firstCoord d).continuous.continuousAt.preimage_mem_nhds (hv.eventually (by norm_num))
  have hnear : (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single j 1)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hev] with z hz
    rw [fderiv_firstCoord_comp hz]
    simp [hj]
  rw [hnear.fderiv_eq]
  simp

private theorem fderiv_apply_const
    {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hddv : DifferentiableAt ℝ (fderiv ℝ v) y)
    (c h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => fderiv ℝ v z c) y h =
      fderiv ℝ (fderiv ℝ v) y h c := by
  have h1 := hddv.hasFDerivAt.clm_apply (hasFDerivAt_const c y)
  have h3 : fderiv ℝ (fun z => fderiv ℝ v z c) y =
      (fderiv ℝ (fderiv ℝ v) y).flip c := by
    simpa using h1.fderiv
  rw [h3]
  rfl

private theorem laplacian_firstCoord_comp
    {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : ContDiffAt ℝ 2 v (firstCoord d y)) :
    Laplacian.laplacian (fun z => v (firstCoord d z)) y =
      Laplacian.laplacian v (firstCoord d y) := by
  have hf : ContDiffAt ℝ 2 (fun z => v (firstCoord d z)) y :=
    hv.comp y (firstCoord d).contDiff.contDiffAt
  rw [laplacian_eq_sum_euclidean_fderiv hf,
    laplacian_eq_sum_euclidean_fderiv hv]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcos : fderiv ℝ (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1)) y
      (EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1) = 0 :=
    second_fderiv_firstCoord_eq_zero hv (firstCoord_single_cos d)
  have hdummy : fderiv ℝ (fun z => fderiv ℝ (fun w => v (firstCoord d w)) z
      (EuclideanSpace.single (Fin.last (d + 1)) 1)) y
      (EuclideanSpace.single (Fin.last (d + 1)) 1) = 0 :=
    second_fderiv_firstCoord_eq_zero hv (firstCoord_single_dummy d)
  simp only [hcos, hdummy, add_zero]
  have hddv : DifferentiableAt ℝ (fderiv ℝ v) (firstCoord d y) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_apply_const hddv]
  exact second_fderiv_firstCoord_coord hv i


private theorem hasFDerivAt_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    HasFDerivAt (fun z => Real.cos (k * lastCoord d z))
      ((-(k * Real.sin (k * lastCoord d y))) • (lastCoord d)) y := by
  have h1 : HasFDerivAt (fun z => k * lastCoord d z) (k • (lastCoord d)) y :=
    (lastCoord d).hasFDerivAt.const_mul k
  have h2 := (Real.hasDerivAt_cos (k * lastCoord d y)).comp_hasFDerivAt y h1
  have h3 : (-(k * Real.sin (k * lastCoord d y))) • (lastCoord d) =
      (-Real.sin (k * lastCoord d y)) • (k • (lastCoord d)) := by
    rw [smul_smul]
    congr 1
    ring
  rw [h3]
  exact h2

private theorem fderiv_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ (fun z => Real.cos (k * lastCoord d z)) y =
      (-(k * Real.sin (k * lastCoord d y))) • (lastCoord d) :=
  (hasFDerivAt_cos_lastCoord d k y).fderiv

private theorem second_fderiv_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) (j : Fin (d + 2)) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => Real.cos (k * lastCoord d w)) z
      (EuclideanSpace.single j 1)) y (EuclideanSpace.single j 1) =
      -k ^ 2 * Real.cos (k * lastCoord d y) *
        (lastCoord d (EuclideanSpace.single j 1)) ^ 2 := by
  have hnear : (fun z => fderiv ℝ (fun w => Real.cos (k * lastCoord d w)) z
      (EuclideanSpace.single j 1)) =ᶠ[𝓝 y]
      fun z => (-(k * lastCoord d (EuclideanSpace.single j 1))) *
        Real.sin (k * lastCoord d z) := by
    filter_upwards with z
    rw [fderiv_cos_lastCoord]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hnear.fderiv_eq]
  have h1 : HasFDerivAt (fun z => k * lastCoord d z) (k • (lastCoord d)) y :=
    (lastCoord d).hasFDerivAt.const_mul k
  have hsin : HasFDerivAt (fun z => Real.sin (k * lastCoord d z))
      (Real.cos (k * lastCoord d y) • (k • (lastCoord d))) y := h1.sin
  have h2 := hsin.const_mul (-(k * lastCoord d (EuclideanSpace.single j 1)))
  rw [h2.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem laplacian_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    Laplacian.laplacian (fun z => Real.cos (k * lastCoord d z)) y =
      -k ^ 2 * Real.cos (k * lastCoord d y) := by
  have hf : ContDiffAt ℝ 2 (fun z => Real.cos (k * lastCoord d z)) y := by
    have h1 : ContDiffAt ℝ 2 (fun z => k * lastCoord d z) y :=
      (contDiff_const.mul (lastCoord d).contDiff).contDiffAt
    exact Real.contDiff_cos.contDiffAt.comp y h1
  rw [laplacian_eq_sum_euclidean_fderiv hf]
  simp only [second_fderiv_cos_lastCoord]
  rw [← Finset.mul_sum]
  have hsum : (∑ j : Fin (d + 2),
      (lastCoord d (EuclideanSpace.single j 1)) ^ 2) = 1 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [lastCoord_single_coord, lastCoord_single_cos, lastCoord_single_dummy]
  rw [hsum, mul_one]

private theorem gradient_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    gradient (fun z => Real.cos (k * lastCoord d z)) y =
      (-(k * Real.sin (k * lastCoord d y))) •
        EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1 := by
  have hriesz : (toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))).symm (lastCoord d) =
      EuclideanSpace.single (Fin.castSucc (Fin.last d)) 1 := by
    apply (toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))).injective
    rw [(toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))).apply_symm_apply (lastCoord d)]
    ext w
    simp [lastCoord_apply, EuclideanSpace.inner_single_left]
  rw [gradient, fderiv_cos_lastCoord, map_smul, hriesz]

private theorem firstCoord_gradient_cos_lastCoord (d : ℕ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    firstCoord d (gradient (fun z => Real.cos (k * lastCoord d z)) y) = 0 := by
  rw [gradient_cos_lastCoord, map_smul, firstCoord_single_cos]
  simp

private theorem laplacian_lift (d : ℕ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ℝ} {y : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : ContDiffAt ℝ 2 v (firstCoord d y)) :
    Laplacian.laplacian (fun z => v (firstCoord d z) * Real.cos (k * lastCoord d z)) y =
      (Laplacian.laplacian v (firstCoord d y) - k ^ 2 * v (firstCoord d y)) *
        Real.cos (k * lastCoord d y) := by
  have ha : ContDiffAt ℝ 2 (fun z => Real.cos (k * lastCoord d z)) y := by
    have h1 : ContDiffAt ℝ 2 (fun z => k * lastCoord d z) y :=
      (contDiff_const.mul (lastCoord d).contDiff).contDiffAt
    exact Real.contDiff_cos.contDiffAt.comp y h1
  have hf : ContDiffAt ℝ 2 (fun z => v (firstCoord d z)) y :=
    hv.comp y (firstCoord d).contDiff.contDiffAt
  have hsmul := ha.laplacian_fun_smul hf
  have hfun : (fun z => v (firstCoord d z) * Real.cos (k * lastCoord d z)) =
      fun z => (fun w => Real.cos (k * lastCoord d w)) z •
        (fun w => v (firstCoord d w)) z := by
    ext z
    rw [smul_eq_mul]
    ring
  rw [hfun, hsmul, laplacian_firstCoord_comp hv, laplacian_cos_lastCoord]
  have hcross : fderiv ℝ (fun z => v (firstCoord d z)) y
      (gradient (fun z => Real.cos (k * lastCoord d z)) y) = 0 := by
    rw [fderiv_firstCoord_comp hv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [firstCoord_gradient_cos_lastCoord]
    simp
  rw [hcross]
  simp only [smul_eq_mul]
  ring


private theorem dist_embed (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (embed d x) (embed d y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [embed_apply_coord, embed_apply_cos, embed_apply_dummy, dist_self]


private def lift (d : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  v (firstCoord d y) * Real.cos (k * lastCoord d y)

private theorem lift_embed (d : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lift d v k (embed d x) = v x := by
  simp [lift, firstCoord_embed, lastCoord_embed]

private theorem contDiffOn_lift {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiffOn ℝ 2 v Ω) (k : ℝ) :
    ContDiffOn ℝ 2 (lift d v k) (firstCoord d ⁻¹' Ω) := by
  have h1 : ContDiffOn ℝ 2 (fun y => v (firstCoord d y)) (firstCoord d ⁻¹' Ω) :=
    hv.comp (firstCoord d).contDiff.contDiffOn (fun y hy => hy)
  have h2 : ContDiffOn ℝ 2 (fun y => Real.cos (k * lastCoord d y)) (firstCoord d ⁻¹' Ω) :=
    (Real.contDiff_cos.comp (contDiff_const.mul (lastCoord d).contDiff)).contDiffOn
  exact h1.mul h2

private theorem norm_firstCoord_le (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖firstCoord d y‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [firstCoord_apply]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : (0 : ℝ) ≤ y (Fin.castSucc (Fin.last d)) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ y (Fin.last (d + 1)) ^ 2 := sq_nonneg _
  nlinarith

private theorem dist_firstCoord_le (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    dist (firstCoord d x) (firstCoord d y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [← map_sub]
  exact norm_firstCoord_le d (x - y)

private theorem local_zero_euclidean {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ x ∈ Ω, 0 ≤ v x) {c : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) (hz : v p = 0) :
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
  let c₀ : EuclideanSpace ℝ (Fin (d + 2)) := embed d p
  let N : Set (EuclideanSpace ℝ (Fin (d + 2))) := firstCoord d ⁻¹' Ω
  have hN : IsOpen N := hΩ.preimage (firstCoord d).continuous
  have hball : Metric.closedBall c₀ R ⊆ N := by
    intro q hq
    have h1 : dist (firstCoord d q) p ≤ R := by
      have h2 : dist (firstCoord d q) p ≤ dist q c₀ := by
        simpa only [c₀, firstCoord_embed] using dist_firstCoord_le d q c₀
      exact h2.trans (Metric.mem_closedBall.mp hq)
    exact hsub (Metric.mem_ball.mpr (h1.trans_lt hRr))
  have hcos : ∀ q ∈ Metric.closedBall c₀ R, 0 ≤ Real.cos (k * lastCoord d q) := by
    intro q hq
    have h1 : |lastCoord d q| ≤ R := by
      have h2 := PiLp.norm_apply_le (q - c₀) (Fin.castSucc (Fin.last d))
      have h3 : ‖q - c₀‖ ≤ R := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hq
      have h4 : lastCoord d (q - c₀) = lastCoord d q := by
        simp only [map_sub, c₀, lastCoord_embed, sub_zero]
      change ‖lastCoord d (q - c₀)‖ ≤ ‖q - c₀‖ at h2
      rw [h4, Real.norm_eq_abs] at h2
      exact h2.trans h3
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [abs_le.mp h1, Real.pi_pos]
    · nlinarith [abs_le.mp h1, Real.pi_pos]
  have hGsm : ContDiffOn ℝ 2 (lift d v k) N := contDiffOn_lift hv k
  have hdiv : ∀ y ∈ Metric.ball c₀ R,
      (∑ i : Fin (d + 2), fderiv ℝ (fun z => DeGiorgi.matMulE
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
        (DeGiorgi.smoothGradField (lift d v k) z) i) y
          (EuclideanSpace.single i 1)) ≤ 0 := by
    intro y hy
    have hyN : y ∈ N := hball (Metric.ball_subset_closedBall hy)
    have hyΩ : firstCoord d y ∈ Ω := hyN
    have hat : ContDiffAt ℝ 2 (lift d v k) y := hGsm.contDiffAt (hN.mem_nhds hyN)
    have hlapy := laplacian_eq_sum_euclidean_fderiv hat
    have hsum : (∑ i : Fin (d + 2), fderiv ℝ (fun z => DeGiorgi.matMulE
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
        (DeGiorgi.smoothGradField (lift d v k) z) i) y
          (EuclideanSpace.single i 1)) = Laplacian.laplacian (lift d v k) y := by
      rw [hlapy]
      apply Finset.sum_congr rfl
      intro i _
      simp [DeGiorgi.matMulE_one, DeGiorgi.smoothGradField]
    rw [hsum]
    rw [show lift d v k = (fun z => v (firstCoord d z) *
      Real.cos (k * lastCoord d z)) from rfl]
    rw [laplacian_lift d (hv.contDiffAt (hΩ.mem_nhds hyΩ)), hlap _ hyΩ]
    have hcy := hcos y (Metric.ball_subset_closedBall hy)
    have h1 : c (firstCoord d y) * v (firstCoord d y) - k ^ 2 * v (firstCoord d y) =
        (c (firstCoord d y) - k ^ 2) * v (firstCoord d y) := by ring
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hcM _ hyΩ]) (hv0 _ hyΩ)) hcy
  have hsuper : DeGiorgi.IsSupersolution
      (DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₀ R)) (lift d v k) :=
    DeGiorgi.isSupersolution_on_ball_of_divergence_nonpos hN hball
      (DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₀ R)) (fun _ => 1)
      (fun i j => contDiffOn_const) (fun x _ => rfl) hGsm hdiv
  have hGnonneg : ∀ q ∈ Metric.ball c₀ R, 0 ≤ lift d v k q := by
    intro q hq
    exact mul_nonneg (hv0 _ (hball (Metric.ball_subset_closedBall hq)))
      (hcos q (Metric.ball_subset_closedBall hq))
  have hGcont : ContinuousOn (lift d v k) (Metric.ball c₀ R) :=
    hGsm.continuousOn.mono ((Metric.ball_subset_closedBall).trans hball)
  have hG0 : lift d v k c₀ = 0 := by
    simpa only [lift, c₀, firstCoord_embed, lastCoord_embed, mul_zero, Real.cos_zero,
      mul_one] using hz
  have hquarter := DeGiorgi.IsSupersolution.eq_zero_on_quarter_ball (d := d + 2)
    (by exact_mod_cast (by omega : 2 < d + 2) : 2 < ((d + 2 : ℕ) : ℝ)) hRpos
    ⟨DeGiorgi.EllipticCoeff.identity (d + 2) (Metric.ball c₀ R), rfl⟩
    hGcont hGnonneg hsuper (Metric.mem_ball_self (by positivity)) hG0
  refine ⟨R / 4, by positivity, ?_, ?_⟩
  · intro x hx
    exact hsub (Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans_le (by linarith [hRr, hRpos])))
  · intro x hx
    have hmem : embed d x ∈ Metric.ball c₀ (R / 4) := by
      rw [Metric.mem_ball, dist_embed]
      exact Metric.mem_ball.mp hx
    have h := hquarter hmem
    simpa only [lift_embed] using h


private theorem eq_zero_of_nonneg_of_laplacian_eq_mul_euclidean {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {v c : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (hv0 : ∀ x ∈ Ω, 0 ≤ v x)
    (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) (hz : v p = 0) :
    ∀ x ∈ Ω, v x = 0 := by
  let O : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, v y = 0}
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
  have hpO : p ∈ O := local_zero_euclidean hd hΩ hv hv0 hcM hlap hp hz
  have hdisj : Disjoint O (Ω ∩ v ⁻¹' {y | y ≠ 0}) := by
    rw [Set.disjoint_left]
    intro x hxO hxP
    exact hxP.2 (hOz x hxO)
  have hsub : Ω ⊆ O := by
    refine IsPreconnected.subset_left_of_subset_union hO hP hdisj ?_ ⟨p, hp, hpO⟩ hΩc
    intro x hx
    by_cases hvx : v x = 0
    · exact Or.inl (local_zero_euclidean hd hΩ hv hv0 hcM hlap hx hvx)
    · exact Or.inr ⟨hx, hvx⟩
  exact fun x hx => hOz x (hsub hx)


theorem eq_zero_of_nonneg_of_laplacian_eq_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {v c : E → ℝ} {M : ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (hv0 : ∀ x ∈ Ω, 0 ≤ v x)
    (hcM : ∀ x ∈ Ω, c x ≤ M)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian v x = c x * v x)
    {p : E} (hp : p ∈ Ω) (hz : v p = 0) :
    ∀ x ∈ Ω, v x = 0 := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let Ω' : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage e.continuous
  have hΩc' : IsPreconnected Ω' :=
    (e.toHomeomorph.isPreconnected_preimage (s := Ω)).mpr hΩc
  have hv' : ContDiffOn ℝ 2 (fun y => v (e y)) Ω' :=
    hv.comp e.contDiff.contDiffOn (fun y hy => hy)
  have hv0' : ∀ y ∈ Ω', 0 ≤ v (e y) := fun y hy => hv0 (e y) hy
  have hcM' : ∀ y ∈ Ω', c (e y) ≤ M := fun y hy => hcM (e y) hy
  have hlap' : ∀ y ∈ Ω', Laplacian.laplacian (fun z => v (e z)) y =
      c (e y) * v (e y) := by
    intro y hy
    simpa only [Function.comp_def] using
      (e.laplacian_comp v y).trans (hlap (e y) hy)
  have hp' : e.symm p ∈ Ω' := by
    simpa only [Ω', Set.mem_preimage, e.apply_symm_apply] using hp
  have hz' : v (e (e.symm p)) = 0 := by
    simpa only [e.apply_symm_apply] using hz
  have hzero := eq_zero_of_nonneg_of_laplacian_eq_mul_euclidean hd hΩ' hΩc'
    hv' hv0' hcM' hlap' hp' hz'
  intro x hx
  have hx' : e.symm x ∈ Ω' := by
    simpa only [Ω', Set.mem_preimage, e.apply_symm_apply] using hx
  simpa only [e.apply_symm_apply] using hzero (e.symm x) hx'


end DifferentialGeometry.Analysis
