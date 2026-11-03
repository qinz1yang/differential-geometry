module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Barrier.Exponential
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.ScalarOperator.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private def inwardBarrier {d : ℕ} (r k : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -exponentialBallBarrier r (-k) x

private theorem inwardBarrier_smooth {d : ℕ} (r k : ℝ) :
    ContDiff ℝ ∞ (inwardBarrier (d := d) r k) :=
  (contDiff_exponentialBallBarrier r (-k)).neg

private theorem inwardBarrier_operator
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (beta : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (r k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scalarEllipticOperator A beta (inwardBarrier r k) x =
      Real.exp (-k * ‖x‖ ^ 2) *
        (4 * k ^ 2 * (∑ i : Fin d, ∑ j : Fin d, x i * A x i j * x j) -
          2 * k * ((∑ i : Fin d, A x i i) + ∑ i : Fin d, beta x i * x i)) := by
  have hD (i : Fin d) : fderiv ℝ (inwardBarrier r k) x (EuclideanSpace.single i 1) =
      -(2 * k * Real.exp (-k * ‖x‖ ^ 2) * x i) := by
    change fderiv ℝ (fun y => -exponentialBallBarrier r (-k) y) x _ = _
    rw [fderiv_fun_neg, neg_apply]
    change -DeGiorgi.smoothGradField (exponentialBallBarrier r (-k)) x i = _
    rw [smoothGradField_exponentialBallBarrier]
    ring
  have hDD (i j : Fin d) :
      fderiv ℝ (fderiv ℝ (inwardBarrier r k)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        Real.exp (-k * ‖x‖ ^ 2) *
          (4 * k ^ 2 * x i * x j - 2 * k * (if i = j then 1 else 0)) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (exponentialBallBarrier (d := d) r (-k))) x :=
      ((contDiff_exponentialBallBarrier (d := d) r (-k)).contDiffAt.fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have he : fderiv ℝ (fun y => DeGiorgi.smoothGradField
          (exponentialBallBarrier r (-k)) y j) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ (exponentialBallBarrier r (-k))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      change fderiv ℝ (fun y => fderiv ℝ (exponentialBallBarrier r (-k)) y
        (EuclideanSpace.single j 1)) x _ = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have hnegfirst : fderiv ℝ (inwardBarrier (d := d) r k) =
        fun y => -fderiv ℝ (exponentialBallBarrier (d := d) r (-k)) y := by
      funext y
      exact fderiv_fun_neg
    simp only [hnegfirst, fderiv_fun_neg, neg_apply]
    rw [← he, fderiv_smoothGradField_exponentialBallBarrier]
    ring
  simp only [scalarEllipticOperator, hD, hDD]
  let E : ℝ := Real.exp (-k * ‖x‖ ^ 2)
  let Q : ℝ := ∑ i : Fin d, ∑ j : Fin d, x i * A x i j * x j
  let Tr : ℝ := ∑ i : Fin d, A x i i
  let D : ℝ := ∑ i : Fin d, beta x i * x i
  change (∑ i : Fin d, ∑ j : Fin d,
      A x i j * (E * (4 * k ^ 2 * x i * x j - 2 * k * (if i = j then 1 else 0)))) +
    (∑ i : Fin d, beta x i * (-(2 * k * E * x i))) =
      E * (4 * k ^ 2 * Q - 2 * k * (Tr + D))
  have hdiag : (∑ i : Fin d, ∑ j : Fin d,
      A x i j * (if i = j then (1 : ℝ) else 0)) = Tr := by
    dsimp only [Tr]
    simp [Finset.sum_ite_eq]
  have hquad : (∑ i : Fin d, ∑ j : Fin d,
      A x i j * (x i * x j)) = Q := by
    dsimp only [Q]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfirst : (∑ i : Fin d, ∑ j : Fin d,
      A x i j * (E * (4 * k ^ 2 * x i * x j - 2 * k * (if i = j then 1 else 0)))) =
      E * (4 * k ^ 2 * Q - 2 * k * Tr) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d,
          (E * (4 * k ^ 2 * (A x i j * (x i * x j))) -
            E * (2 * k * (A x i j * (if i = j then 1 else 0)))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ i : Fin d, ∑ j : Fin d, E * (4 * k ^ 2 * (A x i j * (x i * x j)))) -
            (∑ i : Fin d, ∑ j : Fin d, E * (2 * k * (A x i j * (if i = j then 1 else 0)))) := by
        simp only [Finset.sum_sub_distrib]
      _ = E * (4 * k ^ 2 * (∑ i : Fin d, ∑ j : Fin d, A x i j * (x i * x j))) -
            E * (2 * k * (∑ i : Fin d, ∑ j : Fin d, A x i j * (if i = j then 1 else 0))) := by
        congr 1
        · simp_rw [← Finset.mul_sum]
        · simp_rw [← Finset.mul_sum]
      _ = E * (4 * k ^ 2 * Q - 2 * k * Tr) := by
        rw [hquad, hdiag]
        ring
  have hsecond : (∑ i : Fin d, beta x i * (-(2 * k * E * x i))) = -(2 * k * E * D) := by
    calc
      _ = ∑ i : Fin d, (-(2 * k * E)) * (beta x i * x i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -(2 * k * E) * (∑ i : Fin d, beta x i * x i) := by
        rw [Finset.mul_sum]
      _ = -(2 * k * E * D) := by
        dsimp only [D]
        ring
  rw [hfirst, hsecond]
  ring


private theorem inwardBarrier_inward_derivative
    {r k : ℝ} {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = r) :
    fderiv ℝ (inwardBarrier r k) q (-q) =
      2 * k * Real.exp (-k * r ^ 2) * r ^ 2 := by
  have hb := (((hasFDerivAt_id q).norm_sq.const_mul (-k)).exp).sub
    (hasFDerivAt_const (Real.exp (-k * r ^ 2)) q)
  have he := hb.fderiv
  change fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-k * ‖x‖ ^ 2) -
    Real.exp (-k * r ^ 2)) q = _ at he
  have hfun : inwardBarrier r k =
      fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-k * ‖x‖ ^ 2) - Real.exp (-k * r ^ 2) := by
    funext x
    simp only [inwardBarrier, exponentialBallBarrier, neg_sub]
  rw [hfun, he]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply,
    sub_zero, smul_eq_mul, inner_neg_right, real_inner_self_eq_norm_sq, hq]
  ring

private theorem exists_strict_inward_barrier
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {beta : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hA_cont : ∀ i j, ContinuousOn (fun x => A x i j) (closedBall 0 r))
    (hbeta_cont : ∀ i, ContinuousOn (fun x => beta x i) (closedBall 0 r))
    (hA_pos : ∀ x ∈ closedBall 0 r, (A x).PosDef) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r \ ball 0 (r / 2),
      0 < scalarEllipticOperator A beta (inwardBarrier r k) x - C * inwardBarrier r k x := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 r \ ball 0 (r / 2)
  have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).diff isOpen_ball
  let Q (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, ∑ j : Fin d, x i * A x i j * x j
  let T (x : EuclideanSpace ℝ (Fin d)) : ℝ := (∑ i : Fin d, A x i i) + ∑ i : Fin d, beta x i * x i
  have hQc : ContinuousOn Q K := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((EuclideanSpace.proj i).continuous.continuousOn.mul
      ((hA_cont i j).mono fun _ hx => hx.1)).mul
      (EuclideanSpace.proj j).continuous.continuousOn)
  have hQpos (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : 0 < Q x := by
    have hx0 : (fun i : Fin d => x i) ≠ 0 := by
      intro he
      have hz : x = 0 := by ext i; exact congrFun he i
      have hnot := hx.2
      apply hnot
      simpa only [hz] using mem_ball_self (half_pos hr)
    simpa only [Q, dotProduct, Matrix.mulVec, star_trivial,
      Finset.mul_sum, mul_assoc] using (hA_pos x hx.1).dotProduct_mulVec_pos hx0
  obtain ⟨lam, hlam, hQlam⟩ := hK.exists_forall_le' hQc hQpos
  have hTc : ContinuousOn T K := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro i _
      exact (hA_cont i i).mono fun _ hx => hx.1
    · apply continuousOn_finsetSum
      intro i _
      exact ((hbeta_cont i).mono fun _ hx => hx.1).mul
        (EuclideanSpace.proj i).continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hTc
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hTle (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : T x ≤ M := by
    have hh : |T x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x hx
    exact (le_abs_self _).trans (hh.trans (le_max_left _ _))
  let k : ℝ := (M + C + 1) / lam + 1
  have hkone : 1 ≤ k := by
    dsimp only [k]
    exact le_add_of_nonneg_left (div_nonneg (by positivity) hlam.le)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one hkone
  have hklam : M + C + 1 ≤ k * lam := by
    have he : k * lam = M + C + 1 + lam := by
      dsimp [k]
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlam), one_mul]
    linarith
  refine ⟨k, hk, ?_⟩
  intro x hx
  have hQx := hQlam x hx
  have hTx := hTle x hx
  have hquad : C < 4 * k ^ 2 * Q x - 2 * k * T x := by
    have h1 : 0 ≤ k ^ 2 * (Q x - lam) := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hQx)
    have h2 : 0 ≤ k * (M - T x) := mul_nonneg hk.le (sub_nonneg.mpr hTx)
    have h3 : 0 ≤ k * (k * lam - (M + C + 1)) :=
      mul_nonneg hk.le (sub_nonneg.mpr hklam)
    have h4 : 0 ≤ (k - 1) * (C + 1) := mul_nonneg (sub_nonneg.mpr hkone) (by positivity)
    have h5 : 0 ≤ k * M := mul_nonneg hk.le hM
    nlinarith
  rw [inwardBarrier_operator]
  change 0 < Real.exp (-k * ‖x‖ ^ 2) *
    (4 * k ^ 2 * Q x - 2 * k * T x) - C * inwardBarrier r k x
  have hE := Real.exp_pos (-k * ‖x‖ ^ 2)
  have hR := Real.exp_pos (-k * r ^ 2)
  have hstrict := mul_pos hE (sub_pos.mpr hquad)
  have hnonneg := mul_nonneg hC hR.le
  dsimp only [inwardBarrier, exponentialBallBarrier]
  nlinarith


private theorem centered_hopf_inward_pos_general
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {beta : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin d)} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hA_cont : ∀ i j, ContinuousOn (fun x => A x i j) (closedBall 0 r))
    (hbeta_cont : ∀ i, ContinuousOn (fun x => beta x i) (closedBall 0 r))
    (hA_pos : ∀ x ∈ closedBall 0 r, (A x).PosDef)
    (hu : ContDiffOn ℝ 2 u (ball 0 r)) (hu_cont : ContinuousOn u (closedBall 0 r))
    (hq : q ∈ sphere 0 r) (huq : DifferentiableAt ℝ u q)
    (hpos : ∀ x ∈ ball 0 r, 0 < u x) (hzero : u q = 0)
    (hL : ∀ x ∈ ball 0 r, scalarEllipticOperator A beta u x - C * u x ≤ 0) :
    0 < fderiv ℝ u q (-q) := by
  classical
  obtain ⟨k, hk, hbarrier⟩ := exists_strict_inward_barrier hr hC hA_cont hbeta_cont hA_pos
  let b : EuclideanSpace ℝ (Fin d) → ℝ := inwardBarrier r k
  have hb : ContDiff ℝ ∞ b := inwardBarrier_smooth r k
  have hqnorm : ‖q‖ = r := by simpa only [mem_sphere, dist_zero_right] using hq
  have hbq : b q = 0 := by
    dsimp only [b, inwardBarrier]
    rw [exponentialBallBarrier_eq_zero hq, neg_zero]
  have hb_le_one (x : EuclideanSpace ℝ (Fin d)) : b x ≤ 1 := by
    have he : Real.exp (-k * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg ‖x‖))
    have heR := Real.exp_pos (-k * r ^ 2)
    dsimp only [b, inwardBarrier, exponentialBallBarrier]
    linarith
  have hsball : sphere (0 : EuclideanSpace ℝ (Fin d)) (r / 2) ⊆ ball 0 r :=
    sphere_subset_ball (half_lt_self hr)
  obtain ⟨mu, hmu, humu⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) (r / 2)).exists_forall_le'
    (hu_cont.mono (hsball.trans ball_subset_closedBall)) (fun x hx => hpos x (hsball hx))
  let eps : ℝ := mu / 2
  have heps : 0 < eps := half_pos hmu
  have hu_nonneg : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, 0 ≤ u x := by
    have hc : closure (ball (0 : EuclideanSpace ℝ (Fin d)) r) = closedBall 0 r := closure_ball (0 : EuclideanSpace ℝ (Fin d)) (ne_of_gt hr)
    intro x hx
    exact le_on_closure (fun y hy => (hpos y hy).le) continuousOn_const
      (by rwa [hc]) (by rwa [hc])
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 r \ ball 0 (r / 2)
  have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).diff isOpen_ball
  have hqK : q ∈ K := by
    refine ⟨sphere_subset_closedBall hq, ?_⟩
    simp only [mem_ball, dist_zero_right, hqnorm]
    linarith
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u x + (-eps) * b x
  have hv_cont : ContinuousOn v K :=
    (hu_cont.mono fun _ hx => hx.1).add (continuousOn_const.mul hb.continuous.continuousOn)
  have hvq : v q = 0 := by simp only [v, hzero, hbq, mul_zero, add_zero]
  have hvnonneg : ∀ x ∈ K, 0 ≤ v x := by
    intro x hx
    by_contra hn
    have hxneg : v x < 0 := lt_of_not_ge hn
    obtain ⟨z, hzK, hmin⟩ := hK.exists_isMinOn ⟨q, hqK⟩ hv_cont
    have hzneg : v z < 0 := lt_of_le_of_lt (hmin hx) hxneg
    have hzupper : ‖z‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hzK.1
    have hzlower : r / 2 ≤ ‖z‖ := by
      simpa only [mem_ball, dist_zero_right, not_lt] using hzK.2
    have hzouter : ‖z‖ < r := by
      apply lt_of_le_of_ne hzupper
      intro he
      have hzs : z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r := by simpa only [mem_sphere, dist_zero_right] using he
      have hbz : b z = 0 := by
        dsimp only [b, inwardBarrier]
        rw [exponentialBallBarrier_eq_zero hzs, neg_zero]
      have hun := hu_nonneg z hzK.1
      simp only [v, hbz, mul_zero, add_zero] at hzneg
      exact (not_lt_of_ge hun) hzneg
    have hzinner : r / 2 < ‖z‖ := by
      apply lt_of_le_of_ne hzlower
      intro he
      have hzs : z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) (r / 2) := by
        simpa only [mem_sphere, dist_zero_right] using he.symm
      have huz := humu z hzs
      have hbb := mul_le_mul_of_nonneg_left (hb_le_one z) heps.le
      dsimp only [v, eps] at hzneg
      dsimp only [eps] at hbb
      nlinarith
    have hzball : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by simpa only [mem_ball, dist_zero_right] using hzouter
    have hnear : K ∈ 𝓝 z := by
      have h1 : ball (0 : EuclideanSpace ℝ (Fin d)) r ∈ 𝓝 z := isOpen_ball.mem_nhds hzball
      have h2 : {t : EuclideanSpace ℝ (Fin d) | r / 2 < ‖t‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hzinner
      exact Filter.mem_of_superset (inter_mem h1 h2) fun t ht =>
        ⟨ball_subset_closedBall ht.1, by simpa only [mem_ball, dist_zero_right, not_lt] using ht.2.le⟩
    have hvc : ContDiffAt ℝ 2 v z :=
      (hu.contDiffAt (isOpen_ball.mem_nhds hzball)).add
        (contDiffAt_const.mul (hb.contDiffAt.of_le (by norm_num)))
    have hnegmax : IsLocalMax (fun t => -v t) z := (hmin.isLocalMin hnear).neg
    have htest := scalarEllipticOperator_nonpos_of_isLocalMax A beta hvc.neg hnegmax (hA_pos z hzK.1)
    have hnop : scalarEllipticOperator A beta (fun t => -v t) z =
        -scalarEllipticOperator A beta v z := by
      simpa only [neg_one_mul] using scalarEllipticOperator_const_mul A beta hvc (-1)
    rw [hnop] at htest
    have hvop : scalarEllipticOperator A beta v z =
        scalarEllipticOperator A beta u z - eps * scalarEllipticOperator A beta b z := by
      rw [scalarEllipticOperator_add A beta (hu.contDiffAt (isOpen_ball.mem_nhds hzball))
        (contDiffAt_const.mul (hb.contDiffAt.of_le (by norm_num))),
        scalarEllipticOperator_const_mul A beta (hb.contDiffAt.of_le (by norm_num))]
      ring
    have huL := hL z hzball
    have hbL := hbarrier z hzK
    have hstrict := mul_pos heps hbL
    have hCv := mul_nonpos_of_nonneg_of_nonpos hC hzneg.le
    dsimp only [v] at hCv
    rw [hvop] at htest
    change 0 < eps * (scalarEllipticOperator A beta b z - C * b z) at hstrict
    nlinarith
  have hsegment : segment ℝ q ((1 / 2 : ℝ) • q) ⊆ K := by
    rw [segment_eq_image]
    rintro x ⟨t, ht, rfl⟩
    have he : (1 - t) • q + t • ((1 / 2 : ℝ) • q) = (1 - t / 2) • q := by
      rw [smul_smul, ← add_smul]
      congr 1
      ring
    change (1 - t) • q + t • ((1 / 2 : ℝ) • q) ∈ K
    rw [he]
    have hcoeff : 0 ≤ 1 - t / 2 := by linarith [ht.2]
    have hnorm : ‖(1 - t / 2) • q‖ = (1 - t / 2) * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, hqnorm]
    constructor
    · simp only [mem_closedBall, dist_zero_right, hnorm]
      nlinarith [ht.1]
    · simp only [mem_ball, dist_zero_right, hnorm, not_lt]
      nlinarith [ht.2]
  have hvmin : IsLocalMinOn v K q := (show IsMinOn v K q from fun x hx => by
    rw [hvq]
    exact hvnonneg x hx).isLocalMinOn
  have hd := hvmin.hasFDerivWithinAt_nonneg
    ((huq.hasFDerivAt.add (((hb.differentiable (by simp) q).hasFDerivAt).const_mul (-eps))).hasFDerivWithinAt)
    (sub_mem_posTangentConeAt_of_segment_subset hsegment)
  have hdir : (1 / 2 : ℝ) • q - q = (1 / 2 : ℝ) • (-q) := by
    calc
      (1 / 2 : ℝ) • q - q = ((1 / 2 : ℝ) - 1) • q := by rw [sub_smul, one_smul]
      _ = (-(1 / 2 : ℝ)) • q := by congr 1; norm_num
      _ = (1 / 2 : ℝ) • (-q) := by rw [neg_smul, smul_neg]
  rw [hdir] at hd
  have hdb := inwardBarrier_inward_derivative (k := k) hqnorm
  change fderiv ℝ b q (-q) = _ at hdb
  simp only [add_apply, smul_apply, map_smul, smul_eq_mul] at hd
  rw [hdb] at hd
  have hprod : 0 < eps * (2 * k * Real.exp (-k * r ^ 2) * r ^ 2) := by positivity
  nlinarith


private theorem scalarEllipticOperator_comp_add_left
    (A : V → Matrix (Fin d) (Fin d) ℝ) (beta : V → Fin d → ℝ)
    (u : V → ℝ) (p x : V) :
    scalarEllipticOperator (fun y => A (p + y)) (fun y => beta (p + y))
        (fun y => u (p + y)) x =
      scalarEllipticOperator A beta u (p + x) := by
  have hfirst : fderiv ℝ (fun y => u (p + y)) x = fderiv ℝ u (p + x) := by
    rw [fderiv_comp_add_left]
  have hsecond : fderiv ℝ (fderiv ℝ (fun y => u (p + y))) x =
      fderiv ℝ (fderiv ℝ u) (p + x) := by
    have hfun : fderiv ℝ (fun y => u (p + y)) = fun y => fderiv ℝ u (p + y) := by
      funext y
      rw [fderiv_comp_add_left]
    rw [hfun, fderiv_comp_add_left]
  simp only [scalarEllipticOperator, hfirst, hsecond]

theorem hopf_inward_derivative_pos
    {A : V → Matrix (Fin d) (Fin d) ℝ}
    {beta : V → Fin d → ℝ} {u : V → ℝ} {p q : V} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hA_cont : ∀ i j, ContinuousOn (fun x => A x i j) (closedBall p r))
    (hbeta_cont : ∀ i, ContinuousOn (fun x => beta x i) (closedBall p r))
    (hA_pos : ∀ x ∈ closedBall p r, (A x).PosDef)
    (hu : ContDiffOn ℝ 2 u (ball p r))
    (hu_cont : ContinuousOn u (closedBall p r))
    (hq : q ∈ sphere p r)
    (huq : DifferentiableAt ℝ u q)
    (hpos : ∀ x ∈ ball p r, 0 < u x) (hzero : u q = 0)
    (hL : ∀ x ∈ ball p r, scalarEllipticOperator A beta u x - C * u x ≤ 0) :
    0 < fderiv ℝ u q (p - q) := by
  let T : V → V := fun x => p + x
  let q0 : V := q - p
  let A0 : V → Matrix (Fin d) (Fin d) ℝ := fun x => A (T x)
  let beta0 : V → Fin d → ℝ := fun x => beta (T x)
  let u0 : V → ℝ := fun x => u (T x)
  have hT : ContDiff ℝ ∞ T := contDiff_const.add contDiff_id
  have hTclosed : MapsTo T (closedBall (0 : V) r) (closedBall p r) := by
    intro x hx
    simpa only [T, mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hx
  have hTball : MapsTo T (ball (0 : V) r) (ball p r) := by
    intro x hx
    simpa only [T, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left] using hx
  have hTq : T q0 = q := by
    simp only [T, q0]
    abel
  have hq0 : q0 ∈ sphere (0 : V) r := by
    have hh : dist (T q0) p = r := by simpa only [hTq] using (mem_sphere.mp hq)
    simpa only [mem_sphere, dist_zero_right, sub_zero, T, dist_eq_norm, add_sub_cancel_left] using hh
  have hu0 : ContDiffOn ℝ 2 u0 (ball (0 : V) r) :=
    hu.comp (hT.of_le (by norm_num)).contDiffOn hTball
  have huc0 : ContinuousOn u0 (closedBall (0 : V) r) :=
    hu_cont.comp hT.continuous.continuousOn hTclosed
  have huq0 : DifferentiableAt ℝ u0 q0 := by
    have hh : DifferentiableAt ℝ u (T q0) := by rwa [hTq]
    exact hh.comp q0 (hT.differentiable (by simp) q0)
  have hL0 : ∀ x ∈ ball (0 : V) r,
      scalarEllipticOperator A0 beta0 u0 x - C * u0 x ≤ 0 := by
    intro x hx
    have he := scalarEllipticOperator_comp_add_left A beta u p x
    change scalarEllipticOperator A0 beta0 u0 x = scalarEllipticOperator A beta u (T x) at he
    rw [he]
    exact hL (T x) (hTball hx)
  have hcentered := centered_hopf_inward_pos_general (d := d) hr hC
    (fun i j => (hA_cont i j).comp hT.continuous.continuousOn hTclosed)
    (fun i => (hbeta_cont i).comp hT.continuous.continuousOn hTclosed)
    (fun x hx => hA_pos (T x) (hTclosed hx)) hu0 huc0 hq0 huq0
    (fun x hx => hpos (T x) (hTball hx)) (by change u (T q0) = 0; rwa [hTq]) hL0
  have hfirst : fderiv ℝ u0 q0 = fderiv ℝ u q := by
    change fderiv ℝ (fun y => u (p + y)) q0 = fderiv ℝ u q
    rw [fderiv_comp_add_left]
    congr 1
  rw [hfirst] at hcentered
  have hdir : -q0 = p - q := by
    simp only [q0]
    abel
  rwa [hdir] at hcentered

end DifferentialGeometry.Analysis
