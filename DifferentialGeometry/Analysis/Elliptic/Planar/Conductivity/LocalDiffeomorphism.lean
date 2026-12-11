module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.Complex.Beltrami.Coefficient
public import DifferentialGeometry.Analysis.Complex.Beltrami.LinearParts
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Barrier.Exponential
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Coefficients
public import DifferentialGeometry.Analysis.Elliptic.Planar.StreamFunction
public import DifferentialGeometry.Topology.ContinuousMap.PiecewiseBoundary

public section

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem flux_affine_add_barrier
    (a : V → Matrix (Fin d) (Fin d) ℝ) (R k σ C : ℝ) (j : Fin d) (x : V) (i : Fin d) :
    DeGiorgi.matMulE (a x) (DeGiorgi.smoothGradField
      (fun y => σ * y j + C * exponentialBallBarrier R k y) x) i =
      σ * a x i j + C * DeGiorgi.matMulE (a x)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) x) i := by
  have hj : ContDiff ℝ ∞ (fun y : V => y j) := contDiff_piLp_apply 2
  rw [DeGiorgi.smoothGradField_add (contDiff_const.mul hj)
    (contDiff_const.mul (contDiff_exponentialBallBarrier R k)),
    DeGiorgi.smoothGradField_smul, DeGiorgi.smoothGradField_smul]
  have hgj : DeGiorgi.smoothGradField (fun y : V => y j) x = EuclideanSpace.single j 1 := by
    ext l
    change fderiv ℝ (fun y : V => y j) x (EuclideanSpace.single l 1) = _
    have he := (EuclideanSpace.proj j : V →L[ℝ] ℝ).fderiv (x := x)
    rw [← EuclideanSpace.coe_proj ℝ, he]
    simp [eq_comm]
  change DeGiorgi.matMulE (a x)
    (σ • DeGiorgi.smoothGradField (fun y : V => y j) x +
      C • DeGiorgi.smoothGradField (exponentialBallBarrier R k) x) i = _
  rw [hgj]
  simp only [DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp [PiLp.single_apply, Finset.mul_sum, mul_left_comm, mul_comm]

theorem exists_affine_exponential_supersolutions_on_subballs
    (B : SmoothEllipticBilinearForm d (univ : Set V)) (R₀ : ℝ) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (A : DeGiorgi.EllipticCoeff d (Metric.ball (0 : V) R)),
      EqOn A.a B.a (Metric.ball (0 : V) R) →
      DeGiorgi.MemW01p 2 (exponentialBallBarrier (d := d) R k) (Metric.ball (0 : V) R) ∧
      ∀ σ : ℝ, |σ| ≤ 1 → DeGiorgi.IsSupersolution A
        (fun x => σ * x j + C * exponentialBallBarrier R k x) := by
  obtain ⟨k, hk, hbar⟩ := exists_exponentialBallBarrier_divergence_le_neg_one B R₀
  let D (x : V) := ∑ i, fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)
  have hDc : Continuous D := continuous_finsetSum _ (fun i _ =>
    ((B.smooth_a i j).continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R₀).exists_bound_of_continuousOn hDc.continuousOn
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨k, C, hk, hC, ?_⟩
  intro R hR hRR A hAB
  refine ⟨memW01p_exponentialBallBarrier hR hk.le, ?_⟩
  intro σ hσ
  have hj : ContDiff ℝ ∞ (fun y : V => y j) := contDiff_piLp_apply 2
  have hU : ContDiff ℝ ∞ (fun x : V => σ * x j + C * exponentialBallBarrier R k x) :=
    (contDiff_const.mul hj).add
      (contDiff_const.mul (contDiff_exponentialBallBarrier (d := d) R k))
  apply DeGiorgi.isSupersolution_on_ball_of_divergence_nonpos isOpen_univ
    (subset_univ _) A B.a (fun i l => (B.smooth_a i l).contDiffOn.of_le (by norm_cast)) hAB
    (hU.contDiffOn.of_le (by norm_cast))
  intro x hx
  have hflux (i : Fin d) := funext (fun y => flux_affine_add_barrier B.a R k σ C j y i)
  have hFG (i : Fin d) : DifferentiableAt ℝ
      (fun y => DeGiorgi.matMulE (B.a y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x := by
    have hgc (l : Fin d) : ContDiff ℝ 1
        (fun y => DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) := by
      exact ((contDiff_exponentialBallBarrier R k).fderiv_right
        (by norm_cast)).clm_apply contDiff_const
    have hfc : ContDiff ℝ 1 (fun y => ∑ l, B.a y i l *
        DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) :=
      ContDiff.sum (fun l _ => ((B.smooth_a i l).of_le (by norm_cast)).mul (hgc l))
    exact hfc.differentiable one_ne_zero x
  have hder (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y) (DeGiorgi.smoothGradField
        (fun z => σ * z j + C * exponentialBallBarrier R k z) y) i) x
        (EuclideanSpace.single i 1) =
      σ * fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1) +
        C * fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
          (EuclideanSpace.single i 1) := by
    rw [hflux i]
    exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      ((((B.smooth_a i j).differentiable (by simp) x).hasFDerivAt.const_mul σ).add
        ((hFG i).hasFDerivAt.const_mul C)).fderiv
  simp_rw [hder, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxR₀ : x ∈ Metric.closedBall (0 : V) R₀ :=
    Metric.closedBall_subset_closedBall hRR (Metric.ball_subset_closedBall hx)
  have hDx : |D x| ≤ max M 0 := (hM x hxR₀).trans (le_max_left _ _)
  have hsD : σ * D x ≤ max M 0 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul hσ hDx (abs_nonneg _) (by positivity)).trans_eq (one_mul _)))
  have hb := hbar x hxR₀
  have hderRadius :
      (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
        (EuclideanSpace.single i 1)) =
      (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R₀ k) y) i) x
        (EuclideanSpace.single i 1)) := by
    rw [divergence_exponentialBallBarrier R k B.a x
      (fun i l => (B.smooth_a i l).differentiable (by simp) x),
      divergence_exponentialBallBarrier R₀ k B.a x
        (fun i l => (B.smooth_a i l).differentiable (by simp) x)]
  rw [← hderRadius] at hb
  have hCb := mul_le_mul_of_nonneg_left hb hC.le
  change σ * D x + C * _ ≤ 0
  calc
    _ ≤ max M 0 + C * (-1) := add_le_add hsD hCb
    _ = -1 := by dsimp only [C]; ring
    _ ≤ 0 := neg_nonpos.mpr zero_le_one

theorem exists_affine_exponential_supersolutions
    (B : SmoothEllipticBilinearForm d (univ : Set V)) {R : ℝ} (hR : 0 < R)
    (A : DeGiorgi.EllipticCoeff d (Metric.ball (0 : V) R))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      DeGiorgi.MemW01p 2 (exponentialBallBarrier (d := d) R k) (Metric.ball (0 : V) R) ∧
      ∀ σ : ℝ, |σ| ≤ 1 → DeGiorgi.IsSupersolution A
        (fun x => σ * x j + C * exponentialBallBarrier R k x) := by
  obtain ⟨k, C, hk, hC, h⟩ := exists_affine_exponential_supersolutions_on_subballs B R j
  exact ⟨k, C, hk, hC, h R hR le_rfl A hAB⟩

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_ae_affine_dirichlet_barrier_bound
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R)) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R),
        |u x - x j| ≤ C * exponentialBallBarrier R k x := by
  obtain ⟨k, C, hk, hC, hb0, hsuper⟩ := exists_affine_exponential_supersolutions B hR A hAB j
  have hplus : IsSupersolution A (fun x => x j + C * exponentialBallBarrier R k x) := by
    simpa only [one_mul] using hsuper 1 (by norm_num)
  have hminus : IsSupersolution A (fun x => -x j + C * exponentialBallBarrier R k x) := by
    simpa only [neg_one_mul] using hsuper (-1) (by norm_num)
  have htplus : MemH01 (fun x => u x - (x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply (ht.sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have htminus : MemH01 (fun x => -u x - (-x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply ((ht.smul (-1)).sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have hup := hu.1.ae_le_of_memH01_sub hd Metric.isOpen_ball Metric.isBounded_ball hplus htplus
  have hlo := (hu.2.neg_ball hR).ae_le_of_memH01_sub hd Metric.isOpen_ball
    Metric.isBounded_ball hminus htminus
  refine ⟨k, C, hk, hC, ?_⟩
  filter_upwards [hup, hlo] with x hx hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem IsSolution.exists_affine_dirichlet_barrier_bound_of_continuousOn
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u v : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ x ∈ Metric.ball (0 : V) R,
      |v x - x j| ≤ C * exponentialBallBarrier R k x := by
  obtain ⟨k, C, hk, hC, hb⟩ := hu.exists_ae_affine_dirichlet_barrier_bound hd hR B hAB j ht
  let F := fun x => max (|v x - x j| - C * exponentialBallBarrier R k x) 0
  have hFa : F =ᵐ[volume.restrict (Metric.ball (0 : V) R)] 0 := by
    filter_upwards [hb, huv] with x hx he
    change max (|v x - x j| - C * exponentialBallBarrier R k x) 0 = 0
    rw [← he]
    exact max_eq_right (sub_nonpos.mpr hx)
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hFc : ContinuousOn F (Metric.ball (0 : V) R) :=
    (((hv.sub hj.continuousOn).abs).sub
      (continuousOn_const.mul (contDiff_exponentialBallBarrier R k).continuous.continuousOn)).sup
      continuousOn_const
  have hFe := Measure.eqOn_open_of_ae_eq hFa Metric.isOpen_ball hFc continuousOn_const
  refine ⟨k, C, hk, hC, ?_⟩
  intro x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq (hFe hx)))

end DeGiorgi

end

end

section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem exponentialBallBarrier_le_mul_radius_sq
    {R R₀ k : ℝ} (hR : 0 ≤ R) (hRR : R ≤ R₀) (hk : 0 ≤ k) (x : V) :
    exponentialBallBarrier R k x ≤ k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by
  have hR₀ : 0 ≤ R₀ := hR.trans hRR
  have ha : 0 ≤ k * R ^ 2 := mul_nonneg hk (sq_nonneg R)
  have hb : 1 ≤ Real.exp (k * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
  have hA : Real.exp (k * R ^ 2) ≤ Real.exp (k * R₀ ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR hR₀).mpr hRR) hk)
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(k * R ^ 2)))
    (le_of_lt (Real.exp_pos (k * R ^ 2)))
  rw [← Real.exp_add] at ht
  have hmul := mul_le_mul_of_nonneg_left hA ha
  simp only [add_neg_cancel, Real.exp_zero] at ht
  dsimp only [exponentialBallBarrier]
  nlinarith only [ht, hb, hmul]

end DifferentialGeometry.Analysis

namespace DeGiorgi

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_affine_dirichlet_barrier_bound_on_subballs
    (hd : 2 ≤ d) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (R₀ : ℝ) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (A : EllipticCoeff d (Metric.ball (0 : V) R)) (u v : V → ℝ),
      IsSolution A u → EqOn A.a B.a (Metric.ball (0 : V) R) →
      MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R) →
      ContinuousOn v (Metric.ball (0 : V) R) →
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v →
      ∀ x ∈ Metric.ball (0 : V) R,
        |v x - x j| ≤ C * exponentialBallBarrier R k x ∧
        C * exponentialBallBarrier R k x ≤ C * k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by
  obtain ⟨k, C, hk, hC, hsuperAll⟩ :=
    exists_affine_exponential_supersolutions_on_subballs B R₀ j
  refine ⟨k, C, hk, hC, ?_⟩
  intro R hR hRR A u v hu hAB ht hv huv
  obtain ⟨hb0, hsuper⟩ := hsuperAll R hR hRR A hAB
  have hplus : IsSupersolution A (fun x => x j + C * exponentialBallBarrier R k x) := by
    simpa only [one_mul] using hsuper 1 (by norm_num)
  have hminus : IsSupersolution A (fun x => -x j + C * exponentialBallBarrier R k x) := by
    simpa only [neg_one_mul] using hsuper (-1) (by norm_num)
  have htplus : MemH01 (fun x => u x - (x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply (ht.sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have htminus : MemH01 (fun x => -u x - (-x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply ((ht.smul (-1)).sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have hup := hu.1.ae_le_of_memH01_sub hd Metric.isOpen_ball Metric.isBounded_ball hplus htplus
  have hlo := (hu.2.neg_ball hR).ae_le_of_memH01_sub hd Metric.isOpen_ball
    Metric.isBounded_ball hminus htminus
  have hb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R),
      |u x - x j| ≤ C * exponentialBallBarrier R k x := by
    filter_upwards [hup, hlo] with x hx hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let F := fun x => max (|v x - x j| - C * exponentialBallBarrier R k x) 0
  have hFa : F =ᵐ[volume.restrict (Metric.ball (0 : V) R)] 0 := by
    filter_upwards [hb, huv] with x hx he
    change max (|v x - x j| - C * exponentialBallBarrier R k x) 0 = 0
    rw [← he]
    exact max_eq_right (sub_nonpos.mpr hx)
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hFc : ContinuousOn F (Metric.ball (0 : V) R) :=
    (((hv.sub hj.continuousOn).abs).sub
      (continuousOn_const.mul (contDiff_exponentialBallBarrier R k).continuous.continuousOn)).sup
      continuousOn_const
  have hFe := Measure.eqOn_open_of_ae_eq hFa Metric.isOpen_ball hFc continuousOn_const
  intro x hx
  refine ⟨sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq (hFe hx))), ?_⟩
  calc
    C * exponentialBallBarrier R k x ≤
        C * (k * Real.exp (k * R₀ ^ 2) * R ^ 2) :=
      mul_le_mul_of_nonneg_left (exponentialBallBarrier_le_mul_radius_sq hR.le hRR hk.le x) hC.le
    _ = C * k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by ring

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_continuous_closedBall_representative_of_coordinate_trace
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R)) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) ∧
      ContinuousOn v (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v ∧
      ∀ x ∈ Metric.sphere (0 : V) R, v x = x j := by
  classical
  obtain ⟨v, hv, huv⟩ := hu.exists_contDiffOn_ae_eq Metric.isOpen_ball B hAB
  obtain ⟨k, C, hk, _, hbound⟩ :=
    hu.exists_affine_dirichlet_barrier_bound_of_continuousOn hd hR B hAB j ht hv.continuousOn huv
  let w := (Metric.ball (0 : V) R).piecewise v (fun x => x j)
  have heq : EqOn w v (Metric.ball (0 : V) R) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hwc : ContinuousOn w (Metric.closedBall (0 : V) R) := by
    have hb : Continuous (fun x : V => C * exponentialBallBarrier R k x) :=
      continuous_const.mul (contDiff_exponentialBallBarrier R k).continuous
    have hh := DifferentialGeometry.Topology.ContinuousMap.continuousOn_piecewise_of_norm_sub_le_boundary_vanishing
      Metric.isOpen_ball hv.continuousOn hj.continuousOn hb.continuousOn
      (fun x hx => by
        have hs : x ∈ Metric.sphere (0 : V) R := by
          simpa only [frontier_ball (0 : V) (ne_of_gt hR)] using hx
        rw [exponentialBallBarrier_eq_zero hs, mul_zero])
      (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    simpa only [closure_ball (0 : V) (ne_of_gt hR)] using hh
  refine ⟨w, hv.congr heq, hwc, huv.trans ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (heq hx).symm
  · intro x hx
    apply piecewise_eq_of_notMem
    exact Metric.sphere_disjoint_ball.notMem_of_mem_left hx

theorem IsSolution.exists_continuous_boundary_extension_of_representative
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    {S : Set V} (hS : IsOpen S) (hSR : S ⊆ Metric.ball (0 : V) R)
    {v : V → ℝ} (hv : ContinuousOn v S) (huv : u =ᵐ[volume.restrict S] v) :
    ∃ w : V → ℝ, ContDiffOn ℝ ∞ w (Metric.ball (0 : V) R) ∧
      ContinuousOn w (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] w ∧ EqOn w v S ∧
      ∀ x ∈ Metric.sphere (0 : V) R, w x = x j := by
  obtain ⟨w, hws, hwc, huw, hwbd⟩ :=
    hu.exists_continuous_closedBall_representative_of_coordinate_trace hd hR B hAB j ht
  have huwS : u =ᵐ[volume.restrict S] w :=
    huw.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hSR le_rfl))
  exact ⟨w, hws, hwc, huw,
    Measure.eqOn_open_of_ae_eq (huwS.symm.trans huv) hS (hws.continuousOn.mono hSR) hv, hwbd⟩

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.exists_smooth_representative_stream_function
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff 2 Ω} {u : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hcoeff : EqOn A.a B.a Ω) {c : V} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω) :
    ∃ v s : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball c r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball c r) ∧
      u =ᵐ[volume.restrict (Metric.ball c r)] v ∧
      HasWeakDiv 0 (fun x => matMulE (A.a x) (smoothGradField v x)) (Metric.ball c r) ∧
      ∀ x ∈ Metric.ball c r,
        HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x := by
  obtain ⟨v, hv, huv, hdiv⟩ := hu.exists_smooth_representative_hasWeakDiv hΩ B hcoeff hr hsub
  have hflux : ContDiffOn ℝ ∞ (fun x => matMulE (A.a x) (smoothGradField v x))
      (Metric.ball c r) := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ j, A.a x i j *
      fderiv ℝ v x (EuclideanSpace.single j 1)) (Metric.ball c r)
    apply ContDiffOn.sum
    intro j _
    have hc : ContDiffOn ℝ ∞ (fun x => A.a x i j) (Metric.ball c r) :=
      (B.smooth_a i j).contDiffOn.congr (fun x hx =>
        congrFun (congrFun (hcoeff (hsub (Metric.ball_subset_closedBall hx))) i) j)
    exact hc.mul
      ((hv.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const)
  obtain ⟨s, hs, hds⟩ := exists_stream_function_of_hasWeakDiv_zero Metric.isOpen_ball
    (convex_ball c r) hflux hdiv
  exact ⟨v, s, hv, hs, huv, hdiv, hds⟩

end DeGiorgi

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem beltrami_eq_of_conductivity_conjugate
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (L : ℂ →L[ℝ] ℂ)
    (hx : (L 1).im = -((planarConductivity a b c).mulVec ![(L 1).re, (L Complex.I).re]) 1)
    (hy : (L Complex.I).im =
      ((planarConductivity a b c).mulVec ![(L 1).re, (L Complex.I).re]) 0) :
    complexAntilinearPart L = beltramiCoefficient a b c * complexLinearPart L := by
  have hb : 0 < b := by nlinarith [sq_nonneg c]
  have hd := Real.sqrt_pos.mpr hdet
  have hd2 := Real.sq_sqrt hdet.le
  have ht : 0 < a + b + 2 * Real.sqrt (a * b - c ^ 2) := by positivity
  have hx' : (L 1).im = (c * (L 1).re - a * (L Complex.I).re) /
      Real.sqrt (a * b - c ^ 2) := by
    rw [hx]
    simp [planarConductivity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  have hy' : (L Complex.I).im = (b * (L 1).re - c * (L Complex.I).re) /
      Real.sqrt (a * b - c ^ 2) := by
    rw [hy]
    simp [planarConductivity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  have he : (a + b + 2 * Real.sqrt (a * b - c ^ 2) : ℂ) * complexAntilinearPart L =
      ((a - b : ℝ) + (2 * c : ℝ) * Complex.I) * complexLinearPart L := by
    apply Complex.ext <;>
      simp [complexAntilinearPart, complexLinearPart, Complex.mul_re, Complex.mul_im, hx', hy'] <;>
      field_simp [hd.ne']
    · linear_combination 2 * (L 1).re * hd2
    · linear_combination 2 * (L Complex.I).re * hd2
  have htC : (a + b + 2 * Real.sqrt (a * b - c ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast ht.ne'
  apply (mul_left_cancel₀ htC)
  rw [he]
  simp only [beltramiCoefficient, div_eq_mul_inv, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [htC]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem beltrami_fderiv_of_conductivity_stream
    {v s : V → ℝ} {z : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (planarConductivity a b c)
        (DeGiorgi.smoothGradField v x)) (Complex.orthonormalBasisOneI.repr z))
      (Complex.orthonormalBasisOneI.repr z)) :
    complexAntilinearPart (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
      beltramiCoefficient a b c * complexLinearPart (fderiv ℝ (fun w =>
        (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
          (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hU := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv.hasFDerivAt).comp z he
  have hS := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs).comp z he
  have hW := (hU.add (hS.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hW
  have he0 : e 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he1 : e Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e]
  apply beltrami_eq_of_conductivity_conjugate ha hdet
  · rw [hW]
    simp [ContinuousLinearMap.comp_apply, planarFluxForm,
      e, DeGiorgi.matMulE_apply, DeGiorgi.smoothGradField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]
  · rw [hW]
    simp [ContinuousLinearMap.comp_apply, planarFluxForm,
      e, DeGiorgi.matMulE_apply, DeGiorgi.smoothGradField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_smooth_stream_of_smooth_representative
    {Ω : Set V} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {A : DeGiorgi.EllipticCoeff 2 Ω} {u v : V → ℝ} (hu : DeGiorgi.IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V)) (hAB : EqOn A.a B.a Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    ∃ s : V → ℝ, ContDiffOn ℝ ∞ s Ω ∧ ∀ x ∈ Ω,
      HasFDerivAt s (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y)
        (DeGiorgi.smoothGradField v y)) x) x := by
  have hflux := DeGiorgi.contDiffOn_matMulE_smoothGradField (n := ∞) hΩ
    (fun i j => (B.smooth_a i j).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) j))
    (by simpa only [ENat.coe_top_add_one] using hv)
  exact exists_stream_function_of_hasWeakDiv_zero hΩ hc hflux
    (hu.hasWeakDiv_smooth_representative hΩ (hv.of_le (by norm_cast)) huv)

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.exists_dirichlet_stream_boundary_extension
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin 2)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∃ v₁ s₁ : V → ℝ, ContDiffOn ℝ ∞ v₁ (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ s₁ (Metric.ball (0 : V) R) ∧
      ContinuousOn v₁ (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v₁ ∧
      EqOn v₁ v (Metric.ball (0 : V) r) ∧ EqOn s₁ s (Metric.ball (0 : V) r) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, v₁ x = x j) ∧
      ∀ x ∈ Metric.ball (0 : V) R,
        HasFDerivAt s₁ (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v₁ y)) x) x := by
  have hR : 0 < R := hr.trans_le hrR
  have hsub : Metric.ball (0 : V) r ⊆ Metric.ball (0 : V) R := Metric.ball_subset_ball hrR
  obtain ⟨v₁, hv₁, hvc, huv₁, heq, hvbd⟩ :=
    hu.exists_continuous_boundary_extension_of_representative (by norm_num) hR B hAB j ht
      Metric.isOpen_ball hsub hv huv
  let F := fun x => matMulE (A.a x) (smoothGradField v₁ x)
  have hF := contDiffOn_matMulE_smoothGradField (n := ∞) Metric.isOpen_ball
    (fun i l => (B.smooth_a i l).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) l))
    (by simpa only [ENat.coe_top_add_one] using hv₁)
  have hFs : ∀ x ∈ Metric.ball (0 : V) r, HasFDerivAt s (planarFluxForm F x) x := by
    intro x hx
    have hnear : v₁ =ᶠ[𝓝 x] v :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (0 : V) r from Metric.isOpen_ball.mem_nhds hx).mono
        (fun y hy => heq hy)
    have hgrad : smoothGradField v₁ x = smoothGradField v x := by
      ext l
      exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) hnear.fderiv_eq
    have hh := hs x hx
    simpa only [planarFluxForm, F, hgrad] using hh
  obtain ⟨s₁, hs₁, hseq, hds₁⟩ := exists_stream_function_extension_of_hasWeakDiv_zero
    Metric.isOpen_ball (convex_ball (0 : V) R) Metric.isOpen_ball
    (convex_ball (0 : V) r).isPreconnected hsub (Metric.mem_ball_self hr) hF
    (hu.hasWeakDiv_smooth_representative Metric.isOpen_ball (hv₁.of_le (by norm_cast)) huv₁) hFs
  exact ⟨v₁, s₁, hv₁, hs₁, hvc, huv₁, heq, hseq, hvbd, hds₁⟩

end DeGiorgi

end

end

section

noncomputable section

open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem planarConductivity_eq_of_isSymm_det_eq_one
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hdet : A.det = 1) :
    planarConductivity (A 1 1) (A 0 0) (-A 0 1) = A := by
  have hcross : A 1 0 = A 0 1 := hA.apply 0 1
  have hd : A 1 1 * A 0 0 - (-A 0 1) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  rw [planarConductivity, hd, Real.sqrt_one, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcross]

theorem det_fderiv_eq_gradient_dot_flux_of_stream
    {v s : V → ℝ} {F : V → V} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s (planarFluxForm F (Complex.orthonormalBasisOneI.repr z))
      (Complex.orthonormalBasisOneI.repr z)) :
    (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det =
      dotProduct (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp
        (F (Complex.orthonormalBasisOneI.repr z)).ofLp := by
  let e := Complex.orthonormalBasisOneI.repr
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hU := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv.hasFDerivAt).comp z he
  have hS := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs).comp z he
  have hW := (hU.add (hS.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hW
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  rw [hW]
  have he0 : e 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he1 : e Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e]
  simp [planarFluxForm, e, DeGiorgi.smoothGradField,
    dotProduct, Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]

theorem det_fderiv_eq_gradient_dot_conductivity_mulVec_of_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z)) :
    (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det =
      dotProduct (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp
        ((A (Complex.orthonormalBasisOneI.repr z)).mulVec
          (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp) := by
  rw [det_fderiv_eq_gradient_dot_flux_of_stream hv hs, DeGiorgi.matMulE_ofLp]

theorem det_fderiv_pos_of_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hgrad : DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z) ≠ 0) :
    0 < (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  rw [det_fderiv_eq_gradient_dot_conductivity_mulVec_of_stream hv hs]
  have hne : (DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z)).ofLp ≠ 0 := by
    intro he
    apply hgrad
    ext i
    exact congrFun he i
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne

theorem beltrami_fderiv_of_unit_determinant_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hdet : (A (Complex.orthonormalBasisOneI.repr z)).det = 1)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z)) :
    complexAntilinearPart (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
      beltramiCoefficient (A (Complex.orthonormalBasisOneI.repr z) 1 1)
        (A (Complex.orthonormalBasisOneI.repr z) 0 0)
        (-A (Complex.orthonormalBasisOneI.repr z) 0 1) *
          complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  let P := A (Complex.orthonormalBasisOneI.repr z)
  have hsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hd : P 1 1 * P 0 0 - (-P 0 1) ^ 2 = 1 := by
    have hcross := hsym.apply 0 1
    change P.det = 1 at hdet
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  apply beltrami_fderiv_of_conductivity_stream hA.diag_pos (by rw [hd]; norm_num) hv
  have hmat := planarConductivity_eq_of_isSymm_det_eq_one hsym hdet
  dsimp only [P] at hmat
  simpa only [planarFluxForm, hmat] using hs

theorem exists_localInverse_of_conductivity_stream
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ}
    {Ω : Set V} {n : ℕ∞ω} (hn : n ≠ 0) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ n v Ω) (hs : ContDiffOn ℝ n s Ω)
    {z : ℂ} (hz : Complex.orthonormalBasisOneI.repr z ∈ Ω)
    (hA : (A (Complex.orthonormalBasisOneI.repr z)).PosDef)
    (hstream : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hgrad : DeGiorgi.smoothGradField v (Complex.orthonormalBasisOneI.repr z) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ e.source ⊆ Complex.orthonormalBasisOneI.repr ⁻¹' Ω ∧
      ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target ∧
      ∀ w, e w = (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I := by
  let w : ℂ → ℂ := fun t => (v (Complex.orthonormalBasisOneI.repr t) : ℂ) +
    (s (Complex.orthonormalBasisOneI.repr t) : ℂ) * Complex.I
  let U : Set ℂ := Complex.orthonormalBasisOneI.repr ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage Complex.orthonormalBasisOneI.repr.continuous
  have he : ContDiffOn ℝ n Complex.orthonormalBasisOneI.repr U :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffOn
  have hv' := hv.comp he (fun t ht => ht)
  have hs' := hs.comp he (fun t ht => ht)
  have hw : ContDiffOn ℝ n w U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hv').add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hs').mul contDiffOn_const)
  have hvz := (hv.differentiableOn hn).differentiableAt (hΩ.mem_nhds hz)
  have hdet : (fderiv ℝ w z).toLinearMap.det ≠ 0 :=
    ne_of_gt (det_fderiv_pos_of_conductivity_stream hA hvz hstream hgrad)
  let L := (fderiv ℝ w z).toContinuousLinearEquivOfDetNeZero hdet
  have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ w z := by
    simp only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  have hd : HasFDerivAt w (L : ℂ →L[ℝ] ℂ) z := by
    rw [hL]
    exact ((hw.differentiableOn hn).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  exact exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero hn hw hU hz hd

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem fderiv_complex_stream_eq_zero_of_fderiv_eq_zero
    {A : V → Matrix (Fin 2) (Fin 2) ℝ} {v s : V → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s (planarFluxForm
      (fun x => DeGiorgi.matMulE (A x) (DeGiorgi.smoothGradField v x))
        (Complex.orthonormalBasisOneI.repr z)) (Complex.orthonormalBasisOneI.repr z))
    (hcrit : fderiv ℝ v (Complex.orthonormalBasisOneI.repr z) = 0) :
    fderiv ℝ (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z = 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  have hG : DeGiorgi.smoothGradField v (e z) = 0 := by
    ext i
    change fderiv ℝ v (e z) (EuclideanSpace.single i 1) = 0
    rw [hcrit, zero_apply]
  have hF : planarFluxForm (fun x => DeGiorgi.matMulE (A x)
      (DeGiorgi.smoothGradField v x)) (e z) = 0 := by
    simp only [planarFluxForm, hG, DeGiorgi.matMulE]
    ext x
    simp
  have hs0 : HasFDerivAt s (0 : V →L[ℝ] ℝ) (e z) := hF ▸ hs
  have hv0 : HasFDerivAt v (0 : V →L[ℝ] ℝ) (e z) := hcrit ▸ hv.hasFDerivAt
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hvC := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv0).comp z he
  have hsC := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs0).comp z he
  have hh := (hvC.add (hsC.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hh
  simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    smul_zero, add_zero] using hh

theorem not_constant_complex_stream_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {v s : V → ℝ}
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0) :
    ¬ ∃ c : ℂ, EqOn (fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
      (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I)
        (fun _ => c) (Metric.ball (0 : ℂ) R) := by
  rintro ⟨c, heq⟩
  let e := Complex.orthonormalBasisOneI.repr
  have hvconst : EqOn v (fun _ => c.re) (Metric.ball (0 : V) R) := by
    intro y hy
    have heym : e.symm y ∈ Metric.ball (0 : ℂ) R := by simpa using hy
    have hh := congrArg Complex.re (heq heym)
    simpa only [← show e = Complex.orthonormalBasisOneI.repr from rfl,
      LinearIsometryEquiv.apply_symm_apply, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_self, add_zero] using hh
  have hvclosed : EqOn v (fun _ => c.re) (Metric.closedBall (0 : V) R) :=
    hvconst.of_subset_closure hc continuousOn_const Metric.ball_subset_closedBall
      (by rw [closure_ball (0 : V) hR.ne'])
  have hp : EuclideanSpace.single (0 : Fin 2) R ∈ Metric.sphere (0 : V) R := by
    simp [Real.norm_eq_abs, abs_of_pos hR]
  have hn : EuclideanSpace.single (0 : Fin 2) (-R) ∈ Metric.sphere (0 : V) R := by
    simp [Real.norm_eq_abs, abs_of_pos hR]
  have hp' := (hvclosed (Metric.sphere_subset_closedBall hp)).symm.trans (hbd _ hp)
  have hn' := (hvclosed (Metric.sphere_subset_closedBall hn)).symm.trans (hbd _ hn)
  simp only [PiLp.single_apply, ite_true] at hp' hn'
  linarith

end DifferentialGeometry.Analysis

end

end
