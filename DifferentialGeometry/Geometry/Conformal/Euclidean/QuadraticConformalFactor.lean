/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Ext
public import DifferentialGeometry.Geometry.Conformal.Euclidean.CoordinateDependence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DifferentialGeometry.Analysis.Calculus.Hessian.Quadratic

@[expose] public section

open RealInnerProductSpace InnerProductSpace Filter Metric
open scoped Topology

namespace DifferentialGeometry.LiouvilleQuadratic

open DifferentialGeometry.LiouvilleRigidity DifferentialGeometry.LiouvilleIntegration

noncomputable section

variable {m : ℕ}

abbrev dρ (hm : 3 ≤ m) (F : EuclideanModelSpace m → EuclideanModelSpace m) (j : Fin m) (z : EuclideanModelSpace m) : ℝ :=
  fderiv ℝ (recipConfFactor hm F) z (stdBasis m j)

abbrev ddρ (hm : 3 ≤ m) (F : EuclideanModelSpace m → EuclideanModelSpace m) (j : Fin m) (z : EuclideanModelSpace m) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (stdBasis m j)) z (stdBasis m j)

theorem coord_stdBasis_self (k : Fin m) : (stdBasis m k : EuclideanModelSpace m) k = 1 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply]

theorem coord_stdBasis_of_ne {j k : Fin m} (h : j ≠ k) : (stdBasis m k : EuclideanModelSpace m) j = 0 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply, h]

theorem inner_stdBasis_left (k : Fin m) (w : EuclideanModelSpace m) : ⟪stdBasis m k, w⟫_ℝ = w k := by
  rw [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

theorem inner_stdBasis_right (k : Fin m) (w : EuclideanModelSpace m) : ⟪w, stdBasis m k⟫_ℝ = w k := by
  rw [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp

theorem norm_stdBasis (k : Fin m) : ‖stdBasis m k‖ = 1 := (stdBasis m).orthonormal.1 k

theorem abs_coord_sub_le (k : Fin m) (x c : EuclideanModelSpace m) : |x k - c k| ≤ ‖x - c‖ := by
  rw [show x k - c k = (x - c) k from rfl, ← inner_stdBasis_right k (x - c)]
  calc |⟪x - c, stdBasis m k⟫_ℝ| ≤ ‖x - c‖ * ‖stdBasis m k‖ := abs_real_inner_le_norm _ _
  _ = ‖x - c‖ := by rw [norm_stdBasis, mul_one]

theorem affine_mem_ball {c : EuclideanModelSpace m} {k : Fin m} {r : ℝ} {t : ℝ}
    (ht : |t - c k| < r) : c + (t - c k) • stdBasis m k ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_stdBasis, mul_one,
    Real.norm_eq_abs]
  exact ht

theorem affine_coord_self {c : EuclideanModelSpace m} {k : Fin m} (t : ℝ) :
    (c + (t - c k) • stdBasis m k : EuclideanModelSpace m) k = t := by
  change c k + (t - c k) * (stdBasis m k : EuclideanModelSpace m) k = t
  rw [coord_stdBasis_self]; ring

theorem affine_coord_of_ne {c : EuclideanModelSpace m} {j k : Fin m} (h : j ≠ k) (t : ℝ) :
    (c + (t - c k) • stdBasis m k : EuclideanModelSpace m) j = c j := by
  change c j + (t - c k) * (stdBasis m k : EuclideanModelSpace m) j = c j
  rw [coord_stdBasis_of_ne h]; ring

theorem exists_ne_index {m : ℕ} (hm2 : 2 ≤ m) (k : Fin m) : ∃ a : Fin m, a ≠ k := by
  have h2 : 1 < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a₁, a₂, -, -, ha₁₂⟩ := Finset.one_lt_card_iff.mp h2
  by_cases h : a₁ = k
  · exact ⟨a₂, fun ha2k => ha₁₂ (h.trans ha2k.symm)⟩
  · exact ⟨a₁, h⟩

theorem sum_coord_stdBasis (v : EuclideanModelSpace m) : ∑ i, (v i) • stdBasis m i = v := coord_expand v

theorem clm2_eq_zero_of_stdBasis (B : EuclideanModelSpace m →L[ℝ] (EuclideanModelSpace m →L[ℝ] EuclideanModelSpace m))
    (h : ∀ i j : Fin m, B (stdBasis m j) (stdBasis m i) = 0) (v w : EuclideanModelSpace m) :
    B v w = 0 := by
  conv_lhs => rw [← sum_coord_stdBasis v, ← sum_coord_stdBasis w]
  rw [map_sum]
  simp_rw [map_smul]
  have step : ∀ x : Fin m, (B (∑ j, (v j) • stdBasis m j)) (stdBasis m x) = 0 := by
    intro x
    rw [map_sum, sum_apply]
    simp_rw [map_smul, smul_apply]
    simp_rw [h]
    simp
  simp_rw [step]
  simp

theorem hasDerivAt_profile (g : EuclideanModelSpace m → ℝ) {c : EuclideanModelSpace m} {r : ℝ} {k : Fin m}
    (hdiff : DifferentiableOn ℝ g (Metric.ball c r)) {t : ℝ} (ht : |t - c k| < r) :
    HasDerivAt (fun s => g (c + (s - c k) • stdBasis m k))
      (fderiv ℝ g (c + (t - c k) • stdBasis m k) (stdBasis m k)) t := by
  have hσ : HasDerivAt (fun s => c + (s - c k) • stdBasis m k) (stdBasis m k) t := by
    have heq : (fun s : ℝ => c + (s - c k) • stdBasis m k)
        = fun s => (c - (c k) • stdBasis m k) + s • stdBasis m k := by
      funext s; module
    rw [heq]; exact hasDerivAt_affine _ _ _
  have hmem : c + (t - c k) • stdBasis m k ∈ Metric.ball c r := affine_mem_ball ht
  have hgAt : DifferentiableAt ℝ g (c + (t - c k) • stdBasis m k) :=
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  exact hgAt.hasFDerivAt.comp_hasDerivAt t hσ

theorem fderiv_eq_of_mem_ball_of_coord_eq {g : EuclideanModelSpace m → ℝ} {c : EuclideanModelSpace m} {r : ℝ} {k : Fin m}
    (hdiff : DifferentiableOn ℝ g (Metric.ball c r))
    (hfac : ∀ x y : EuclideanModelSpace m, x ∈ Metric.ball c r → y ∈ Metric.ball c r → x k = y k → g x = g y)
    {z w : EuclideanModelSpace m} (hz : z ∈ Metric.ball c r) (hw : w ∈ Metric.ball c r) (hzw : z k = w k)
    (v : EuclideanModelSpace m) :
    fderiv ℝ g z v = fderiv ℝ g w v := by
  have hev : (fun u => g (z + u)) =ᶠ[𝓝 (0 : EuclideanModelSpace m)] fun u => g (w + u) := by
    have hTz : Tendsto (fun u => z + u) (𝓝 0) (𝓝 z) :=
      (continuous_const.add continuous_id).tendsto' 0 z (add_zero z)
    have hTw : Tendsto (fun u => w + u) (𝓝 0) (𝓝 w) :=
      (continuous_const.add continuous_id).tendsto' 0 w (add_zero w)
    have hz' : ∀ᶠ u in 𝓝 (0 : EuclideanModelSpace m), z + u ∈ Metric.ball c r :=
      hTz.eventually (Metric.isOpen_ball.mem_nhds hz)
    have hw' : ∀ᶠ u in 𝓝 (0 : EuclideanModelSpace m), w + u ∈ Metric.ball c r :=
      hTw.eventually (Metric.isOpen_ball.mem_nhds hw)
    filter_upwards [hz', hw'] with u hzu hwu
    exact hfac _ _ hzu hwu (by change z k + u k = w k + u k; rw [hzw])
  have hzf : HasFDerivAt (fun u => g (z + u)) (fderiv ℝ g z) 0 := by
    have hgz : HasFDerivAt g (fderiv ℝ g z) z :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt
    have hgz' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : EuclideanModelSpace m)) := by
      rw [add_zero]; exact hgz
    have htr : HasFDerivAt (fun u : EuclideanModelSpace m => z + u) (ContinuousLinearMap.id ℝ (EuclideanModelSpace m)) 0 := by
      simpa using (hasFDerivAt_id (0 : EuclideanModelSpace m)).const_add z
    have hcomp := hgz'.comp 0 htr
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hwf : HasFDerivAt (fun u => g (w + u)) (fderiv ℝ g w) 0 := by
    have hgw : HasFDerivAt g (fderiv ℝ g w) w :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasFDerivAt
    have hgw' : HasFDerivAt g (fderiv ℝ g w) (w + (0 : EuclideanModelSpace m)) := by
      rw [add_zero]; exact hgw
    have htr : HasFDerivAt (fun u : EuclideanModelSpace m => w + u) (ContinuousLinearMap.id ℝ (EuclideanModelSpace m)) 0 := by
      simpa using (hasFDerivAt_id (0 : EuclideanModelSpace m)).const_add w
    have hcomp := hgw'.comp 0 htr
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have heq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
  rw [hzf.fderiv, hwf.fderiv] at heq
  exact congrFun (congrArg DFunLike.coe heq) v

theorem inner_sum_smul_stdBasis (B : Fin m → ℝ) (l : Fin m) :
    ⟪∑ j, B j • stdBasis m j, stdBasis m l⟫_ℝ = B l := by
  rw [sum_inner]
  simp_rw [real_inner_smul_left, OrthonormalBasis.inner_eq_ite]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem inner_sum_smul_stdBasis_right (B : Fin m → ℝ) (v : EuclideanModelSpace m) :
    ⟪∑ j, B j • stdBasis m j, v⟫_ℝ = ∑ l, B l * v l := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro l _
  rw [real_inner_smul_left, inner_stdBasis_left]

theorem normSq_sum_smul_stdBasis (B : Fin m → ℝ) :
    ‖∑ j, B j • stdBasis m j‖^2 = ∑ l, (B l)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [inner_sum]
  simp_rw [real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_sum_smul_stdBasis B l, pow_two]

theorem norm_sq_eq_sum (v : EuclideanModelSpace m) : ‖v‖^2 = ∑ i, (v i)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  simp [pow_two]

theorem normSq_eq_sum_inner (v : EuclideanModelSpace m) : ‖v‖^2 = ∑ l, (⟪v, stdBasis m l⟫_ℝ)^2 := by
  conv_lhs => rw [← (stdBasis m).sum_repr v]
  rw [normSq_sum_smul_stdBasis]
  apply Finset.sum_congr rfl
  intro l _
  rw [(stdBasis m).repr_apply_apply, real_inner_comm]

theorem inner_eq_sum_coord (v w : EuclideanModelSpace m) : ⟪v, w⟫_ℝ = ∑ l, ⟪v, stdBasis m l⟫_ℝ * (w l) := by
  conv_lhs => rw [← (stdBasis m).sum_repr v]
  rw [inner_sum_smul_stdBasis_right]
  apply Finset.sum_congr rfl
  intro l _
  rw [(stdBasis m).repr_apply_apply, real_inner_comm]

private theorem bilin_stdBasis_eq_smul_inner
    {H : EuclideanModelSpace m →L[ℝ] EuclideanModelSpace m →L[ℝ] ℝ} {A : ℝ}
    (hdiag : ∀ i, H (stdBasis m i) (stdBasis m i) = A)
    (hoff : ∀ i j, i ≠ j → H (stdBasis m i) (stdBasis m j) = 0)
    (v w : EuclideanModelSpace m) : H v w = A * inner ℝ v w := by
  have hexp : H v w =
      ∑ j, ∑ i, v i * (w j * H (stdBasis m i) (stdBasis m j)) := by
    conv_lhs => rw [← sum_coord_stdBasis v]
    rw [map_sum]
    rw [sum_apply]
    simp_rw [map_smul, smul_apply, smul_eq_mul]
    conv_lhs => rw [← sum_coord_stdBasis w]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hexp]
  have hinner : (∑ j, v j * w j) = inner ℝ v w := by
    rw [inner_eq_sum_coord]
    simp_rw [inner_stdBasis_right]
  rw [← hinner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [hdiag j]
    ring
  · intro i _ hij
    rw [hoff i j hij]
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable (hm : 3 ≤ m) (F : EuclideanModelSpace m → EuclideanModelSpace m) (hF : ContDiff ℝ 3 F) {U : Set (EuclideanModelSpace m)}
  (hconf : ∀ x ∈ U, IsConformalMap (fderiv ℝ F x)) (hU : IsOpen U)

private theorem contDiffAt_recipConfFactor
    (hF : ContDiff ℝ 3 F)
    (hconf : ∀ x ∈ U, IsConformalMap (fderiv ℝ F x))
    {x : EuclideanModelSpace m} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (recipConfFactor hm F) x := by
  have hsq : ContDiffAt ℝ 2 (confFactorSq hm F) x :=
    (contDiff_confFactorSq hm F hF).contDiffAt
  exact (Real.contDiffAt_rpow_const_of_ne (x := confFactorSq hm F x)
    (p := -(1 / 2 : ℝ)) (n := (2 : WithTop ℕ∞))
    (confFactorSq_pos hm F hconf hx).ne').comp x hsq

private theorem recipConfFactor_hessian_eq_smul
    (hF : ContDiff ℝ 3 F)
    (hconf : ∀ x ∈ U, IsConformalMap (fderiv ℝ F x))
    (hU : IsOpen U) {x : EuclideanModelSpace m} (hx : x ∈ U) :
    ∃ A : ℝ, ∀ v w : EuclideanModelSpace m,
      fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x v w = A * inner ℝ v w := by
  classical
  have hcd := contDiffAt_recipConfFactor (hm := hm) (F := F) (hF := hF) (hconf := hconf) (hx := hx)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ (recipConfFactor hm F)) x :=
    hcd.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (recipConfFactor hm F)) x :=
    hdf.differentiableAt (by norm_num)
  let e := stdBasis m
  let j0 : Fin m := ⟨0, by omega⟩
  refine ⟨fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (e j0)) x
    (e j0), ?_⟩
  have hdiag : ∀ i, fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x (e i) (e i) =
      fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (e j0)) x (e j0) := by
    intro i
    calc fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x (e i) (e i)
        = fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (e i)) x
            (e i) :=
          (DifferentialGeometry.Analysis.Calculus.fderiv_clm_apply_const hdiff
            (e i) (e i)).symm
      _ = fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (e j0)) x
            (e j0) := recipConfFactor_diag hm F hF hconf hU hx i j0
  have hoff : ∀ i j, i ≠ j →
      fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x (e i) (e j) = 0 := by
    intro i j hij
    calc fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x (e i) (e j)
        = fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (e j)) x
            (e i) :=
          (DifferentialGeometry.Analysis.Calculus.fderiv_clm_apply_const hdiff
            (e j) (e i)).symm
      _ = 0 := recipConfFactor_offdiag hm F hF hconf hU hx hij
  intro v w
  exact bilin_stdBasis_eq_smul_inner hdiag hoff v w

include hF hconf hU

theorem recipPartial_factoring {c : EuclideanModelSpace m} {r : ℝ} (_hr : 0 < r)
    (hball : Metric.ball c r ⊆ U) (k : Fin m)
    {x y : EuclideanModelSpace m} (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) (hk : x k = y k) :
    dρ hm F k x = dρ hm F k y := by
  have hdiff : DifferentiableOn ℝ (dρ hm F k) (Metric.ball c r) :=
    (differentiableOn_recipPartial hm F hF hconf k).mono hball
  have hzero : ∀ z ∈ Metric.ball c r, ∀ j : Fin m, j ≠ k →
      fderiv ℝ (dρ hm F k) z (stdBasis m j) = 0 :=
    fun z hz j hjk => recipConfFactor_offdiag hm F hF hconf hU (hball hz) hjk
  exact eq_of_forall_fderiv_basis_ne_eq_zero Metric.isOpen_ball (convex_ball c r) hdiff hzero hx hy hk

theorem ddρ_const {c : EuclideanModelSpace m} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    {z : EuclideanModelSpace m} (hz : z ∈ Metric.ball c r) (k : Fin m) :
    ddρ hm F k z = ddρ hm F k c := by
  have hdiff : ∀ j, DifferentiableOn ℝ (dρ hm F j) (Metric.ball c r) :=
    fun j => (differentiableOn_recipPartial hm F hF hconf j).mono hball
  have hfac : ∀ j, ∀ x y : EuclideanModelSpace m, x ∈ Metric.ball c r → y ∈ Metric.ball c r → x j = y j →
      dρ hm F j x = dρ hm F j y :=
    fun j x y hx hy hj => recipPartial_factoring hm F hF hconf hU hr hball j hx hy hj
  obtain ⟨a, hak⟩ := exists_ne_index (by omega : 2 ≤ m) k
  have hwmem : c + (z k - c k) • stdBasis m k ∈ Metric.ball c r :=
    affine_mem_ball (lt_of_le_of_lt (abs_coord_sub_le k z c)
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz))
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have h1 : ddρ hm F k z
      = ddρ hm F k (c + (z k - c k) • stdBasis m k) :=
    fderiv_eq_of_mem_ball_of_coord_eq (hdiff k) (hfac k) hz hwmem
      (affine_coord_self (z k)).symm (stdBasis m k)
  have h2 : ddρ hm F k (c + (z k - c k) • stdBasis m k)
      = ddρ hm F a (c + (z k - c k) • stdBasis m k) :=
    recipConfFactor_diag hm F hF hconf hU (hball hwmem) k a
  have h3 : ddρ hm F a (c + (z k - c k) • stdBasis m k) = ddρ hm F a c :=
    fderiv_eq_of_mem_ball_of_coord_eq (hdiff a) (hfac a) hwmem hc
      (affine_coord_of_ne hak (z k)) (stdBasis m a)
  have h4 : ddρ hm F a c = ddρ hm F k c :=
    recipConfFactor_diag hm F hF hconf hU (hball hc) a k
  exact h1.trans (h2.trans (h3.trans h4))

theorem dρ_affine {c : EuclideanModelSpace m} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (k : Fin m) {z : EuclideanModelSpace m} (hz : z ∈ Metric.ball c r) :
    dρ hm F k z = (ddρ hm F k c) * (z k) + (dρ hm F k c - ddρ hm F k c * (c k)) := by
  have hdiffk : DifferentiableOn ℝ (dρ hm F k) (Metric.ball c r) :=
    (differentiableOn_recipPartial hm F hF hconf k).mono hball
  have Ioo_of_abs : ∀ t : ℝ, |t - c k| < r ↔ t ∈ Set.Ioo (c k - r) (c k + r) := by
    intro t
    rw [Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hpdiff : DifferentiableOn ℝ
      (fun s => dρ hm F k (c + (s - c k) • stdBasis m k)) (Set.Ioo (c k - r) (c k + r)) := by
    intro t ht
    exact (hasDerivAt_profile (dρ hm F k) hdiffk
      ((Ioo_of_abs t).mpr ht)).differentiableAt.differentiableWithinAt
  have hpder : ∀ t ∈ Set.Ioo (c k - r) (c k + r),
      deriv (fun s => dρ hm F k (c + (s - c k) • stdBasis m k)) t = ddρ hm F k c := by
    intro t ht
    have ht' : |t - c k| < r := (Ioo_of_abs t).mpr ht
    rw [(hasDerivAt_profile (dρ hm F k) hdiffk ht').deriv]
    exact ddρ_const hm F hF hconf hU hr hball (affine_mem_ball ht') k
  have hck : c k ∈ Set.Ioo (c k - r) (c k + r) := by
    rw [Set.mem_Ioo]; constructor <;> linarith [hr]
  have hEq : Set.EqOn (fun s => dρ hm F k (c + (s - c k) • stdBasis m k))
      (fun s => (ddρ hm F k c) * s + (dρ hm F k c - ddρ hm F k c * (c k)))
      (Set.Ioo (c k - r) (c k + r)) := by
    apply IsOpen.eqOn_of_deriv_eq isOpen_Ioo (convex_Ioo _ _).isPreconnected hpdiff
    · exact ((differentiable_id.const_mul _).add (differentiable_const _)).differentiableOn
    · intro t ht
      rw [hpder t ht]
      have h3 := ((hasDerivAt_id t).const_mul (ddρ hm F k c)).add
        (hasDerivAt_const t (dρ hm F k c - ddρ hm F k c * (c k)))
      rw [mul_one, add_zero] at h3
      exact h3.deriv.symm
    · exact hck
    · show dρ hm F k (c + (c k - c k) • stdBasis m k)
        = (ddρ hm F k c) * (c k) + (dρ hm F k c - ddρ hm F k c * (c k))
      rw [sub_self, zero_smul, add_zero]; ring
  have hzk : z k ∈ Set.Ioo (c k - r) (c k + r) := by
    rw [← Ioo_of_abs]
    exact lt_of_le_of_lt (abs_coord_sub_le k z c)
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz)
  have h1 : dρ hm F k z = dρ hm F k (c + (z k - c k) • stdBasis m k) :=
    recipPartial_factoring hm F hF hconf hU hr hball k hz
      (affine_mem_ball (lt_of_le_of_lt (abs_coord_sub_le k z c)
        (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz))) (affine_coord_self (z k)).symm
  rw [h1]
  exact hEq hzk

theorem recipConfFactor_quadratic {c : EuclideanModelSpace m} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ U) :
    ∃ A a₀ : ℝ, ∃ Bv : EuclideanModelSpace m,
      (∀ z ∈ Metric.ball c r, recipConfFactor hm F z = (A / 2) * ‖z‖^2 + ⟪Bv, z⟫_ℝ + a₀)
      ∧ (∀ z ∈ Metric.ball c r, ∀ j, dρ hm F j z = A * (z j) + ⟪Bv, stdBasis m j⟫_ℝ)
      ∧ (∀ z ∈ Metric.ball c r, ∀ j, ddρ hm F j z = A) := by
  have _ : 0 < r := hr
  have hρcd : ContDiffOn ℝ 2 (recipConfFactor hm F) (Metric.ball c r) :=
    fun x hx => (contDiffAt_recipConfFactor (hm := hm) (F := F) (hF := hF) (hconf := hconf) (hx := hball hx)).contDiffWithinAt
  have hH : ∀ x ∈ Metric.ball c r, ∃ A : ℝ, ∀ v w : EuclideanModelSpace m,
      fderiv ℝ (fderiv ℝ (recipConfFactor hm F)) x v w = A * inner ℝ v w :=
    fun x hx => recipConfFactor_hessian_eq_smul (hm := hm) (F := F) (hF := hF) (hconf := hconf) (hU := hU) (hx := hball hx)
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanModelSpace m) := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨A, Bv, a₀, hquad⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_quadratic_of_hessian_eq_smul_inner
      Metric.isOpen_ball (convex_ball c r).isPreconnected hdim hρcd hH
  refine ⟨A, a₀, Bv, hquad, ?_, ?_⟩
  · intro z hz j
    have heq : recipConfFactor hm F =ᶠ[𝓝 z]
        fun y => A / 2 * ‖y‖ ^ 2 + inner ℝ Bv y + a₀ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hquad
    calc dρ hm F j z
        = fderiv ℝ (recipConfFactor hm F) z (stdBasis m j) := rfl
      _ = fderiv ℝ (fun y => A / 2 * ‖y‖ ^ 2 + inner ℝ Bv y + a₀) z
            (stdBasis m j) := by rw [heq.fderiv_eq]
      _ = (A • innerSL ℝ z + innerSL ℝ Bv) (stdBasis m j) := by
            rw [DifferentialGeometry.Analysis.Calculus.fderiv_quadratic]
      _ = A * z j + inner ℝ Bv (stdBasis m j) := by
            simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
            rw [inner_stdBasis_right]
  · intro z hz j
    have hfun : (fun y => fderiv ℝ (recipConfFactor hm F) y (stdBasis m j))
        =ᶠ[𝓝 z] fun y => fderiv ℝ
          (fun x => A / 2 * ‖x‖ ^ 2 + inner ℝ Bv x + a₀) y (stdBasis m j) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      have hyeq : recipConfFactor hm F =ᶠ[𝓝 y]
          fun x => A / 2 * ‖x‖ ^ 2 + inner ℝ Bv x + a₀ :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) hquad
      rw [hyeq.fderiv_eq]
    calc ddρ hm F j z
        = fderiv ℝ
            (fun y => fderiv ℝ (recipConfFactor hm F) y (stdBasis m j)) z
              (stdBasis m j) := rfl
      _ = fderiv ℝ
            (fun y => fderiv ℝ
              (fun x => A / 2 * ‖x‖ ^ 2 + inner ℝ Bv x + a₀) y
                (stdBasis m j)) z (stdBasis m j) := by rw [hfun.fderiv_eq]
      _ = A := by
            have hcd : DifferentiableAt ℝ
                (fderiv ℝ (fun y : EuclideanModelSpace m =>
                  A / 2 * ‖y‖ ^ 2 + inner ℝ Bv y + a₀)) z := by
              have hfun2 : (fderiv ℝ (fun y : EuclideanModelSpace m =>
                    A / 2 * ‖y‖ ^ 2 + inner ℝ Bv y + a₀)) =
                  fun y => A • innerSL ℝ y + innerSL ℝ Bv := by
                funext y
                rw [DifferentialGeometry.Analysis.Calculus.fderiv_quadratic]
              rw [hfun2]
              exact (((innerSL ℝ).differentiableAt.const_smul A).add
                (differentiableAt_const (innerSL ℝ Bv)))
            rw [DifferentialGeometry.Analysis.Calculus.fderiv_clm_apply_const hcd
              (stdBasis m j) (stdBasis m j)]
            rw [DifferentialGeometry.Analysis.Calculus.fderiv_fderiv_quadratic_apply]
            simp

theorem recipConfFactor_scalar_flat {z : EuclideanModelSpace m} (hz : z ∈ U) {a b : Fin m} (hab : a ≠ b) :
    recipConfFactor hm F z * (ddρ hm F a z + ddρ hm F b z)
      = ∑ l : Fin m, (dρ hm F l z)^2 := by
  have hσ : 0 < confFactorSq hm F z := confFactorSq_pos hm F hconf hz
  have haa := ddRecip_eq hm F hF hconf hU hz a a
  have hbb := ddRecip_eq hm F hF hconf hU hz b b
  have hgl : ∀ l : Fin m, fderiv ℝ (recipConfFactor hm F) z (stdBasis m l)
      = -(1/2 : ℝ) * (confFactorSq hm F z) ^ (-(3/2 : ℝ)) * dc2 hm F l z :=
    fun l => dRecip_eq hm F hF hconf hz l
  have hpd := pairdiag hm F hF hconf hU hz hab
  have key1 : (confFactorSq hm F z) ^ (-(1/2 : ℝ)) * (confFactorSq hm F z) ^ (-(3/2 : ℝ))
      = (confFactorSq hm F z) ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hσ]; norm_num
  have key2 : (confFactorSq hm F z) ^ (-(1/2 : ℝ)) * (confFactorSq hm F z) ^ (-(5/2 : ℝ))
      = (confFactorSq hm F z) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add hσ]; norm_num
  have key3 : ((confFactorSq hm F z) ^ (-(3/2 : ℝ)))^2
      = (confFactorSq hm F z) ^ (-(3 : ℝ)) := by
    rw [sq, ← Real.rpow_add hσ]; norm_num
  have key4 : (confFactorSq hm F z) ^ (-(2 : ℝ))
      = (confFactorSq hm F z) ^ (-(3 : ℝ)) * (confFactorSq hm F z) := by
    have h : (confFactorSq hm F z) ^ (-(3 : ℝ)) * (confFactorSq hm F z) ^ (1 : ℝ)
        = (confFactorSq hm F z) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hσ]; norm_num
    rw [Real.rpow_one] at h
    exact h.symm
  rw [show recipConfFactor hm F z = (confFactorSq hm F z) ^ (-(1/2 : ℝ)) from rfl]
  change (confFactorSq hm F z) ^ (-(1/2 : ℝ)) *
      (fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (stdBasis m a)) z (stdBasis m a)
      + fderiv ℝ (fun y => fderiv ℝ (recipConfFactor hm F) y (stdBasis m b)) z (stdBasis m b))
    = ∑ l : Fin m, (fderiv ℝ (recipConfFactor hm F) z (stdBasis m l))^2
  rw [haa, hbb]
  rw [Finset.sum_congr rfl (fun l _ => congrArg (· ^ 2) (hgl l))]
  have e1 : (confFactorSq hm F z) ^ (-(1/2 : ℝ)) *
        (-(1/2 : ℝ) * (confFactorSq hm F z) ^ (-(3/2 : ℝ)) * ddc2 hm F a a z
          + (3/4 : ℝ) * (confFactorSq hm F z) ^ (-(5/2 : ℝ)) * dc2 hm F a z * dc2 hm F a z
        + (-(1/2 : ℝ) * (confFactorSq hm F z) ^ (-(3/2 : ℝ)) * ddc2 hm F b b z
          + (3/4 : ℝ) * (confFactorSq hm F z) ^ (-(5/2 : ℝ)) * dc2 hm F b z * dc2 hm F b z))
      = -(1/2 : ℝ) * (confFactorSq hm F z) ^ (-(2 : ℝ))
          * (ddc2 hm F a a z + ddc2 hm F b b z)
        + (3/4 : ℝ) * (confFactorSq hm F z) ^ (-(3 : ℝ))
          * (dc2 hm F a z * dc2 hm F a z + dc2 hm F b z * dc2 hm F b z) := by
    linear_combination
      (-(1/2) * ddc2 hm F a a z) * key1 + ((3/4) * dc2 hm F a z * dc2 hm F a z) * key2
        + (-(1/2) * ddc2 hm F b b z) * key1
        + ((3/4) * dc2 hm F b z * dc2 hm F b z) * key2
  have e2 : ∑ l : Fin m, (-(1/2 : ℝ) * (confFactorSq hm F z) ^ (-(3/2 : ℝ)) * dc2 hm F l z)^2
      = (1/4 : ℝ) * (confFactorSq hm F z) ^ (-(3 : ℝ)) * ∑ l, (dc2 hm F l z)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    linear_combination ((1/4) * (dc2 hm F l z)^2) * key3
  rw [e1, e2]
  linear_combination (-(1/4) * (confFactorSq hm F z) ^ (-(3 : ℝ))) * hpd
    + (-(1/2) * (ddc2 hm F a a z + ddc2 hm F b b z)) * key4

theorem recipConfFactor_quadratic_full {c : EuclideanModelSpace m} (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ A a₀ : ℝ, ∃ Bv : EuclideanModelSpace m,
      Metric.ball c r ⊆ U
      ∧ (∀ z ∈ Metric.ball c r, recipConfFactor hm F z = (A / 2) * ‖z‖^2 + ⟪Bv, z⟫_ℝ + a₀)
      ∧ 2 * A * a₀ = ‖Bv‖^2
      ∧ (∀ z ∈ Metric.ball c r, ∀ j, dρ hm F j z = A * (z j) + ⟪Bv, stdBasis m j⟫_ℝ)
      ∧ (∀ z ∈ Metric.ball c r, ∀ j, ddρ hm F j z = A) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨A, a₀, Bv, hquad, hd, hdd⟩ := recipConfFactor_quadratic hm F hF hconf hU hr hball
  refine ⟨r, hr, A, a₀, Bv, hball, hquad, ?_, hd, hdd⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin m, a ≠ b := by
    have h2 : 1 < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, b, -, -, hab⟩ := Finset.one_lt_card_iff.mp h2
    exact ⟨a, b, hab⟩
  have hcm : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hs := recipConfFactor_scalar_flat hm F hF hconf hU (hball hcm) hab
  rw [hdd c hcm a, hdd c hcm b, hquad c hcm] at hs
  rw [Finset.sum_congr rfl (fun l _ => congrArg (· ^ 2) (hd c hcm l))] at hs
  have hexp : ∑ l, (A * (c l) + ⟪Bv, stdBasis m l⟫_ℝ)^2
      = A^2 * (∑ l, (c l)^2) + 2 * A * (∑ l, ⟪Bv, stdBasis m l⟫_ℝ * (c l))
        + ∑ l, (⟪Bv, stdBasis m l⟫_ℝ)^2 := by
    have h1 : ∀ l : Fin m, (A * (c l) + ⟪Bv, stdBasis m l⟫_ℝ)^2
        = A^2 * (c l)^2 + 2 * A * (⟪Bv, stdBasis m l⟫_ℝ * (c l))
          + (⟪Bv, stdBasis m l⟫_ℝ)^2 := fun l => by ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, ← norm_sq_eq_sum c, ← inner_eq_sum_coord Bv c, ← normSq_eq_sum_inner Bv] at hs
  linear_combination hs

omit hF hconf hU in
theorem recipConfFactor_cases {c : EuclideanModelSpace m} {r : ℝ} {A a₀ : ℝ} {Bv : EuclideanModelSpace m}
    (hquad : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = (A / 2) * ‖z‖ ^ 2 + ⟪Bv, z⟫_ℝ + a₀)
    (hdisc : 2 * A * a₀ = ‖Bv‖ ^ 2) :
    (A = 0 ∧ ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = a₀)
    ∨ (A ≠ 0 ∧ ∀ z ∈ Metric.ball c r,
        recipConfFactor hm F z = (A / 2) * ‖z + (1/A) • Bv‖^2) := by
  by_cases hA : A = 0
  · left
    have hBv0 : Bv = 0 := by
      have h1 : ‖Bv‖^2 = 0 := by rw [← hdisc, hA]; ring
      have h2 : ‖Bv‖ = 0 := sq_eq_zero_iff.mp h1
      exact norm_eq_zero.mp h2
    exact ⟨hA, fun z hz => by
      rw [hquad z hz, hA, hBv0]
      simp [inner_zero_left]⟩
  · right
    refine ⟨hA, fun z hz => ?_⟩
    rw [hquad z hz]
    have hBv' : ‖(1/A) • Bv‖^2 = (1/A)^2 * ‖Bv‖^2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_div, abs_one, div_pow, div_pow, one_pow,
        sq_abs]
    have h1 : ‖z + (1/A) • Bv‖^2
        = ‖z‖^2 + 2 * ((1/A) * ⟪Bv, z⟫_ℝ) + (1/A)^2 * ‖Bv‖^2 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm z Bv, hBv']
    rw [h1, ← hdisc]
    field_simp [hA]

omit hF hU in
theorem confFactorSq_const_of_recipConfFactor_const {c : EuclideanModelSpace m} {r : ℝ}
    (hball : Metric.ball c r ⊆ U) {a₀ : ℝ}
    (hρconst : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = a₀) :
    ∀ z ∈ Metric.ball c r, confFactorSq hm F z = a₀ ^ (-(2 : ℝ)) := by
  intro z hz
  have hσ : 0 < confFactorSq hm F z := confFactorSq_pos hm F hconf (hball hz)
  have h1 : recipConfFactor hm F z = (confFactorSq hm F z) ^ (-(1/2 : ℝ)) := rfl
  rw [hρconst z hz] at h1
  rw [h1, ← Real.rpow_mul hσ.le, show (-(1/2 : ℝ)) * (-(2 : ℝ)) = 1 by norm_num,
    Real.rpow_one]

omit hF hU in
theorem dc2_eq_zero_of_recipConfFactor_const {c : EuclideanModelSpace m} {r : ℝ}
    (hball : Metric.ball c r ⊆ U) {a₀ : ℝ}
    (hρconst : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = a₀) :
    ∀ z ∈ Metric.ball c r, ∀ l, dc2 hm F l z = 0 := by
  intro z hz l
  have hev : confFactorSq hm F =ᶠ[𝓝 z] fun _ => a₀ ^ (-(2 : ℝ)) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
      (confFactorSq_const_of_recipConfFactor_const hm F hconf hball hρconst)
  change fderiv ℝ (confFactorSq hm F) z (stdBasis m l) = 0
  rw [hev.fderiv_eq]
  simp

theorem HessF_eq_zero_of_recipConfFactor_const {c : EuclideanModelSpace m} {r : ℝ}
    (hball : Metric.ball c r ⊆ U) {a₀ : ℝ}
    (hρconst : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = a₀) :
    ∀ z ∈ Metric.ball c r, HessF F z = 0 := by
  intro z hz
  have hdc2 := dc2_eq_zero_of_recipConfFactor_const hm F hconf hball hρconst
  have hH0 : ∀ i j : Fin m, HessF F z (stdBasis m j) (stdBasis m i) = 0 := by
    intro i j
    have hk : ∀ k : Fin m, ⟪HessF F z (stdBasis m j) (stdBasis m i), pF F k z⟫_ℝ = 0 := by
      intro k
      have h := christoffel' hm F hF hconf hU (hball hz) i j k
      rw [hdc2 z hz i, hdc2 z hz j, hdc2 z hz k] at h
      simpa using h
    have hvv : ⟪HessF F z (stdBasis m j) (stdBasis m i),
        HessF F z (stdBasis m j) (stdBasis m i)⟫_ℝ = 0 := by
      have hp := frame_parseval hm F hconf (hball hz) (HessF F z (stdBasis m j) (stdBasis m i))
        (HessF F z (stdBasis m j) (stdBasis m i))
      rw [hp]
      simp [hk]
    exact inner_self_eq_zero.mp hvv
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change HessF F z v w = 0
  exact clm2_eq_zero_of_stdBasis (HessF F z) hH0 v w

theorem isSimilarity_on_ball_of_recipConfFactor_const {c : EuclideanModelSpace m} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ U) {a₀ : ℝ}
    (hρconst : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = a₀) :
    ∃ L : EuclideanModelSpace m →L[ℝ] EuclideanModelSpace m, IsConformalMap L ∧ ∃ t : EuclideanModelSpace m,
      ∀ z ∈ Metric.ball c r, F z = L z + t := by
  have hcm : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hH0 := HessF_eq_zero_of_recipConfFactor_const hm F hF hconf hU hball hρconst
  have hdiffF : DifferentiableOn ℝ (fderiv ℝ F) (Metric.ball c r) :=
    ((contDiff_fderiv F hF).differentiable (by norm_num)).differentiableOn.mono
      (Set.subset_univ _)
  have hfc : ∀ z ∈ Metric.ball c r, fderiv ℝ F z = fderiv ℝ F c := by
    intro z hz
    have h0 : ∀ w ∈ Metric.ball c r, fderivWithin ℝ (fderiv ℝ F) (Metric.ball c r) w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      exact hH0 w hw
    exact (convex_ball c r).is_const_of_fderivWithin_eq_zero hdiffF h0 hz hcm
  refine ⟨fderiv ℝ F c, hconf c (hball hcm), F c - (fderiv ℝ F c) c, fun z hz => ?_⟩
  have hFd : DifferentiableOn ℝ (fun z => F z - (fderiv ℝ F c) z) (Metric.ball c r) := by
    intro w hw
    have h1 : DifferentiableAt ℝ F w := (hF.differentiable (by norm_num)) w
    have h2 := h1.sub ((fderiv ℝ F c).differentiableAt)
    rw [show (F - ⇑(fderiv ℝ F c)) = (fun z => F z - (fderiv ℝ F c) z) from rfl] at h2
    exact h2.differentiableWithinAt
  have hG0 : ∀ w ∈ Metric.ball c r,
      fderivWithin ℝ (fun z => F z - (fderiv ℝ F c) z) (Metric.ball c r) w = 0 := by
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
    have hFd' : DifferentiableAt ℝ F w := (hF.differentiable (by norm_num)) w
    have hLd' : DifferentiableAt ℝ (⇑(fderiv ℝ F c)) w := (fderiv ℝ F c).differentiableAt
    rw [show (fun z => F z - (fderiv ℝ F c) z) = F - ⇑(fderiv ℝ F c) from rfl]
    rw [fderiv_sub hFd' hLd']
    rw [(fderiv ℝ F c).hasFDerivAt.fderiv, hfc w hw, sub_self]
  have hGc := (convex_ball c r).is_const_of_fderivWithin_eq_zero hFd hG0 hz hcm
  have h3 : F z - (fderiv ℝ F c) z = F c - (fderiv ℝ F c) c := hGc
  rw [sub_eq_iff_eq_add] at h3
  rw [h3, add_comm]

theorem isSimilarity_on_ball_of_quadratic_A_eq_zero {c : EuclideanModelSpace m} {r : ℝ} (hr : 0 < r)
    {A a₀ : ℝ} {Bv : EuclideanModelSpace m} (hball : Metric.ball c r ⊆ U)
    (hquad : ∀ z ∈ Metric.ball c r, recipConfFactor hm F z = (A / 2) * ‖z‖ ^ 2 + ⟪Bv, z⟫_ℝ + a₀)
    (hdisc : 2 * A * a₀ = ‖Bv‖ ^ 2) (hA : A = 0) :
    ∃ L : EuclideanModelSpace m →L[ℝ] EuclideanModelSpace m, IsConformalMap L ∧ ∃ t : EuclideanModelSpace m,
      ∀ z ∈ Metric.ball c r, F z = L z + t := by
  obtain ⟨-, hρconst⟩ | ⟨hAne, -⟩ := recipConfFactor_cases hm F hquad hdisc
  · exact isSimilarity_on_ball_of_recipConfFactor_const hm F hF hconf hU hr hball hρconst
  · exact absurd hA hAne

end

end DifferentialGeometry.LiouvilleQuadratic
