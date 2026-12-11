module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import DifferentialGeometry.Geometry.Metric.Approximation.DirectedSplittingCompatibility
public import DifferentialGeometry.Topology.Manifold.OneManifold.HalfChart
public import DifferentialGeometry.Analysis.Calculus.ApproximateIsometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.Approximation


theorem norm_euclideanSpace_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

variable {X A B : Type*} [MetricSpace X] [MetricSpace A] [MetricSpace B]

theorem exists_unit_row_alignment_of_splittingCompatible {p : X} {a₀ : A} {b₀ : B} {k : ℕ}
    {δ ε τ : ℝ}
    (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), a₀)) δ)
    (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : SplittingCompatible φ ψ τ) :
    ∃ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 ∧ ∀ x ∈ ball p τ⁻¹,
      |⟪w, (ψ.toFun x).fst⟫_ℝ| ≤ τ⁻¹ / 2 →
        |(φ.toFun x).fst 0 - ⟪w, (ψ.toFun x).fst⟫_ℝ| ≤ 5 * τ := by
  obtain ⟨-, Q, E, Fac, hQ⟩ := hcomp
  have hτ : 0 < τ := E.error_pos
  let g : ℝ → ℝ := fun t => E.toFun (EuclideanSpace.single 0 t) 0
  have hnorm1 (t : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) t‖ = |t| := by
    rw [PiLp.norm_single, Real.norm_eq_abs]
  have hg0 : g 0 = 0 := by
    simp only [g]
    rw [show EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 by simp, E.basepoint]
    rfl
  have hgE (t : ℝ) : E.toFun (EuclideanSpace.single 0 t) = EuclideanSpace.single 0 (g t) :=
    DifferentialGeometry.Topology.Manifold.OneManifold.val_eq_single _
  have hgd (v v' : ℝ) (hv : |v| < 2 * (τ⁻¹ / 2)) (hv' : |v'| < 2 * (τ⁻¹ / 2)) :
      |(|g v - g v'| - |v - v'|)| ≤ τ := by
    have hmv : EuclideanSpace.single (0 : Fin 1) v ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) τ⁻¹ := by
      rw [mem_ball, dist_zero_right, hnorm1]; linarith
    have hmv' : EuclideanSpace.single (0 : Fin 1) v' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) τ⁻¹ := by
      rw [mem_ball, dist_zero_right, hnorm1]; linarith
    have h := E.distortion _ hmv _ hmv'
    rw [hgE, hgE, dist_eq_norm, dist_eq_norm, norm_euclideanSpace_fin_one,
      norm_euclideanSpace_fin_one] at h
    simpa using h
  obtain ⟨σ, hσ, hfc⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_sign_of_distortion_le (f := g)
      (a := τ⁻¹ / 2) (δ := τ) (by positivity) hg0 hgd
  let e₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k - 1))) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)
  let w : EuclideanSpace ℝ (Fin k) := σ • Q.symm e₀
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have he₀ : ‖e₀‖ = 1 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 e₀
    simp only [e₀, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, PiLp.norm_single, norm_one] at h
    nlinarith [norm_nonneg e₀]
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσabs, one_mul, LinearIsometryEquiv.norm_map, he₀]
  have hinner (u : EuclideanSpace ℝ (Fin k)) : ⟪w, u⟫_ℝ = σ * (Q u).fst 0 := by
    rw [real_inner_smul_left, ← Q.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      WithLp.prod_inner_apply]
    simp only [e₀, inner_zero_left, add_zero,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  refine ⟨w, hw, fun x hx hsmall => ?_⟩
  set u := (Q (ψ.toFun x).fst).fst with hu
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu0 : |u 0| ≤ τ⁻¹ / 2 := by
    rw [hinner, abs_mul, hσabs, one_mul] at hsmall
    exact hsmall
  have hclose : |E.toFun u 0 - (φ.toFun x).fst 0| ≤ τ := by
    have h1 := hQ x hx
    have h2 := WithLp.dist_fst_le
      (WithLp.toLp 2 (E.toFun (Q (ψ.toFun x).fst).fst,
        Fac.toFun (WithLp.toLp 2 ((Q (ψ.toFun x).fst).snd, (ψ.toFun x).snd)))) (φ.toFun x)
    rw [dist_eq_norm, norm_euclideanSpace_fin_one] at h2
    simp only [WithLp.toLp_fst] at h2
    exact h2.trans h1
  have hEu : E.toFun u 0 = g (u 0) := by
    simp only [g]
    rw [← DifferentialGeometry.Topology.Manifold.OneManifold.val_eq_single u]
  have hfcu := hfc (u 0) hu0
  rw [hinner]
  have hgoal : (φ.toFun x).fst 0 - σ * u 0 =
      ((φ.toFun x).fst 0 - E.toFun u 0) + (g (u 0) - σ * u 0) := by rw [hEu]; ring
  rw [hgoal]
  calc _ ≤ |(φ.toFun x).fst 0 - E.toFun u 0| + |g (u 0) - σ * u 0| := abs_add_le _ _
    _ ≤ τ + 4 * τ := by
        apply add_le_add _ hfcu
        rw [abs_sub_comm]; exact hclose
    _ = 5 * τ := by ring

theorem exists_sign_alignment_of_splittingCompatible_one_one {p : X} {a₀ : A} {b₀ : B}
    {δ ε τ : ℝ}
    (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), a₀)) δ)
    (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), b₀)) ε)
    (hcomp : SplittingCompatible φ ψ τ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ ball p τ⁻¹, |(ψ.toFun x).fst 0| ≤ τ⁻¹ / 2 →
      |(φ.toFun x).fst 0 - σ * (ψ.toFun x).fst 0| ≤ 5 * τ := by
  obtain ⟨w, hw, hal⟩ := exists_unit_row_alignment_of_splittingCompatible φ ψ hcomp
  have hw0 : |w 0| = 1 := by rw [← norm_euclideanSpace_fin_one, hw]
  refine ⟨w 0, (abs_eq (by norm_num)).mp hw0, fun x hx hsmall => ?_⟩
  have hin : ⟪w, (ψ.toFun x).fst⟫_ℝ = w 0 * (ψ.toFun x).fst 0 := by
    rw [DifferentialGeometry.Topology.Manifold.OneManifold.val_eq_single w, EuclideanSpace.inner_single_left]
    simp
  rw [← hin]
  apply hal x hx
  rw [hin, abs_mul, hw0, one_mul]
  exact hsmall

theorem neg_anchor_alignment_example :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ v : ℝ, |v| ≤ 1 → |-v - σ * v| ≤ 4 * 0 :=
  DifferentialGeometry.Analysis.Calculus.exists_sign_of_distortion_le (f := fun t => -t)
    (a := 1) one_pos (by simp)
    (fun v w _ _ => by rw [show -v - -w = -(v - w) by ring, abs_neg, sub_self, abs_zero])

def unitLineSplitting :
    KleinerLottApproximation.KleinerLottApprox (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), ()))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), ())) (1 / 4) :=
  (IsometryEquiv.refl _).toKleinerLottApprox rfl (by norm_num) (by norm_num)

theorem unitLineSplitting_compatible :
    SplittingCompatible unitLineSplitting unitLineSplitting (1 / 2) := by
  let : Unique (EuclideanSpace ℝ (Fin (1 - 1))) :=
    { default := 0
      uniq := fun v => by ext i; exact absurd i.isLt (by simp) }
  apply splittingCompatible_of_exact_factorization unitLineSplitting unitLineSplitting le_rfl
    (by norm_num) (by norm_num)
    (LinearIsometryEquiv.withLpProdUnique 2 ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin (1 - 1)))).symm
    ((IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin (1 - 1))) Unit))
    rfl
  intro x _
  rfl

theorem unitLineSplitting_sign_alignment :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ ball (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
      ())) (1 / 2)⁻¹, |(unitLineSplitting.toFun x).fst 0| ≤ (1 / 2)⁻¹ / 2 →
        |(unitLineSplitting.toFun x).fst 0 - σ * (unitLineSplitting.toFun x).fst 0| ≤
          5 * (1 / 2) :=
  exists_sign_alignment_of_splittingCompatible_one_one unitLineSplitting unitLineSplitting
    unitLineSplitting_compatible

end DifferentialGeometry.Geometry.Metric.Approximation
