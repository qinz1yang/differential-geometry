module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Geometry.Metric.Approximation.IsometricKleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v
variable {X : Type u} [MetricSpace X]

def HasEuclideanSplitting (p : X) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (Y : Type v) (mY : MetricSpace Y), letI := mY
    ∃ q : Y, Nonempty (KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), q)) ε)

theorem hasEuclideanSplitting_zero (p : X) {ε : ℝ} (hε : 0 < ε) (hεone : ε < 1) :
    HasEuclideanSplitting.{u, u} p 0 ε := by
  let e := (IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin 0)) X).symm
  exact ⟨X, inferInstance, p, ⟨e.toKleinerLottApprox (by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl) hε hεone⟩⟩

noncomputable def splittingRank (p : X) (β : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => HasEuclideanSplitting.{u, v} p k (β k)) N

theorem splittingRank_le (p : X) (β : ℕ → ℝ) (N : ℕ) :
    splittingRank.{u, v} p β N ≤ N := by
  classical
  exact Nat.findGreatest_le N

theorem splittingRank_eq_iff (p : X) (β : ℕ → ℝ) (N k : ℕ) :
    splittingRank.{u, v} p β N = k ↔ k ≤ N ∧
      (k ≠ 0 → HasEuclideanSplitting.{u, v} p k (β k)) ∧
      ∀ j, k < j → j ≤ N → ¬ HasEuclideanSplitting.{u, v} p j (β j) := by
  classical
  exact Nat.findGreatest_eq_iff (P := fun j => HasEuclideanSplitting.{u, v} p j (β j))

theorem le_splittingRank (p : X) (β : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N)
    (h : HasEuclideanSplitting.{u, v} p k (β k)) : k ≤ splittingRank.{u, v} p β N := by
  classical
  exact Nat.le_findGreatest hk h

theorem splittingRank_zero_iff (p : X) (β : ℕ → ℝ) (N : ℕ) :
    splittingRank.{u, v} p β N = 0 ↔
      ∀ j, 0 < j → j ≤ N → ¬ HasEuclideanSplitting.{u, v} p j (β j) := by
  classical
  exact Nat.findGreatest_eq_zero_iff (P := fun j => HasEuclideanSplitting.{u, v} p j (β j))

theorem hasEuclideanSplitting_of_splittingRank_eq {p : X}
    {β : ℕ → ℝ} {N k : ℕ} (hk : k ≠ 0) (h : splittingRank.{u, v} p β N = k) :
    HasEuclideanSplitting.{u, v} p k (β k) :=
  ((splittingRank_eq_iff p β N k).mp h).2.1 hk

theorem hasSplitting_real_scaled {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    @HasEuclideanSplitting.{0, 0} ℝ ((inferInstance : MetricSpace ℝ).rescale r⁻¹ (inv_pos.mpr hr))
      0 1 δ := by
  refine ⟨PUnit.{1}, inferInstance, PUnit.unit,
    kleinerLott_of_scaled_surjective (inv_pos.mpr hr)
    (fun x => WithLp.toLp 2 ((!₂[r⁻¹ * x] : EuclideanSpace ℝ (Fin 1)), PUnit.unit)) ?_ ?_
    (p := (0 : ℝ)) (q := WithLp.toLp 2 (0, PUnit.unit)) ?_ hδ hδ1⟩
  · intro x y
    rw [(WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin 1)) PUnit.unit).dist_eq]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, mul_pow,
      Real.dist_eq, sq_abs]
    simp
    ring
  · rintro ⟨a, u⟩
    refine ⟨r * a 0, ?_⟩
    have hu : u = PUnit.unit := Subsingleton.elim _ _
    subst hu
    have ha : (!₂[r⁻¹ * (r * a 0)] : EuclideanSpace ℝ (Fin 1)) = a := by
      ext i
      fin_cases i
      simp [hr.ne']
    change WithLp.toLp 2 ((!₂[r⁻¹ * (r * a 0)] : EuclideanSpace ℝ (Fin 1)), PUnit.unit) = _
    rw [ha]
  · simp

theorem hasSplitting_euclidean_scaled (k : ℕ) {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    @HasEuclideanSplitting.{0, 0} (EuclideanSpace ℝ (Fin k))
      ((inferInstance : MetricSpace (EuclideanSpace ℝ (Fin k))).rescale r⁻¹ (inv_pos.mpr hr))
      0 k δ := by
  refine ⟨PUnit.{1}, inferInstance, PUnit.unit,
    kleinerLott_of_scaled_surjective (inv_pos.mpr hr)
    (fun x => WithLp.toLp 2 (r⁻¹ • x, PUnit.unit)) ?_ ?_
    (p := (0 : EuclideanSpace ℝ (Fin k))) (q := WithLp.toLp 2 (0, PUnit.unit)) ?_ hδ hδ1⟩
  · intro x y
    rw [(WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin k)) PUnit.unit).dist_eq,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  · rintro ⟨a, u⟩
    refine ⟨r • a, ?_⟩
    have hu : u = PUnit.unit := Subsingleton.elim _ _
    subst hu
    change WithLp.toLp 2 (r⁻¹ • r • a, PUnit.unit) = _
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · simp

end DifferentialGeometry.MetricGeometry
