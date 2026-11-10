module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation

@[expose] public section

open Bundle Manifold
open scoped ContDiff

local instance DifferentialGeometry.Geometry.Curvature.Stability.SectionalLowerBound.leviCivitaConnection_isContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Geometry.Curvature

theorem metricRm04_gram_le_of_curvatureOp_eq_smul
    {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g G : SmoothRiemannianMetric I M) (x : M) {ε κ : ℝ} (hε : ε ≤ 1 / 1000) (hκ : 1 / 2 ≤ κ)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g G G x ≤ ε)
    (u v : TangentSpace I x)
    (hr : riemannOp (leviCivitaConnection G) x u v v = (κ * G.inner x v v) • u) :
    (1 / 16 : ℝ) * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) ≤
      metricRm04StandardAt g x u v v u := by
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  let A := G.inner x u u
  let B := G.inner x v v
  have hA : 0 ≤ A := metric_inner_self_nonneg G x u
  have hB : 0 ≤ B := metric_inner_self_nonneg G x v
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hnormA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
  have hnormB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
  have hdiag (w : TangentSpace I x) : g.inner x w w ≤ (5 / 4 : ℝ) * G.inner x w w := by
    have hm := (metricDifference_abs_le g G G x w w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hsmall 0 (by norm_num)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg G x w)] at hm
    have hquarter : ε ≤ 1 / 4 := by linarith only [hε]
    have hdiff := (abs_le.mp hm).2
    calc
      g.inner x w w ≤ G.inner x w w + ε * G.inner x w w := by
        linarith only [hdiff]
      _ ≤ G.inner x w w + (1 / 4 : ℝ) * G.inner x w w :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hquarter (metric_inner_self_nonneg G x w))
      _ = (5 / 4 : ℝ) * G.inner x w w := by ring
  have hgram : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≤ 2 * (A * B) := by
    have hp := mul_le_mul (hdiag u) (hdiag v) (metric_inner_self_nonneg g x v)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) hA)
    change g.inner x u u * g.inner x v v ≤ (5 / 4 : ℝ) * A * ((5 / 4 : ℝ) * B) at hp
    calc
      _ ≤ g.inner x u u * g.inner x v v := sub_le_self _ (sq_nonneg _)
      _ ≤ (5 / 4 : ℝ) * A * ((5 / 4 : ℝ) * B) := hp
      _ = (25 / 16 : ℝ) * (A * B) := by ring
      _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_right (by norm_num) hAB
  have hRm : metricRm04StandardAt G x u v v u = κ * (A * B) := by
    rw [metricRm04StandardAt_eq_inner_riemannOp]
    simp only [LeviCivita_eq_leviCivitaConnection]
    rw [hr, map_smul, smul_eq_mul]
    dsimp only [A, B]
    ring
  have herr := abs_metricRm04_sub_le_of_small_metric_derivatives g G x
    (show ε ≤ 1 / 2 by linarith only [hε]) hsmall u v v u
  simp only [LeviCivita_eq_leviCivitaConnection] at herr
  rw [hRm, hr, Geometry.Riemannian.sqrt_inner_smul,
    abs_of_nonneg (mul_nonneg (by linarith only [hκ] : 0 ≤ κ) hB)] at herr
  change |metricRm04StandardAt g x u v v u - κ * (A * B)| ≤
    ε * (360 * Real.sqrt A * Real.sqrt B * Real.sqrt B + κ * B * Real.sqrt A) * Real.sqrt A at herr
  have he : ε * (360 * Real.sqrt A * Real.sqrt B * Real.sqrt B + κ * B * Real.sqrt A) *
      Real.sqrt A = (360 + κ) * ε * (A * B) := by
    calc
      _ = ε * (360 * (Real.sqrt A * Real.sqrt A) * (Real.sqrt B * Real.sqrt B) +
        κ * B * (Real.sqrt A * Real.sqrt A)) := by ring
      _ = _ := by rw [hnormA, hnormB]; ring
  rw [he] at herr
  have hcoef : (1 / 8 : ℝ) ≤ κ - (360 + κ) * ε := by
    have hm := mul_le_mul_of_nonneg_left hε (by linarith only [hκ] : 0 ≤ 360 + κ)
    calc
      (1 / 8 : ℝ) ≤ (999 / 1000 : ℝ) * (1 / 2) - 360 / 1000 := by norm_num
      _ ≤ (999 / 1000 : ℝ) * κ - 360 / 1000 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hκ (by norm_num)) _
      _ = κ - (360 + κ) * (1 / 1000) := by ring
      _ ≤ κ - (360 + κ) * ε := sub_le_sub_left hm κ
  have hprod := mul_le_mul_of_nonneg_right hcoef hAB
  have hlo := (abs_le.mp herr).1
  calc
    _ ≤ (1 / 16 : ℝ) * (2 * (A * B)) :=
      mul_le_mul_of_nonneg_left hgram (by norm_num)
    _ = (1 / 8 : ℝ) * (A * B) := by ring
    _ ≤ (κ - (360 + κ) * ε) * (A * B) := hprod
    _ = κ * (A * B) - (360 + κ) * ε * (A * B) := by ring
    _ ≤ metricRm04StandardAt g x u v v u := by linarith only [hlo]

end DifferentialGeometry.Geometry.Curvature
