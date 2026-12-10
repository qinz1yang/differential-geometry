module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
public import DifferentialGeometry.Analysis.Calculus.Lipschitz.DistanceDependence

public section

noncomputable section

open Manifold Set
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry

private theorem exp_mul_sub_one_le
    {K R d : ℝ} (hK : 0 ≤ K) (hd : d ∈ Icc (0 : ℝ) R) :
    Real.exp (K * d) - 1 ≤ K * Real.exp (K * R) * d := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * d)))
    (Real.exp_pos (K * d)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have he : Real.exp (K * d) ≤ Real.exp (K * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd.2 hK)
  calc
    Real.exp (K * d) - 1 ≤ K * d * Real.exp (K * d) := by linarith
    _ ≤ K * d * Real.exp (K * R) := mul_le_mul_of_nonneg_left he (mul_nonneg hK hd.1)
    _ = K * Real.exp (K * R) * d := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_lipschitzOnWith_riemannianEDistOf_toReal_of_le_exp_mul
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (x y : ℝ → M) (Cx Cy : NNReal)
    (hx : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      riemannianEDistOf (g a) (x s) (x t) ≤ ENNReal.ofReal ((Cx : ℝ) * |t - s|))
    (hy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      riemannianEDistOf (g a) (y s) (y t) ≤ ENNReal.ofReal ((Cy : ℝ) * |t - s|))
    (hfinite : riemannianEDistOf (g a) (x a) (y a) ≠ ⊤) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun u ↦ (riemannianEDistOf (g u) (x u) (y u)).toReal) (Icc a b) := by
  exact DifferentialGeometry.Analysis.exists_lipschitzOnWith_dist_of_le_exp_mul
    (d := fun u => riemannianEDistOf (g u))
    (a := a) (b := b) (K := K) (Cx := Cx) (Cy := Cy) (x := x) (y := y)
    (fun t p q r => riemannianEDistOf_triangle (g t) p q r)
    (fun t p q => riemannianEDistOf_comm (g t) p q)
    hcmp hx hy hfinite

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lipschitzOnWith_riemannianEDistOf_toReal_of_le_exp_mul_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ}
    (hcmp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ p q : M,
      riemannianEDistOf (g s) p q ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) * riemannianEDistOf (g t) p q)
    (x y : ℝ → M)
    (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (hy : ContMDiffOn 𝓘(ℝ, ℝ) I 1 y (Icc a b))
    (hfinite : riemannianEDistOf (g a) (x a) (y a) ≠ ⊤) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun u ↦ (riemannianEDistOf (g u) (x u) (y u)).toReal) (Icc a b) := by
  obtain ⟨Cx, hCx⟩ := exists_riemannianEDistOf_le_mul_abs_sub (g a) hx
  obtain ⟨Cy, hCy⟩ := exists_riemannianEDistOf_le_mul_abs_sub (g a) hy
  exact exists_lipschitzOnWith_riemannianEDistOf_toReal_of_le_exp_mul
    g hcmp x y Cx Cy hCx hCy hfinite

end DifferentialGeometry
