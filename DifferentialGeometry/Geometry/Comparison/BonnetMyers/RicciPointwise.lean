module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciLowerAt_of_rm
    (g : SmoothRiemannianMetric I M) {x : M} {Rm : ℝ}
    (hRm :
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x)) ≤ Rm)
    (v : TangentSpace I x) :
    -((Module.finrank ℝ E : ℝ) ^ 2 * Rm) * g.inner x v v ≤
      ricciTensor (I := I) g x v v := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H x
  have hrank : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x hxbase).finrank_eq
  let A : ℝ := Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
    (metricRm04At (I := I) (M := M) g x))
  have hcomp : ∀ i j,
      |metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j))| ≤
        (Module.finrank ℝ E : ℝ) * A := by
    intro i j
    calc
      |metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j))| ≤
          (Module.finrank ℝ (TangentSpace I x) : ℝ) * A := by
        simpa [A] using metricRicciComp_le (I := I) g basis hON i j
      _ = (Module.finrank ℝ E : ℝ) * A := by rw [hrank]
  have hunit : ∀ u : TangentSpace I x, g.inner x u u = 1 →
      |metricRicciAt (I := I) (M := M) g x (vec2 (I := I) u u)| ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * A := by
    intro u hu
    have h := ricci_unitSphere_le_of_componentBound
      (I := I) g (metricRicciAt (I := I) (M := M) g x) basis hON
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hcomp u hu
    calc
      |metricRicciAt (I := I) (M := M) g x (vec2 (I := I) u u)| ≤
          (Module.finrank ℝ (TangentSpace I x) : ℝ) *
            ((Module.finrank ℝ E : ℝ) * A) := by
        simpa [A, mul_assoc] using h
      _ = (Module.finrank ℝ E : ℝ) ^ 2 * A := by
        rw [hrank]
        ring
  have hquad := tensor02_quadForm_abs_le_of_unit_bound
    (I := I) g (metricRicciAt (I := I) (M := M) g x) hunit v
  rw [metricRicciAt_apply_eq_ricciTensor (I := I) g x v v] at hquad
  have hinner : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · subst v
      simp
    · exact (g.pos x v hv).le
  have hcoef :
      (Module.finrank ℝ E : ℝ) ^ 2 * A ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * Rm :=
    mul_le_mul_of_nonneg_left hRm (sq_nonneg _)
  have habs : |ricciTensor (I := I) g x v v| ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * Rm) * g.inner x v v :=
    hquad.trans (mul_le_mul_of_nonneg_right hcoef hinner)
  simpa only [neg_mul] using (abs_le.mp habs).1




end DifferentialGeometry.Geometry.Comparison.BonnetMyers

end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.BonnetMyers

universe u

theorem ballVolume_ge_of_rm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRm : ∀ y ∈ riemannianBallOf g x R,
      R ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1) :
    ENNReal.ofReal (Real.exp (-6) / 8 * (r / R) ^ 3) *
        riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  have hdim : Module.finrank ℝ E = 3 := Fact.out
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hR : 0 < R := hr.trans_le hrR
  have hRic : ∀ y ∈ riemannianBallOf g x R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (3 / R) ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v := by
    intro y hy v
    have hN4 : normSq0S g y 4 (metricRm04At g y) ≤ ((R ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, ← one_div, le_div_iff₀ (by positivity)]
      rw [show (2 * 2 : ℕ) = 4 by norm_num, mul_comm]
      exact hRm y hy
    have hsq : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ (R ^ 2)⁻¹ :=
      (Real.sqrt_le_sqrt hN4).trans_eq (Real.sqrt_sq (by positivity))
    have hlow := DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricciLowerAt_of_rm
      (I := I) g hsq v
    have hinner : 0 ≤ g.inner y v v := by
      rcases eq_or_ne v 0 with hv | hv
      · subst v
        simp
      · exact (g.pos y v hv).le
    rw [hdim] at hlow ⊢
    have hcoef : -(((3 - 1 : ℕ) : ℝ) * (3 / R) ^ 2) ≤
        -(((3 : ℕ) : ℝ) ^ 2 * (R ^ 2)⁻¹) := by
      rw [div_pow]
      field_simp
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef hinner).trans hlow
  have hmain := DifferentialGeometry.Geometry.Comparison.Volume.Bishop.riemannianBallOf_volume_ratio_ge_of_ricci_lower
    g hg x (q := 3 / R) (by positivity) hr hrR hRic
  have hc : Real.exp (-(3 / R * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) *
      (r / (2 * R)) ^ Module.finrank ℝ E = Real.exp (-6) / 8 * (r / R) ^ 3 := by
    rw [hdim]
    have h6 : 3 / R * ((3 - 1 : ℕ) : ℝ) * R = 6 := by
      field_simp
      norm_num
    rw [h6]
    field_simp
    ring
  rwa [hc] at hmain

theorem exists_ballVolume_ge_of_rm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : M) {r R : ℝ}, 0 < r → r ≤ R →
      (∀ y ∈ riemannianBallOf g x R,
        R ^ 4 * normSq0S g y 4 (metricRm04At g y) ≤ 1) →
      ENNReal.ofReal (c * (r / R) ^ 3) *
          riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  refine ⟨Real.exp (-6) / 8, by positivity, ?_⟩
  intro x r R hr hrR hRm
  exact ballVolume_ge_of_rm_le g hg x hr hrR hRm

end DifferentialGeometry.Geometry.Comparison.BonnetMyers
end
end
