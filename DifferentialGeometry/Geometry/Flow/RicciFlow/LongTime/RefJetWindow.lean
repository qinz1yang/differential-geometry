module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RefJetScale
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
theorem qSeq_equiv {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) {t u Λ : ℝ} (ht : 0 < t) (hΛ : 1 ≤ Λ) {V : Set M}
    (hequiv : ∀ r ∈ Icc t u, ∀ x ∈ V, ∀ v : TangentSpace I x,
      Λ⁻¹ * (r * h.inner x v v) ≤ (S.base.metric r).inner x v v ∧
        (S.base.metric r).inner x v v ≤ Λ * (r * h.inner x v v))
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 2) (htτ : t * τ ∈ Icc t u) :
    MetricUniformEquivalentOn (I := I) V h (qSeq S t ht 0 τ) (2 * Λ) := by
  refine ⟨by linarith, fun x hx v => ?_⟩
  have hh : 0 ≤ h.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (h.pos x v hv).le
  obtain ⟨h1, h2⟩ := hequiv (t * τ) htτ x hx v
  have hΛ0 : 0 < Λ := by linarith
  have hΛi : 0 ≤ Λ⁻¹ := inv_nonneg.2 hΛ0.le
  simp only [qSeq, scaleMetric_inner]
  constructor
  · calc (2 * Λ)⁻¹ * h.inner x v v = Λ⁻¹ * (1 / 2) * h.inner x v v := by field_simp
      _ ≤ Λ⁻¹ * τ * h.inner x v v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΛi) hh
      _ = t⁻¹ * (Λ⁻¹ * (t * τ * h.inner x v v)) := by field_simp
      _ ≤ t⁻¹ * (S.base.metric (t * τ)).inner x v v :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
  · calc t⁻¹ * (S.base.metric (t * τ)).inner x v v ≤ t⁻¹ * (Λ * (t * τ * h.inner x v v)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht.le)
      _ = Λ * τ * h.inner x v v := by field_simp
      _ ≤ 2 * Λ * h.inner x v v :=
          mul_le_mul_of_nonneg_right (by nlinarith) hh

omit [CompleteSpace E] [I.Boundaryless] in
theorem qSeq_shi {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t u KShi : ℝ} (ht : 0 < t) (hKShi : 0 ≤ KShi) {V : Set M} (N : ℕ)
    (hShi : ∀ s ≤ N, ∀ r ∈ Icc t u, ∀ x ∈ V,
      normSq0S (S.base.metric r) x (2 + s)
        (ricCovTower (I := I) (S.base.metric r) (S.base.metric r) s x) * r ^ (2 + s) ≤ KShi ^ 2)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (htτ : t * τ ∈ Icc t u) {s : ℕ} (hs : s ≤ N) {x : M} (hx : x ∈ V) :
    Real.sqrt (normSq0S (qSeq S t ht 0 τ) x (2 + s)
      (ricCovTower (I := I) (qSeq S t ht 0 τ) (qSeq S t ht 0 τ) s x)) ≤ KShi := by
  have hshi := hShi s hs (t * τ) htτ x hx
  simp only [qSeq]
  rw [ricCovTower_scaleMetric_left, ricCovTower_scaleMetric_right, normSq0S_scale]
  rw [Real.sqrt_le_iff]
  refine ⟨hKShi, ?_⟩
  have h0 : 0 ≤ normSq0S (S.base.metric (t * τ)) x (2 + s)
      (ricCovTower (I := I) (S.base.metric (t * τ)) (S.base.metric (t * τ)) s x) :=
    normSq0S_nonneg _ _ _ _
  have hpow : (t⁻¹)⁻¹ ^ (2 + s) ≤ (t * τ) ^ (2 + s) := by
    rw [inv_inv]
    exact pow_le_pow_left₀ ht.le (by nlinarith) _
  calc (t⁻¹)⁻¹ ^ (2 + s) * normSq0S (S.base.metric (t * τ)) x (2 + s)
        (ricCovTower (I := I) (S.base.metric (t * τ)) (S.base.metric (t * τ)) s x)
      ≤ (t * τ) ^ (2 + s) * normSq0S (S.base.metric (t * τ)) x (2 + s)
        (ricCovTower (I := I) (S.base.metric (t * τ)) (S.base.metric (t * τ)) s x) :=
        mul_le_mul_of_nonneg_right hpow h0
    _ ≤ KShi ^ 2 := by rw [mul_comm]; exact hshi

end DifferentialGeometry.RicciFlow.LongTime
