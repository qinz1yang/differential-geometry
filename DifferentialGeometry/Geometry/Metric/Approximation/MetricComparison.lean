module

public import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteBundleReadings
public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open _root_.Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]

theorem eventually_pullback_inner_le_of_isCompact {r : ℕ∞} (hr : 1 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (g : ∀ i, SmoothRiemannianMetric I (M i)) {K : ℕ} (hK : 1 ≤ K)
    (j : ∀ i, PartialDiffeomorph I I N (M i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (chartCoeff G x))
    {C : Set N} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ C, ∀ X : TangentSpace I x,
      (g i).inner (j i x) (mfderiv I I (j i : N → M i) x X) (mfderiv I I (j i : N → M i) x X) ≤
        (1 + ε) * G.inner x X X := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨ψ, hψ, hψbad⟩ := Filter.extraction_of_frequently_atTop hbad
  simp only [not_forall, not_le, exists_prop] at hψbad
  choose x hxC X hX using hψbad
  have hXpos : ∀ k, 0 < G.inner (x k) (X k) (X k) := fun k => by
    rcases (DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg G (x k) (X k)).lt_or_eq
      with h | h
    · exact h
    · exfalso
      have hX0 : X k = 0 := by
        by_contra hne
        exact (G.pos (x k) (X k) hne).ne' h.symm
      have h1 := hX k
      simp [hX0] at h1
  set c : ℕ → ℝ := fun k => (Real.sqrt (G.inner (x k) (X k) (X k)))⁻¹ with hc
  set Y : ∀ k, TangentSpace I (x k) := fun k => c k • X k with hY
  have hcsq : ∀ k, c k * c k * G.inner (x k) (X k) (X k) = 1 := fun k => by
    rw [hc]
    dsimp only
    rw [← mul_inv, Real.mul_self_sqrt (hXpos k).le, inv_mul_cancel₀ (hXpos k).ne']
  have hYunit : ∀ k, G.inner (x k) (Y k) (Y k) = 1 := fun k => by
    rw [hY]
    dsimp only
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hcsq k]
    ring
  have hYbad : ∀ k, 1 + ε < (g (ψ k)).inner (j (ψ k) (x k))
      (mfderiv I I (j (ψ k) : N → M (ψ k)) (x k) (Y k))
      (mfderiv I I (j (ψ k) : N → M (ψ k)) (x k) (Y k)) := fun k => by
    rw [hY]
    dsimp only
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h1 := hX k
    have h2 := hcsq k
    have hc0 : 0 < c k * c k := by
      have : 0 < c k := inv_pos.mpr (Real.sqrt_pos.mpr (hXpos k))
      positivity
    nlinarith
  obtain ⟨xI, -, φ₁, hφ₁, hx₁⟩ := hC.tendsto_subseq hxC
  obtain ⟨YI, φ₂, hφ₂, hYlim⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Geodesic.exists_subseq_tendsto_tangentBundle_of_inner_le
      hr G hx₁ (fun k => Y (φ₁ k)) (B := 1) (fun k => (hYunit _).le)
  have hσ : Tendsto (fun k => ψ (φ₁ (φ₂ k))) atTop atTop :=
    (hψ.comp (hφ₁.comp hφ₂)).tendsto_atTop
  have hT3 := DifferentialGeometry.Geometry.Riemannian.Geodesic.tendsto_pullback_inner_of_tendsto
    hr G g hK j hexh hconv hσ hYlim hYlim
  have hT2 := DifferentialGeometry.Geometry.Riemannian.Geodesic.tendsto_inner_of_tendsto_tangentBundle
    hr G hYlim hYlim
  have hunit : G.inner xI YI YI = 1 :=
    tendsto_nhds_unique hT2 (tendsto_const_nhds.congr fun k => (hYunit _).symm)
  rw [hunit] at hT3
  have hge := ge_of_tendsto' hT3 fun k => (hYbad (φ₁ (φ₂ k))).le
  linarith

end DifferentialGeometry.Geometry.Metric.Approximation
