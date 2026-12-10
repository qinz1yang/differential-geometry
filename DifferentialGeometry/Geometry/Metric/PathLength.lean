module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricPathELength_le_of_inner_le (g h : SmoothRiemannianMetric I M)
    (γ : ℝ → M) {L : ℝ} (hL : 0 ≤ L)
    (hinner : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ s),
      g.inner (γ s) v v ≤ L ^ 2 * h.inner (γ s) v v) :
    metricPathELength g γ 0 1 ≤ ENNReal.ofReal L * metricPathELength h γ 0 1 := by
  rw [metricPathELength_eq, metricPathELength_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  have hroot := Real.sqrt_le_sqrt
    (hinner s hs (mfderiv 𝓘(ℝ, ℝ) I γ s 1))
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hroot
  simpa only [ENNReal.ofReal_mul hL] using ENNReal.ofReal_le_ofReal hroot

namespace Geometry.Metric

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_path_pathELength_lt_and_edist_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf g z r) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      metricPathELength g gamma 0 1 < ENNReal.ofReal (r + eta) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianEDistOf g z (gamma t) < ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_, ?_⟩
  · exact hlen
  · intro t ht
    have hd : Manifold.riemannianEDist I z (gamma t) ≤
        Manifold.pathELength I gamma 0 t :=
      Manifold.riemannianEDist_le_pathELength hsm.contMDiffOn h0 rfl ht.1
    have hm : Manifold.pathELength I gamma 0 t ≤
        Manifold.pathELength I gamma 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    exact (hd.trans hm).trans_lt hlen

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem metricPathELength_scaleMetric (g : SmoothRiemannianMetric I M)
    {Q : ℝ} (hQ : 0 < Q) (gamma : ℝ → M) (a b : ℝ) :
    metricPathELength (scaleMetric Q hQ g) gamma a b =
      ENNReal.ofReal (Real.sqrt Q) * metricPathELength g gamma a b := by
  rw [metricPathELength_eq, metricPathELength_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _hs => ?_
  rw [scaleMetric_inner, Real.sqrt_mul hQ.le, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end Geometry.Metric

end DifferentialGeometry
