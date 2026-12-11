module

public import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage

public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric.Comparison

theorem ball_subset_image_of_lower_metric_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [RegularSpace M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T3Space N]
    (h : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric J N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U) (hinj : Set.InjOn f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {base : M} {R r A δ : ℝ}
    (hδ : δ < 1) (hcompact : IsCompact (riemannianClosedBallOf h base R))
    (hball : riemannianClosedBallOf h base R ⊆ U)
    (hlow : ∀ p ∈ U, ∀ w : TangentSpace I p,
      (1 - δ) * h.inner p w w ≤
        g.inner (f p) (mfderiv I J f p w) (mfderiv I J f p w))
    {q : M} (hq : q ∈ riemannianBallOf h base r)
    (hmargin : A / Real.sqrt (1 - δ) + r < R) :
    riemannianBallOf g (f q) A ⊆ f '' riemannianClosedBallOf h base R := by
  have hδpos : 0 < 1 - δ := by linarith
  let : Nonempty M := ⟨q⟩
  obtain ⟨Φ, hsource, _, hΦ⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_partialDiffeomorph_of_injOn_of_metric_lower
      h g hU hf hinj hdim (c := fun _ => 1 - δ) (fun _ _ => hδpos)
      (fun x hx v => hlow x hx v)
  have hsub : riemannianClosedBallOf h base R ⊆ Φ.source := by
    rw [hsource]
    exact hball
  have key := DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower
    h g Φ (O := base) (x := q) (r := r) (R := R) (A := A)
    (C := 1 / Real.sqrt (1 - δ)) (by positivity) hcompact hsub
    (fun z hz v => by
      have hzU : z ∈ U := hball hz
      have h1 := hlow z hzU v
      rw [hΦ]
      have hsq2 : (1 / Real.sqrt (1 - δ)) ^ 2 = 1 / (1 - δ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hδpos.le]
      rw [hsq2]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδpos]
      linarith)
    hq (by rw [one_div, ← div_eq_inv_mul]; exact hmargin)
  rw [hΦ] at key
  exact key

end DifferentialGeometry.Geometry.Metric.Comparison
