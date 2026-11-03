module

public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

theorem uniform_quadratic_bound_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] (gs : SmoothRiemannianMetric I M) (Q D : ℝ → (x : M) → TangentSpace I x → ℝ)
    {s s' : ℝ} (hss' : s < s')
    (hQ : Continuous (fun q : {r : ℝ // r ∈ Icc s s'} × TangentBundle I M =>
      Q q.1.1 q.2.proj q.2.2))
    (hD : Continuous (fun q : {r : ℝ // r ∈ Icc s s'} × TangentBundle I M =>
      D q.1.1 q.2.proj q.2.2))
    (hQ2 : ∀ r x (V : TangentSpace I x) (c : ℝ), Q r x (c • V) = c * c * Q r x V)
    (hD2 : ∀ r x (V : TangentSpace I x) (c : ℝ), D r x (c • V) = c * c * D r x V)
    (hQs : ∀ x (V : TangentSpace I x), Q s x V = gs.inner x V V) {η : ℝ} (hη : 0 < η) (T : Set M)
    (h0 : ∀ z ∈ T, ∀ V : TangentSpace I z, |D s z V| ≤ (η / 2) * Q s z V) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ s' - s ∧
      ∀ r ∈ Icc s (s + ε), ∀ z ∈ T, ∀ V : TangentSpace I z, |D r z V| ≤ η * Q r z V := by
  classical
  let U := MetricUnitTangent (I := I) (M := M) gs
  have : CompactSpace U := ⟨metricUnit_compact (I := I) (M := M) gs⟩
  let Iss := {r : ℝ // r ∈ Icc s s'}
  let ts : Iss := ⟨s, le_rfl, hss'.le⟩
  let f : Iss → U → ℝ := fun r p =>
    |D r.1 p.1.proj p.1.2| - η * Q r.1 p.1.proj p.1.2
  have hpull : Continuous (fun p : Iss × U => ((p.1, p.2.1) : Iss × TangentBundle I M)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous (fun p : Iss × U => f p.1 p.2) :=
    ((hD.comp hpull).abs).sub (continuous_const.mul (hQ.comp hpull))
  let B : Set U := {p | MetricUnitTangent.base (I := I) (M := M) p ∈ T}
  let X : Set U := closure B
  have hX : IsCompact X := isClosed_closure.isCompact
  have hXs : ∀ p ∈ X, f ts p ≤ -(η / 2) := by
    have hcl : IsClosed {p : U | f ts p ≤ -(η / 2)} :=
      isClosed_le (hf.comp (continuous_const.prodMk continuous_id)) continuous_const
    refine closure_minimal (fun p hp => ?_) hcl
    have h1 : |D s p.1.proj p.1.2| ≤ (η / 2) * Q s p.1.proj p.1.2 := h0 _ hp p.1.2
    have hu : Q s p.1.proj p.1.2 = 1 := by
      rw [hQs]
      exact p.2
    change |D s p.1.proj p.1.2| - η * Q s p.1.proj p.1.2 ≤ -(η / 2)
    rw [hu] at h1 ⊢
    linarith
  have hsmall : ∀ᶠ r in 𝓝 ts, ∀ p ∈ X, f r p < 0 := by
    apply hX.eventually_forall_of_forall_eventually
    intro p hp
    exact hf.continuousAt.eventually_lt_const (by linarith [hXs p hp])
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  have hmin : 0 < min (s' - s) ρ := lt_min (sub_pos.mpr hss') hρ
  have hε1 : min (s' - s) ρ / 2 ≤ s' - s := by linarith [min_le_left (s' - s) ρ]
  have hε2 : min (s' - s) ρ / 2 < ρ := by linarith [min_le_right (s' - s) ρ]
  refine ⟨min (s' - s) ρ / 2, by positivity, hε1, ?_⟩
  intro r hr z hz V
  have hrI : r ∈ Icc s s' := ⟨hr.1, by linarith [hr.2]⟩
  have hrs : (⟨r, hrI⟩ : Iss) ∈ Metric.ball ts ρ := by
    rw [Metric.mem_ball]
    change dist r s < ρ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [hr.2]
  by_cases hV : V = 0
  · subst hV
    have hD0 : D r z 0 = 0 := by
      have := hD2 r z 0 0
      simpa using this
    have hQ0 : Q r z 0 = 0 := by
      have := hQ2 r z 0 0
      simpa using this
    simp [hD0, hQ0]
  · have hpos : 0 < gs.inner z V V := gs.pos z V hV
    have hsq : 0 < Real.sqrt (gs.inner z V V) := Real.sqrt_pos.mpr hpos
    set c : ℝ := (Real.sqrt (gs.inner z V V))⁻¹ with hc
    have hss : Real.sqrt (gs.inner z V V) * Real.sqrt (gs.inner z V V) = gs.inner z V V := by
      simpa only [sq] using Real.sq_sqrt hpos.le
    have hunit : gs.inner z (c • V) (c • V) = 1 := by
      rw [metric_smul2, hc]
      field_simp [hsq.ne']
      linarith [hss]
    let p : U := ⟨(⟨z, c • V⟩ : TangentBundle I M), hunit⟩
    have hpX : p ∈ X := subset_closure hz
    have h1 : f ⟨r, hrI⟩ p < 0 := hball hrs p hpX
    have hcc : 0 < c * c := by positivity
    change |D r z (c • V)| - η * Q r z (c • V) < 0 at h1
    rw [hD2, hQ2, abs_mul, abs_of_nonneg hcc.le] at h1
    have h3 : |D r z V| - η * Q r z V < 0 := by
      by_contra hh
      have := mul_nonneg hcc.le (not_lt.mp hh)
      nlinarith
    linarith

end DifferentialGeometry.Geometry.Metric
