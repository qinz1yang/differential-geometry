import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MetricSpace M]

theorem riemannianEDistOf_eq_edist
    (g : SmoothRiemannianMetric I M)
    (hgeo : ∀ x y : M, x ≠ y → ∃ γ : ℝ → M,
      γ 0 = x ∧ γ (dist x y) = y ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      (∀ t : ℝ, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1))
    (hpot : ∀ x : M, ∃ F : ℝ → M → ℝ,
      (∀ ε : ℝ, 0 < ε → ContMDiff I 𝓘(ℝ, ℝ) 1 (F ε)) ∧
      (∀ ε : ℝ, 0 < ε → F ε x = 0) ∧
      (∀ y : M, Tendsto (fun ε : ℝ => F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (dist x y))) ∧
      (∀ (ε : ℝ), 0 < ε → ∀ (z : M) (v : TangentSpace I z),
        |mvfderiv I (F ε) z v| ≤ Real.sqrt (g.inner z v v))) :
    ∀ x y : M, riemannianEDistOf g x y = edist x y := by
  intro x y
  apply le_antisymm
  · by_cases hxy : x = y
    · subst y
      rw [riemannianEDistOf_self, edist_self]
    · obtain ⟨γ, hγ0, hγd, hγcont, hγunit⟩ := hgeo x y hxy
      have hspeed : ∀ t ∈ Ioo (0 : ℝ) (dist x y),
          Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) ≤ 1 := by
        intro t ht
        rw [hγunit t, Real.sqrt_one]
      have hle := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound
        g (a := 0) (b := dist x y) (C := 1) dist_nonneg (hγcont.contMDiffOn.of_le (by decide)) hspeed
      have hle' : riemannianEDistOf g x y ≤ ENNReal.ofReal (dist x y) := by
        simpa [hγ0, hγd, sub_zero] using hle
      simpa [edist_dist, Real.dist_eq, abs_of_nonneg dist_nonneg] using hle'
  · obtain ⟨F, hFcont, hF0, hFlim, hFbound⟩ := hpot x
    have hle : ∀ ε : ℝ, 0 < ε → edist (F ε x) (F ε y) ≤ riemannianEDistOf g x y := by
      intro ε hε
      have hbound : ∀ (z : M) (v : TangentSpace I z),
          ‖(mfderiv I 𝓘(ℝ, ℝ) (F ε) z v : ℝ)‖ ≤
            (1 : ℝ≥0) * Real.sqrt (g.inner z v v) := by
        intro z v
        change |mvfderiv I (F ε) z v| ≤ (1 : ℝ) * Real.sqrt (g.inner z v v)
        simpa only [NNReal.coe_one, one_mul] using hFbound ε hε z v
      have h := DifferentialGeometry.Geometry.edist_map_le_of_metric_mfderiv_bound
        (g := g) (f := F ε) (C := 1) (by norm_num) (hFcont ε hε) hbound x y
      rw [hF0 ε hε] at h ⊢
      simpa using h
    have hlim : Tendsto (fun ε : ℝ => edist (F ε x) (F ε y))
        (𝓝[>] (0 : ℝ)) (𝓝 (edist x y)) := by
      have habs : Tendsto (fun ε : ℝ => |F ε y|) (𝓝[>] (0 : ℝ))
          (𝓝 |dist x y|) := (hFlim y).abs
      have hof : Tendsto (fun ε : ℝ => ENNReal.ofReal |F ε y|) (𝓝[>] (0 : ℝ))
          (𝓝 (ENNReal.ofReal |dist x y|)) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp habs
      have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          edist (F ε x) (F ε y) = ENNReal.ofReal |F ε y| := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [hF0 ε hε, edist_dist, Real.dist_eq]
        simp
      have hof' : Tendsto (fun ε : ℝ => ENNReal.ofReal |F ε y|) (𝓝[>] (0 : ℝ))
          (𝓝 (edist x y)) := by
        simpa [edist_dist, Real.dist_eq, abs_of_nonneg dist_nonneg] using hof
      exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hcongr) hof'
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact le_of_tendsto hlim (hpos.mono fun ε hε => hle ε hε)

end DifferentialGeometry.Geometry.Metric
