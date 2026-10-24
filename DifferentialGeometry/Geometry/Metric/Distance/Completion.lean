import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Completion
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import DifferentialGeometry.Geometry.Metric.Distance.PathLength
import DifferentialGeometry.Geometry.Metric.Segment
import DifferentialGeometry.Topology.MetricSpace.GeodesicCompactness
import DifferentialGeometry.Topology.MetricSpace.Completion
import DifferentialGeometry.Topology.MetricSpace.VariationParametrization
import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


private theorem exists_approximate_geodesic
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y) :
    ∀ x y : M, ∀ ε : ℝ, 0 < ε →
      ∃ γ : ℝ → M, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
          dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε) := by
  let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have hR : IsRiemannianManifold I M := by
    constructor
    intro a b
    change edist a b = riemannianEDistOf g a b
    exact hmetric a b
  intro x y ε hε
  obtain ⟨c, hc, hc0, hc1, hlen⟩ :=
    Manifold.exists_short_curve_of_isRiemannianManifold (I := I) x y hε
  have hv : BoundedVariationOn c univ := (hlen.trans_le le_top).ne
  let ℓ := (eVariationOn c univ).toReal
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hℓlt : ℓ < dist x y + ε := by
    have h := (ENNReal.toReal_lt_toReal hv ENNReal.ofReal_ne_top).mpr hlen
    simpa only [ℓ, ENNReal.toReal_ofReal (add_nonneg dist_nonneg hε.le)] using h
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, q, hqLip, hq0, hq1, hqφ, hqvar⟩ :=
    Metric.exists_lipschitz_parametrization_of_finite_variation c hc hv
  let γ : ℝ → M := fun t =>
    q ⟨projIcc 0 ℓ hℓ0 (ℓ * t), (projIcc 0 ℓ hℓ0 (ℓ * t)).property⟩
  have hγc : Continuous γ := by
    dsimp only [γ]
    exact hqLip.continuous.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := ℓ) (h := hℓ0)).comp
        (continuous_const.mul continuous_id))
  have hγ0 : γ 0 = x := by
    dsimp only [γ]
    rw [mul_zero, projIcc_left]
    exact hq0.trans hc0
  have hγ1 : γ 1 = y := by
    have harg : ℓ ∈ Icc (0 : ℝ) ℓ := ⟨hℓ0, le_rfl⟩
    dsimp only [γ]
    rw [mul_one, projIcc_of_mem hℓ0 harg]
    simp only [ℓ, hq1, hc1]
  have hγd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε) := by
    intro a ha b hb hab
    have ha' : ℓ * a ∈ Icc (0 : ℝ) ℓ :=
      ⟨mul_nonneg hℓ0 ha.1, (mul_le_mul_of_nonneg_left ha.2 hℓ0).trans_eq (mul_one ℓ)⟩
    have hb' : ℓ * b ∈ Icc (0 : ℝ) ℓ :=
      ⟨mul_nonneg hℓ0 hb.1, (mul_le_mul_of_nonneg_left hb.2 hℓ0).trans_eq (mul_one ℓ)⟩
    have hdist := hqLip.dist_le_mul ⟨ℓ * a, ha'⟩ ⟨ℓ * b, hb'⟩
    have hdist' : dist (q ⟨ℓ * a, ha'⟩) (q ⟨ℓ * b, hb'⟩) ≤ ℓ * (b - a) := by
      calc
        dist (q ⟨ℓ * a, ha'⟩) (q ⟨ℓ * b, hb'⟩) ≤
            1 * dist (⟨ℓ * a, ha'⟩ : Icc (0 : ℝ) ℓ) ⟨ℓ * b, hb'⟩ := hdist
        _ = |ℓ * a - ℓ * b| := by
          rw [one_mul, Subtype.dist_eq, Real.dist_eq]
        _ = ℓ * (b - a) := by
          rw [← mul_sub,
            abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hℓ0 (sub_nonpos.mpr hab))]
          ring
    have hγa : γ a = q ⟨ℓ * a, ha'⟩ := by
      dsimp only [γ]
      rw [projIcc_of_mem hℓ0 ha']
    have hγb : γ b = q ⟨ℓ * b, hb'⟩ := by
      dsimp only [γ]
      rw [projIcc_of_mem hℓ0 hb']
    rw [hγa, hγb]
    calc
      dist (q ⟨ℓ * a, ha'⟩) (q ⟨ℓ * b, hb'⟩) ≤ ℓ * (b - a) := hdist'
      _ = (b - a) * ℓ := by ring
      _ ≤ (b - a) * (dist x y + ε) :=
        mul_le_mul_of_nonneg_left hℓlt.le (sub_nonneg.mpr hab)
  exact ⟨γ, hγc, hγ0, hγ1, hγd⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_sphere_point_near_completion_point
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (q : UniformSpace.Completion M) (x : M) {rho : ℝ} (hrho : 0 ≤ rho)
    (hr : rho < dist (x : UniformSpace.Completion M) q) :
    ∃ y : M, dist x y = rho ∧ dist (y : UniformSpace.Completion M) q <
      2 * (dist (x : UniformSpace.Completion M) q - rho) := by
  exact Metric.exists_sphere_point_near_completion_point
    (exists_approximate_geodesic g hmetric) q x hrho hr

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M]

theorem exists_completion_segment_of_punctured_compact_ball
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {q : UniformSpace.Completion M} {R : ℝ}
    (hcompact : IsCompact (Metric.closedBall q R))
    (hcover : Metric.closedBall q R ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (x : M) (hx : dist (x : UniformSpace.Completion M) q < R / 2) :
    ∃ f : C(Icc (0 : ℝ) 1, UniformSpace.Completion M),
      f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = q ∧
      (∀ s, f s ∈ Metric.closedBall q R) ∧
      ∀ s t, dist (f s) (f t) = dist (x : UniformSpace.Completion M) q * dist s t := by
  have _ : FiniteDimensional ℝ E := inferInstance
  have _ : NeZero (Module.finrank ℝ E) := inferInstance
  have _ : I.Boundaryless := inferInstance
  have _ : SigmaCompactSpace M := inferInstance
  exact Metric.exists_completion_segment_of_punctured_compact_ball
    (exists_approximate_geodesic g hmetric) hcompact hcover x hx


theorem exists_radial_segment_of_punctured_compact_ball
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {q : UniformSpace.Completion M}
    {R : ℝ} (hcompact : IsCompact (Metric.closedBall q R))
    (hcover : Metric.closedBall q R ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (x : M) (hx : dist (x : UniformSpace.Completion M) q < R / 2) :
    ∃ gamma : C(ℝ, UniformSpace.Completion M),
      gamma 0 = q ∧ gamma (dist (x : UniformSpace.Completion M) q) = x ∧
      ∀ s ∈ Icc 0 (dist (x : UniformSpace.Completion M) q),
        ∀ t ∈ Icc 0 (dist (x : UniformSpace.Completion M) q),
          dist (gamma s) (gamma t) = |s - t| := by
  obtain ⟨f, hf0, hf1, _, hf⟩ :=
    exists_completion_segment_of_punctured_compact_ball g hmetric hcompact hcover x hx
  let L := dist (x : UniformSpace.Completion M) q
  by_cases hz : L = 0
  · have heq : (x : UniformSpace.Completion M) = q := dist_eq_zero.mp hz
    refine ⟨ContinuousMap.const _ q, rfl, heq.symm, ?_⟩
    intro s hs t ht
    have hs0 : s = 0 := le_antisymm (hz ▸ hs.2) hs.1
    have ht0 : t = 0 := le_antisymm (hz ▸ ht.2) ht.1
    simp only [ContinuousMap.const_apply, dist_self, hs0, ht0, sub_self, abs_zero]
  have hL : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
  let c : C(ℝ, Icc (0 : ℝ) 1) :=
    ⟨fun t => projIcc 0 1 zero_le_one (1 - t / L),
      continuous_projIcc.comp (continuous_const.sub (continuous_id.div_const L))⟩
  refine ⟨f.comp c, ?_, ?_, ?_⟩
  · simpa only [ContinuousMap.comp_apply, c, ContinuousMap.coe_mk, zero_div, sub_zero,
      projIcc_right] using hf1
  · change f (c L) = x
    simpa only [c, ContinuousMap.coe_mk, div_self hL.ne', sub_self,
      projIcc_left] using hf0
  · intro s hs t ht
    have hs' : 1 - s / L ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr ((div_le_one hL).mpr hs.2)
      · exact sub_le_self _ (div_nonneg hs.1 hL.le)
    have ht' : 1 - t / L ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr ((div_le_one hL).mpr ht.2)
      · exact sub_le_self _ (div_nonneg ht.1 hL.le)
    simp only [ContinuousMap.comp_apply, c, ContinuousMap.coe_mk, hf, Subtype.dist_eq,
      Real.dist_eq, projIcc_of_mem zero_le_one hs', projIcc_of_mem zero_le_one ht']
    change L * |(1 - s / L) - (1 - t / L)| = |s - t|
    rw [show (1 - s / L) - (1 - t / L) = (t - s) / L by ring,
      abs_div, abs_of_pos hL, mul_div_cancel₀ _ hL.ne', abs_sub_comm]

theorem exists_smooth_geodesic_minimizer_of_completion_point_avoidance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p q : M} (hp : dist (p : UniformSpace.Completion M) z < r / 3)
    (hq : dist (q : UniformSpace.Completion M) z < r / 3) :
    ∃ gamma : ℝ → M, gamma 0 = p ∧ gamma 1 = q ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (gamma s : UniformSpace.Completion M) ∈ Metric.closedBall z r) ∧
      metricPathELength g gamma 0 1 = ENNReal.ofReal (dist p q) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        metricPathELength g gamma a b = ENNReal.ofReal (b - a) * ENNReal.ofReal (dist p q)) ∧
      Riemannian.Geodesic.IsGeodesicOn (I := I) g gamma (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        g.inner (gamma s) (mfderiv 𝓘(ℝ, ℝ) I gamma s 1)
          (mfderiv 𝓘(ℝ, ℝ) I gamma s 1) = dist p q ^ 2 := by
  have hr : 0 < r := by linarith only [hp, dist_nonneg (x := (p : UniformSpace.Completion M)) (y := z)]
  have hpz : 0 < dist (p : UniformSpace.Completion M) z :=
    dist_pos.mpr (fun h => hz ⟨p, h⟩)
  have hqz : 0 < dist (q : UniformSpace.Completion M) z :=
    dist_pos.mpr (fun h => hz ⟨q, h⟩)
  obtain ⟨a, ha0, ha1, _, ha⟩ := exists_completion_segment_of_punctured_compact_ball
    g hmetric hcompact hcover p (by linarith only [hp, hr])
  obtain ⟨b, hb0, hb1, _, hb⟩ := exists_completion_segment_of_punctured_compact_ball
    g hmetric hcompact hcover q (by linarith only [hq, hr])
  have hgap := dist_lt_dist_add_dist_of_geodesic_avoidance hpz hqz
    a b ha0 ha1 hb0 hb1 ha hb havoid
  rw [UniformSpace.Completion.dist_eq, dist_comm z] at hgap
  have htri := dist_triangle (p : UniformSpace.Completion M) z (q : UniformSpace.Completion M)
  rw [UniformSpace.Completion.dist_eq, dist_comm z] at htri
  exact exists_smooth_geodesic_minimizer_of_punctured_compact_ball g hmetric
    UniformSpace.Completion.coe_isometry hcompact hcover hgap
    (by linarith only [hp, hq, htri])

end DifferentialGeometry.Geometry
