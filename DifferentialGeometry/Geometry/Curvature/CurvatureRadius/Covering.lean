module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpaceApplications

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Curvature.CurvatureRadius


section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem abs_curvatureScale_sub_le [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hfin : ∀ p, curvatureRadius g p ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) (p q : M) :
    |c * (curvatureRadius g p).toReal - c * (curvatureRadius g q).toReal| ≤
      c * (riemannianEDistOf (I := I) g p q).toReal := by
  have key : ∀ a b : M, (curvatureRadius g a).toReal ≤
      (curvatureRadius g b).toReal + (riemannianEDistOf (I := I) g a b).toReal := by
    intro a b
    have hd : riemannianEDistOf (I := I) g a b ≠ ⊤ := riemannianEDistOf_ne_top g a b
    rw [← ENNReal.toReal_add (hfin b) hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b, hd⟩)
      (curvatureRadius_le_add_riemannianEDistOf g a b)
  have habs : |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| ≤
      (riemannianEDistOf (I := I) g p q).toReal := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [key p q]
    · have h := key q p
      rw [riemannianEDistOf_comm] at h
      linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left habs hc

omit [CompleteSpace E] in
theorem ricciBoundedBelowOn_of_lt_curvatureRadius [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {p : M} {a : ℝ}
    (hR : ENNReal.ofReal a < curvatureRadius g p) :
    BonnetMyers.ricciBoundedBelowOn (I := I) g (riemannianBallOf g p a)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2)⁻¹)) := by
  intro x hx v
  exact ricci_lower_of_sectionalBoundedBelowAt g x
    (sectionalBoundedBelowAt_of_lt_curvatureRadius g hR hx) v

omit [CompleteSpace E] in
theorem sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    {p : M} {r : ℝ} (hr : 0 < r) (hR : ENNReal.ofReal r ≤ curvatureRadius g p) :
    ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact fun q hq => sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hq
  · have hreal : (curvatureRadius g p).toReal = r := by
      rw [← heq, ENNReal.toReal_ofReal hr.le]
    have hclosed : ∀ q ∈ riemannianBallOf g p (curvatureRadius g p).toReal,
        SectionalBoundedBelowAt g q (-(((curvatureRadius g p).toReal) ^ 2)⁻¹) := by
      have hRpos : 0 < (curvatureRadius g p).toReal := by
        rw [hreal]
        exact hr
      intro q hq v w
      have hqlt : riemannianEDistOf (I := I) g p q <
          ENNReal.ofReal (curvatureRadius g p).toReal := hq
      have hd : riemannianEDistOf (I := I) g p q ≠ ⊤ := ne_top_of_lt hqlt
      have hd0 : 0 ≤ (riemannianEDistOf (I := I) g p q).toReal := ENNReal.toReal_nonneg
      have hdR : (riemannianEDistOf (I := I) g p q).toReal < (curvatureRadius g p).toReal := by
        rw [← ENNReal.ofReal_toReal hd] at hqlt
        exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mp hqlt
      have hev : ∀ᶠ s in 𝓝[<] (curvatureRadius g p).toReal,
          -(s ^ 2)⁻¹ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2) ≤
            metricRm04StandardAt (I := I) (M := M) g q v w w v := by
        filter_upwards [Ioo_mem_nhdsLT hdR] with s hs
        have hs0 : 0 < s := lt_of_le_of_lt hd0 hs.1
        have hlt : ENNReal.ofReal s < curvatureRadius g p := by
          rw [← heq]
          exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by simpa only [hreal] using hs.2)
        have hqr : q ∈ riemannianBallOf g p s := by
          change riemannianEDistOf (I := I) g p q < ENNReal.ofReal s
          rw [← ENNReal.ofReal_toReal hd]
          exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr hs.1
        exact sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hqr v w
      have hcont : ContinuousAt
          (fun s : ℝ => -(s ^ 2)⁻¹ * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2))
          (curvatureRadius g p).toReal := by
        have hne : (curvatureRadius g p).toReal ^ 2 ≠ 0 := by positivity
        exact (((continuousAt_id.pow 2).inv₀ hne).neg).mul continuousAt_const
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    intro q hq
    have hq' : q ∈ riemannianBallOf g p (curvatureRadius g p).toReal := by
      simpa only [hreal] using hq
    have h := hclosed q hq'
    simpa only [hreal] using h

theorem ricciBoundedBelowOn_curvatureScale [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {p : M} (hfin : curvatureRadius g p ≠ ⊤)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (hDc : D * c < 1) :
    BonnetMyers.ricciBoundedBelowOn (I := I) g
      (riemannianBallOf g p (D * (c * (curvatureRadius g p).toReal)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (-((D⁻¹ / (c * (curvatureRadius g p).toReal)) ^ 2))) := by
  have hR := toReal_curvatureRadius_pos g hfin
  set R := (curvatureRadius g p).toReal with hRdef
  have hlt : D * (c * R) < R := by
    have h : D * (c * R) = (D * c) * R := by ring
    rw [h]
    exact mul_lt_of_lt_one_left hR hDc
  have hRlt : ENNReal.ofReal (D * (c * R)) < curvatureRadius g p := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hlt
  have hκ : (D⁻¹ / (c * R)) ^ 2 = ((D * (c * R)) ^ 2)⁻¹ := by
    field_simp
  rw [hκ]
  exact ricciBoundedBelowOn_of_lt_curvatureRadius g hRlt

theorem exists_finite_disjoint_curvatureScale_selection [T3Space M] [ConnectedSpace M]
    [CompactSpace M] (g : SmoothRiemannianMetric I M) (hfin : ∀ p : M, curvatureRadius g p ≠ ⊤)
    (P : Set M) {c : ℝ} (hc : 0 < c) :
    letI := inducedMetricSpace g
    let r : M → ℝ := fun p => c * (curvatureRadius g p).toReal
    ∃ J : Set M, J ⊆ P ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => Metric.ball p (r p)) ∧
      ∀ p ∈ P, ∃ i ∈ J, (Metric.ball p (r p) ∩ Metric.ball i (r i)).Nonempty ∧
        r p ≤ 2 * r i ∧ dist p i < 3 * r i ∧ Metric.ball p (r p) ⊆ Metric.ball i (5 * r i) := by
  let := inducedMetricSpace g
  intro r
  obtain ⟨a, b, ha, hab⟩ := exists_toReal_curvatureRadius_bounds g hfin
  exact Metric.exists_finite_disjoint_ball_selection
    (isCompact_univ.totallyBounded.subset (subset_univ P)) r (mul_pos hc ha)
    (fun p _ => mul_le_mul_of_nonneg_left (hab p).1 hc.le)
    (fun p _ => mul_le_mul_of_nonneg_left (hab p).2 hc.le)

theorem exists_finite_disjoint_curvatureScale_selection_riemannianBallOf [T3Space M]
    [ConnectedSpace M] [CompactSpace M] (g : SmoothRiemannianMetric I M)
    (hfin : ∀ p : M, curvatureRadius g p ≠ ⊤) (P : Set M) {c : ℝ} (hc : 0 < c) :
    let r : M → ℝ := fun p => c * (curvatureRadius g p).toReal
    ∃ J : Set M, J ⊆ P ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => riemannianBallOf g p (r p)) ∧
      ∀ p ∈ P, ∃ i ∈ J, (riemannianBallOf g p (r p) ∩ riemannianBallOf g i (r i)).Nonempty ∧
        r p ≤ 2 * r i ∧ (riemannianEDistOf (I := I) g p i).toReal < 3 * r i ∧
          riemannianBallOf g p (r p) ⊆ riemannianBallOf g i (5 * r i) := by
  intro r
  have h := exists_finite_disjoint_curvatureScale_selection g hfin P hc
  simp only [inducedMetricSpace_ball g, inducedMetricSpace_dist g] at h
  exact h

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]
  [T3Space M] [ConnectedSpace M] [CompactSpace M]

theorem curvatureScale_enlargement_lt_one {c Δ C : ℝ}
    (hsel : c * Δ ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    (3 * C + 2 * (Δ / 3)) * c < 1 := by
  have h : (3 * C + 2 * (Δ / 3)) * c = 3 * (c * C) + 2 / 3 * (c * Δ) := by ring
  rw [h]
  linarith

theorem exists_finite_curvatureScale_cover_of_subset
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p : M, curvatureRadius g p ≠ ⊤) (S : Set M)
    {c Δ C : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hsel : c * Δ ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    letI := inducedMetricSpace g
    let ρ : M → ℝ := fun p => c * (curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * (Δ / 3))⁻¹
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => Metric.ball p (Δ * ρ p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, Metric.ball p (Δ * ρ p) ⊆ Metric.ball i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ Metric.ball i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  intro ρ q
  have hD : 0 < 3 * C + 2 * (Δ / 3) := by positivity
  have hDc := curvatureScale_enlargement_lt_one hsel hover
  exact DifferentialGeometry.Geometry.Metric.Distance.exists_finite_scale_cover_of_ricci_bound_induced (Λ := ⟨c, hc.le⟩) g S
    (abs_curvatureScale_sub_le g hfin hc.le)
    (fun p => mul_pos hc (toReal_curvatureRadius_pos g (hfin p)))
    hΔ hC (inv_nonneg.mpr hD.le) hsel hover
    (fun p _ => ricciBoundedBelowOn_curvatureScale g (hfin p) hc hD hDc)

theorem exists_finite_curvatureScale_cover_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p : M, curvatureRadius g p ≠ ⊤) (S : Set M)
    {c Δ C : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hsel : c * Δ ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    let ρ : M → ℝ := fun p => c * (curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * (Δ / 3))⁻¹
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧
      J.PairwiseDisjoint (fun p => riemannianBallOf g p (Δ * ρ p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, riemannianBallOf g p (Δ * ρ p) ⊆ riemannianBallOf g i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ riemannianBallOf g i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  intro ρ q
  have h := exists_finite_curvatureScale_cover_of_subset g hfin S hc hΔ hC hsel hover
  simp only [inducedMetricSpace_ball g] at h
  exact h

end Inner

end DifferentialGeometry.Geometry.Curvature.CurvatureRadius
