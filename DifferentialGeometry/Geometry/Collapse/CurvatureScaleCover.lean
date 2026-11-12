module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpaceApplications
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Filter Set
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem curvatureRadius_ne_top_of_not_sectionalBoundedBelow [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hneg : ¬ SectionalBoundedBelow g 0) (p : M) :
    curvatureRadius g p ≠ ⊤ :=
  fun htop => hneg ((curvatureRadius_eq_top_iff p).mp htop)

theorem toReal_curvatureRadius_pos [T2Space M] (g : SmoothRiemannianMetric I M) {p : M}
    (hfin : curvatureRadius g p ≠ ⊤) : 0 < (curvatureRadius g p).toReal :=
  ENNReal.toReal_pos (curvatureRadius_pos g p).ne' hfin

omit [CompleteSpace E] in
theorem abs_curvatureScale_sub_le [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hfin : ∀ p, curvatureRadius g p ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) (p q : M) :
    |c * (curvatureRadius g p).toReal - c * (curvatureRadius g q).toReal| ≤
      c * (riemannianEDistOf (I := I) g p q).toReal := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (abs_toReal_curvatureRadius_sub_le g hfin p q) hc

omit [CompleteSpace E] in
theorem lipschitzWith_curvatureScale [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p, curvatureRadius g p ≠ ⊤) (c : ℝ≥0) :
    letI := inducedMetricSpace g
    LipschitzWith c (fun p => (c : ℝ) * (curvatureRadius g p).toReal) :=
  inducedMetricSpace_lipschitzWith_iff.2 fun p q => by
    have hc : 0 ≤ (c : ℝ) := c.coe_nonneg
    calc
      |(c : ℝ) * (curvatureRadius g p).toReal - (c : ℝ) * (curvatureRadius g q).toReal|
          = (c : ℝ) * |(curvatureRadius g p).toReal - (curvatureRadius g q).toReal| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      _ ≤ (c : ℝ) * (riemannianEDistOf (I := I) g p q).toReal :=
            mul_le_mul_of_nonneg_left (abs_toReal_curvatureRadius_sub_le g hfin p q) hc

theorem exists_toReal_curvatureRadius_bounds [T3Space M] [ConnectedSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p, curvatureRadius g p ≠ ⊤) :
    ∃ a b : ℝ, 0 < a ∧ ∀ p : M,
      a ≤ (curvatureRadius g p).toReal ∧ (curvatureRadius g p).toReal ≤ b := by
  obtain ⟨a, ha, hfloor⟩ := exists_pos_le_curvatureRadius g
  let := inducedMetricSpace g
  have hLip := lipschitzWith_curvatureScale g hfin 1
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image hLip.continuous.continuousOn
  refine ⟨a, b, ha, fun p => ⟨?_, ?_⟩⟩
  · have h := ENNReal.toReal_mono (hfin p) (hfloor p)
    rwa [ENNReal.toReal_ofReal ha.le] at h
  · have h := hb (mem_image_of_mem _ (mem_univ p))
    simpa using h

omit [CompleteSpace E] in
theorem ricciBoundedBelowOn_of_lt_curvatureRadius [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {p : M} {a : ℝ}
    (hR : ENNReal.ofReal a < curvatureRadius g p) :
    ricciBoundedBelowOn (I := I) g (riemannianBallOf g p a)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2)⁻¹)) := by
  intro x hx v
  exact ricci_lower_of_sectionalBoundedBelowAt g x
    (sectionalBoundedBelowAt_of_lt_curvatureRadius g hR hx) v

theorem ricciBoundedBelowOn_curvatureScale [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {p : M} (hfin : curvatureRadius g p ≠ ⊤)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (hDc : D * c < 1) :
    ricciBoundedBelowOn (I := I) g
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
  exact exists_finite_scale_cover_of_ricci_bound_induced (Λ := ⟨c, hc.le⟩) g S
    (abs_curvatureScale_sub_le g hfin hc.le)
    (fun p => mul_pos hc (toReal_curvatureRadius_pos g (hfin p)))
    hΔ hC (inv_nonneg.mpr hD.le) hsel hover
    (fun p _ => ricciBoundedBelowOn_curvatureScale g (hfin p) hc hD hDc)

theorem exists_finite_curvatureScale_cover
    (g : SmoothRiemannianMetric I M) (hfin : ∀ p : M, curvatureRadius g p ≠ ⊤)
    {c Δ C : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hsel : c * Δ ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    letI := inducedMetricSpace g
    let ρ : M → ℝ := fun p => c * (curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * (Δ / 3))⁻¹
    ∃ J : Set M, J.Finite ∧ J.PairwiseDisjoint (fun p => Metric.ball p (Δ * ρ p / 3)) ∧
      (∀ p : M, ∃ i ∈ J, Metric.ball p (Δ * ρ p) ⊆ Metric.ball i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ Metric.ball i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  obtain ⟨J, -, hJ, hdisj, hcover, hmult⟩ :=
    exists_finite_curvatureScale_cover_of_subset g hfin univ hc hΔ hC hsel hover
  exact ⟨J, hJ, hdisj, fun p => hcover p (mem_univ p), hmult⟩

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

end DifferentialGeometry.Geometry.Collapse
