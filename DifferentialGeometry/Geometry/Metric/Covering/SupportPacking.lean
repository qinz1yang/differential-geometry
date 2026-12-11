module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.InnerProductSpace.AffineProjectionDistance
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionPacking
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.ScaledBallComparison
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleFiniteFamily
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleMultiplicity
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleSelectionFinite
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists
public import DifferentialGeometry.Topology.MetricSpace.LipschitzBallSelection
public import DifferentialGeometry.Topology.MetricSpace.VariableRadiusCover

public section

set_option autoImplicit false
noncomputable section
open Set Metric Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
theorem selected_center_geometry_of_local_scale_control
    (I : Set H) (r : H → ℝ) (x₀ : H) (r₀ b B : ℝ)
    (hr₀ : 0 < r₀) (hb : 1 ≤ b)
    (hscale : ∀ i ∈ I, dist i x₀ ≤ 128 * b * max (r i) r₀ →
      r₀ / B ≤ r i ∧ r i ≤ B * r₀) :
    let D : ℝ := 80 * B + 31
    let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
    ∀ i ∈ J, r₀ / B ≤ r i ∧ r i ≤ B * r₀ ∧ dist i x₀ < D * b * r₀ := by
  dsimp only
  let D : ℝ := 80 * B + 31
  let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  intro i hi
  obtain ⟨z, hzi, hzx⟩ := hi.2
  have hzleft : dist i z ≤ 80 * b * r i := by
    simpa only [mem_closedBall, dist_comm z i] using hzi
  have hzright : dist z x₀ < 30 * b * r₀ := hzx
  have hraw : dist i x₀ < 80 * b * r i + 30 * b * r₀ :=
    (dist_triangle i z x₀).trans_lt (add_lt_add_of_le_of_lt hzleft hzright)
  have hmax : 0 ≤ max (r i) r₀ := hr₀.le.trans (le_max_right _ _)
  have hlocality : dist i x₀ ≤ 128 * b * max (r i) r₀ := by
    apply hraw.le.trans
    calc
      _ ≤ 80 * b * max (r i) r₀ + 30 * b * max (r i) r₀ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ ≤ 128 * b * max (r i) r₀ := by nlinarith [mul_nonneg hbpos.le hmax]
  obtain ⟨hlo, hup⟩ := hscale i hi.1 hlocality
  refine ⟨hlo, hup, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 80 * b)
  nlinarith [mul_pos hbpos hr₀]

theorem ncard_le_pow_finrank_of_pairwiseDisjoint_balls
    (I : Set H) (hI : I.Finite) (r : H → ℝ)
    (P : Submodule ℝ H) [FiniteDimensional ℝ P]
    (x₀ : H) (r₀ b B δ : ℝ) (hr₀ : 0 < r₀) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hr : ∀ i ∈ I, 0 < r i)
    (hdisjoint : I.PairwiseDisjoint (fun i => ball i (r i)))
    (hscale : ∀ i ∈ I, dist i x₀ ≤ 128 * b * max (r i) r₀ →
      r₀ / B ≤ r i ∧ r i ≤ B * r₀)
    (hflat : ∀ i ∈ I, dist i x₀ < r₀ / δ →
      infDist i (AffineSubspace.mk' x₀ P : Set H) ≤ δ * r₀)
    (hδ : 0 < δ) (hinterior : δ * (80 * B + 31) * b < 1) :
    let D : ℝ := 80 * B + 31
    let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
    (J.ncard : ℝ) ≤ (1 + 2 * B * D * b) ^ Module.finrank ℝ P := by
  dsimp only
  let D : ℝ := 80 * B + 31
  let J : Set H := I ∩ {i | (closedBall i (80 * b * r i) ∩ ball x₀ (30 * b * r₀)).Nonempty}
  have hlocal : ∀ i ∈ J, r₀ / B ≤ r i ∧ r i ≤ B * r₀ ∧ dist i x₀ < D * b * r₀ :=
    selected_center_geometry_of_local_scale_control I r x₀ r₀ b B hr₀ hb hscale
  have hJ : J.Finite := hI.subset (fun _ hi => hi.1)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hDpos : 0 < D := by dsimp [D]; nlinarith [hB]
  have hδB : δ * B < 1 / 2 := by
    have hDge : 2 * B ≤ D := by dsimp [D]; nlinarith [hB]
    have hDb : 2 * B ≤ D * b := hDge.trans (le_mul_of_one_le_right hDpos.le hb)
    have h2 : δ * (2 * B) ≤ δ * (D * b) := mul_le_mul_of_nonneg_left hDb hδ.le
    have hi' : δ * D * b < 1 := by simpa only [D] using hinterior
    nlinarith
  have hinside : D * b * r₀ < r₀ / δ := by
    apply (lt_div_iff₀ hδ).mpr
    have hi' : δ * D * b < 1 := by simpa only [D] using hinterior
    have hh := mul_lt_mul_of_pos_right hi' hr₀
    nlinarith
  have hq : 0 < r₀ / B := div_pos hr₀ hBpos
  have hδr : δ * r₀ ≤ (r₀ / B) / 2 := by
    have h := mul_lt_mul_of_pos_right hδB hr₀
    rw [div_div]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < B * 2)]
    nlinarith
  let : Fintype J := hJ.fintype
  have hnormal (i : J) :
      ‖((i : H) - x₀) - P.starProjection ((i : H) - x₀)‖ ≤ (r₀ / B) / 2 := by
    rw [P.norm_sub_starProjection_eq_infDist_affine]
    exact (hflat i i.property.1 ((hlocal i i.property).2.2.trans hinside)).trans hδr
  have hsep (i j : J) (hij : i ≠ j) : 2 * (r₀ / B) ≤ dist (i : H) (j : H) := by
    have hne : (i : H) ≠ (j : H) := fun h => hij (Subtype.ext h)
    have hd := (disjoint_ball_ball_iff (hr i i.property.1) (hr j j.property.1)).mp
      (hdisjoint i.property.1 j.property.1 hne)
    have hi := (hlocal i i.property).1
    have hj := (hlocal j j.property).1
    linarith
  have hR : 0 ≤ D * b * r₀ := mul_nonneg (mul_nonneg hDpos.le hbpos.le) hr₀.le
  have hpack := P.card_le_of_near_subspace_separated_family
    (fun i : J => (i : H)) x₀ (R := D * b * r₀) (ε := 2 * (r₀ / B))
    (δ := (r₀ / B) / 2) hR (by linarith)
    (fun i => by simpa only [dist_eq_norm] using (hlocal i i.property).2.2.le)
    hnormal hsep
  have hconstant : 1 + 2 * (D * b * r₀) / (2 * (r₀ / B) - 2 * ((r₀ / B) / 2)) =
      1 + 2 * B * D * b := by
    have hg : 2 * (r₀ / B) - 2 * ((r₀ / B) / 2) = r₀ / B := by ring
    rw [hg]
    field_simp [hBpos.ne', hr₀.ne']
  rw [hconstant, Set.fintypeCard_eq_ncard] at hpack
  exact hpack

section Metric

variable {X : Type*} [MetricSpace X]

theorem exists_finite_disjoint_lipschitz_scale_selection_of_compact
    {K : Set X} (hK : IsCompact K) (E : Set X) (hEK : E ⊆ K) {ρ : X → ℝ} {Λ : NNReal} {Δ : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (hΔ : 0 < Δ) (hsmall : (Λ : ℝ) * Δ ≤ 1 / 100) :
    ∃ I : Set X, I ⊆ E ∧ I.Finite ∧ I.PairwiseDisjoint (fun i => ball i (Δ * ρ i / 3)) ∧
      ∀ p ∈ E, ∃ i ∈ I, dist p i < 7 / 10 * Δ * ρ i ∧
        ρ p < 101 / 100 * ρ i ∧ ball p (Δ * ρ p) ⊆ ball i (2 * Δ * ρ i) := by
  exact Metric.exists_finite_disjoint_lipschitz_scale_selection_of_compact_envelope
    (K := K) (E := E) hK hEK hρ hρpos hΔ hsmall

theorem exists_finite_maximal_ball_cover_of_envelope
    {S : Set X} (htot : TotallyBounded S) (Z : Set X) (r : X → ℝ)
    (hS : ∀ v, (ball v (r v) ∩ Z).Nonempty → v ∈ S)
    {rmin R : ℝ} (hmin : 0 < rmin) (hlower : ∀ p, rmin ≤ r p) (hupper : ∀ p, r p ≤ R) :
    ∃ I : Set X, I.Finite ∧
      (∀ i ∈ I, (ball i (r i) ∩ Z).Nonempty ∧
        ∀ q, (ball q (r q) ∩ Z).Nonempty → ball i (r i) ⊆ ball q (r q) → r q ≤ 2 * r i) ∧
      I.PairwiseDisjoint (fun i => ball i (r i)) ∧
      (∀ i ∈ I, ∀ q, dist i q ≤ 10 * r i → r q ≤ 20 * r i) ∧
      Z ⊆ ⋃ i ∈ I, ball i (5 * r i) := by
  exact Metric.exists_finite_maximal_ball_cover_of_totallyBounded_candidates
    htot Z r hmin hlower hupper hS

variable [MeasurableSpace X] [BorelSpace X]

theorem exists_finite_scale_cover_with_multiplicity_of_compact
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (E : Set X) (hEK : E ⊆ K) {ρ : X → ℝ}
    {Λ : NNReal} {Δ C b : ℝ} (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (hΔ : 0 < Δ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hselection : (Λ : ℝ) * Δ ≤ 1 / 100) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hpos : ∀ i ∈ E, 0 < μ.real (ball i (Δ * ρ i / 3)))
    (hfinite : ∀ i ∈ E, μ (ball i ((3 * C + 2 * (Δ / 3)) * ρ i)) ≠ ⊤)
    (hcomparison : ∀ i ∈ E, μ.real (ball i ((3 * C + 2 * (Δ / 3)) * ρ i)) ≤
      b * μ.real (ball i (Δ * ρ i / 3))) :
    ∃ I : Set X, I ⊆ E ∧ I.Finite ∧ I.PairwiseDisjoint (fun i => ball i (Δ * ρ i / 3)) ∧
      (∀ p ∈ E, ∃ i ∈ I, ball p (Δ * ρ p) ⊆ ball i (2 * Δ * ρ i)) ∧
      ∀ x : X, ((I ∩ {i | x ∈ ball i (C * ρ i)}).ncard : ℝ) ≤ b := by
  exact DifferentialGeometry.Geometry.Metric.exists_finite_scale_cover_with_multiplicity_of_compact_envelope
    μ (K := K) (E := E) hK hEK hρ hρpos hΔ hC hb hselection hoverlap hpos hfinite hcomparison

end Metric

section Proper

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {Hm : Type*} [TopologicalSpace Hm] {Im : ModelWithCorners ℝ E Hm} [Im.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace Hm M]
  [IsManifold Im ∞ M] [T2Space (TangentBundle Im M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace Im x)]
  [IsRiemannianManifold Im M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace Im x)]
  [ConnectedSpace M] [ProperSpace M] [SigmaCompactSpace M]

theorem exists_finite_scale_cover_of_ricci_bound_proper
    (g : SmoothRiemannianMetric Im M) (hEnorm : TensorInner.Tangent.IsMetricNorm (I := Im) g)
    {K : Set M} (hK : IsCompact K) (S : Set M) (hSK : S ⊆ K) {ρ : M → ℝ} {Λ : NNReal}
    {Δ C q : ℝ} (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (hΔ : 0 < Δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hselection : (Λ : ℝ) * Δ ≤ 1 / 100) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hRic : ∀ p ∈ S, Comparison.BonnetMyers.ricciBoundedBelowOn (I := Im) g
      (ball p ((3 * C + 2 * (Δ / 3)) * ρ p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ p) ^ 2)))) :
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => ball p (Δ * ρ p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (Δ * ρ p) ⊆ ball i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ ball i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := Im) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let D := 3 * C + 2 * (Δ / 3)
  have hs : 0 < Δ / 3 := by positivity
  have hsD : Δ / 3 ≤ D := by dsimp only [D]; linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm (t : ℝ) (ht : 0 < t) : 0 < modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
    modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hball (p : M) (r : ℝ) :
      {y : M | riemannianEDist Im p y < ENNReal.ofReal r} = ball p r := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := Im), edist_lt_ofReal]
    exact dist_comm p y ▸ Iff.rfl
  apply exists_finite_scale_cover_with_multiplicity_of_compact μ hK S hSK hρ hρpos hΔ hC
    (div_nonneg (hm D (hs.trans_le hsD)).le (hm _ hs).le) hselection hoverlap
  · intro p _
    exact ENNReal.toReal_pos (measure_ball_pos μ p
      (div_pos (mul_pos hΔ (hρpos p)) (by norm_num))).ne' (measure_ball_lt_top (μ := μ)).ne
  · intro p _
    exact (measure_ball_lt_top (μ := μ)).ne
  · intro p hp
    have hric := hRic p hp
    rw [← hball p (D * ρ p)] at hric
    have hc := Comparison.Volume.ballVolume_mul_scale_le_model_ratio g hEnorm p hq (hρpos p) hs hsD hric
    have hv (r : ℝ) : Comparison.Volume.AsymptoticVolumeRatio.ballVolume g p r = μ (ball p r) := by
      simp only [Comparison.Volume.AsymptoticVolumeRatio.ballVolume, μ, hball]
    rw [hv, hv] at hc
    have hc' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ball_lt_top (μ := μ)).ne) hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (hm D (hs.trans_le hsD)).le (hm _ hs).le)] at hc'
    have hid : (Δ / 3) * ρ p = Δ * ρ p / 3 := by ring
    simpa only [hid, D, Measure.real] using hc'

theorem ncard_supports_meeting_ball_le_of_ricci_bound_proper
    (g : SmoothRiemannianMetric Im M) (hEnorm : TensorInner.Tangent.IsMetricNorm (I := Im) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C a q : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 < a) (hq : 0 ≤ q) (hbudget : Λ * max R C ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → Comparison.BonnetMyers.ricciBoundedBelowOn (I := Im) g
      (ball (c j) (4 * (R + 2 * C + a) * ρ (c j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ (c j)) ^ 2)))) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * ρ p)).Nonempty}.ncard : ℝ) ≤
      modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (4 * (R + 2 * C + a)) /
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := Im) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let D := 4 * (R + 2 * C + a)
  have haD : a ≤ D := by dsimp only [D]; linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm (t : ℝ) (ht : 0 < t) : 0 < modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
    modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hball (x : M) (r : ℝ) :
      {y : M | riemannianEDist Im x y < ENNReal.ofReal r} = ball x r := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := Im), edist_lt_ofReal]
    exact dist_comm x y ▸ Iff.rfl
  apply DifferentialGeometry.Geometry.Metric.card_supports_meeting_ball_le μ J c S hρ hρpos hR hC ha.le
    (div_nonneg (hm D (ha.trans_le haD)).le (hm a ha).le) hbudget hS hdisj p
  · intro j _ _
    exact ENNReal.toReal_pos (measure_ball_pos μ (c j) (mul_pos ha (hρpos (c j)))).ne'
      (measure_ball_lt_top (μ := μ)).ne
  · intro j _ _
    exact (measure_ball_lt_top (μ := μ)).ne
  · intro j hj hmeet
    have hric := hRic j hj hmeet
    rw [← hball (c j) (D * ρ (c j))] at hric
    have hcmp := Comparison.Volume.ballVolume_mul_scale_le_model_ratio g hEnorm (c j) hq (hρpos (c j)) ha haD hric
    have hv (r : ℝ) : Comparison.Volume.AsymptoticVolumeRatio.ballVolume g (c j) r = μ (ball (c j) r) := by
      simp only [Comparison.Volume.AsymptoticVolumeRatio.ballVolume, μ, hball]
    rw [hv, hv] at hcmp
    have hcmp' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top (μ := μ)).ne) hcmp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (hm D (ha.trans_le haD)).le (hm a ha).le)] at hcmp'
    simpa only [D, Measure.real] using hcmp'

theorem ncard_supports_meeting_ball_le_of_scaled_ricci_bound_proper
    (g : SmoothRiemannianMetric Im M) (hEnorm : TensorInner.Tangent.IsMetricNorm (I := Im) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ R C a q : ℝ} (hΔ : 0 < Δ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ha : 0 < a) (hq : 0 ≤ q)
    (hbudget : Λ * max (R * Δ) (C * Δ) ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * Δ * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * Δ * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * Δ * ρ p)).Nonempty → Comparison.BonnetMyers.ricciBoundedBelowOn (I := Im) g
      (ball (c j) (4 * (R + 2 * C + a) * Δ * ρ (c j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / (Δ * ρ (c j))) ^ 2)))) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * Δ * ρ p)).Nonempty}.ncard : ℝ) ≤
      modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (4 * (R + 2 * C + a)) /
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h := ncard_supports_meeting_ball_le_of_ricci_bound_proper g hEnorm J c S hρ hρpos
    (R := R * Δ) (C := C * Δ) (a := a * Δ) (q := q / Δ) (by positivity) (by positivity)
    (by positivity) (div_nonneg hq hΔ.le) hbudget hS hdisj p (by
      intro j hj hmeet
      have hr := hRic j hj hmeet
      have h1 : 4 * (R * Δ + 2 * (C * Δ) + a * Δ) * ρ (c j) =
          4 * (R + 2 * C + a) * Δ * ρ (c j) := by ring
      have h2 : q / Δ / ρ (c j) = q / (Δ * ρ (c j)) := by rw [div_div]
      rw [h1, h2]
      exact hr)
  have h1 : 4 * (R * Δ + 2 * (C * Δ) + a * Δ) = Δ * (4 * (R + 2 * C + a)) := by ring
  rw [h1, mul_comm a Δ, modelVolume_neg_sq_scale q Δ _ _ hq hΔ hn,
    modelVolume_neg_sq_scale q Δ _ _ hq hΔ hn,
    mul_div_mul_left _ _ (pow_ne_zero _ hΔ.ne')] at h
  exact h

end Proper

section CurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {Hc : Type*} [TopologicalSpace Hc] {Ic : ModelWithCorners ℝ E Hc} [Ic.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hc M]
  [IsManifold Ic ∞ M] [T2Space (TangentBundle Ic M)]
  [T3Space M] [ConnectedSpace M] [CompactSpace M]

theorem exists_finite_curvatureScale_cover
    (g : SmoothRiemannianMetric Ic M) (hfin : ∀ p : M, DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤)
    {c Δ C : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hsel : c * Δ ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    letI := inducedMetricSpace g
    let ρ : M → ℝ := fun p => c * (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * (Δ / 3))⁻¹
    ∃ J : Set M, J.Finite ∧ J.PairwiseDisjoint (fun p => Metric.ball p (Δ * ρ p / 3)) ∧
      (∀ p : M, ∃ i ∈ J, Metric.ball p (Δ * ρ p) ⊆ Metric.ball i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ Metric.ball i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  obtain ⟨J, -, hJ, hdisj, hcover, hmult⟩ :=
    exists_finite_curvatureScale_cover_of_subset g hfin univ hc hΔ hC hsel hover
  exact ⟨J, hJ, hdisj, fun p => hcover p (mem_univ p), hmult⟩

end CurvatureScale

section Subcover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {Hs : Type*} [TopologicalSpace Hs] {Is : ModelWithCorners ℝ E Hs} [Is.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hs M]
  [IsManifold Is ∞ M] [T2Space (TangentBundle Is M)]
  [T3Space M] [ConnectedSpace M] [CompactSpace M]

theorem exists_fin_subcover_curvatureScale
    (g : SmoothRiemannianMetric Is M) (hfin : ∀ p : M, DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) (S : Set M)
    {c a C : ℝ} (hc : 0 < c) (ha : 0 < a) (hC : 0 ≤ C)
    (hsel : c * a ≤ 1 / 100) (hover : c * C ≤ 1 / 4)
    {Pk : Type*} (center : Pk → M) (plateau domain : Pk → Set M)
    (hpacket : ∀ p ∈ S, ∃ P : Pk, center P = p ∧
      riemannianBallOf g p (4 * a * (c * (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p).toReal)) ⊆ plateau P ∧
      domain P ⊆ riemannianBallOf g p (C * (c * (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p).toReal))) :
    let ρ : M → ℝ := fun p => c * (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * a)⁻¹
    ∃ (n : ℕ) (F : Fin n → Pk), (∀ k, center (F k) ∈ S) ∧
      Function.Injective (fun k => center (F k)) ∧
      Pairwise (fun k l => Disjoint (riemannianBallOf g (center (F k)) (a * ρ (center (F k))))
        (riemannianBallOf g (center (F l)) (a * ρ (center (F l))))) ∧
      S ⊆ ⋃ k, plateau (F k) ∧
      ∀ x : M, (({k | x ∈ domain (F k)} : Set (Fin n)).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  intro ρ q
  let := inducedMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace Is x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian g
  have := hRM
  have := hcont
  have hLip : LipschitzWith ⟨c, hc.le⟩ ρ :=
    inducedMetricSpace_lipschitzWith_iff.2 (abs_curvatureScale_sub_le g hfin hc.le)
  have hD : 0 < 3 * C + 2 * a := by positivity
  have hDc : (3 * C + 2 * a) * c < 1 := by nlinarith only [hsel, hover]
  have hpacket' : ∀ p ∈ S, ∃ P : Pk, center P = p ∧
      Metric.ball p (4 * a * ρ p) ⊆ plateau P ∧ domain P ⊆ Metric.ball p (C * ρ p) := by
    intro p hp
    simp only [inducedMetricSpace_ball g]
    exact hpacket p hp
  have h := Comparison.Volume.exists_fin_bounded_multiplicity_cover_of_ricci_bound g hEnorm S hLip
    (fun p => mul_pos hc (toReal_curvatureRadius_pos g (hfin p))) ha hC (inv_nonneg.mpr hD.le)
    (show c * a ≤ 1 / 2 by linarith only [hsel]) hover (fun p _ => by
      rw [inducedMetricSpace_ball g]
      exact ricciBoundedBelowOn_curvatureScale g (hfin p) hc hD hDc)
    center plateau domain hpacket'
  simp only [inducedMetricSpace_ball g] at h
  exact h

end Subcover

section Maximal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {Hx : Type*} [TopologicalSpace Hx] {Ix : ModelWithCorners ℝ E Hx} [Ix.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hx M]
  [IsManifold Ix ∞ M] [T2Space (TangentBundle Ix M)]
  [T3Space M] [ConnectedSpace M] [CompactSpace M]

theorem exists_maximal_disjoint_ball_selection
    (g : SmoothRiemannianMetric Ix M) (hfin : ∀ p : M, DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) (S : Set M)
    {c a C : ℝ} (hc : 0 < c) (ha : 0 < a) (hC : 0 ≤ C)
    (hsel : c * a ≤ 1 / 100) (hover : c * C ≤ 1 / 4) :
    let ρ : M → ℝ := fun p => c * (DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p).toReal
    let q : ℝ := (3 * C + 2 * a)⁻¹
    (∃ J : Set M, Maximal (fun K : Set M => K ⊆ S ∧
      K.PairwiseDisjoint (fun i => riemannianBallOf g i (a * ρ i))) J) ∧
    ∀ J : Set M, Maximal (fun K : Set M => K ⊆ S ∧
      K.PairwiseDisjoint (fun i => riemannianBallOf g i (a * ρ i))) J →
      J.Finite ∧ S ⊆ ⋃ i ∈ J, riemannianBallOf g i (4 * a * ρ i) ∧
      ∀ x : M, ((J ∩ {i | x ∈ riemannianBallOf g i (C * ρ i)}).ncard : ℝ) ≤
        modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
          modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  intro ρ q
  let := inducedMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace Ix x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian g
  have := hRM
  have := hcont
  have hLip : LipschitzWith ⟨c, hc.le⟩ ρ :=
    inducedMetricSpace_lipschitzWith_iff.2 (abs_curvatureScale_sub_le g hfin hc.le)
  have hD : 0 < 3 * C + 2 * a := by positivity
  have hDc : (3 * C + 2 * a) * c < 1 := by nlinarith
  have h := Comparison.Volume.maximal_scale_selection_of_ricci_bound g hEnorm S hLip
    (fun p => mul_pos hc (toReal_curvatureRadius_pos g (hfin p))) ha hC (inv_nonneg.mpr hD.le)
    (show c * a ≤ 1 / 2 by linarith) hover (fun p _ => by
      rw [inducedMetricSpace_ball g]
      exact ricciBoundedBelowOn_curvatureScale g (hfin p) hc hD hDc)
  simp only [inducedMetricSpace_ball g] at h
  exact h

end Maximal

end DifferentialGeometry.Geometry.Metric
