module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegister
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Metric.Approximation.LowDimensionalRankApplications

open DifferentialGeometry.Geometry.Comparison.Volume

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u v w

def closedCounterexampleRatio (n : ℕ) : ℝ :=
  min (CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4) (1 / (16 * (n : ℝ) ^ 4))

theorem closedCounterexampleRatio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < closedCounterexampleRatio n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact lt_min (by have := CurvatureRadius.euclideanThreeUnitBallVolume_pos; positivity) (by positivity)

theorem closedCounterexampleRatio_lt_volume (n : ℕ) :
    closedCounterexampleRatio n < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume := by
  have := CurvatureRadius.euclideanThreeUnitBallVolume_pos
  exact (min_le_left _ _).trans_lt (by linarith)

theorem closedCounterexampleRatio_mul_le {n : ℕ} (hn : 1 ≤ n) :
    closedCounterexampleRatio n * (16 * (n : ℝ) ^ 4) ≤ 1 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : closedCounterexampleRatio n ≤ 1 / (16 * (n : ℝ) ^ 4) := min_le_right _ _
  calc closedCounterexampleRatio n * (16 * (n : ℝ) ^ 4)
      ≤ 1 / (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 := by field_simp

def boundaryCounterexampleRatio (δStar : ℝ) (n : ℕ) : ℝ :=
  min δStar (min (CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 8) (1 / (16 * (n : ℝ) ^ 4)))

theorem boundaryCounterexampleRatio_pos {δStar : ℝ} (hδ : 0 < δStar) {n : ℕ} (hn : 1 ≤ n) :
    0 < boundaryCounterexampleRatio δStar n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact lt_min hδ (lt_min (by have := CurvatureRadius.euclideanThreeUnitBallVolume_pos; positivity)
    (by positivity))

theorem boundaryCounterexampleRatio_le (δStar : ℝ) (n : ℕ) :
    boundaryCounterexampleRatio δStar n ≤ δStar :=
  min_le_left _ _

theorem boundaryCounterexampleRatio_lt_cap (δStar : ℝ) (n : ℕ) :
    boundaryCounterexampleRatio δStar n < boundaryVolumeCap := by
  have := CurvatureRadius.euclideanThreeUnitBallVolume_pos
  unfold boundaryVolumeCap
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)

theorem boundaryCounterexampleRatio_lt_volume (δStar : ℝ) (n : ℕ) :
    boundaryCounterexampleRatio δStar n < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume :=
  (boundaryCounterexampleRatio_lt_cap δStar n).trans boundaryVolumeCap_lt

theorem boundaryCounterexampleRatio_mul_le (δStar : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    boundaryCounterexampleRatio δStar n * (16 * (n : ℝ) ^ 4) ≤ 1 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : boundaryCounterexampleRatio δStar n ≤ 1 / (16 * (n : ℝ) ^ 4) :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc boundaryCounterexampleRatio δStar n * (16 * (n : ℝ) ^ 4)
      ≤ 1 / (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 := by field_simp

theorem exists_closed_counterexample_of_no_threshold (K : ℕ) (A : ℝ → ℝ)
    (Good : CompactCarrier.{u} → Prop)
    (h : ¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ → Good W)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (W : CompactCarrier.{u}) (_ : ConnectedSpace W.Carrier)
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) ∧
        closedCollapseHypotheses W g K A (closedCounterexampleRatio n) ∧ ¬ Good W := by
  by_contra hno
  apply h
  refine ⟨closedCounterexampleRatio n, closedCounterexampleRatio_pos hn,
    closedCounterexampleRatio_lt_volume n, ?_⟩
  intro W hW g hfin hcol
  by_contra hgood
  exact hno ⟨W, hW, g, hfin, hcol, hgood⟩

theorem exists_boundary_counterexample_of_no_threshold (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (hδ : 0 < δStar)
    (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
      NearlyCuspidalBoundary W g K w → Prop)
    (h : ¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ → Good W g w₀ B)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (W : CompactCarrier.{u}) (_ : ConnectedSpace W.Carrier)
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio δStar n)),
      boundaryVolumeCollapsed W g (boundaryCounterexampleRatio δStar n) ∧
        CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio δStar n) ∧
          ¬ Good W g (boundaryCounterexampleRatio δStar n) B := by
  by_contra hno
  apply h
  refine ⟨boundaryCounterexampleRatio δStar n, boundaryCounterexampleRatio_pos hδ hn,
    boundaryCounterexampleRatio_lt_volume δStar n, ?_⟩
  intro W hW g B hvol hder
  by_contra hgood
  exact hno ⟨W, hW, g, B, hvol, hder, hgood⟩

theorem closed_standing_of_closedCollapseHypotheses {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : closedCollapseHypotheses W g K A (closedCounterexampleRatio n)) (p : W.Carrier) :
    ENNReal.ofReal (2 * (n : ℝ) * firstVolumeScale g p (n : ℝ)⁻¹) < CurvatureRadius.curvatureRadius g p :=
  ofReal_two_mul_firstVolumeScale_lt_of_collapsed g p (by exact_mod_cast hn)
    (closedCounterexampleRatio_mul_le hn) (h.2.1 p)

theorem closed_reduce_of_closedCollapseHypotheses {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h : closedCollapseHypotheses W g K A (closedCounterexampleRatio n)) (p : W.Carrier)
    {C w : ℝ} (hCn : C < n) (hwn : (n : ℝ)⁻¹ ≤ w) (hwc : w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume) :
    ∀ k ≤ K, ∀ q ∈ riemannianBallOf g p (C * firstVolumeScale g p w),
      curvatureDerivativeNorm g k q ≤
        boundaryDerivativeConstant A K C w * (firstVolumeScale g p w ^ (k + 2))⁻¹ := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hδ : closedCounterexampleRatio n * (n : ℝ) ^ 4 ≤ 1 := by
    have h16 := closedCounterexampleRatio_mul_le hn1
    have hpos := closedCounterexampleRatio_pos hn1
    have : (0 : ℝ) ≤ n ^ 4 := by positivity
    nlinarith
  exact curvatureDerivativeNorm_le_on_firstVolumeScale_ball g h.2.2 hnR hδ
    (closed_standing_of_closedCollapseHypotheses hn1 h p) hCn hwn hwc

theorem curvatureDerivativeNorm_le_closedAnalyticBound {D : ClosedEarlyData}
    {T : ClosedThresholds D} (R : ClosedRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h : closedCollapseHypotheses W g K A (closedCounterexampleRatio n))
    (hw' : (n : ℝ)⁻¹ ≤ closedWPrime R.later.scale) (p : W.Carrier) {ρ : ℝ}
    (hρ : 2 * ρ + 2 < n) :
    ∀ k ≤ K, ∀ q ∈ riemannianBallOf g p
        ((2 * ρ + 2) * firstVolumeScale g p (closedWPrime R.later.scale)),
      curvatureDerivativeNorm g k q ≤
        (2 ^ (K + 2))⁻¹ * closedAnalyticBound K (boundaryDerivativeConstant A K) R.later.scale ρ *
          (firstVolumeScale g p (closedWPrime R.later.scale) ^ (k + 2))⁻¹ := by
  intro k hk q hq
  have hwc : closedWPrime R.later.scale < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume :=
    R.later.wPrime_lt_w.trans R.later.w_lt_volume
  have hb := closed_reduce_of_closedCollapseHypotheses hn h p hρ hw' hwc k hk q hq
  unfold closedAnalyticBound
  rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem closed_curvatureRadius_lower_bound_of_closedCollapseHypotheses {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : closedCollapseHypotheses W g K A (closedCounterexampleRatio n)) (p : W.Carrier) :
    ENNReal.ofReal ((n : ℝ) * firstVolumeScale g p (n : ℝ)⁻¹) ≤ CurvatureRadius.curvatureRadius g p := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (closed_standing_of_closedCollapseHypotheses hn h p).le
  have := firstVolumeScale_nonneg g p (n : ℝ)⁻¹
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem exists_closed_standing_sequence_of_no_threshold (K : ℕ) (A : ℝ → ℝ)
    (Good : CompactCarrier.{u} → Prop)
    (h : ¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ → Good W) :
    ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      ∀ n, (∀ p, CurvatureRadius.curvatureRadius (g n) p ≠ ⊤) ∧
        closedCollapseHypotheses (W n) (g n) K A (closedCounterexampleRatio (n + 2)) ∧
        ¬ Good (W n) ∧
        (∀ p, ENNReal.ofReal (2 * ((n + 2 : ℕ) : ℝ) * firstVolumeScale (g n) p ((n + 2 : ℕ) : ℝ)⁻¹)
          < CurvatureRadius.curvatureRadius (g n) p) ∧
        ∀ p (C w : ℝ), C < ((n + 2 : ℕ) : ℝ) → ((n + 2 : ℕ) : ℝ)⁻¹ ≤ w →
          w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
          ∀ k ≤ K, ∀ q ∈ riemannianBallOf (g n) p (C * firstVolumeScale (g n) p w),
            curvatureDerivativeNorm (g n) k q ≤
              boundaryDerivativeConstant A K C w * (firstVolumeScale (g n) p w ^ (k + 2))⁻¹ := by
  have hmem : ∀ n : ℕ, ∃ (W : CompactCarrier.{u}) (_ : ConnectedSpace W.Carrier)
      (g : SmoothRiemannianMetric W.model W.Carrier),
      (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) ∧
        closedCollapseHypotheses W g K A (closedCounterexampleRatio (n + 2)) ∧ ¬ Good W :=
    fun n => exists_closed_counterexample_of_no_threshold K A Good h (by omega)
  choose W hW g hg using hmem
  refine ⟨W, hW, g, fun n => ⟨(hg n).1, (hg n).2.1, (hg n).2.2, fun p => ?_, ?_⟩⟩
  · exact closed_standing_of_closedCollapseHypotheses (by omega) (hg n).2.1 p
  · intro p C w hCn hwn hwc
    exact closed_reduce_of_closedCollapseHypotheses (by omega) (hg n).2.1 p hCn hwn hwc

theorem exists_closed_standing_sequence_of_no_aux_threshold (K : ℕ) (A : ℝ → ℝ)
    (h : ¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
          (Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
                DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0))) :
    ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      ∀ n, (∀ p, CurvatureRadius.curvatureRadius (g n) p ≠ ⊤) ∧
        closedCollapseHypotheses (W n) (g n) K A (closedCounterexampleRatio (n + 2)) ∧
        IsEmpty (Geometrization.GraphPresentation.RawGraphPresentation (W n)) ∧
        (∀ g' : SmoothRiemannianMetric (W n).model (W n).Carrier,
          ¬ DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0) ∧
        ∀ p, ENNReal.ofReal (2 * ((n + 2 : ℕ) : ℝ) *
          firstVolumeScale (g n) p ((n + 2 : ℕ) : ℝ)⁻¹) < CurvatureRadius.curvatureRadius (g n) p := by
  obtain ⟨W, hW, g, hg⟩ := exists_closed_standing_sequence_of_no_threshold K A _ h
  refine ⟨W, hW, g, fun n => ⟨(hg n).1, (hg n).2.1, ?_, ?_, (hg n).2.2.2.1⟩⟩
  · exact not_nonempty_iff.mp fun hne => (hg n).2.2.1 (Or.inl hne)
  · exact fun g' hg' => (hg n).2.2.1 (Or.inr ⟨(hg n).2.1.1, g', hg'⟩)

theorem exists_closedRegister_three_splitting_exclusion (D : ClosedEarlyData)
    (T : ClosedThresholds D) :
    ∃ (η : ℝ) (hη : 0 < η), η < 1 / 10 ∧
      ∃ R : ClosedRegister D { T with beta3UpperBound := η, beta3UpperBound_pos := hη },
        R.later.excl.β₃ < η ∧
        ∀ (Z : Type u) [MetricSpace Z] (z : Z) (C : Type v) [MetricSpace C] [CompleteSpace C]
          (c : C),
          (∀ x y : C, ∃ γ : Icc (0 : ℝ) 1 → C, Continuous γ ∧
            γ ⟨0, by norm_num⟩ = x ∧ γ ⟨1, by norm_num⟩ = y ∧
            ∀ s t, dist (γ s) (γ t) = dist x y * dist s t) →
          dimH (univ : Set C) ≤ 2 →
          DifferentialGeometry.Geometry.Comparison.fourPointComparison 0
            (univ : Set C) →
          ∀ σ : ℝ, σ ≤ R.later.excl.β₃ → DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox z c σ →
            ¬ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, w} z 3 R.later.excl.β₃ := by
  obtain ⟨η, hη, hηsmall, hex⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_uniform_three_splitting_exclusion.{u, v, w}
  obtain ⟨R⟩ := exists_closedRegister D { T with beta3UpperBound := η, beta3UpperBound_pos := hη }
  have hβ₃ : R.later.excl.β₃ < η := R.later.β₃_lt
  refine ⟨η, hη, hηsmall, R, hβ₃, ?_⟩
  intro Z _ z C _ _ c hseg hdim hcomp σ hσ
  exact hex Z z C c hseg hdim hcomp σ R.later.excl.β₃ (hσ.trans hβ₃.le) hβ₃.le

theorem exists_boundary_counterexample_sequence_of_no_threshold (K : ℕ) (A : ℝ → ℝ)
    {δStar : ℝ} (hδ : 0 < δStar)
    (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
      NearlyCuspidalBoundary W g K w → Prop)
    (h : ¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ → Good W g w₀ B) :
    ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
      ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
        CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1)) ∧
        ¬ Good (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) (B n) := by
  have hmem := fun n : ℕ =>
    exists_boundary_counterexample_of_no_threshold K A hδ Good h (n := n + 1) (by omega)
  choose W hW g B hg using hmem
  exact ⟨W, hW, g, B, hg⟩

end DifferentialGeometry.Geometry.Collapse
