import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryModifiedScaleStrictIdx
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryUniformWitnessesIdx
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindingsIdx

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem eventually_exists_firstVolumeScale_envelope_of_no_threshold :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∀ᶠ n : ℕ in atTop, ∀ p q : (W n).Carrier,
            firstVolumeScale (g n) p w - Λ / 2 * (riemannianEDistOf (g n) p q).toReal ≤
              firstVolumeScale (g n) q (w / (2 * (1 + 2 / Λ) ^ 3)) := by
  obtain ⟨δS, hδS, hP⟩ := eventually_exists_firstVolumeScale_envelope_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2, hP hδ₀ hδ₀S K hK W g B (fun n => (hseq n).1)⟩

theorem eventually_exists_smooth_firstVolumeScale_between_and_small_on_collar_of_no_threshold :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n in atTop, ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧ (∀ p, 0 < ρ n p) ∧
              (∀ p, firstVolumeScale (g n) p w / 2 ≤ ρ n p ∧
                ρ n p ≤ 2 * firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              ∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δS, hδS, hP⟩ := eventually_exists_smooth_firstVolumeScale_between_and_small_on_collar_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2, hP hδ₀ hδ₀S K hK W g B (fun n => (hseq n).1)⟩

theorem standing_inequality_and_derivative_bounds_of_no_threshold :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
        ∀ n : ℕ, 3 ≤ n → ∀ p : (W n).Carrier,
          ENNReal.ofReal (2 * n * firstVolumeScale (g n) p (n : ℝ)⁻¹) < curvatureRadius (g n) p ∧
          ∀ {C w : ℝ}, C < n → (n : ℝ)⁻¹ ≤ w → w < euclideanThreeUnitBallVolume →
            ∀ k ≤ K, ∀ q ∈ riemannianBallOf (g n) p (C * firstVolumeScale (g n) p w),
              curvatureDerivativeNorm (g n) k q ≤
                boundaryDerivativeConstant A K C w * (firstVolumeScale (g n) p w ^ (k + 2))⁻¹ := by
  obtain ⟨δS, hδS, hP⟩ := standing_inequality_and_derivative_bounds_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2,
    hP hδ₀ hδ₀S K hK A W g B (fun n => (hseq n).1) (fun n => (hseq n).2.1)⟩

theorem eventually_exists_smooth_firstVolumeScale_between_and_normalizedCenterMetric_bounds_of_no_threshold :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n : ℕ in atTop, ∃ hρ : ∀ p, 0 < ρ n p,
              ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧
              (∀ p, firstVolumeScale (g n) p w / 2 ≤ ρ n p ∧
                ρ n p ≤ 2 * firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              (∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
              ∀ p : (W n).Carrier,
                w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
                    (ballVolume (g n) p (ρ n p)).toReal / ρ n p ^ 3 ∧
                (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p
                    ((n : ℝ) / 4),
                  SectionalBoundedBelowAt (normalizedCenterMetric (g n) (ρ n p) (hρ p)) y
                    (-(((n : ℝ) / 4) ^ 2)⁻¹)) ∧
                (∀ R : ℝ, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
                  ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p R,
                    curvatureDerivativeNorm (normalizedCenterMetric (g n) (ρ n p) (hρ p)) k y ≤
                      (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2)
                        (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
                (0 < distanceToBoundary (W n) (g n) p →
                  n * (distanceToBoundary (W n) (g n) p).toReal /
                      ((distanceToBoundary (W n) (g n) p).toReal + 3) <
                    (distanceToBoundary (W n) (g n) p).toReal / ρ n p) ∧
                (ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
                  (n : ℝ) / 2 < (distanceToBoundary (W n) (g n) p).toReal / ρ n p ∧
                  ∀ b : ℝ, b ≤ (n : ℝ) / 2 →
                    riemannianBallOf (g n) p (b * ρ n p) ⊆
                      (W n).model.interior (W n).Carrier)) ∧
            ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δS, hδS, hP⟩ := eventually_exists_smooth_firstVolumeScale_between_and_normalizedCenterMetric_bounds_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2,
    hP hδ₀ hδ₀S K hK A hA W g B (fun n => (hseq n).1) (fun n => (hseq n).2.1)⟩

theorem eventually_exists_smooth_firstVolumeScale_strict_between_and_le_on_collar_of_no_threshold :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (Good : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{u}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n in atTop, (∀ p, 0 < ρ n p) ∧
              ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧
              (∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
              ∀ p, firstVolumeScale (g n) p w / 2 < ρ n p ∧
                ρ n p < 2 * firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ (i : Fin (B n).count) (q : CuspHalfSpace),
              q.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun q) ≤ ε := by
  obtain ⟨δS, hδS, hP⟩ := eventually_exists_smooth_firstVolumeScale_strict_between_and_le_on_collar_succ.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2, hP hδ₀ hδ₀S K hK W g B (fun n => (hseq n).1)⟩

section Completion

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem exists_model_witness_at_scale_on_completion_of_no_threshold :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {δ' T : ℝ}, 0 < δ' →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (Good : ∀ (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier) (w : ℝ),
        NearlyCuspidalBoundary W g K w → Prop),
      (¬ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
          boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
            Good W g w₀ B) →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, ¬ Good (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)) ∧
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤)),
        (∀ n, RiemannianMetricComplete (I := 𝓡 3) (ĝ n)) →
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (pieceInteriorMetric (W n) (g n) ⊤).inner x) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (ρ : (W n).Carrier → ℝ) (hρ : ∀ p, 0 < ρ p),
        (∀ p, ρ p < 2 * firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        ∀ (p : (W n).pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary (W n) (g n) p →
        ∃ s ∈ Icc T V, ∃ hs : 0 < s,
          (∀ y ∈ Metric.ball p (400 * (s * ρ p)),
            SectionalBoundedBelowAt (ĝ n) y (-((1 / 60) ^ 2 * (s * ρ p)⁻¹ ^ 2))) ∧
          ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
            Nonempty (@KleinerLottApprox ((W n).pieceInterior ⊤) C
              ((inducedMetricSpace (ĝ n)).rescale (s * ρ p)⁻¹ (inv_pos.mpr (mul_pos hs (hρ p))))
              mC p o δ) := by
  obtain ⟨δS, hδS, hP⟩ := exists_model_witness_at_scale_on_completion_succ
  refine ⟨δS, hδS, ?_⟩
  intro K hK A hA Λ w hΛ hw hwc δ' T hδ' δ₀ hδ₀ hδ₀S Good hno
  obtain ⟨W, hW, g, B, hseq⟩ :=
    exists_boundary_counterexample_sequence_of_no_threshold K A hδ₀ Good hno
  exact ⟨W, hW, g, B, fun n => (hseq n).2.2, fun ĝ hcomp heq =>
    hP K hK A hA hΛ hw hwc hδ' hδ₀ hδ₀S W g B (fun n => (hseq n).1) (fun n => (hseq n).2.1) ĝ
      hcomp heq⟩

end Completion

end DifferentialGeometry.Geometry.Collapse
