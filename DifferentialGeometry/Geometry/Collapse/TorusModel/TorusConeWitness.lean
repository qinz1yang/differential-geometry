module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Curvature
public import DifferentialGeometry.Geometry.Metric.FlatTorus.BallChart
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Metric.InnerProductRadialCone
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLott
public import DifferentialGeometry.Geometry.Metric.Regularity
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThreeApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set _root_.Metric DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Manifold ContDiff

section

open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold Bundle DifferentialGeometry.MetricGeometry _root_.Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "gE3" => DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def weakMetric {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
    (n : ℕ∞ω) (hn : n ≤ ∞) (g : SmoothRiemannianMetric I3 X) :
    ContMDiffRiemannianMetric I3 n E3 (TangentSpace I3 : X → Type _) where
  inner := g.inner
  symm := g.symm
  pos := g.pos
  isVonNBounded := g.isVonNBounded
  contMDiff := g.contMDiff.of_le hn

theorem weakMetric_sectional {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E3 X] [IsManifold I3 ∞ X] (n : ℕ∞ω) (hn : n ≤ ∞)
    (g : SmoothRiemannianMetric I3 X)
    (hg : ∀ y, SectionalBoundedBelowAt g y 0) (x : X) (v w : TangentSpace I3 x) :
    0 ≤ (weakMetric n hn g).sectionalCurvature x v w :=
  MetricSmoothing.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hg x v w

theorem isRiemannianManifold_weak {Y : Type} [MetricSpace Y] [ChartedSpace E3 Y]
    [IsManifold I3 ∞ Y] (n : ℕ∞ω) (hn : n ≤ ∞) (g : SmoothRiemannianMetric I3 Y)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI : RiemannianBundle (fun x : Y => TangentSpace I3 x) :=
      ⟨(weakMetric n hn g).toRiemannianMetric⟩
    IsRiemannianManifold I3 Y := by
  exact DifferentialGeometry.Geometry.Riemannian.isRiemannianManifold_weaken
    (I := I3) (X := Y) g n hn hmetric

theorem torAtBig (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (K : ℕ) {ε e δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (he : 0 < e) (he1 : e < 1 / 40) (hδ : 0 < δ) (hδ2 : δ < radialSmoothingConeError (ε / 4))
    (p : DifferentialGeometry.FlatTorus.Tor Λ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hdiam : Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) ≤ δ * (s * r)) :
    radialConeWitnessAt (DifferentialGeometry.FlatTorus.torMetric Λ) K ε e δ p r s hr hs := by
  have hδ1 : δ < 1 := hδ2.trans_le ((min_le_left _ _).trans (by norm_num))
  have hn : ((K - 1 : ℕ) : ℕ∞ω) ≤ ∞ := by simp
  have hsr : 0 < s * r := mul_pos hs hr
  have hsec : ∀ y, SectionalBoundedBelowAt (DifferentialGeometry.FlatTorus.torMetric Λ) y 0 := fun y =>
    FlatTorus.torMetric_sectional Λ y le_rfl
  obtain ⟨φ⟩ := kleinerLottApprox_punit_of_diam_le p (isCompact_univ.isBounded) hδ hδ1 (s * r) hsr hdiam
  have hF := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ)
    hsr φ RadialConeData.punit
    (fun y _ => FlatTorus.torMetric_sectional Λ y (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    hε hε1 hδ2 he he1
  have hδ5 : δ < 1 / 5 := hδ2.trans_le ((min_le_left _ _).trans (by norm_num))
  have hΨ : ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 (DifferentialGeometry.FlatTorus.Tor Λ)
      (DifferentialGeometry.FlatTorus.Tor Λ) ∞, Ψ.source = Metric.ball p (ρ' * (s * r)) ∧ Ψ.target = univ := by
    intro ρ' hρ'
    refine ⟨(Diffeomorph.refl I3 (DifferentialGeometry.FlatTorus.Tor Λ) ∞).toPartialDiffeomorph, ?_, rfl⟩
    symm
    refine eq_univ_of_forall fun x => ?_
    rw [Metric.mem_ball]
    have h1 : dist x p ≤ Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p)
    exact h1.trans_lt (hdiam.trans_lt
      ((mul_lt_mul_of_pos_right hδ5 hsr).trans_le
        (mul_le_mul_of_nonneg_right hρ'.1 hsr.le)))
  have : NeZero (Module.finrank ℝ E3) := ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  unfold radialConeWitnessAt
  refine ⟨DifferentialGeometry.FlatTorus.Tor Λ, DifferentialGeometry.FlatTorus.torusMetricSpace Λ, inferInstance, inferInstance,
    weakMetric _ hn (DifferentialGeometry.FlatTorus.torMetric Λ), p, inferInstance, inferInstance,
    isRiemannianManifold_weak _ hn (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ),
    weakMetric_sectional _ hn (DifferentialGeometry.FlatTorus.torMetric Λ) hsec,
    fourPointComparison_zero_univ_of_sectional_nonneg (DifferentialGeometry.FlatTorus.torMetric Λ)
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) hsec,
    segments_of_riemannianEDistOf_eq (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ),
    PUnit.{1}, inferInstance, PUnit.unit, ⟨RadialConeData.punit⟩, inferInstance,
    fun τ hτ hτ1 => exists_kleinerLottApprox_rescale_point_of_compactSpace p hτ hτ1,
    DifferentialGeometry.FlatTorus.Tor Λ, inferInstance, inferInstance, inferInstance, Homeomorph.refl _,
    fun y _ => FlatTorus.torMetric_sectional Λ y (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))), ⟨φ⟩, hF, hΨ⟩

theorem torAtSmall (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {f : ℝ} (hf0 : 0 < f) (hf : ∀ i, f ≤ Λ.L i)
    (K : ℕ) {ε e δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40) (hδ : 0 < δ)
    (hδ2 : δ < radialSmoothingConeError (ε / 4)) (p : DifferentialGeometry.FlatTorus.Tor Λ) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hsr : s * r ≤ δ * (f / 4)) :
    radialConeWitnessAt (DifferentialGeometry.FlatTorus.torMetric Λ) K ε e δ p r s hr hs := by
  have hδ1 : δ < 1 := hδ2.trans_le ((min_le_left _ _).trans (by norm_num))
  have hn : ((K - 1 : ℕ) : ℕ∞ω) ≤ ∞ := by simp
  have hsr0 : 0 < s * r := mul_pos hs hr
  have hsec : ∀ y, SectionalBoundedBelowAt (DifferentialGeometry.FlatTorus.torMetric Λ) y 0 := fun y =>
    FlatTorus.torMetric_sectional Λ y le_rfl
  have hbuf : ∀ y ∈ Metric.ball p (400 * (s * r)),
      SectionalBoundedBelowAt (DifferentialGeometry.FlatTorus.torMetric Λ) y (-((1 / 60) ^ 2 * (s * r)⁻¹ ^ 2)) :=
    fun y _ => FlatTorus.torMetric_sectional Λ y (by
      have : 0 ≤ ((1 / 60 : ℝ) ^ 2 * ((s * r)⁻¹) ^ 2) := by positivity
      linarith)
  obtain ⟨pt, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  obtain ⟨φ⟩ := DifferentialGeometry.FlatTorus.nonempty_kleinerLottApprox_smallBall Λ hf0 hf (DifferentialGeometry.FlatTorus.torPi Λ pt) hsr0 hδ hδ1 hsr
  have hF := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ)
    hsr0 φ (RadialConeData.ofInnerProductSpace E3) hbuf hε hε1 hδ2 he he1
  have hΨ : ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 (DifferentialGeometry.FlatTorus.Tor Λ) E3 ∞,
      Ψ.source = Metric.ball (DifferentialGeometry.FlatTorus.torPi Λ pt) (ρ' * (s * r)) ∧ Ψ.target = univ := by
    intro ρ' hρ'
    refine DifferentialGeometry.FlatTorus.exists_ball_partialDiffeomorph Λ hf0 hf pt (mul_pos (by linarith [hρ'.1]) hsr0) ?_
    nlinarith [hρ'.2]
  have : NeZero (Module.finrank ℝ E3) := ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  unfold radialConeWitnessAt
  refine ⟨E3, inferInstance, inferInstance, inferInstance,
    weakMetric _ hn (gE3), 0, inferInstance, inferInstance,
    isRiemannianManifold_weak _ hn (gE3) riemannianEDistOf_euclid,
    weakMetric_sectional _ hn (gE3) DifferentialGeometry.Geometry.Riemannian.VolumeComparison.sectionalThree_euclidean_sec,
    fourPointComparison_zero_univ_of_sectional_nonneg (gE3)
      riemannianEDistOf_euclid DifferentialGeometry.Geometry.Riemannian.VolumeComparison.sectionalThree_euclidean_sec,
    segments_of_riemannianEDistOf_eq (gE3) riemannianEDistOf_euclid,
    E3, inferInstance, 0, ⟨RadialConeData.ofInnerProductSpace E3⟩, inferInstance,
    fun τ hτ hτ1 => ⟨0, fun R' hR' _ =>
      RadialConeData.nonempty_kleinerLottApprox_rescale_self
        (RadialConeData.ofInnerProductSpace E3) R' hR' hτ hτ1⟩,
    E3, inferInstance, inferInstance, inferInstance, Homeomorph.refl _, hbuf, ⟨φ⟩, hF, hΨ⟩

end DifferentialGeometry.Geometry.Collapse

end

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem torusMetric_radialConeWitness (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {f D : ℝ} (hf0 : 0 < f)
    (hf : ∀ i, f ≤ Λ.L i) (hD : Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) ≤ D) (K : ℕ)
    {Λ' w ε e T V δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40)
    (hδ : 0 < δ) (hδ2 : δ < radialSmoothingConeError (ε / 4)) (hT : 0 < T) (hTV : T ≤ V)
    (hV : 4 * T * D ≤ δ ^ 2 * f * V) :
    radialConeWitness (DifferentialGeometry.FlatTorus.torMetric Λ) K Λ' w ε e T V δ := by
  intro p r hr _
  by_cases hsmall : T * r ≤ δ * (f / 4)
  · exact ⟨T, ⟨le_rfl, hTV⟩, hT, torAtSmall Λ hf0 hf K hε hε1 he he1 hδ hδ2 p hr hT hsmall⟩
  · have hVpos : 0 < V := hT.trans_le hTV
    have hlt : δ * (f / 4) < T * r := not_le.mp hsmall
    have hDle : D ≤ δ * (V * r) := by
      have h1 : δ ^ 2 * f * V < 4 * T * (δ * (V * r)) := by
        have h2 : δ * f < 4 * (T * r) := by linarith
        have h3 : 0 < δ * V := mul_pos hδ hVpos
        nlinarith
      have h4 : 4 * T * D < 4 * T * (δ * (V * r)) := lt_of_le_of_lt hV h1
      have h5 : 0 < 4 * T := by positivity
      exact (mul_lt_mul_iff_right₀ h5 |>.mp h4).le
    exact ⟨V, ⟨hTV, le_rfl⟩, hVpos,
      torAtBig Λ K hε hε1 he he1 hδ hδ2 p hr hVpos (hD.trans hDle)⟩

end DifferentialGeometry.Geometry.Collapse
