module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickScaleCurvatureRadiusLowerBound

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem thick_seed : ∃ c : ℝ, 0 < c ∧
    ∀ (Q : OrientedThreeStage.{u}) (ĝ : Q.Metric) (p : Q.Carrier) (w r a : ℝ),
      0 < w → 0 < r → curvatureRadius ĝ p = ENNReal.ofReal r →
      ENNReal.ofReal (w * r ^ 3) ≤ Geometry.Collapse.ballVolume ĝ p r → 0 < a → a ≤ r →
      (∀ q ∈ riemannianBallOf ĝ p a, SectionalBoundedBelowAt ĝ q (-(a ^ 2)⁻¹)) ∧
        ENNReal.ofReal (c * w * a ^ 3) ≤ Geometry.Collapse.ballVolume ĝ p a := by
  obtain ⟨c, hc, hseed⟩ := seed_scale_down.{u}
  refine ⟨c, hc, ?_⟩
  intro Q ĝ p w r a hw hr hcr hvol ha har
  exact hseed Q.Carrier ĝ p w r a hw ha har
    (sec_lower_on_ball_of_curvatureRadius Q ĝ p hr hcr) hvol

theorem hasNormalizedSeed_of_uniformScaleLowerBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (hscale : ∀ w : ℝ, 0 < w → ∃ a : ℝ, 0 < a ∧ ∃ T : ℝ,
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        curvatureRadius s.normalizedMetric p = ENNReal.ofReal ρ →
        ENNReal.ofReal (w * ρ ^ 3) ≤ Geometry.Collapse.ballVolume s.normalizedMetric p ρ → a ≤ ρ) :
    ∀ w : ℝ, 0 < w → ∃ T a v : ℝ, 0 < a ∧ 0 < v ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r →
        curvatureRadius s.normalizedMetric p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ Geometry.Collapse.ballVolume s.normalizedMetric p r →
        HasNormalizedSeed s p a v := by
  obtain ⟨c, hc, hseed⟩ := thick_seed.{u}
  intro w hw
  obtain ⟨a, ha, T, hT⟩ := hscale w hw
  refine ⟨T, a, c * w, ha, mul_pos hc hw, ?_⟩
  intro s hs p r hr hcr hvol
  exact hseed s.stage s.normalizedMetric p w r a hw hr hcr hvol ha (hT s hs p r hr hcr hvol)

theorem thickSequenceHasHyperbolicSubsequence_of_curvatureBounds {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Geometry.Collapse.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2))
    (K : ℕ)
    (hW1 : ∃ (b T C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Geometry.Collapse.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹)
    (w : ℝ) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w :=
  thickSequenceHasHyperbolicSubsequence_of_tracedRegionSupply_and_seedSupply Hp hdec hneg hLTF03 hW2 w
    (hasNormalizedSeed_of_uniformScaleLowerBound (thick_scale_lower_bound Hp K hW1))

end DifferentialGeometry.RicciFlow.LongTime
