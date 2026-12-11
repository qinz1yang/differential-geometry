module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileHypotheses
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer.Defs

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

def kcapPt (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hKcap :
      ∀ A : ℝ, 0 < A → ∃ Q _T θ : ℝ, 1 ≤ Q ∧ 0 < θ ∧ ∀ Dcap : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
        ∃ T' : ℝ, ∀ s : RegularSlice F.observation, T' ≤ s.time → ∀ T₀ : ℝ, T' ≤ T₀ → T₀ ≤ s.time →
        ∀ (p : CutoffParameters)
          (records : ∀ i : Fin (sliceHistory F s).eventCount,
            T₀ - θ ≤ (sliceHistory F s).time i.succ →
            GeometricCutoffRecord (sliceHistory F s).toHistory i p),
          (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
            p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
            32 * (Dcap + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) →
          ∀ y : s.stage.Carrier,
          (∃ (j : Fin (sliceHistory F s).eventCount)
              (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
              (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
              (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) hl y)
              (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
              B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
                s.time - (sliceHistory F s).time j.succ ≤
                  θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (Dcap : ℝ → ℝ) (hD : ∀ A : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap A) :
    ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop :=
  fun A s y =>
    if hA : 0 < A then
      let θ : ℝ := (hKcap A hA).choose_spec.choose_spec.choose
      let T' : ℝ := ((hKcap A hA).choose_spec.choose_spec.choose_spec.2.2 (Dcap A) (hD A)).choose
      ∃ T₀ : ℝ, T' ≤ T₀ ∧ T₀ ≤ s.time ∧
      ∃ (p : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i p),
      (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
          p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
          32 * (Dcap A + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
          (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) ∧
      (∃ (j : Fin (sliceHistory F s).eventCount)
            (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
            (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
            (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
              (Fin.last (sliceHistory F s).eventCount) hl y)
            (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
            B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap A + 1 ∧
              s.time - (sliceHistory F s).time j.succ ≤
                θ * (((records j hj).static b).neck.scale)⁻¹)
    else False

theorem hcap_of_Kcap (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hKcap :
      ∀ A : ℝ, 0 < A → ∃ Q _T θ : ℝ, 1 ≤ Q ∧ 0 < θ ∧ ∀ Dcap : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
        ∃ T' : ℝ, ∀ s : RegularSlice F.observation, T' ≤ s.time → ∀ T₀ : ℝ, T' ≤ T₀ → T₀ ≤ s.time →
        ∀ (p : CutoffParameters)
          (records : ∀ i : Fin (sliceHistory F s).eventCount,
            T₀ - θ ≤ (sliceHistory F s).time i.succ →
            GeometricCutoffRecord (sliceHistory F s).toHistory i p),
          (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
            p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
            32 * (Dcap + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) →
          ∀ y : s.stage.Carrier,
          (∃ (j : Fin (sliceHistory F s).eventCount)
              (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
              (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
              (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) hl y)
              (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
              B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
                s.time - (sliceHistory F s).time j.succ ≤
                  θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (Dcap : ℝ → ℝ) (hD : ∀ A : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap A) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → kcapPt Hp hKcap Dcap hD A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y := by
  intro A hA
  have hspec := (hKcap A hA).choose_spec.choose_spec.choose_spec
  have hT' := (hspec.2.2 (Dcap A) (hD A)).choose_spec
  refine ⟨(hKcap A hA).choose, 1, (hspec.2.2 (Dcap A) (hD A)).choose, hspec.1, le_rfl, ?_⟩
  intro s hs y _ _ hc z hz
  rw [kcapPt, dite_eq_left hA] at hc
  obtain ⟨T₀, hT₀, hT₀s, p, records, hrec, hcp⟩ := hc
  exact hT' s (hT₀.trans hT₀s) T₀ hT₀ hT₀s p records hrec y hcp z hz

end DifferentialGeometry.RicciFlow.LongTime
