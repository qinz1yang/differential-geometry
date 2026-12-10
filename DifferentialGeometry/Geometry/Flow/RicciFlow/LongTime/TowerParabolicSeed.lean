module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParabolicSeedStrip
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Curvature.DimensionThree
   DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem tower_pinching {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (m : ℕ) (v : Icc (0 : ℝ) (F.tower.history m).toHistory.horizon), ∀ x,
        curvatureOperatorLowerBoundAt
          ((F.tower.history m).toHistory.stageMetric
            ((F.tower.history m).toHistory.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt
            ((F.tower.history m).toHistory.stageMetric
              ((F.tower.history m).toHistory.activeStage v) v) x)
          (Phi (metricScalarAt
            ((F.tower.history m).toHistory.stageMetric
              ((F.tower.history m).toHistory.activeStage v) v) x)) := by
  obtain ⟨Phi, hPhi, hbound⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
      Hp.pinchingShift_pos
  refine ⟨Phi, hPhi, fun m v x => ?_⟩
  let gm := (F.tower.history m).toHistory.stageMetric
    ((F.tower.history m).toHistory.activeStage v) v
  have hvm : (v : ℝ) ≤ (m : ℝ) := by
    have h := v.2.2
    have e : ((F.tower.history m).toHistory).horizon = (m : ℝ) := F.tower.horizon_eq m
    exact h.trans (le_of_eq e)
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = 3 := by
    change Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt gm x hdim
  have hreg := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion gm
    (Hp.pinchingShift + v) x).mp (history_region Hp m v v.2.1 hvm _ rfl x)
  have hb := hbound (Hp.pinchingShift + v) (le_add_of_nonneg_right v.2.1) _ _ hreg
  have hp := hPhi.pos (metricScalarAt gm x)
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin gm x basis horth] at hb
  exact (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le gm basis horth).mpr (by linarith)

theorem hSeed {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∀ ε K κ τ₁ τ₂ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < K → 0 < κ → 0 < τ₁ → 0 < τ₂ →
      ∃ σ ℓ wst : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < ℓ ∧ ℓ ≤ τ₁ ∧ 0 < wst ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (v : Icc (0 : ℝ) N.horizon) (y : (N.stageAt v).Carrier) (r' : ℝ), 0 < r' →
        (∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r' ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage v) v) z ρ) →
        (∃ (a : Icc (0 : ℝ) N.horizon) (hav : a ≤ v)
          (X : BackwardPointTrace N (N.activeStage a) (N.activeStage v) (N.activeStage_mono hav) y),
          (a : ℝ) = v - τ₁ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a ≤ w) (hwv : w ≤ v),
            N.isTracedRegion w
              (X.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹)) →
        ∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ v)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage v) (N.activeStage_mono ha') y),
          (a' : ℝ) = v - ℓ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwv : w ≤ v),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (σ * r') ∧
            ENNReal.ofReal (wst * (σ * r') ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
                (σ * r') := by
  obtain ⟨Phi, hPhi, hpin⟩ := tower_pinching Hp
  intro ε K κ τ₁ τ₂ hε hε2 hK hκ hτ₁ hτ₂
  obtain ⟨σ, ℓ, wst, hσ, hσ1, hℓ, hℓτ, hwst, hgen⟩ :=
    seedStrip_gen.{u} ε K κ τ₁ τ₂ hε hε2 hK hκ hτ₁ hτ₂
  refine ⟨σ, ℓ, wst, hσ, hσ1, hℓ, hℓτ, hwst, fun s => ?_⟩
  intro N v y r' hr' hsec hvol hgood
  exact hgen (sliceTowerHistory s) hPhi v
    (fun v' _ x => hpin (sliceTowerIndex s) v' x) y r' hr' hsec hvol hgood

end DifferentialGeometry.RicciFlow.LongTime
