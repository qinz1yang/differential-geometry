import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelTimeExtendedCeilingScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeCapNonResurgerySupremumBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NonResurgeryRecentSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBlowupSequenceExclusionWithBirthConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PuncturedConeFlowRayExclusionWithBirthConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCurvatureDerivativeBoundsFromRadialTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBlowupExclusionFromVanishingNeckRatio
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckRayFromLocalCurvatureBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RadialTraceWindowFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
open DifferentialGeometry.RicciFlow.LongTime (coarseSpatialWitnessCeiling one_le_coarseSpatialWitnessCeiling coarseCanonicalConstant_le_coarseSpatialWitnessCeiling)

theorem two_level_time_of_recent_supply_with_extended_ceilings (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (Rn : ClosedBirthConstants → ℝ) (mn : ClosedBirthConstants → ℕ),
    ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      TimeDerivativeSupply F q.neckRadius Γf.Ctime →
      pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder → (Rn Γf ≤ pB.modelRadius ∧ mn Γf ≤ pB.modelOrder) →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ)
          (secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ) (extendedTimeCeiling.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A := by
  obtain ⟨Rn, mn, hN⟩ := hNRprime_of_recent_supply.{u} P g
  refine ⟨Rn, mn, ?_⟩
  exact largerBallScalarAt_of_extendedCeilings P g Rn mn
    (fun S F q hTower hdiag A hA hnot => regime_glue S F q hTower hdiag A hA hnot)
    (no_bad_sequence_of_neck_radius_le_radius P g)
    (native_regime_false_SupFn P g Rn mn (no_bad_sequence_of_neck_radius_le_radius P g)
      (native_hnreg_of_hnzero_SupFn P g Rn mn
        (native_hnzero_of_flowRay_SupFn P g Rn mn
          (hflowNRay_of_NJseg_SupFn P g Rn mn
            (exists_uniform_local_curvature_derivative_bound_of_radial_sup P g Rn mn
              (exists_trace_window_of_cap_count_control_and_radial_trace_sup_norm P g Rn mn
                (largeCap_crossing_count_of_nonResurgery_SupFn P g Rn mn hN)))))))
end DifferentialGeometry.RicciFlow.LongTime
