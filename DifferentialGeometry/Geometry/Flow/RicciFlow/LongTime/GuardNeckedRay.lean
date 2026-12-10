module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckedMissingRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

public section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_twoLevel_guard_necked_ray
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      ∀ (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
        2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A →
        (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
          ∀ n, let H := (F.tower.history n).toHistory;
          ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
            T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
            ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
            q.neckRadius t ≤ r →
            ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
              (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
            ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
              (H.activeStage_mono haT) p,
            ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
              (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
            ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
                (H.activeStage_mono hvt)) (A * r),
            ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
              ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        CanonicalLateTimeCore F Γ.epsilon
          (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ) →
      ∃ Hbase : ℝ, 4 ≤ Hbase ∧
      ∀ idx : ℕ → ℕ,
      let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
        (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, q.neckRadius (t i) ≤ r i) →
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
      ∃ (rho : ℝ) (hrho : 0 < rho), rho + 2 ≤ A * Real.sqrt Hbase + 3 ∧
        ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
        let _ : EMetricSpace Pl.M := Pl.emetricSpace
        ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
          metricScalarAt Pl.metric Pl.basepoint = 1 ∧
          (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
            algebraicCurvatureOperatorNonnegativeCone) ∧
          (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
          (∀ R : ℝ, 0 ≤ R → R < rho →
            IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
          Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
          Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
            (cocompact Pl.M) ∧
          (∀ y : Pl.M, ¬ Tendsto ray
            (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
          Tendsto (fun v => metricScalarAt Pl.metric (ray v))
            (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
          ∀ᶠ v : Ico (0 : ℝ) rho in
              comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
            Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v)) := by
  obtain ⟨ε₀, hε₀, hguard⟩ := exists_guard_necked_missing_ray P g
  refine ⟨fun _ _ => ε₀, fun _ _ => hε₀, ?_⟩
  intro pB Γ Γf _hfine S F q hTower hdiag hacc hrad hord A hA _hw hcore
  exact hguard S F q hTower hdiag hacc hrad hord hcore Γ.epsilon_cone A
    (zero_lt_one.trans hA)

end DifferentialGeometry.RicciFlow.LongTime
