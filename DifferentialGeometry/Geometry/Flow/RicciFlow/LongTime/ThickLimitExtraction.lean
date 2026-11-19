module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSmall
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Transport

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_hyperbolic_subsequence {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (S : LatePointSequence F)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound
        (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
        riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
          (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
        HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ H : FiniteVolumeHyperbolicModel.{0},
      PointedSmoothConverges (S.subsequence σ hσ) (uliftModel.{u} H) := by
  obtain ⟨Q, hcan, hconn, _, hsrcconn, hnest⟩ := exists_canonical_limit S hjets hinj
  let : ConnectedSpace Q.limit.M := hconn
  obtain ⟨O⟩ := limit_oriented S Q.subseq Q.limit Q.maps hsrcconn hnest
  have hcurv := (canonical_limit_hyperbolic Hp hdec hneg hLTF03 S Q.subseq Q.strictMono
    Q.limit Q.maps Q.convergence.metrics hcan).2
  obtain ⟨V, _, hV⟩ := canonical_limit_volume_bound Hp
  have hvol := (hV S Q.subseq Q.strictMono Q.limit Q.maps Q.convergence.metrics hcan).trans_lt
    (ENNReal.ofReal_lt_top : ENNReal.ofReal V < ⊤)
  obtain ⟨H, e, hp, hg⟩ := exists_ulift_hyperbolic_model Q.limit O Q.limit_complete hcurv hvol
  let L := modelPointed (uliftModel.{u} H)
  let e' : L.M ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.limit.M := e
  let Φ := Q.maps.pullback e' hp
  obtain ⟨C, hC⟩ := Q.maps.exists_metricConvergenceData_canonicalSourceData_pullback Q.convergence.metrics hcan e' hp hg
  obtain ⟨C', hC'⟩ := exists_canonical_subseq_convergence Φ C hC
  exact ⟨Q.subseq, Q.strictMono, H, Φ.subseq, C', hC'⟩

theorem thickSequenceHasHyperbolicSubsequence {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (w : ℝ)
    (hjets : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, HasLocalCurvDerivBound
          (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
        ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
          riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
            (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
          HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w := by
  intro _ S hS
  obtain ⟨σ, hσ, H, hconv⟩ := exists_hyperbolic_subsequence Hp hdec hneg hLTF03 S
    (hjets S hS) (hinj S hS)
  exact ⟨σ, hσ, uliftModel H, hconv⟩

end DifferentialGeometry.RicciFlow.LongTime
