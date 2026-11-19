module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DiagonalComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitDiagonal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitExtraction

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem actualThickLimitsSequentiallyCompact_of_extraction
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F) (w : ℝ)
    (hextract : ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w) :
    ThickLimitsSequentiallyCompact Hp hdec hneg w := by
  intro hw models hmodels
  obtain ⟨S, hS, _, B, U, hp, hb, hcap, happrox⟩ := exists_diagonal w models hmodels
  obtain ⟨σ, hσ, M, hconv⟩ := hextract hw S hS
  have hactual : IsWThickLimit F w M :=
    ⟨S.subsequence σ hσ, thick_subsequence hS σ hσ, hconv⟩
  obtain ⟨Φ, C, hcan⟩ := hconv
  let A : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed M) σ :=
    PointedRiemannianConvergenceMaps.ofSubseq (X := S.pointedSeq) σ Φ
  let C₀ : MetricConvergenceData A := MetricConvergenceData.ofSubseq (X := S.pointedSeq) σ C
  have hcan₀ : ∀ n, C₀.domain n = CanonicalMetricCompactness.canonicalSourceData A n := by
    intro n
    change MetricSourceData.ofSubseq (X := S.pointedSeq) σ n (C.domain n) = _
    rw [hcan n]
    rfl
  let Y : PointedRiemannianSeq.{u, 0, 0} ThreeModel := ⟨fun j => modelPointed (models j)⟩
  let : ConnectedSpace (modelPointed M).M := M.connected
  obtain ⟨k, hk, Ψ, D, hD⟩ := exists_convergence_of_diagonal (Y := Y)
    (show MetricComplete (modelPointed M) from M.complete.complete)
    σ hσ A C₀ hcan₀ B U hp hb hcap happrox
  obtain ⟨D', hD'⟩ := exists_canonical_subseq_convergence Ψ D hD
  exact ⟨σ ∘ k, hσ.comp hk, M, hactual, Ψ.subseq, D', hD'⟩

theorem actualThickLimitsSequentiallyCompact {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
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
    ThickLimitsSequentiallyCompact Hp hdec hneg w :=
  actualThickLimitsSequentiallyCompact_of_extraction Hp hdec hneg w
    (thickSequenceHasHyperbolicSubsequence Hp hdec hneg hLTF03 w hjets hinj)

end DifferentialGeometry.RicciFlow.LongTime
