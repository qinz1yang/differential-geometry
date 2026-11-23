module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Defs

def KappaSeedWindowFwd (nr : ℝ → ℝ) (A κ T : ℝ) (H : ObservedHistory.{u}) : Prop :=
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → nr w ≤ r) →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono haT) p,
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
      (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
      (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
      (A * r),
    ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage v) v) x ρ'

def PickedBallFootprint (β Rad : ℝ) (K : RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    (v : ℝ) (w O : (K.stage j.castSucc).Carrier) (D : ℝ≥0∞) : Prop :=
  ∀ z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.base.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ τ : ℝ, v - β / (K.toHistory.event j).incoming.flow.scalar v w ≤ τ → τ ≤ v →
      K.time j.castSucc < τ →
      riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric τ) O z < D

def PickedBallTwoPointRicciLowerBound (ℓ β Rad : ℝ) (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w O : (K.stage j.castSucc).Carrier) : Prop :=
  ∀ z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.base.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ t : ℝ, v - β / (K.toHistory.event j).incoming.flow.scalar v w < t → t < v →
      K.time j.castSucc < t →
    ∀ (y : (K.stage j.castSucc).Carrier) (ξ : TangentSpace ThreeModel y),
      (riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric t) O y <
          ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric t) z y <
          ENNReal.ofReal ℓ) →
      ricciTensor ((K.toHistory.event j).incoming.flow.base.metric t) y ξ ξ ≤
        (3 / ℓ ^ 2) * ((K.toHistory.event j).incoming.flow.base.metric t).inner y ξ ξ

end Defs

end DifferentialGeometry.RicciFlow.Surgery.Topology
