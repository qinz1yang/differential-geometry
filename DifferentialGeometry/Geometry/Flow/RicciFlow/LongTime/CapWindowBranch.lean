module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence

theorem RetainedCoreHistory.capWindow_branch_of_records (C : ℝ≥0) :
    ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ (Dw D₂ η : ℝ), 0 < Dw → Dw < D₂ → 0 < η →
    ∃ Rr : ℝ, D₂ + 1 < Rr ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ 0 < δ₀ ∧
    ∀ (K : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
      K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → Rr ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale ∧
        1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ (e : Fin K.eventCount), K.EventSlabsDerivative C qcan e.castSucc →
    ∀ v : ℝ, K.time e.castSucc < v → v < K.time e.succ →
      (K.toHistory.event e).incoming.DerivativeBoundBefore C qcan v →
    ∀ w : (K.stage e.castSucc).Carrier, K.CapWindowPoint records e.castSucc w v Dw (1 / 2) →
    ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → (K.stage e.castSucc).Carrier)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
      Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dw + 1 ∧
      ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
        τw ∈ Icc (0 : ℝ) (1 / 2) ∧
        ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
          metricDerivNorm m (localPullMetric (scaleMetric lam hlam
              (K.toHistory.stageMetric e.castSucc v)) Ξ hΞ)
            ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
            (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η := by
  obtain ⟨Cbirth, hCbirth, hP⟩ :=
    RetainedCoreHistory.exists_capWindow_embedding_standard_close.{u} C
  refine ⟨Cbirth, hCbirth, fun Dw D₂ η hDw hD₂ hη => ?_⟩
  obtain ⟨Rr, hRr, m₀, hm₀, ζ₀, δ₀, hζ₀, hδ₀, hP'⟩ := hP Dw D₂ η hDw hD₂ hη
  refine ⟨Rr, hRr, m₀, hm₀, ζ₀, δ₀, hζ₀, hδ₀, ?_⟩
  intro K p₀ δb ρb p records hrec hδ hR hm hζ qcan a₀ hq hHI hlow hbirth e hslab v hv1 hv2 hder
    w hcw
  have h := hP' K p₀ δb ρb records hrec hδ hR hm hζ qcan a₀ hq hHI hlow hbirth e.castSucc
    (K.time e.succ) (K.toHistory.event e).incoming (K.event_initial e) hslab v hv1 hv2 hder w hcw
  obtain ⟨Ξ, hΞ, z₀, hinj, hz₀, hn, i, b, Q, τw, hτw, hcl⟩ := h
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
  exact ⟨Ξ, hΞ, z₀, hinj, hz₀, hn, _, _, Q, τw, hτw, hcl⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
