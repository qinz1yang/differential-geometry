module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutFamilyExistence
public import DifferentialGeometry.Geometry.Hyperbolic.EndCountCkStability
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.Nonempty
public import DifferentialGeometry.Geometry.Hyperbolic.ThickBallVolume

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ckErr_eq_hyperbolic_ckErr (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (f : H.Carrier → N) (k : ℕ) (p : H.Carrier) :
    LongTime.metricPullbackError H g' c f k p = Geometry.Hyperbolic.ckErr H g' c f k p := rfl

theorem exists_global_diffeomorph_of_smoothEmbedding_ckErr :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            LongTime.metricPullbackError H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η :=
  exists_isometry_close_of_ckErr_and_truncation_count_le.{u, u}

theorem exists_late_cut_family_of_enhanced {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier) :
    Nonempty (LateCutFamily F K slices) := by
  have hadm' : hasAnalyticAdmissibility F δ := hasAnalyticAdmissibility_of_full hadm
  obtain ⟨E⟩ := hadm
  exact LongTime.exists_lateCutFamily_of_supplies (F := F) (K := K) (hK := hK) (δ := δ) (hadm := hadm')
    (hdec := hdec) (slices := slices) (htimes := htimes) (hnonempty := hnonempty)
    (hHG03 := nonempty_hyperbolicTruncation.{u})
    (Hp := E.toAnalyticSurgeryProfile)
    (hP1 := hasLinkedCanonicalWindows_of_linkedWindows _ E.linked_windows) (Ctime := E.Ctime)
    (hP2 := hasUniformScalarTimeDerivativeBound_of_supply _ _ E.time_derivative) (hP3 := allOrderCanonicalCollarWitnesses_of_collarWindowSupply _ E.collar_window)
    (hP4 := explicitConeToleranceBound_of_coneEpsilonSupply _ E.epsilon_cone) (hP6 := hasLateCanonicalNeighbourhoods_of_largerBallSupply _ E.larger_ball_canonical)
    (hP5 := lateLinkedRecords_of_supply _ E.late_linked_records)
    (hcompat := compatibleUpgradedCapRecords_of_supply _ E.compatible_cap_records)
    (hStrong := strongCanonicalWitnesses_of_supply _ E.strong) (hprof := modelConstraints_of_profile _ E.model_constraints)
    (heps := epsilonBound_of_coneEpsilonSupply _ E.epsilon_cone) (hRFCa := frontierCollarClause_of_fullSupply _ E.frontier_collar_full)
    (hCapWin := capWindowClause_of_profile _)
    (hHG06 := exists_global_diffeomorph_of_smoothEmbedding_ckErr.{u}) (hMGL := DifferentialGeometry.Geometry.Hyperbolic.exists_thick_ball_volume_lower.{u})

end DifferentialGeometry.RicciFlow.LongTime
