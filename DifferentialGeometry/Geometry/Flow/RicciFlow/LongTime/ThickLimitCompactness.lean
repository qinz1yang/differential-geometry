module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem late_sequence_complete (S : LatePointSequence F) : SeqMetricComplete S.pointedSeq := by
  constructor
  intro n
  let : CompactSpace (S.pointedSeq.obj n).M := (inferInstance : CompactSpace (S.slices n).stage.Carrier)
  unfold MetricComplete
  infer_instance

theorem exists_canonical_limit (S : LatePointSequence F)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound
        (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
        riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
          (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
        Bounds.HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ∃ Q : Convergence.MetricCompactLimit S.pointedSeq,
      (∀ n, Q.convergence.metrics.domain n = CanonicalMetricCompactness.canonicalSourceData Q.maps n) ∧
      ConnectedSpace Q.limit.M ∧ (∀ n, IsCompact (closure (Q.maps.source n))) ∧
      (∀ n, IsConnected (Q.maps.source n)) ∧
      (∀ n, closure (Q.maps.source n) ⊆ Q.maps.source (n + 1)) := by
  obtain ⟨Q, hcan, _, hconn, hcpt, hsrcconn, hnest⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      S.pointedSeq.connectedComponent (late_sequence_complete S).connectedComponent
      (fun n => (S.pointedSeq.obj n).connectedComponent_connected) hjets hinj
  let U : ∀ n, Opens (S.pointedSeq.obj n).M :=
    fun n => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.pointedSeq.obj n).basepoint
  have hp : ∀ n, (S.pointedSeq.obj n).basepoint ∈ U n := fun _ => mem_connectedComponent
  let Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq Q.limit Q.subseq := Q.maps.liftTargetOpen U hp
  obtain ⟨C, hC⟩ := Q.maps.exists_canonical_metric_convergence_liftTargetOpen U hp Q.convergence.metrics hcan
  let R : Convergence.MetricCompactLimit S.pointedSeq :=
    { subseq := Q.subseq
      strictMono := Q.strictMono
      limit := Q.limit
      limit_complete := Q.limit_complete
      maps := Φ
      convergence := ⟨C⟩ }
  exact ⟨R, hC, hconn, hcpt, hsrcconn, hnest⟩

theorem limit_oriented (S : LatePointSequence F) (σ : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq L σ)
    (hconn : ∀ n, IsConnected (Φ.source n))
    (hnest : ∀ n, closure (Φ.source n) ⊆ Φ.source (n + 1)) :
    Nonempty (ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel L.M 3) := by
  let U : ℕ → Opens L.M := fun n => ⟨Φ.source n, (Φ.partialDiffeomorph n).open_source⟩
  have hU : Monotone U := monotone_nat_of_le_succ fun n => subset_closure.trans (hnest n)
  have hcover : ∀ x : L.M, ∃ n, x ∈ U n := by
    intro x
    obtain ⟨n, hn⟩ := Φ.source_subset (isCompact_singleton (x := x))
    exact ⟨n, hn n le_rfl (mem_singleton x)⟩
  let o : ∀ n, Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S.slices (σ n)).stage.Carrier := fun n =>
    Manifold.smoothOrientationOfManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel (by
      rw [show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 from finrank_euclideanSpace_fin]
      exact { dimension_eq := finrank_euclideanSpace_fin
              orientation := (S.slices (σ n)).stage.orientation.orientation
              locally_constant := (S.slices (σ n)).stage.orientation.locally_constant })
  obtain ⟨_, _, O, _⟩ := Manifold.exists_subsequence_preserves_smoothOrientation_on_monotone_open_cover
    DifferentialGeometry.Topology.Manifold.Background.ThreeModel U hU hcover (fun n => (hconn n).isPreconnected) L.basepoint Φ.base_mem
    Φ.partialDiffeomorph (fun _ => Subset.rfl) o
  obtain ⟨O', _⟩ := Manifold.exists_manifoldOrientation_eq_of_smoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel O
  exact ⟨by simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace_fin] using O'⟩

end DifferentialGeometry.RicciFlow.LongTime
