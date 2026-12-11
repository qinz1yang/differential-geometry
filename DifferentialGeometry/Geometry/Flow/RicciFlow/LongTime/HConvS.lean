module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HEndInitial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem stageCast_transport (H : FiniteVolumeHyperbolicModel.{u})
    {A B : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) (mA : A.Metric) (mB : B.Metric) (hm : HEq mA mB)
    (f : H.Carrier → B.Carrier) (U : TopologicalSpace.Opens H.Carrier) (c : ℝ) :
    (ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U → ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (fun x => cast (congrArg (·.Carrier) h).symm (f x)) U) ∧
    (IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => cast (congrArg (·.Carrier) h).symm (f x))) ∧
    ∀ (k : ℕ) (p : H.Carrier), Geometry.Hyperbolic.ckErr H mA c (fun x => cast (congrArg (·.Carrier) h).symm (f x)) k p =
      Geometry.Hyperbolic.ckErr H mB c f k p := by
  subst h
  obtain rfl := eq_of_heq hm
  exact ⟨id, id, fun _ _ => rfl⟩

theorem hconvS {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u})
    (S : LatePointSequence F)
    (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id)
    (C : MetricConvergenceData Φ)
    (hcan : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ k) :
    ∀ (δ r : ℝ) (m : ℕ), 0 < δ → 0 < r → ∃ I : ℕ, ∀ i : ℕ, I ≤ i →
      ∃ U : TopologicalSpace.Opens H.Carrier,
        riemannianBallOf H.metric H.basepoint r ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sliceApprox S H Φ i) U ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => sliceApprox S H Φ i x) ∧
        ∀ k : ℕ, k ≤ m → ∀ p ∈ riemannianBallOf H.metric H.basepoint r,
          Geometry.Hyperbolic.ckErr H (postMetric F.observation (S.slices i).time) (S.slices i).time⁻¹
            (sliceApprox S H Φ i) k p < δ := by
  intro δ r m hδ _hr
  have hε : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hε1 : min (δ / 2) (1 / 2 : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : min (δ / 2) (1 / 2 : ℝ) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK : IsCompact (riemannianClosedBallOf H.metric H.basepoint r) :=
    H.complete.closedEBall_isCompact _ _
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint r, Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint r⟩
  have hUK : (U : Set H.Carrier) ⊆ riemannianClosedBallOf H.metric H.basepoint r :=
    fun q hq => show riemannianEDistOf (I := 𝓡 3) H.metric H.basepoint q ≤ ENNReal.ofReal r from
      le_of_lt hq
  have hUi : (U : Set H.Carrier) ⊆ interior (riemannianClosedBallOf H.metric H.basepoint r) :=
    DifferentialGeometry.Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf _ _ _
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.1
    (C.eventually_map_metric_approximation hcan _ hK m hε hε1)
  refine ⟨I, fun i hi => ?_⟩
  obtain ⟨hKs, happ⟩ := hI i hi
  obtain ⟨D0⟩ := happ (U : Set H.Carrier) hUi
  let φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier (S.slices i).stage.Carrier ∞ :=
    Φ.partialDiffeomorph i
  have D : DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := 𝓡 3) (U : Set H.Carrier) (min (δ / 2) (1 / 2 : ℝ)) m
      (φ : H.Carrier → (S.slices i).stage.Carrier) H.metric (S.slices i).normalizedMetric := D0
  have hUs : (U : Set H.Carrier) ⊆ φ.source := hUK.trans hKs
  have hφs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ : H.Carrier → (S.slices i).stage.Carrier) U :=
    φ.contMDiffOn.mono hUs
  have hloc : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ y := fun y hy =>
    φ.isLocalDiffeomorphAt _ _ _ (hUs hy)
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y) := fun y hy => by
    obtain ⟨e, he⟩ := (hloc y hy).isInvertible_mfderiv (by simp)
    rw [← he]
    exact e.injective
  have hemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => φ x) :=
    Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (isLocalDiffeomorph_restrict_open U (fun x => hloc x x.2))
      (fun x y hxy => Subtype.ext (φ.injOn (hUs x.2) (hUs y.2) hxy))
  obtain ⟨t1, t2, t3⟩ := stageCast_transport H (postStage_eq_sliceStage (S.slices i))
    (postMetric F.observation (S.slices i).time) (S.slices i).metric
    (postMetric_regularSlice F.observation (S.slices i)) φ U (S.slices i).time⁻¹
  refine ⟨U, subset_rfl, t1 hφs, t2 hemb, fun k hk p hp => ?_⟩
  have ht : 0 < (S.slices i).time⁻¹ := inv_pos.mpr (S.slices i).positive
  have hb := metricPullbackError_eq_metricDerivNorm H (S.slices i).metric _ ht φ U hφs hinj k ⟨p, hp⟩
  have heq : pullbackRestrict H (scaleMetric _ ht (S.slices i).metric) φ U hφs hinj =
      DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn φ U hUs (S.slices i).normalizedMetric := by
    ext z v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner]
    simp only [pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner]
    rw [Geometry.Metric.Pullback.mfderiv_comp_val _ U hφs z v, Geometry.Metric.Pullback.mfderiv_comp_val _ U hφs z w]
    rfl
  rw [heq] at hb
  calc Geometry.Hyperbolic.ckErr H (postMetric F.observation (S.slices i).time) (S.slices i).time⁻¹
        (sliceApprox S H Φ i) k p = Geometry.Hyperbolic.ckErr H (S.slices i).metric (S.slices i).time⁻¹ φ k p :=
        t3 k p
    _ = _ := hb
    _ ≤ min (δ / 2) (1 / 2 : ℝ) :=
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.pullback_metric_deriv_norm_le φ U hUs subset_rfl H.metric (S.slices i).normalizedMetric D hk
          ⟨p, hp⟩
    _ < δ := hεδ

end DifferentialGeometry.RicciFlow.LongTime
