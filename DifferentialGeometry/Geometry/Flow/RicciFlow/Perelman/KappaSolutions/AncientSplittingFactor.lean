module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TerminalScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitting.Basic
public import DifferentialGeometry.Geometry.Metric.UniversalCover.ProductScalar
public import DifferentialGeometry.Topology.Covering.SimplyConnectedProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientSplittingFactorTopology : TopologicalSpace F.M := F.topology
local instance ancientSplittingFactorCharted : ChartedSpace H F.M := F.charted
local instance ancientSplittingFactorSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSplittingFactorC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientSplittingFactorT2 : T2Space F.M := F.t2
local instance ancientSplittingFactorSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientSplittingFactorInhabited : Inhabited F.M := ⟨F.basepoint⟩

local instance ancientSplittingFactorLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance ancientSplittingFactorSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

private theorem simplyConnectedSpace_of_simplyConnectedSpace_prod_real {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace (X × ℝ)] : SimplyConnectedSpace X := by
  exact DifferentialGeometry.Topology.simplyConnectedSpace_of_simplyConnectedSpace_prod_of_contractible
    (X := X) (Y := ℝ)

theorem connectedSpace_and_simplyConnectedSpace_of_universalCover_product
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (hconnected : ConnectedSpace F.M) :
    ConnectedSpace G.M ∧ SimplyConnectedSpace G.M := by
  let _ : TopologicalSpace G.M := G.topology
  let _ : ConnectedSpace F.M := hconnected
  have hsc : SimplyConnectedSpace (G.M × ℝ) :=
    Phi.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  let _ : SimplyConnectedSpace (G.M × ℝ) := hsc
  have hscG : SimplyConnectedSpace G.M := simplyConnectedSpace_of_simplyConnectedSpace_prod_real
  let _ : SimplyConnectedSpace G.M := hscG
  exact ⟨inferInstance, hscG⟩

theorem metricComplete_of_universalCover_product
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (hconnected : ConnectedSpace F.M) (t : ℝ)
    (hprod : ∀ (y : G.M) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (w, c)) =
        (G.S.metric t).inner y v w + a * c)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t)) :
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t) := by
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : IsManifold (𝓡 2) 1 G.M :=
    IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
  let _ : T2Space G.M := G.t2
  let _ : SigmaCompactSpace G.M := G.sigmaCompact
  let _ : T2Space (TangentBundle (𝓡 2) G.M) := G.t2TangentBundle
  let _ : ConnectedSpace F.M := hconnected
  let _ : SigmaCompactSpace (UniversalCover F.M) :=
    Phi.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have hliftBase : RiemannianMetricComplete (I := I) (F.S.metric t) := ⟨hcomplete⟩
  have hlift : RiemannianMetricComplete (I := I)
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) :=
    UniversalCover.liftedMetric_complete (I := I) (F.S.metric t) hliftBase
  have heq : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi =
      (G.S.metric t).prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    obtain ⟨y, s⟩ := z
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    change (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) v) =
      (G.S.metric t).inner y u.1 v.1 + inner ℝ (u.2 : ℝ) (v.2 : ℝ)
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    exact hprod y s u.1 v.1 (u.2 : ℝ) (v.2 : ℝ)
  have hc : RiemannianMetricComplete
      ((G.S.metric t).prod (euclideanMetric (E := ℝ))) := by
    rw [← heq]
    exact DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
      (J := I) hlift Phi
  have hfac : RiemannianMetricComplete (I := 𝓡 2) (G.S.metric t) :=
    (RiemannianMetricComplete.prod_iff.mp hc).1
  dsimp only [DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete, PointedFlowData.atTime]
  exact hfac.complete

theorem ancient_fixed_universal_cover_product_of_negative_time_metric_product
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (hconnected : ConnectedSpace F.M)
    (hcompleteF : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hscalarG : ∀ t : ℝ, t < 0 → ∀ y : G.M, 0 < G.S.scalar t y)
    (hscalar0 : ∀ y : G.M, 0 < G.S.scalar 0 y)
    (hprod : ∀ t : ℝ, t < 0 → ∀ (y : G.M) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (fun z : G.M × ℝ => Phi z) (y, s) (w, c)) =
        (G.S.metric t).inner y v w + a * c) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G' : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G'.M := G'.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G'.M := G'.charted
      let _ : IsManifold (𝓡 2) ∞ G'.M := G'.smooth
      let _ : IsManifold (𝓡 2) 1 G'.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G'.M) (n := ∞) (by decide)
      let _ : T2Space G'.M := G'.t2
      let _ : SigmaCompactSpace G'.M := G'.sigmaCompact
      ConnectedSpace G'.M ∧ SimplyConnectedSpace G'.M ∧
        (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G'.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ y : G'.M, 0 < G'.S.scalar t y) ∧
        ∃ Phi' : (G'.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          ∀ (t : ℝ), t ≤ 0 → ∀ (y : G'.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi' (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi' (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi' (y, s) (w, c)) =
              (G'.S.metric t).inner y v w + a * c := by
  have hpack :=
    connectedSpace_and_simplyConnectedSpace_of_universalCover_product F G Phi hconnected
  have hcompleteG : ∀ t : ℝ, t < 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t) :=
    fun t ht => metricComplete_of_universalCover_product F G Phi hconnected t (hprod t ht)
      (hcompleteF t ht.le)
  exact ancient_fixed_universal_cover_product_of_negative_splitting
    F G Phi hconnected hcompleteF hpack.1 hpack.2 hcompleteG hscalarG hprod hscalar0

theorem splitSurface_scalar_pos_at_zero_of_negative_product
    (hdim : Module.finrank ℝ E = 3)
    (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 → PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hscalar : ∀ t : ℝ, t < 0 → ∀ y : G.M, 0 < G.S.scalar t y)
    (hproduct : ∀ t : ℝ, t < 0 → ∀ (y : G.M) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
        (G.S.metric t).inner y v w + a * c) :
    ∀ y : G.M, 0 < G.S.scalar 0 y := by
  let _ : T2Space (TangentBundle I F.M) := F.t2TangentBundle
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : T2Space G.M := G.t2
  have hcomplete' : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular,
      RiemannianMetricComplete (I := I) (F.S.metric t) := by
    intro t ht
    exact ⟨hcomplete t (le_of_lt ht)⟩
  have hbounded' : ∀ a b : ℝ, Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
          (F.S.metric t) x 4 (F.S.rm04 t x) ≤ C := by
    intro a b hab
    by_cases hle : a ≤ b
    · have hb : b < 0 := hab (Set.mem_Icc.mpr ⟨hle, le_rfl⟩)
      obtain ⟨C, _, hC⟩ := hbounded (a - 1) b
        ((sub_lt_self a zero_lt_one).trans_le hle) hb.le
      refine ⟨C, ?_⟩
      intro t ht x
      exact hC t ⟨(sub_le_self a zero_le_one).trans ht.1, ht.2⟩ x
    · exact ⟨0, fun t ht => False.elim (hle (ht.1.trans ht.2))⟩
  have hcone : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular, ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro t ht x
    exact pointedFlow_metricAlgebraicCurvatureTensorAt_mem_nonnegativeCone F hcurvature t
      (le_of_lt ht) x
  have hprod0 := universalCover_product_inner_at_zero_of_negative_times F G Phi hproduct
  intro y
  have hle : F.S.scalar (-1) (UniversalCover.proj (Phi (y, 0))) ≤
      F.S.scalar 0 (UniversalCover.proj (Phi (y, 0))) :=
    hamilton_ancient_scalar_le_terminal F.S F.isSolution hcomplete' hbounded'
    hcone (t := (-1 : ℝ)) (b := 0) neg_one_lt_zero.le (by simp)
    (by intro t ht; simpa using ht) (UniversalCover.proj (Phi (y, 0)))
  have hm : F.S.scalar (-1) (UniversalCover.proj (Phi (y, 0))) = G.S.scalar (-1) y :=
    Geometry.Metric.universalCover_product_scalar_eq (F.S.metric (-1))
      (G.S.metric (-1)) Phi (hproduct (-1) neg_one_lt_zero) y 0
  have hz : F.S.scalar 0 (UniversalCover.proj (Phi (y, 0))) = G.S.scalar 0 y :=
    Geometry.Metric.universalCover_product_scalar_eq (F.S.metric 0)
      (G.S.metric 0) Phi hprod0 y 0
  exact (hscalar (-1) neg_one_lt_zero y).trans_le (calc
    G.S.scalar (-1) y = F.S.scalar (-1) (UniversalCover.proj (Phi (y, 0))) := hm.symm
    _ ≤ F.S.scalar 0 (UniversalCover.proj (Phi (y, 0))) := hle
    _ = G.S.scalar 0 y := hz)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
