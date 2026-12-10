module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem secLower_of_pointedFlowNonnegativeCurvatureOperator {D : RealTimeInterval}
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t : ℝ)
    (h : PointedFlowNonnegativeCurvatureOperator (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F t) :
    SecLower (F.S.metric t) 0 Set.univ := by
  intro x _ V W
  have hquad := h x 1 (fun _ => (1 : ℝ)) (fun _ => V) (fun _ => W)
  have hvec : (fun i : Fin 4 => ![V, W, W, V] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) V W W V := by
    funext i
    fin_cases i <;> rfl
  have hgoal : metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x
        (fun i : Fin 4 => ![V, W, W, V] i) =
      metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x (vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) V W W V) := by
    rw [hvec]
  rw [hgoal]
  simpa only [Fin.sum_univ_one, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply, one_mul,
    zero_mul] using hquad

theorem metricComplete_slice_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hsol : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hanc : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol)) :
    ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      MetricComplete ({ L.space with metric := g t } :
        PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) := by
  intro t ht
  have hc := hanc.complete t ht
  rwa [show (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).atTime t =
      ({ L.space with metric := g t } : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      from rfl] at hc

theorem secLower_slice_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hsol : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hanc : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol)) :
    ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, SecLower (g t) 0 Set.univ :=
  fun t ht => secLower_of_pointedFlowNonnegativeCurvatureOperator _ t
    (hanc.nonnegativeCurvatureOperator t ht)

theorem rmNormSq_le_of_ancientKappaSolution {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hsol : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hanc : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol)) :
    ∃ C : ℝ, ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ x : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) t x ≤ C := by
  obtain ⟨C, _hscalar, hrm⟩ :=
    DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.ancientKappa_rmNormSqBounded
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol) (by simp [ThreeSpace]) hanc
  exact ⟨(Real.sqrt 3 * C) ^ 2, fun t ht x => hrm t ht x⟩

theorem eventually_metricComparisonOn_of_halfLineExtension {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M} (hg : IsHalfLineExtension B g) :
    ∃ diagonal : ℕ → ℕ, StrictMono diagonal ∧
      ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
        Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps →
          ∀ᶠ i in Filter.atTop,
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => g s)
              (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.metric s)
              (L.maps.partialDiffeomorph (B.subseq (diagonal i)))
              K (Set.Icc a b) order eps) := by
  obtain ⟨_hg0, _hagree, diagonal, hdiag, hconv⟩ := hg
  exact ⟨diagonal, hdiag, fun K hK a b hab hsub order eps heps => by
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps, Function.comp_apply] using hi.2.2⟩

def HalfLineAncientLimitFrontier {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g ∧
    ∃ hsol : IsSolutionOn ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol)

theorem halfLineAncientLimitFrontier_of_exists_ancient {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J}
    (h : HalfLineExtensionExists B) (hancient : HalfLineExtensionAncient B) :
    HalfLineAncientLimitFrontier B := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg, hancient g hg⟩

theorem halfLineAncientLimitFrontier_of_halfLineAnalyticInputs {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} {B : BackwardExtension L J} (h : HalfLineAnalyticInputs B) :
    HalfLineAncientLimitFrontier B := by
  obtain ⟨⟨g, hg⟩, _hgeom, _hrm, hancient⟩ := h
  exact ⟨g, hg, hancient g hg⟩

theorem ancientExtension_nonempty_of_halfLineAncientLimitFrontier {eps kappa sigma : ℝ}
    {Phi : ℝ → ℝ} {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J)
    (h : HalfLineAncientLimitFrontier B) : Nonempty (AncientExtension B) := by
  obtain ⟨g, ⟨hg0, hagree, diagonal, hdiag, hconv⟩, hsol, hanc⟩ := h
  obtain ⟨C, hC⟩ := rmNormSq_le_of_ancientKappaSolution hsol hanc
  refine ⟨{ extension :=
              { solution := ({ metric := g } :
                  DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M))
                isSolution := hsol
                terminal := hg0
                subseq := B.subseq ∘ diagonal
                strictMono := B.strictMono.comp hdiag
                convergence := hconv
                complete := metricComplete_slice_of_ancientKappaSolution hsol hanc
                nonnegative := secLower_slice_of_ancientKappaSolution hsol hanc
                compact_time_bound := fun a b hab hsub =>
                  ⟨C, fun t ht x => hC t (hsub ht) x⟩ }
            agrees := hagree
            diagonal := diagonal
            strictMono := hdiag
            maps_agree := rfl
            ancient := hanc
            normalized := pointedFlowScalarAtBase_flowOfMetric hg0 hsol
            global_rm := ⟨C, hC⟩ }⟩

def HalfLineAncientExtensionFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
      (delta : ℝ) (hd : 0 < delta)
      (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
      HalfLineAncientLimitFrontier B

theorem halfLineAncientExtensionFrontier_of_halfLineAnalyticInputFrontier {kappa sigma : ℝ}
    {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
        HalfLineAnalyticInputs B) :
    HalfLineAncientExtensionFrontier.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  exact ⟨epsStar, hpos, fun eps heps hle X L delta hd B =>
    halfLineAncientLimitFrontier_of_halfLineAnalyticInputs (hmain eps heps hle X L delta hd B)⟩

theorem ancient_extension_of_halfLineAncientLimitFrontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : HalfLineAncientExtensionFrontier.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
          Nonempty (AncientExtension B) := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X L delta hd B => ?_⟩
  exact ancientExtension_nonempty_of_halfLineAncientLimitFrontier B
    (hmain eps heps hle X L delta hd B)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_slab_not_subset_closedInterval {delta : ℝ} (hd : 0 < delta) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ∧
      ¬ (Set.Icc a b ⊆ (RealTimeInterval.closed (-delta) 0 (by linarith)).carrier) := by
  refine ⟨-delta - 1, 0, by linarith, ?_, ?_⟩
  · intro s hs
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr hs.2
  · intro hsub
    have hmem : -(delta + 1) ∈ Set.Icc (-delta) (0 : ℝ) :=
      hsub ⟨by linarith, by linarith⟩
    linarith [hmem.1]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
