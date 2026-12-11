module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FarPointSeparatingNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceScalarTransfer
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Gluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardTimeExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardScalarBound
public import DifferentialGeometry.Analysis.Calculus.PinchingEnvelope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EntropyBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLimitScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointNeckArmReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNonroundBufferedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedMixedCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedRoundCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessStrictStability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.MixedCurvatureTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture

open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Compactness.Limits

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

theorem good_point_derivatives {kappa : ℝ} :
    ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → interior D.carrier ⊆ D.regular →
          ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ x t, Nonempty (WindowedModelWitness eps kappa S D x t) →
            (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, |Evolution.Curvature.scalarDifferential S t x v| ≤
              2 * C * S.scalar t x * Real.sqrt (S.scalar t x) *
                Real.sqrt ((S.metric t).inner x v v)) ∧
            |derivWithin (fun s => S.scalar s x) (Set.Iic t) t| ≤ C * S.scalar t x ^ 2 := by
  exact good_point_derivatives_of_modelCurvatureBound
    (KappaSolutions.ancientKappa_modelCurvatureBoundNearBase
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace]))

theorem first_backward_slab {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  exact exists_backward_extension_of_model_curvature_bound
    (KappaSolutions.ancientKappa_modelCurvatureBoundNearBase
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace])) hsigma hPhi

theorem uniform_moving_slice_propagation {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C := by
  exact uniform_moving_slice_propagation_of_recenteredSourceBound
    (recentered_source_bound hkappa hsigma hPhi)

theorem far_point_separating_neck {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (J : RealTimeInterval) (B : BackwardExtension L J),
        ¬ CompactSpace L.space.M → ∀ D : ℝ, 0 ≤ D →
        (∀ s ∈ J.carrier, ∀ y z : L.space.M,
          |DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) y z -
            DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y z| ≤ D) →
        ∀ p : L.space.M, ∃ alpha D0 C0 : ℝ, 0 < alpha ∧ alpha < 1 / 11 ∧
          0 < D0 ∧ 0 < C0 ∧ ∀ s ∈ J.carrier, ∀ y : L.space.M,
            D0 < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y →
            C0 < B.solution.scalar s y →
            ∃ (neck : Geometry.Neck.SpatialNeck (B.solution.metric s) alpha y) (z : L.space.M),
              DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y <
                DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p z ∧
              p ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)) ∧
              z ∉ connectedComponentIn (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))ᶜ p ∧
              ∀ v ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                ∀ w ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) v w ≤
                    C0 / Real.sqrt (B.solution.scalar s y) := by
  obtain ⟨eps0, heps0, hmain⟩ := exists_far_point_separating_neck.{u} kappa
  let epsStar := min eps0 (min kappa (min sigma (Phi 0)))
  refine ⟨epsStar, lt_min heps0 (lt_min hkappa (lt_min hsigma (hPhi.pos 0))), ?_⟩
  intro eps _ heps X L J B hnoncompact D hD hdist p
  exact hmain (heps.trans (min_le_left eps0 (min kappa (min sigma (Phi 0)))))
    X L J B hnoncompact D hD hdist p

theorem ancient_extension_of_frontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
        HalfLineAnalyticInputs B) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
          Nonempty (AncientExtension B) := by
  obtain ⟨epsStar, hpos, hI⟩ := h
  exact ⟨epsStar, hpos, fun eps heps hle X L delta hd B =>
    ancientExtension_of_halfLine B (hI eps heps hle X L delta hd B)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem ancient_extension {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (delta : ℝ) (hd : 0 < delta)
        (B : BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))),
          Nonempty (AncientExtension B) := by
  have hmod := KappaSolutions.ancientKappa_modelCurvatureBoundNearBase
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (kappa := kappa) (by simp [ThreeSpace])
  obtain ⟨epsC, hepsC, hchain⟩ := exists_cofinal_backwardExtensions_of_scalar_bounds hmod hsigma hPhi
  obtain ⟨epsS, hepsS, hscalar⟩ :=
    exists_uniform_backward_scalar_bound_on_finite_horizon hkappa hsigma hPhi
  refine ⟨min epsC epsS, lt_min hepsC hepsS, ?_⟩
  intro eps heps hle X L delta hd B₀
  have ha₀ : -delta < 0 := neg_neg_of_pos hd
  obtain ⟨a, ha, B, _ha0, _hanti, hcofinal, _hB0, hagree,
      rho, _hrho, _hstep, _hagrees, hcompatible, q, hq, hsubseq, hnest⟩ :=
    hchain eps heps (hle.trans (min_le_left _ _)) X L (-delta) ha₀ B₀ (by
      intro T
      obtain ⟨C, hC⟩ := hscalar eps heps (hle.trans (min_le_right _ _)) X L T
      exact ⟨C, fun a ha B hTa _ _ _ => hC a ha hTa B⟩)
  exact exists_ancientExtension_of_cofinal_backwardExtensions B₀ hkappa Icc_subset_Iic_self
    a ha B hcofinal hcompatible (fun n t ht _ => hagree n t ht) q hq hsubseq hnest

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

def StrictWitness (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (eps kappa : ℝ) (x : M) (t : ℝ) : Prop :=
  ∃ W : WindowedModelWitness eps kappa S D x t,
    ∀ a b : ℕ, a + 2 * b ≤ modelOrder eps →
      ∀ s ∈ Set.Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
          W.model.basepoint (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (W.comparison.jet b s)
            (W.model.S.metric s) (W.model.S.metric s) y < eps

theorem strict_model_witness_open (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S D) {eps kappa : ℝ}
    (U : Set (M × ℝ)) (hU : IsOpen U)
    (hadmissible : ∀ q ∈ U,
      Set.Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular) :
    IsOpen (U ∩ {q : M × ℝ | StrictWitness S D eps kappa q.1 q.2}) := by
  have hbase := isOpen_setOf_regular_strict_model_witness (S := S) hS eps kappa
  have heq : U ∩ {q : M × ℝ | StrictWitness S D eps kappa q.1 q.2} =
      U ∩ {q : M × ℝ |
        Set.Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
          ∃ W : WindowedModelWitness eps kappa S D q.1 q.2,
            ∀ a b : ℕ, a + 2 * b ≤ modelOrder eps →
              ∀ s ∈ Set.Icc (-modelDepth eps) 0,
                ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0)
                  W.model.basepoint (modelRadius eps),
                  DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (W.comparison.jet b s)
                    (W.model.S.metric s) (W.model.S.metric s) y < eps} := by
    ext q
    constructor
    · rintro ⟨hq, hW⟩
      exact ⟨hq, hadmissible q hq, hW⟩
    · rintro ⟨hq, _, hW⟩
      exact ⟨hq, hW⟩
  rw [heq]
  exact hU.inter hbase

theorem witness_of_ancient_extension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (heps : 0 < eps) (heps1 : eps < 1)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
    {J : RealTimeInterval} (B : BackwardExtension L J) (A : AncientExtension B) :
    ∀ᶠ i in Filter.atTop,
      OrientedWitness (X.term (L.subseq (A.extension.subseq i))).S (X.interval (L.subseq (A.extension.subseq i)))
        (X.orientation (L.subseq (A.extension.subseq i))) eps kappa
        (X.term (L.subseq (A.extension.subseq i))).basepoint 0 := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Fm := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps A.extension.subseq A.extension.strictMono
  have hzero : (0 : ℝ) ∈ ancientTimeInterval.carrier := by
    simp
  have hmet : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.extension.solution.metric 0) :=
    ⟨MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.extension.pointed.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0)
      (A.ancient.complete 0 hzero)⟩
  have hab : -modelDepth eps ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr heps.le)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-modelDepth eps) 0 := ⟨hab, le_rfl⟩
  have hsub : Set.Icc (-modelDepth eps) 0 ⊆ ancientTimeInterval.carrier :=
    fun s hs => by rw [ancientTimeInterval_carrier]; exact hs.2
  let Kb := riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.extension.solution.metric 0)
    A.extension.pointed.basepoint (modelRadius eps + 1)
  let Ks := riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.extension.solution.metric 0)
    A.extension.pointed.basepoint (modelRadius eps)
  have hKb : IsCompact Kb := RiemannianMetricComplete.closedEBall_isCompact hmet _ _
  have hKs : IsCompact Ks := RiemannianMetricComplete.closedEBall_isCompact hmet _ _
  have hbig := A.extension.convergence Kb hKb (-(modelDepth eps)) 0 hab hsub (modelOrder eps) eps heps
  have hsmall := A.extension.convergence Ks hKs (-(modelDepth eps)) 0 hab hsub (modelOrder eps) eps heps
  have hrad : 0 < modelRadius eps - 1 := by
    have h1 : (1 : ℝ) < modelRadius eps := by
      rw [modelRadius, one_lt_inv_iff₀]
      refine ⟨Real.sqrt_pos.mpr heps, ?_⟩
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      simpa using heps1
    linarith
  have hd : ∀ᶠ i in Filter.atTop,
      modelDepth eps ≤ 2 * X.depth (L.subseq (A.extension.subseq i)) := by
    have htend : Filter.Tendsto (fun i => X.depth (L.subseq (A.extension.subseq i)))
        Filter.atTop Filter.atTop :=
      X.depth_tendsto.comp (L.strictMono.tendsto_atTop.comp A.extension.strictMono.tendsto_atTop)
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop (modelDepth eps / 2))] with i hi
    linarith
  have hcap : ∀ᶠ i in Filter.atTop,
      riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term (L.subseq (A.extension.subseq i))).S.metric 0)
        (X.term (L.subseq (A.extension.subseq i))).basepoint (modelRadius eps - 1) ⊆
        (Fm.partialDiffeomorph i) '' (Fm.partialDiffeomorph i).source := by
    filter_upwards [A.extension.strictMono.tendsto_atTop.eventually
      (L.capture (modelRadius eps - 1) hrad)] with i hi
    exact hi
  filter_upwards [hd, hbig, hsmall, hcap] with i hdI hbigI hsmallI hcapI
  have hQ1 : (X.term (L.subseq (A.extension.subseq i))).S.scalar 0
      (X.term (L.subseq (A.extension.subseq i))).basepoint = 1 :=
    X.base_one (L.subseq (A.extension.subseq i))
  have hQpos : 0 < (X.term (L.subseq (A.extension.subseq i))).S.scalar 0
      (X.term (L.subseq (A.extension.subseq i))).basepoint := by
    rw [hQ1]; norm_num
  have hbase_eq : (Fm.partialDiffeomorph i) A.extension.pointed.basepoint =
      (X.term (L.subseq (A.extension.subseq i))).basepoint := by
    simpa only [BackwardExtension.pointed, Function.comp_apply, Fm, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps,
      FlowSequence.atTime, PointedFlowData.atTime, SolutionFamily.family_metric] using
      Fm.basepoint_map i
  have hg : rescaledMetric (X.term (L.subseq (A.extension.subseq i))).S 0
      ((X.term (L.subseq (A.extension.subseq i))).S.scalar 0
        (X.term (L.subseq (A.extension.subseq i))).basepoint) hQpos
      = (X.term (L.subseq (A.extension.subseq i))).S.metric := by
    funext s'
    apply SmoothRiemannianMetric.ext_inner
    intro x' a b
    simp only [rescaledMetric, hQ1, parabolicTime, zero_add, div_one, scaleMetric_inner, one_mul]
  obtain ⟨C⟩ := hsmallI.2.2
  have hC : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => A.extension.solution.metric s)
      (rescaledMetric (X.term (L.subseq (A.extension.subseq i))).S 0
        ((X.term (L.subseq (A.extension.subseq i))).S.scalar 0
          (X.term (L.subseq (A.extension.subseq i))).basepoint) hQpos)
      (Fm.partialDiffeomorph i) Ks (Set.Icc (-modelDepth eps) 0) (modelOrder eps) eps := by
    refine ⟨C.pullback, ?_, C.jet, C.jet_zero, C.jet_succ, C.equivalence, C.close⟩
    intro s y hy v
    rw [C.pullback_eq s y hy v, hg]
    simp only [Fm, Function.comp_apply]
  obtain ⟨eta, _heta, hreserve⟩ := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_source_capture_reserve
    (fun s => A.extension.solution.metric s)
    (rescaledMetric (X.term (L.subseq (A.extension.subseq i))).S 0
      ((X.term (L.subseq (A.extension.subseq i))).S.scalar 0
        (X.term (L.subseq (A.extension.subseq i))).basepoint) hQpos)
    (Fm.partialDiffeomorph i) A.extension.pointed.basepoint hmem0 heps heps1 hC hKs hsmallI.2.1
  refine ⟨{ eps_pos := heps
            eps_lt_one := heps1
            time_mem := ?_
            scalar_pos := hQpos
            window_mem := ?_
            model := A.extension.pointed
            model_ancient := A.ancient
            model_scalar_base := A.normalized
            embedding := Fm.partialDiffeomorph i
            buffered_ball := ?_
            base_map := ?_
            comparison := hC
            source_capture := ?_ }, ?_⟩
  · rw [X.carrier_eq (L.subseq (A.extension.subseq i))]
    exact ⟨by linarith [X.depth_pos (L.subseq (A.extension.subseq i))], le_rfl⟩
  · rw [X.carrier_eq (L.subseq (A.extension.subseq i))]
    intro s hs
    refine ⟨?_, hs.2⟩
    have h1 : (0 : ℝ) - (eps * (X.term (L.subseq (A.extension.subseq i))).S.scalar 0
        (X.term (L.subseq (A.extension.subseq i))).basepoint)⁻¹ = -modelDepth eps := by
      rw [X.base_one (L.subseq (A.extension.subseq i)), modelDepth, mul_one]; ring
    rw [h1] at hs
    linarith [hdI, hs.1]
  · exact hbigI.2.1
  · exact hbase_eq
  · intro q hq
    have hq' : q ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (rescaledMetric (X.term (L.subseq (A.extension.subseq i))).S 0
          ((X.term (L.subseq (A.extension.subseq i))).S.scalar 0
            (X.term (L.subseq (A.extension.subseq i))).basepoint) hQpos 0)
        (X.term (L.subseq (A.extension.subseq i))).basepoint (modelRadius eps - 1 + eta) :=
      (le_of_lt hq).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hq'' : q ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (rescaledMetric (X.term (L.subseq (A.extension.subseq i))).S 0
          ((X.term (L.subseq (A.extension.subseq i))).S.scalar 0
            (X.term (L.subseq (A.extension.subseq i))).basepoint) hQpos 0)
        ((Fm.partialDiffeomorph i) A.extension.pointed.basepoint)
        (modelRadius eps - 1 + eta) := by
      rw [hbase_eq]
      exact hq'
    obtain ⟨z, hz, hzq⟩ := hreserve hq''
    exact ⟨z, hsmallI.2.1 hz, hzq⟩
  · exact ⟨L.orientation, fun y hy => L.orientation_preserved (A.extension.subseq i) y hy⟩

theorem no_selected_countersequence {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ e : ℝ, 0 < e ∧ ∀ eps : ℝ, 0 < eps → eps < 1 → eps ≤ e →
      ¬ Nonempty (SelectedCountersequence.{u} eps kappa sigma Phi) := by
  obtain ⟨e1, he1, h1⟩ := bounded_curvature_at_distance.{u} hkappa hsigma hPhi
  obtain ⟨e2, he2, h2⟩ := terminal_limit_global_bound.{u} hkappa hsigma hPhi
  obtain ⟨e3, he3, h3⟩ := first_backward_slab.{u} hsigma hPhi
  obtain ⟨e4, he4, h4⟩ := ancient_extension.{u} hkappa hsigma hPhi
  refine ⟨min (min e1 e2) (min e3 e4), lt_min (lt_min he1 he2) (lt_min he3 he4), ?_⟩
  intro eps hp hp1 he ⟨X⟩
  have hleft := (le_min_iff.mp he).1
  have hright := (le_min_iff.mp he).2
  obtain ⟨hb, hd⟩ := h1 eps hp (le_min_iff.mp hleft).1 X.toNormalizedSequence
  obtain ⟨L⟩ := h2 eps hp (le_min_iff.mp hleft).2 X.toNormalizedSequence hb hd
  obtain ⟨delta, hdelta, ⟨B⟩⟩ := h3 eps hp (le_min_iff.mp hright).1 X.toNormalizedSequence L
  obtain ⟨A⟩ := h4 eps hp (le_min_iff.mp hright).2 X.toNormalizedSequence L delta hdelta B
  obtain ⟨i, hi⟩ := (witness_of_ancient_extension hp hp1 X.toNormalizedSequence L B A).exists
  exact X.bad _ hi

theorem abstract_model_theorem {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (heps : 0 < eps) (heps1 : eps < 1) (hkappa : 0 < kappa) (hsigma : 0 < sigma)
    (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.sqrt eps ∧ ModelRadiusWorksClosed.{u} eps kappa sigma Phi r := by
  classical
  by_contra h
  have failure : ∀ r : ℝ, 0 < r → r ≤ Real.sqrt eps →
      ¬ ModelRadiusWorksClosed.{u} eps kappa sigma Phi r := by
    intro r hr hrs hw
    exact h ⟨r, hr, hrs, hw⟩
  obtain ⟨e, he, hno⟩ := no_selected_countersequence.{u} hkappa hsigma hPhi
  have hsmall : 0 < min eps e := lt_min heps he
  exact hno (min eps e) hsmall ((min_le_left _ _).trans_lt heps1) (min_le_right _ _)
    (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.selected_countersequence_of_radius_failure' heps heps1 hsmall (min_le_left _ _)
      failure)

theorem closed_flow_models [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] {T : ℝ} (hT : 0 < T)
    (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ico 0 T → Q0 ≤ S.scalar t x →
        OrientedWitness S (RealTimeInterval.closedOpen 0 T hT) o eps kappa x t := by
  classical
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨kappa₀, hkappa₀, hbelow⟩ :=
    spatial_no_local_collapsing (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) hT S hS hdim (rho := 1) one_pos
  obtain ⟨kappa, hkappa, hkeq⟩ : ∃ kappa : ℝ, 0 < kappa ∧ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa = kappa₀ :=
    ⟨kappa₀ / DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor, div_pos hkappa₀ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor_pos,
      mul_div_cancel₀ _ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor_pos.ne'⟩
  refine ⟨kappa, hkappa, fun eps heps heps1 => ?_⟩
  obtain ⟨K, hKpos, hKinit⟩ :=
    DifferentialGeometry.Geometry.Curvature.DimensionThree.exists_curvatureOperatorLowerBoundAt_metricRm04
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric 0) hdim
  have hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric 0) x
      ⟨S.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric 0) x⟩ K := by
    intro x
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hKinit x
  obtain ⟨Phi0, hPhi0, hPhi0ge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    ((hamiltonIveyPinchingBound_monotone hKpos.le).monotoneOn (Set.Ici 0))
    (fun s _ => hamiltonIveyPinchingBound_nonneg hKpos.le s)
    (hamiltonIveyPinchingBound_quotient_tendsto hKpos.le)
  have hKexp : 0 < K * Real.exp 3 := mul_pos hKpos (Real.exp_pos 3)
  let Phi : ℝ → ℝ := fun s => Phi0 s + K * Real.exp 3
  have hPhi : AdmissiblePinchingFunction Phi := DifferentialGeometry.Analysis.AdmissiblePinchingFunction.add_const hPhi0 hKexp.le
  let A : ℝ := 2 / T
  have hA : 0 < A := by dsimp only [A]; exact div_pos (by norm_num) hT
  let Phi' : ℝ → ℝ := rescalePinchingFunction A Phi
  have hPhi' : AdmissiblePinchingFunction Phi' := hPhi.rescale hA
  let sigma : ℝ := Real.sqrt A / 2
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    exact div_pos (Real.sqrt_pos.mpr hA) (by norm_num)
  obtain ⟨r, hrpos, hrle, hmodel⟩ :=
    abstract_model_theorem (eps := eps) (kappa := kappa) (sigma := sigma) (Phi := Phi')
      heps heps1 hkappa hsigma hPhi'
  obtain ⟨C2, hC2nn, hC2⟩ := exists_curvature_bound_on_carrier_interval_of_isSolutionOn
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S hS (a := 0) (b := T / 2)
    (by intro s hs; exact ⟨hs.1, lt_of_le_of_lt hs.2 (by linarith only [hT])⟩)
  let Msc : ℝ := (3:ℝ) ^ 2 * Real.sqrt C2
  have hMsc : ∀ s ∈ Set.Icc 0 (T / 2), ∀ y : M, S.scalar s y ≤ Msc := by
    intro s hs y
    have h1 := scalar_abs_le_rm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) y
    have h2 : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) y) ≤ C2 := by
      have h := hC2 s hs y
      simpa only [SolutionFamily.family_metric] using h
    have h3 : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) = Module.finrank ℝ ThreeSpace := rfl
    rw [h3, hdim] at h1
    refine le_trans (le_abs_self _) (le_trans h1 ?_)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)
  let Q0 : ℝ := max Msc (A / r ^ 2) + 1
  have hQ0pos : 0 < Q0 := by
    have h1 : 0 < A / r ^ 2 := div_pos hA (pow_pos hrpos 2)
    have h2 : A / r ^ 2 ≤ max Msc (A / r ^ 2) := le_max_right _ _
    dsimp only [Q0]
    linarith only [h1, h2]
  refine ⟨Q0, hQ0pos, fun x t ht hscalar => ?_⟩
  have hQ0big : Msc < Q0 := by
    have h2 : Msc ≤ max Msc (A / r ^ 2) := le_max_left _ _
    dsimp only [Q0]
    linarith only [h2]
  have htgt : T / 2 < t := by
    by_contra hcon
    have hs : t ∈ Set.Icc 0 (T / 2) := ⟨ht.1, not_lt.mp hcon⟩
    have h := hMsc t hs x
    linarith only [h, hscalar, hQ0big]
  have hAt1 : 1 < A * t := by
    have heq : A * (T / 2) = 1 := by dsimp only [A]; field_simp
    have h2 := mul_lt_mul_of_pos_left htgt hA
    linarith only [heq, h2]
  let T3 : ℝ := (t + T) / 2
  have hT3gt : T / 2 < T3 := by dsimp only [T3]; linarith only [hT, htgt]
  have hT3lt : T3 < T := by dsimp only [T3]; linarith only [ht.2]
  have hT3nn : 0 ≤ T3 := by linarith only [hT, hT3gt]
  have hT3sub : Set.Icc 0 T3 ⊆ (RealTimeInterval.closedOpen 0 T hT).carrier := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 hT3lt⟩
  have himpinch : PhiAlmostNonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S (Set.Icc 0 T3) Phi := by
    have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
      S hS hT3nn hKpos (by simpa using hT3sub)
      (by intro s hs; exact ⟨hs.1, by linarith only [hs.2, hT3lt]⟩) hdim hinit
    intro t' ht' y
    obtain ⟨basis, horth, _⟩ := hprop t' (by simpa using ht') y
    have hbound : -leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y
        ⟨S.rm04 t' y, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩ ≤ hamiltonIveyPinchingBound K (S.scalar t' y) := by
      refine le_csInf ⟨1 * max (S.scalar t' y) 0 + 2 * 1 * K * Real.exp (2 + (2 * (1:ℝ))⁻¹),
        1, one_pos, rfl⟩ ?_
      rintro a ⟨d, hd, rfl⟩
      have hmain := hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S hKpos hd hprop t' (by simpa using ht') y
      have hpinch : -leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y
          ⟨S.rm04 t' y, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩ ≤
          DimensionThree.pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            (S.metric t') y ⟨S.rm04 t' y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩) :=
        le_max_left _ _
      have hden : (1 : ℝ) ≤ 1 + 2 * K * (t' - 0) := by
        have h2 : 0 ≤ 2 * K * (t' - 0) :=
          mul_nonneg (mul_nonneg (by norm_num) hKpos.le) (by linarith only [ht'.1])
        linarith only [h2]
      have hfrac : 2 * d * K * Real.exp (2 + (2 * d)⁻¹) / (1 + 2 * K * (t' - 0)) ≤
          2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
        div_le_self (mul_nonneg (mul_nonneg (by linarith only [hd]) hKpos.le)
          (le_of_lt (Real.exp_pos _))) hden
      have hmax : d * S.scalar t' y ≤ d * max (S.scalar t' y) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
      linarith only [hmain, hpinch, hfrac, hmax]
    have hkey : -leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y
        ⟨S.rm04 t' y, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩ ≤ Phi (S.scalar t' y) := by
      rcases le_total 0 (S.scalar t' y) with hR | hR
      · have h1 := hPhi0ge (S.scalar t' y) hR
        have hexp : (0:ℝ) ≤ K * Real.exp 3 := hKexp.le
        dsimp only [Phi]
        linarith only [hbound, h1, hexp]
      · have h1 := hamiltonIveyPinchingBound_le_of_nonpos hKpos.le hR
        have h2 := hPhi0.pos (S.scalar t' y)
        dsimp only [Phi]
        linarith only [hbound, h1, h2]
    have heq := DimensionThree.leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (S.metric t') y basis horth ⟨S.rm04 t' y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩
    rw [DimensionThree.curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (S.metric t') basis horth (A := ⟨S.rm04 t' y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t') y⟩)
      (K := Phi (S.scalar t' y)), ← heq]
    exact hkey
  have hbase0 : (0:ℝ) ∈ (RealTimeInterval.closedOpen 0 T hT).carrier := ⟨le_rfl, hT⟩
  let Dpar : RealTimeInterval := parabolicInterval (RealTimeInterval.closedOpen 0 T hT) 0 A hbase0
  let SI : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) := parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S 0 A hA
  have hcar : Dpar.carrier = Set.Ico 0 (A * T) := by
    dsimp only [Dpar]
    simpa using parabolicInterval_closedOpen_carrier (T := T) (τ := 0) (R := A) hT hA hbase0
  have hregcar : Dpar.regular = Set.Ioo 0 (A * T) := by
    dsimp only [Dpar]
    simpa using parabolicInterval_closedOpen_regular (T := T) (τ := 0) (R := A) hT hA hbase0
  let T'' : ℝ := A * T3
  have hT''1 : 1 ≤ T'' := by
    have h1 : A * (T / 2) = 1 := by dsimp only [A]; field_simp
    have h2 : A * (T / 2) < A * T3 := mul_lt_mul_of_pos_left hT3gt hA
    dsimp only [T'']
    linarith only [h1, h2]
  have hT''lt : T'' < A * T := by
    dsimp only [T'']
    exact mul_lt_mul_of_pos_left hT3lt hA
  let D'' : RealTimeInterval := RealTimeInterval.closed 0 T'' (by linarith only [hT''1])
  let S'' : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) := SI
  have hsub'' : D''.carrier ⊆ Dpar.carrier := by
    intro s hs
    rw [hcar]
    exact ⟨hs.1, lt_of_le_of_lt hs.2 hT''lt⟩
  have hreg'' : D''.regular ⊆ Dpar.regular := by
    intro s hs
    rw [hregcar]
    exact ⟨hs.1, lt_of_lt_of_le hs.2 hT''lt.le⟩
  have hSI : IsSolutionOn SI Dpar := parabolicSolution_isSolutionOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S hS 0 A hA hbase0
  have hS'' : IsSolutionOn S'' D'' := isSolutionOn_timeRestrict (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) hSI hsub'' hreg''
  have hpin_para : PhiAlmostNonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) SI
      {s : ℝ | parabolicTime 0 A s ∈ Set.Icc 0 T3} Phi' :=
    phiAlmostNonnegative_paraSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S hA himpinch
  have hnoncollapse : ParabolicallyKappaNoncollapsedBelowScale S'' D''
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) sigma := by
    rw [hkeq]
    apply parabolicallyKappaNoncollapsedBelowScale_of_spatially
    have hpara := parabolic_spatial_noncollapse (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S 0 A hA hbase0 kappa₀ 1
      hbelow
    have hres := spatiallyKappaNoncollapsed_timeRestrict (S := SI) (D' := D'') hsub'' hpara
    have hle : sigma ≤ Real.sqrt A * 1 := by
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      dsimp only [sigma]
      rw [mul_one]
      linarith only [hsA]
    exact ⟨hsigma, fun t B hB => hres.2 t B (le_trans hB hle)⟩
  have hcurv : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D''.carrier → ∃ C : ℝ,
      ∀ s ∈ Set.Icc a b, ∀ y : M, Noncollapsing.FlowMetricBall.rmNormSq S'' s y ≤ C := by
    intro a b hab hsubab
    obtain ⟨C, hCnn, hC⟩ := exists_curvature_bound_on_carrier_interval_of_isSolutionOn
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S'' hS'' hsubab
    refine ⟨C, fun s hs y => ?_⟩
    have h := hC s hs y
    simpa only [Noncollapsing.FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply,
      SolutionFamily.family_metric] using h
  have hpin : PhiAlmostNonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S'' D''.carrier Phi' := by
    intro s hs y
    have hs' : parabolicTime 0 A s ∈ Set.Icc 0 T3 := by
      have hs2 : s ≤ T'' := hs.2
      dsimp only [T''] at hs2
      have hle : s / A ≤ T3 := by
        rw [div_le_iff₀ hA]
        rwa [mul_comm] at hs2
      exact ⟨by simpa only [parabolicTime, zero_add] using div_nonneg hs.1 hA.le,
        by simpa only [parabolicTime, zero_add] using hle⟩
    exact hpin_para s hs' y
  have hhyp : ClosedModelHypotheses S'' D'' kappa sigma Phi' :=
    { isSolution := hS''
      complete := fun s _ => RiemannianMetricComplete.of_compact (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S''.metric s)
      curvature := hcurv
      pinching := hpin
      noncollapse := hnoncollapse }
  have hmem : A * t ∈ Set.Icc 1 T'' := by
    refine ⟨hAt1.le, ?_⟩
    dsimp only [T'']
    have h1 : t ≤ T3 := by dsimp only [T3]; linarith only [ht.2]
    exact mul_le_mul_of_nonneg_left h1 hA.le
  have hthr : r⁻¹ ^ 2 ≤ S''.scalar (A * t) x := by
    have h1 : A / r ^ 2 ≤ Q0 := by
      have h2 : A / r ^ 2 ≤ max Msc (A / r ^ 2) := le_max_right _ _
      dsimp only [Q0]
      linarith only [h2]
    have hQ0gt : A / r ^ 2 < Q0 := by
      dsimp only [Q0]
      linarith only [le_max_right Msc (A / r ^ 2)]
    have h2 : A / r ^ 2 < S.scalar t x := lt_of_lt_of_le hQ0gt hscalar
    have hsc : S''.scalar (A * t) x = A⁻¹ * S.scalar t x := by
      have htime : parabolicTime 0 A (A * t) = t := by
        dsimp only [parabolicTime]
        field_simp
        ring
      dsimp only [S'', SI]
      rw [parabolicSolution_scalar]
      simp only [htime]
    rw [hsc]
    calc r⁻¹ ^ 2 = 1 / r ^ 2 := by rw [inv_pow, one_div]
      _ = A⁻¹ * (A / r ^ 2) := by field_simp
      _ ≤ A⁻¹ * S.scalar t x := mul_le_mul_of_nonneg_left h2.le (inv_nonneg.mpr hA.le)
  have hwit0 : OrientedWitness S'' D'' o eps kappa x (A * t) :=
    hmodel M o T'' hT''1 S'' hhyp x (A * t) hmem hthr
  have hwit1 : OrientedWitness SI Dpar o eps kappa x (A * t) :=
    orientedWitness_of_timeRestrict (S := SI) (D' := D'') hsub'' hwit0
  have hwit2 := (orientedWitness_paraSolution_iff S o hA hbase0 (A * t) x eps kappa).mp hwit1
  have htime : parabolicTime 0 A (A * t) = t := by
    dsimp only [parabolicTime]
    field_simp
    ring
  rw [htime] at hwit2
  exact hwit2

open KappaSolutions in
theorem buffered_canonical_pullback :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : RealTimeInterval) (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t → Nonempty (CanonicalWitness S D eps C1 C2 x t) := by
  classical
  refine ⟨1 / 44, by norm_num, ?_⟩
  intro eps heps heps44
  have hsmall : eps < 1 / 11 := lt_of_le_of_lt heps44 (by norm_num)
  obtain ⟨Cn, dn, hCn, hdn, hdn1, hnonround⟩ :=
    exists_universal_nonround_windowed_bufferedCanonical.{u} heps hsmall 1
  obtain ⟨Cr1, Cr2, hCr1, hCr2, hround⟩ :=
    exists_windowedModelWitness_canonicalWitness_of_round_model.{u}
  obtain ⟨dr, hdr, hroundTransfer⟩ := hround eps heps (by linarith)
  refine ⟨max Cn Cr1, max Cn Cr2, hCn.trans (le_max_left _ _),
    hCn.trans (le_max_left _ _), fun kappa _hkappa =>
      ⟨min dn dr, lt_min hdn hdr, (min_le_left _ _).trans_lt hdn1, ?_⟩⟩
  intro M _ _ _ _ _ D S hS o x t hreg hw
  obtain ⟨W, orient, _hpreserved⟩ := hw
  by_cases hr : IsShrinkingSphericalSpaceFormFlow W.model
  · obtain ⟨K⟩ := hroundTransfer W (min_le_right _ _) hS hreg hr
    exact ⟨K.enlargeConstants (le_max_right _ _) (le_max_right _ _)⟩
  · obtain ⟨B⟩ := hnonround kappa M D S hS (min dn dr) x t W
      (min_le_left _ _) hreg hr orient
    exact ⟨(B.canonicalWitnessMono B.tolerance_lt.le hsmall).enlargeConstants
      (le_max_left _ _) (le_max_left _ _)⟩

theorem smooth_canonical_neighborhood :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
          (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
          (_hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (_o : TangentOrientationSection M),
          ∃ Qcan : ℝ, 0 < Qcan ∧ ∀ x t, t ∈ Set.Ico 0 T → Qcan ≤ S.scalar t x →
            Nonempty (CanonicalWitness S (RealTimeInterval.closedOpen 0 T hT) eps C1 C2 x t) := by
  obtain ⟨epsCan, hepsCan, hpb⟩ := buffered_canonical_pullback.{u}
  refine ⟨epsCan, hepsCan, ?_⟩
  intro eps heps hsmall
  obtain ⟨C1, C2, hC1, hC2, htransfer⟩ := hpb eps heps hsmall
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨kappa, hkappa, hm⟩ := closed_flow_models hT S hS o
  obtain ⟨delta, hd, hd1, hdelta⟩ := htransfer kappa hkappa
  obtain ⟨Q, hQ, hmodel⟩ := hm delta hd hd1
  refine ⟨Q, hQ, ?_⟩
  intro x t ht hR
  have hw := hmodel x t ht hR
  apply hdelta M _ S hS o x t ?_ hw
  obtain ⟨W, _⟩ := hw
  simpa only [RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
    interior_mono W.window_mem

theorem fixed_kappa_compactness {kappa : ℝ}
    (X : ℕ → PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ancientTimeInterval)
    (hX : ∀ i, IsAncientKappaSolution kappa (X i))
    (hbase : ∀ i, PointedFlowScalarAtBase (X i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ancientTimeInterval)
      (f : ℕ → ℕ), StrictMono f ∧ IsAncientKappaSolution kappa L ∧
        PointedFlowScalarAtBase L 1 ∧
        ∃ F : PointedRiemannianConvergenceMaps
          (({ interval := fun _ => ancientTimeInterval, term := X } : FlowSequence).atTime 0)
          (L.atTime 0) f, MetricSourceCapture F ∧ ConvergesOn F L.S ancientTimeInterval := by
  exact DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.exists_ancientKappa_fixed_kappa_compactness_captured
    X hX hbase

theorem high_curvature_derivatives (a b : ℕ) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
        (S : SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (_hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (_o : TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ J : MixedCurvatureJet S (RealTimeInterval.closedOpen 0 T hT), ∀ x t,
          t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧ J.norm a b t y ≤
              C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by
  obtain ⟨B, hB, hmodel⟩ :=
    KappaSolutions.exists_universal_normalized_ancient_curvature_bounds.{u}
  obtain ⟨C, eta, hC, heta, hbound⟩ :=
    exists_windowedModelWitness_scalar_weighted_mixedCurvatureNorm_bound
      (Real.sqrt (B 2)) (Real.sqrt_nonneg _) a b
  apply high_curvature_derivatives_of_mixedCurvatureNorm_bound a b
  refine ⟨C, eta, hC, heta, ?_⟩
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨kappa, _hkappa, hmodels⟩ := closed_flow_models hT S hS o
  obtain ⟨Q0, hQ0, hwitness⟩ := hmodels (1 / 4) (by norm_num) (by norm_num)
  refine ⟨Q0, hQ0, fun x t ht hQ y hy => ?_⟩
  obtain ⟨W, _orientation, _horiented⟩ := hwitness x t ⟨ht.1.le, ht.2⟩ hQ
  apply hbound hS W le_rfl (by
      simpa only [RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
        interior_mono W.window_mem) ht
  · intro s hs z hz
    rw [Real.sq_sqrt (hB 2).le]
    exact hmodel kappa W.model W.model_ancient W.model_scalar_base 2 z hz s hs.2
  · exact (show riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x y <
      ENNReal.ofReal (eta / Real.sqrt (S.scalar t x)) from hy).le

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
