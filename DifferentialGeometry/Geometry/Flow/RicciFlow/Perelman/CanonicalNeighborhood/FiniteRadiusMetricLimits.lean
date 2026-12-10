module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalScalarJets
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.FiniteRadius
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.CompatibleChainLimitsGeneric

public section

section FiniteRadiusCurvature

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

theorem FiniteControlledRadius.exists_scalar_upper_bound_on_closedBall
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (F : FiniteControlledRadius X) {r : ℝ} (hr : 0 ≤ r) (hrF : r < F.radius) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ∈
      riemannianClosedBallOf ((X.term i).S.metric 0) (X.term i).basepoint r,
        (X.term i).S.scalar 0 y ≤ A := by
  obtain ⟨A, hA⟩ := F.inner_bound ((r + F.radius) / 2) (by linarith) (by linarith)
  refine ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro i y hy
  apply (hA i y ?_).trans (le_max_left _ _)
  have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [ENNReal.toReal_ofReal hr] at hdist
  change DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < _
  change (riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint y).toReal < _
  linarith

theorem exists_eventually_curvature_bound_below_controlled_radius
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ F : FiniteControlledRadius X, ∀ r : ℝ, 0 ≤ r → r < F.radius →
            ∃ delta K : ℝ, 0 < delta ∧ 0 < K ∧ ∀ᶠ i in atTop,
              Icc (-delta) 0 ⊆ (X.interval i).carrier ∧
              Ioo (-delta) 0 ⊆ (X.interval i).regular ∧
              ∀ t ∈ Icc (-delta) 0, ∀ y ∈
                riemannianClosedBallOf ((X.term i).S.metric 0) (X.term i).basepoint r,
                CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ K := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvature_bound_of_terminal_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hsmall sigma Phi hPhi X F r hr hrF
  obtain ⟨A, _hA, hA⟩ := F.exists_scalar_upper_bound_on_closedBall hr hrF
  have hsigma : 0 < sigma :=
    pos_of_mul_pos_right (X.noncollapse 0).1 (Real.sqrt_nonneg _)
  obtain ⟨delta, K, hdelta, hK, hcurv⟩ :=
    hbound eps heps hsmall sigma hsigma Phi hPhi A
  refine ⟨delta, K, hdelta, hK, ?_⟩
  filter_upwards [hcurv X, X.depth_tendsto.eventually_ge_atTop delta] with i hi hdepth
  refine ⟨?_, ?_, fun t ht y hy => (hi y (hA i y hy)).2 t ht⟩
  · intro t ht
    rw [X.carrier_eq i]
    exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht
    rw [X.regular_eq i]
    exact ⟨by linarith [ht.1], ht.2⟩

theorem exists_eventually_curvDerivNorm_bound_below_controlled_radius
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ F : FiniteControlledRadius X, ∀ r : ℝ, 0 ≤ r → r < F.radius →
            ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ i in atTop,
              ∀ m : ℕ, ∀ y ∈
                riemannianClosedBallOf ((X.term i).S.metric 0) (X.term i).basepoint r,
                CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) y ≤ C m := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvDerivNorm_bound_of_terminal_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hsmall sigma Phi hPhi X F r hr hrF
  obtain ⟨A, _hA, hA⟩ := F.exists_scalar_upper_bound_on_closedBall hr hrF
  obtain ⟨C, hC, hcurv⟩ := hbound eps heps hsmall sigma Phi hPhi A
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcurv X] with i hi m y hy
  exact hi m y (hA i y hy)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end FiniteRadiusCurvature

section FiniteRadiusInjectivity

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem FiniteControlledRadius.exists_eventually_hasInjRadiusAt_on_closedBall
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    (F : FiniteControlledRadius X) {kappa' : ℝ} (hnc : X.TerminalSliceNoncollapsed kappa')
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {r : ℝ} (hr : 0 ≤ r)
    (hrF : r < F.radius) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ᶠ i in atTop,
      ∀ y ∈ riemannianClosedBallOf
        ((X.term i).S.metric 0) (X.term i).basepoint r,
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt ((X.term i).atTime 0) y eta := by
  let s : ℝ := (r + F.radius) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsF : s < F.radius := by dsimp [s]; linarith
  have hs : 0 ≤ s := hr.trans hrs.le
  obtain ⟨A, hA, hscalar⟩ := F.exists_scalar_upper_bound_on_closedBall hs hsF
  have hzero : ∀ i, (0 : ℝ) ∈ (X.interval i).carrier := by
    intro i
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hcarrier : ∀ i, Icc (0 : ℝ) 0 ⊆ (X.interval i).carrier := by
    intro i t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hzero i
  have hscalar0 : TerminalParabolicScalarBallBoundAtSameTime X 0 s := by
    refine ⟨A, hA, ?_⟩
    intro i t ht y hy
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hscalar i y hy
  obtain ⟨K, hK, hcurvature⟩ :=
    terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime
      X hPhi 0 s hcarrier hscalar0
  let rho : ℝ := min (s - r) (min 1 (K + 1)⁻¹)
  have hrho : 0 < rho := lt_min (by linarith) (lt_min one_pos (inv_pos.mpr (by linarith)))
  have hrhos : rho ≤ s - r := min_le_left _ _
  have hrho1 : rho ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrhoK : rho ≤ (K + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hrho_mul : rho * K ≤ 1 := by
    have hmul : rho * (K + 1) ≤ 1 := by
      calc
        _ ≤ (K + 1)⁻¹ * (K + 1) := mul_le_mul_of_nonneg_right hrhoK (by linarith)
        _ = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith
  have hscaled : rho ^ 4 * K ≤ 1 := by
    calc
      _ = rho ^ 3 * (rho * K) := by ring
      _ ≤ 1 ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ hrho.le hrho1 3) hrho_mul
        (mul_nonneg hrho.le hK.le) (by norm_num)
      _ = 1 := by norm_num
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨iota, hiota, hinj⟩ := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hnc.1
  refine ⟨iota * rho, mul_pos hiota hrho, ?_⟩
  filter_upwards [hnc.2] with i hnc_i
  intro y hy
  let B : Noncollapsing.FlowMetricBall (X.term i).S ⟨0, hzero i⟩ := ⟨y, rho, hrho⟩
  have hcurv : ∀ z ∈ riemannianBallOf ((X.term i).S.metric 0) y rho,
      rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) z 4
        (metricRm04At ((X.term i).S.metric 0) z) ≤ 1 := by
    intro z hz
    have hzs : z ∈ riemannianClosedBallOf
        ((X.term i).S.metric 0) (X.term i).basepoint s := by
      calc
        _ ≤ riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint y +
            riemannianEDistOf ((X.term i).S.metric 0) y z :=
          riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal rho := add_le_add hy hz.le
        _ = ENNReal.ofReal (r + rho) := (ENNReal.ofReal_add hr hrho.le).symm
        _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal (by linarith)
    have hbound : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) z 4
        (metricRm04At ((X.term i).S.metric 0) z) ≤ K :=
      hcurvature i 0 ⟨le_rfl, le_rfl⟩ z hzs
    exact (mul_le_mul_of_nonneg_left hbound (pow_nonneg hrho.le 4)).trans hscaled
  have hcontrol : B.IsSpatiallyRmControlled := hcurv
  have hvol := (hnc_i ⟨0, hzero i⟩ rfl B hrho1 hcontrol).2
  have hvol' : ENNReal.ofReal (kappa' * rho ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term i).M ((X.term i).S.metric 0)
        (riemannianBallOf ((X.term i).S.metric 0) y rho) := by
    rw [ENNReal.ofReal_mul hnc.1.le, ENNReal.ofReal_pow hrho.le]
    exact hvol
  have hcomplete : RiemannianMetricComplete ((X.term i).S.metric 0) :=
    ⟨X.complete i 0 (hzero i)⟩
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.hasInjRadiusAt_of_expMap_injOn ((X.term i).atTime 0) y (mul_pos hiota hrho)
    (hinj (X.term i).M ((X.term i).S.metric 0) hcomplete y rho hrho hcurv hvol')

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end FiniteRadiusInjectivity

section FiniteRadiusMetricLimits

set_option autoImplicit false

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Geometry.Curvature DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_compatible_metric_limits_below_controlled_radius
    {kappa : ℝ} (hkappa : 0 < kappa)
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ F : FiniteControlledRadius X, ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
            let Y := X.toFlowSequence.atTime 0
            ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ δ : ℕ → ℝ,
              (∀ n, 0 < δ n ∧ δ n ≤ ε n ∧ δ n ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
              Summable δ ∧
              ∃ Ψ : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
                  (Y.obj (σ n)).M (Y.obj (σ (n + 1))).M ∞,
                (∀ n, Ψ n (Y.obj (σ n)).basepoint = (Y.obj (σ (n + 1))).basepoint) ∧
                (∀ n, Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                  (riemannianClosedBallOf (Y.obj (σ n)).metric (Y.obj (σ n)).basepoint
                    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius F.radius n)) (δ n) n (Ψ n)
                  (Y.obj (σ n)).metric (Y.obj (σ (n + 1))).metric)) ∧
                let M := fun n => (Y.obj (σ n)).M
                let g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M n) :=
                  fun n => (Y.obj (σ n)).metric
                let K : ∀ n, Set (M n) := fun n =>
                  riemannianClosedBallOf (g n) (Y.obj (σ n)).basepoint
                    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius n)
                ∃ N : ℕ,
                  let Ψ' : ∀ j, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
                      (M (N + j)) (M (N + (j + 1))) ∞ := fun j => Ψ (N + j)
                  let U : ∀ j, Opens (M (N + j)) := fun j =>
                    ⟨riemannianBallOf (g (N + j)) (Y.obj (σ (N + j))).basepoint
                      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius (N + j)), isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ _) continuous_const⟩
                  ∃ _ : ∀ j k, DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                      (K (N + j)) (1 / 2) 0
                      (chainComp (Mf := fun j => M (N + j)) Ψ' j k)
                      (g (N + j)) (g (N + (j + k))),
                    ∃ hU : ∀ j k, (U j : Set (M (N + j))) ⊆
                        (chainComp (Mf := fun j => M (N + j)) Ψ' j k).source,
                      ∃ _ : ∀ j,
                          (chainComp (Mf := fun j => M (N + j)) Ψ' j 1 :
                            M (N + j) → M (N + (j + 1))) '' (U j : Set (M (N + j))) ⊆
                              (U (j + 1) : Set (M (N + (j + 1)))),
                        (∀ j p : ℕ, ∃ a : ℕ,
                          (chainComp (Mf := fun j => M (N + j)) Ψ' j a :
                            M (N + j) → M (N + (j + a))) '' (U j : Set (M (N + j))) ⊆
                              K (N + (j + a)) ∧
                          ∀ c : ℕ, Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                            (K (N + (j + a))) (1 / 2) p
                            (chainComp (Mf := fun j => M (N + j)) Ψ' (j + a) c)
                            (g (N + (j + a))) (g (N + ((j + a) + c))))) ∧
                        ∃ hne : ∀ j, Nonempty (U j),
                          let := hne
                          ∃ φ : ℕ → ℕ, StrictMono φ ∧
                            StrictMono (fun k => σ (N + φ k)) ∧
                            ∃ gInf : ∀ j, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U j),
                              (∀ j,
                                letI : SigmaCompactSpace (U j) :=
                                  isSigmaCompact_iff_sigmaCompactSpace.mp
                                    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U j).isOpen)
                                DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
                                  (fun k => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn
                                    (chainComp (Mf := fun j => M (N + j)) Ψ' j (φ k - j))
                                    (U j) (hU j (φ k - j)) (g (N + (j + (φ k - j)))))
                                  (gInf j) ((g (N + j)).restrictOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (U j))) ∧
                              ∃ hU0 : ∀ j k, (U j : Set (M (N + j))) ⊆
                                  (chainComp Ψ (N + j) k).source,
                                ∃ hmap0 : ∀ j,
                                    (chainComp Ψ (N + j) 1 :
                                      M (N + j) → M (N + (j + 1))) ''
                                        (U j : Set (M (N + j))) ⊆
                                          (U (j + 1) : Set (M (N + (j + 1)))),
                                  let S := SmoothSeqSystem.ofPartialDiffeomorphs U
                                    (fun j => chainComp Ψ (N + j) 1)
                                    (fun j => hU0 j 1) hmap0
                                  S.MetricCocycle gInf := by
  classical
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨epsCurv, hepsCurv, hcurv⟩ :=
    exists_eventually_curvDerivNorm_bound_below_controlled_radius hmod
  obtain ⟨epsNC, hepsNC, hnc⟩ := exists_terminalSliceNoncollapsed.{u} hkappa
  refine ⟨min epsCurv epsNC, lt_min hepsCurv hepsNC, ?_⟩
  intro eps heps hle sigma Phi hPhi X F ε hε
  have hsmall : eps ≤ epsCurv := hle.trans (min_le_left _ _)
  obtain ⟨kappa', -, hncX⟩ := hnc Phi hPhi
  have hncX := hncX eps heps (hle.trans (min_le_right _ _)) sigma X
  let Y := X.toFlowSequence.atTime 0
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SeqMetricComplete Y := by
    refine ⟨fun i => X.complete i 0 ?_⟩
    rw [X.carrier_eq i]
    exact ⟨by linarith only [X.depth_pos i], le_rfl⟩
  have hjets : ∀ n p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound
        (Y.obj i) (Y.obj i).basepoint (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteOuterRadius F.radius n) p C := by
    intro n p
    have hr : 0 ≤ DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteOuterRadius F.radius n :=
      ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius_pos F.radius_pos n).trans
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius_lt_outerRadius F.radius_pos n)).le
    obtain ⟨C, hC, hbound⟩ := hcurv eps heps hsmall sigma Phi hPhi X F
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteOuterRadius F.radius n) hr (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteOuterRadius_lt F.radius_pos n)
    exact ⟨C p, hC p, hbound.mono fun i hi y hy => hi p y hy⟩
  have hinj : ∀ n, ∃ eta : ℝ, 0 < eta ∧
      ∀ᶠ i in atTop, ∀ y : (Y.obj i).M,
        riemannianEDistOf (Y.obj i).metric (Y.obj i).basepoint y ≤
          ENNReal.ofReal (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius F.radius n) →
            DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt (Y.obj i) y eta := by
    intro n
    exact F.exists_eventually_hasInjRadiusAt_on_closedBall hncX hPhi
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius_pos F.radius_pos n).le
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteComparisonRadius_lt F.radius_pos n)
  obtain ⟨σ, hσ, δ, hδ, hsum, Ψ, hbase, hstep, N, D0, hsource, hmaps, Dhi⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.exists_subsequence_chain_metric_bounds_below_radius Y hcomplete X.connected
      F.radius_pos ε hε hjets hinj
  let M := fun n => (Y.obj (σ n)).M
  let g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M n) := fun n => (Y.obj (σ n)).metric
  let K : ∀ n, Set (M n) := fun n =>
    riemannianClosedBallOf (g n) (Y.obj (σ n)).basepoint (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius n)
  let Ψ' : ∀ j, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      (M (N + j)) (M (N + (j + 1))) ∞ := fun j => Ψ (N + j)
  let U : ∀ j, Opens (M (N + j)) := fun j =>
    ⟨riemannianBallOf (g (N + j)) (Y.obj (σ (N + j))).basepoint
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius (N + j)), isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ _) continuous_const⟩
  have hmap : ∀ j,
      (chainComp (Mf := fun j => M (N + j)) Ψ' j 1 :
        M (N + j) → M (N + (j + 1))) '' (U j : Set (M (N + j))) ⊆
          (U (j + 1) : Set (M (N + (j + 1)))) :=
    fun j => (hmaps j 1).image_subset
  have hne : ∀ j, Nonempty (U j) := by
    intro j
    refine ⟨⟨(Y.obj (σ (N + j))).basepoint, ?_⟩⟩
    change riemannianEDistOf (g (N + j)) _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius_pos F.radius_pos (N + j))
  refine ⟨σ, hσ, δ, hδ, hsum, Ψ, hbase, hstep, N, D0, hsource, hmap, Dhi, hne, ?_⟩
  let := hne
  let P : ∀ i, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn (Y.obj i) := fun i =>
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.properMetricOn (Y.obj i) (hcomplete.complete i) (X.connected i)
  let : ∀ j, MetricSpace (M (N + j)) := fun j =>
    (P (σ (N + j))).ms.replaceTopology
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (Y.obj (σ (N + j))) (P (σ (N + j)))).symm
  have hUK : ∀ j, (U j : Set (M (N + j))) ⊆ K (N + j) := by
    intro j y hy
    change riemannianEDistOf (g (N + j)) (Y.obj (σ (N + j))).basepoint y ≤
      ENNReal.ofReal (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius (N + j))
    change riemannianEDistOf (g (N + j)) (Y.obj (σ (N + j))).basepoint y <
      ENNReal.ofReal (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.finiteStageRadius F.radius (N + j)) at hy
    exact hy.le
  obtain ⟨φ, hφ, gInf, hconv, hcompat⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.exists_compatible_chain_pullback_metric_limits_on Ψ' (fun j => g (N + j))
      (fun j => K (N + j)) U hne hUK hsource hmap D0 Dhi
  refine ⟨φ, hφ, fun i j hij => hσ (Nat.add_lt_add_left (hφ hij) N),
    gInf, hconv, ?_⟩
  have hsource0 : ∀ j k, (U j : Set (M (N + j))) ⊆
      (chainComp Ψ (N + j) k).source := by
    intro j k
    have hcast : ∀ {a b : ℕ} (h : a = b)
        (G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M (N + j)) (M a) ∞),
        (h ▸ G).source = G.source := by
      intro a b h G
      cases h
      rfl
    have hs : (chainComp (Mf := fun j => M (N + j)) Ψ' j k).source =
        (chainComp Ψ (N + j) k).source := by
      dsimp only [Ψ']
      rw [chainComp_shift_eq]
      exact hcast (Nat.add_assoc N j k) _
    rw [← hs]
    exact hsource j k
  have hmap0 : ∀ j,
      (chainComp Ψ (N + j) 1 : M (N + j) → M (N + (j + 1))) ''
        (U j : Set (M (N + j))) ⊆ (U (j + 1) : Set (M (N + (j + 1)))) := by
    intro j
    simpa only [chainComp_one_eq, Ψ'] using hmap j
  refine ⟨hsource0, hmap0, ?_⟩
  apply SmoothSeqSystem.MetricCocycle.ofSucc
  intro j x v w
  have hmapsEq : DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
      (chainComp (Mf := fun j => M (N + j)) Ψ' j 1) (hmap j) =
        DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap (chainComp Ψ (N + j) 1) (hmap0 j) := by
    funext z
    apply Subtype.ext
    change chainComp (Mf := fun j => M (N + j)) Ψ' j 1 z = chainComp Ψ (N + j) 1 z
    rw [chainComp_one_eq, chainComp_one_eq]
  let φ : U j → U (j + 1) := (SmoothSeqSystem.ofPartialDiffeomorphs U
      (fun j => chainComp Ψ (N + j) 1)
      (fun j => hsource0 j 1) hmap0).toSeqSystem.map (Nat.le_succ j)
  change (gInf (j + 1)).inner (φ x)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel φ x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel φ x w) = (gInf j).inner x v w
  have hφ : φ = DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
      (chainComp (Mf := fun j => M (N + j)) Ψ' j 1) (hmap j) := by
    dsimp only [φ]
    have hF : (SmoothSeqSystem.ofPartialDiffeomorphs U
        (fun j => chainComp Ψ (N + j) 1)
        (fun j => hsource0 j 1) hmap0).toSeqSystem.map (Nat.le_succ j) =
          DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap (chainComp Ψ (N + j) 1) (hmap0 j) := by
      unfold SmoothSeqSystem.ofPartialDiffeomorphs
      apply SmoothSeqSystem.ofSucc_map_succ
    exact hF.trans hmapsEq.symm
  rw [hφ]
  exact (hcompat j x v w).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end FiniteRadiusMetricLimits
