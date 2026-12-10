module

public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedAtDistanceFromRmBallBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBallNesting
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallAtBase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallAtSameTime.CurvatureAtDistance
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

@[expose]
def TerminalParabolicScalarBallBoundAtSameTime {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t ∈ Set.Icc start 0, ∀ y : (X.term i).M,
    riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) (X.term i).basepoint y ≤
      ENNReal.ofReal ρ →
    (X.term i).S.scalar t y ≤ C

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_forall_lt_rescalePinchingFunction_le (Phi : ℝ → ℝ) (Q : ℕ → ℝ) (B : ℝ) :
    ∀ N : ℕ, ∃ tol : ℝ, ∀ i, i < N → DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi B ≤ tol := by
  intro N
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨tol, htol⟩ := ih
    refine ⟨max tol (DifferentialGeometry.Analysis.rescalePinchingFunction (Q N) Phi B), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (htol i hlt) (le_max_left _ _)
    · subst heq
      exact le_max_right _ _

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.pinchingTolerance_of_tendsto {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {Q : ℕ → ℝ} (hQ : ∀ i, 0 < Q i)
    (hQtend : Filter.Tendsto Q Filter.atTop Filter.atTop) (B : ℝ) :
    ∃ tol : ℝ, 0 < tol ∧ ∀ i, ∀ u ∈ Set.Icc 0 B,
      DifferentialGeometry.Analysis.rescalePinchingFunction (Q i) Phi u ≤ tol := by
  obtain ⟨Q₀, hQ₀, htail⟩ := DifferentialGeometry.Analysis.exists_forall_rescalePinchingFunction_le hPhi one_pos (B := B)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hQtend.eventually (Filter.eventually_ge_atTop Q₀))
  obtain ⟨tol, htol⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_forall_lt_rescalePinchingFunction_le Phi Q B N
  refine ⟨max tol 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun i u hu => ?_⟩
  by_cases hi : i < N
  · refine le_trans ?_ (le_max_left _ _)
    exact le_trans ((hPhi.rescale (hQ i)).mono hu.2) (htol i hi)
  · exact le_trans (htail (Q i) (hN i (le_of_not_gt hi)) u hu) (le_max_right _ _)

theorem terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (start ρ : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier)
    (hscl : TerminalParabolicScalarBallBoundAtSameTime X start ρ) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hscl⟩ := hscl
  have hP : 0 < C / 4 := by linarith
  obtain ⟨tol, htolpos, htol⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.pinchingTolerance_of_tendsto hPhi (fun i => X.scale_pos i)
    X.scale_tendsto (4 * (C / 4))
  have hKpos : 0 < 2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol) :=
    mul_pos (by positivity : (0 : ℝ) < 2 * (2 * Real.sqrt 3)) (by linarith)
  refine ⟨(2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol)) ^ 2, pow_pos hKpos 2, ?_⟩
  intro i t ht y hy
  have hbridge : RmNormBoundOn (X.term i).S (2 * Real.sqrt 3) := fun t w basis horth a ha =>
    sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (X.term i).S t w basis horth ha
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hub : (X.term i).S.scalar t y ≤ 4 * (C / 4) := by linarith [hscl i t ht y hy]
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by positivity) hbridge
    (hPhi.rescale (X.scale_pos i)) (X.pinching i) hdim (hcarrier i ht) y hP hub
  have hA : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (4 * (C / 4)) ≤ tol :=
    htol i (4 * (C / 4)) ⟨by linarith [hP], le_rfl⟩
  have hB : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0 ≤ tol :=
    htol i 0 ⟨le_rfl, by linarith [hP]⟩
  have hle : 2 * (2 * Real.sqrt 3) *
        (C / 4 + DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (4 * (C / 4)) +
          DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0) ≤
      2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsq : Noncollapsing.FlowMetricBall.rmNormSq (X.term i).S t y ≤
      (2 * (2 * Real.sqrt 3) * (C / 4 + tol + tol)) ^ 2 :=
    (Real.sqrt_le_iff.mp (hrm.trans hle)).2
  have hcurv : Noncollapsing.FlowMetricBall.rmNormSq (X.term i).S t y =
      curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y := rfl
  rwa [hcurv] at hsq

theorem bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hK : 0 ≤ K)
    (hscl : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.metric s).inner x v v) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨e, he, hscl⟩ := hscl
  refine bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound hK
    ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hscl eps hp hle X ρ hρ)⟩ hric

@[expose] public section

theorem exists_eventually_terminalParabolicRmBallBoundAtSameTime_of_ricciTensorBound
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.metric s).inner x v v) →
              ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(c / 2)) 0, ∀ y : (X.term i).M,
                riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t)
                  (X.term i).basepoint y ≤ ENNReal.ofReal (c / Real.sqrt 2) →
                curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_eventually_curvDerivNormSq_le_at_boundedDistance hmod
  refine ⟨epsStar, c, C, hepsStar, hc, hC, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hric
  have hdim : 2 ≤ Module.finrank ℝ ThreeSpace := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    omega
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.depth_tendsto.eventually (Filter.eventually_ge_atTop (c / 4))] with i hi hdeep
  intro t ht y hy
  have hcarrier : Set.Icc (-(c / 2)) 0 ⊆ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact fun s hs => ⟨by linarith [hs.1, hdeep], hs.2⟩
  have hregular : Set.Ioo (-(c / 2)) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    exact fun s hs => ⟨by linarith [hs.1, hdeep], hs.2⟩
  have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
  have hcomp : ∀ s ∈ Set.Icc t 0,
      RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) :=
    fun s hs => ⟨X.complete i s (hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) ht.2 hK
    (fun s hs => hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)
    (fun s hs => hregular ⟨by linarith [hs.1, ht.1], hs.2⟩) hcomp
    (fun s hs => hric i s ⟨le_trans ht.1 hs.1, hs.2⟩) (X.term i).basepoint y
  have ht_le : (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric t) (X.term i).basepoint y) (by positivity)).mp hy
  have hzero_le : (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 := by
    linarith [hadd.1]
  exact hi t ht y (by simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using hzero_le)

theorem finite_horn_construction_of_rmBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hrm : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicRmBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
        ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.metric s).inner x v v) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth :=
  finite_horn_construction_of_boundedAtDistance (by
    obtain ⟨e, he, h⟩ :=
      bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound hK hrm hric
    exact ⟨e, he, fun eps hp hle X => (h eps hp hle X).1⟩)

theorem terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (start ρ : ℝ) (h : TerminalParabolicRmBallBoundAtSameTime X start ρ) :
    TerminalParabolicScalarBallBoundAtSameTime X start ρ := by
  obtain ⟨C, hC, hb⟩ := h
  have hpos : 0 < (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    exact mul_pos (by rw [h3]; norm_num) (Real.sqrt_pos.mpr hC)
  refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C, hpos, ?_⟩
  intro i t ht y hy
  have hzero : curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.metric t) 0 =
      metricRm04 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M) ((X.term i).S.metric t) := rfl
  have hrm : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y) ≤ C := by
    have h0 := hb i t ht y hy
    rw [curvDerivNormSq, hzero, metricRm04_apply] at h0
    exact h0
  have hscal := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric t) y
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) = Module.finrank ℝ ThreeSpace := rfl
  rw [hdim] at hscal
  exact le_trans (le_abs_self _) (le_trans hscal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm) (by positivity)))

theorem terminalParabolicRmBallBoundAtSameTime_iff_scalarBallBoundAtSameTime
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (start ρ : ℝ)
    (hcarrier : ∀ i, Set.Icc start 0 ⊆ (X.interval i).carrier) :
    TerminalParabolicRmBallBoundAtSameTime X start ρ ↔
      TerminalParabolicScalarBallBoundAtSameTime X start ρ :=
  ⟨terminalParabolicScalarBallBoundAtSameTime_of_rmBallBoundAtSameTime X start ρ,
    terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi start ρ hcarrier⟩

theorem finite_horn_construction_of_scalarBallBoundAtSameTime_and_ricciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {K : ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (hK : 0 ≤ K)
    (hscl : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
        TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ)
    (hric : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
            (X.term i).S.ricciAt s x (vec2 v v) ≤
              ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                ((X.term i).S.metric s).inner x v v) :
    ∃ alphaMax collarMin : ℝ, 0 < alphaMax ∧ alphaMax < 1 / 11 ∧ 0 < collarMin ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaMax → ∀ collar : ℝ, collarMin ≤ collar →
        ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            FiniteControlledRadius X → ∃ H : RealizedFiniteHorn X.toFlowSequence,
              H.horn.neckPrecision = alpha ∧ collar ≤ H.horn.collarDepth := by
  obtain ⟨e, he, hscl⟩ := hscl
  exact finite_horn_construction_of_rmBallBoundAtSameTime_and_ricciTensorBound
    hK
    ⟨e, he, fun eps hp hle X ρ hρ =>
      terminalParabolicRmBallBoundAtSameTime_of_scalarBallBoundAtSameTime X hPhi
        (-(modelDepth eps)) ρ (fun i => (normalizedSequence_modelDepth_window X hp i).1)
        (hscl eps hp hle X ρ hρ)⟩ hric

def TerminalParabolicRmBallWindow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ ρ : ℝ, 0 < ρ ∧
    TerminalParabolicRmBallBound X start (2 * ρ) ∧
    TerminalParabolicBallNesting X start rho ρ

theorem terminalParabolicRmBallWindow_iff_curvatureBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start : ℝ) :
    TerminalParabolicRmBallWindow X start ↔ TerminalParabolicCurvatureBound X start :=
  (terminalParabolicCurvatureBound_iff_scale_windows X start).symm

theorem terminalDerivativeBounds_of_terminalParabolicRmBallWindow
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (heps : 0 < eps) (h : TerminalParabolicRmBallWindow X (-(modelDepth eps))) :
    TerminalDerivativeBounds X :=
  terminalDerivativeBounds_of_parabolicCurvatureBounds X
    (parabolicCurvatureBoundsAtBase_of_terminalParabolicCurvatureControl X heps
      (terminalParabolicCurvatureControl_of_bound X heps
        ((terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mp h)))

abbrev TerminalParabolicRmBallWindowShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      TerminalParabolicRmBallWindow X (-(modelDepth eps))

theorem terminalParabolicRmBallWindowShell_iff_terminalParabolicCurvatureBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalParabolicRmBallWindowShell.{u} kappa sigma Phi ↔
      TerminalParabolicCurvatureBoundShell.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, hw⟩
    exact ⟨e, he, fun eps hp hle X =>
      (terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mp
        (hw eps hp hle X)⟩
  · rintro ⟨e, he, hw⟩
    exact ⟨e, he, fun eps hp hle X =>
      (terminalParabolicRmBallWindow_iff_curvatureBound X (-(modelDepth eps))).mpr
        (hw eps hp hle X)⟩

theorem terminalDerivativeBoundShell_of_terminalParabolicRmBallWindowShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalParabolicRmBallWindowShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hw⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    terminalDerivativeBounds_of_terminalParabolicRmBallWindow X hp (hw eps hp hle X)⟩

def TerminalRmBallBoundAtZero {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → TerminalParabolicRmBallBound X 0 rho

def TerminalHigherDerivativeBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∀ a : ℕ, 1 ≤ a → ∃ C : ℝ, ∀ i, ∀ y,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
      curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a ((X.term i).S.metric 0) y ≤ C

theorem terminalDerivativeBounds_iff_rmBallBoundAtZero_and_higherDerivativeBounds
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    TerminalDerivativeBounds X ↔
      TerminalRmBallBoundAtZero X ∧ TerminalHigherDerivativeBounds X := by
  constructor
  · intro h
    exact ⟨terminalRmBallBound_at_zero_of_terminalDerivativeBounds X h,
      fun rho hrho a _ => h rho hrho a⟩
  · rintro ⟨h0, hh⟩ rho hrho a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨C, hC, hb⟩ := h0 rho hrho
      refine ⟨Real.sqrt C, fun i y hy => ?_⟩
      have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
      have hy' : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0)
          (X.term i).basepoint y ≤ ENNReal.ofReal rho :=
        (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((X.term i).S.metric 0) (X.term i).basepoint y) hrho.le).mpr
          (by simpa only [DifferentialGeometry.Geometry.Neck.metricDistance] using hy)
      rw [curvDerivNorm]
      exact Real.sqrt_le_sqrt (hb i 0 ⟨le_rfl, le_rfl⟩ y hy')
    · exact hh rho hrho a (Nat.succ_le_of_lt ha)

theorem pointedFlowNotFlat_of_normalizedSequence {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    PointedFlowNotFlat (X.term i) := by
  refine pointedFlowNotFlat_of_scalar_ne_zero (X.term i) (t := 0) ?_ (X.term i).basepoint ?_
  · rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  · rw [X.base_one i]
    norm_num

abbrev TerminalRmBallBoundAtSameTimeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
      TerminalParabolicRmBallBoundAtSameTime X (-(modelDepth eps)) ρ

abbrev UniformRicciTensorBound.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
      ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
          (X.term i).S.ricciAt s x (vec2 v v) ≤
            ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
              ((X.term i).S.metric s).inner x v v

theorem terminalDerivativeBoundShell_of_terminalRmBallBoundAtSameTimeShell_and_uniformRicciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : TerminalRmBallBoundAtSameTimeShell.{u} kappa sigma Phi)
    (hric : UniformRicciTensorBound.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨K, hK, hric⟩ := hric
  obtain ⟨e, he, hb⟩ :=
    bounded_curvature_at_distance_of_rmBallBoundAtSameTime_and_ricciTensorBound
      (kappa := kappa) (sigma := sigma) (Phi := Phi) hK hrm hric
  exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).2⟩

theorem terminalParabolicRmBallWindowShell_of_terminalRmBallBoundAtSameTimeShell_and_uniformRicciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : TerminalRmBallBoundAtSameTimeShell.{u} kappa sigma Phi)
    (hric : UniformRicciTensorBound.{u} kappa sigma Phi) :
    TerminalParabolicRmBallWindowShell.{u} kappa sigma Phi := by
  obtain ⟨K, hK, e₂, he₂, hric₂⟩ := hric
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X rho hrho => ?_⟩
  have hwin := normalizedSequence_modelDepth_window X hp
  have hric' : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
          (X.term i).S.ricciAt s x (vec2 v v) ≤
            ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
              ((X.term i).S.metric s).inner x v v :=
    hric₂ eps hp (hle.trans (min_le_right e₁ e₂)) X
  obtain ⟨ρ, hρ, hnest⟩ :=
    terminalParabolicBallNesting_modelDepth_of_ricciTensorBound X hp hK hric' rho hrho
  refine ⟨ρ, hρ, ?_, hnest⟩
  exact terminalParabolicRmBallBound_of_rmBallBoundAtSameTime X (-(modelDepth eps)) (2 * ρ) K
    (by positivity) hK (fun i => (hwin i).1)
    (fun i s hs => (hwin i).2 ⟨hs.1.le, hs.2⟩) hric'
    (hrm₁ eps hp (hle.trans (min_le_left e₁ e₂)) X (2 * ρ) (by positivity))

abbrev TerminalScalarBallBoundAtSameTimeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ ρ : ℝ, 0 < ρ →
      TerminalParabolicScalarBallBoundAtSameTime X (-(modelDepth eps)) ρ

theorem terminalDerivativeBoundShell_of_terminalScalarBallBoundAtSameTimeShell_and_uniformRicciTensorBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : TerminalScalarBallBoundAtSameTimeShell.{u} kappa sigma Phi)
    (hric : UniformRicciTensorBound.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨K, hK, hric⟩ := hric
  obtain ⟨e, he, hb⟩ :=
    bounded_curvature_at_distance_of_scalarBallBoundAtSameTime_and_ricciTensorBound
      (kappa := kappa) (sigma := sigma) (Phi := Phi) hPhi hK hscl hric
  exact ⟨e, he, fun eps hp hle X => (hb eps hp hle X).2⟩

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
