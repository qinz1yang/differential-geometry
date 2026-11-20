module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBallNesting
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallAtBase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicRmBallAtSameTime.CurvatureAtDistance
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem exists_eventually_terminalParabolicRmBallBoundAtSameTime_of_ricciTensorBound
    {kappa K : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) (hK : 0 ≤ K) :
    ∃ epsStar c C : ℝ, 0 < epsStar ∧ 0 < c ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            (∀ i, ∀ s ∈ Set.Icc (-(c / 2)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x,
              0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
                (X.term i).S.ricciAt s x (vec2 v v) ≤
                  ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
                    ((X.term i).S.base.metric s).inner x v v) →
              ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (-(c / 2)) 0, ∀ y : (X.term i).M,
                riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t)
                  (X.term i).basepoint y ≤ ENNReal.ofReal (c / Real.sqrt 2) →
                curvDerivNormSq (I := Topology.Manifold.ThreeSpaceModel) 0 ((X.term i).S.base.metric t) y ≤ C := by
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
      RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) :=
    fun s hs => ⟨X.complete i s (hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)⟩
  have hadd := KappaSolutions.ricciFlow_additive_distance_bound_of_ricci_upper (I := Topology.Manifold.ThreeSpaceModel)
    (S := (X.term i).S) (X.term i).isSolution hdim (X.connected i) ht.2 hK
    (fun s hs => hcarrier ⟨by linarith [hs.1, ht.1], hs.2⟩)
    (fun s hs => hregular ⟨by linarith [hs.1, ht.1], hs.2⟩) hcomp
    (fun s hs => hric i s ⟨le_trans ht.1 hs.1, hs.2⟩) (X.term i).basepoint y
  have ht_le : (riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric t)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (I := Topology.Manifold.ThreeSpaceModel)
      ((X.term i).S.base.metric t) (X.term i).basepoint y) (by positivity)).mp hy
  have hzero_le : (riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric 0)
      (X.term i).basepoint y).toReal ≤ c / Real.sqrt 2 := by
    linarith [hadd.1]
  exact hi t ht y (by simpa only [Geometry.Metric.metricDistance] using hzero_le)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
