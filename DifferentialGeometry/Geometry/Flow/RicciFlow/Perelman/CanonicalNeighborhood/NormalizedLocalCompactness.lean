module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Local
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.LocalProperness
public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedCurvatureWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceNoncollapse
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section
public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem exists_eventually_curvDerivNorm_le_on_scalar_sublevel
    {kappa : ℝ} :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ A : ℝ, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ p : (X.term i).M,
              (X.term i).S.scalar 0 p ≤ A →
                CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) p ≤ B := by
  obtain ⟨epsStar, hepsStar, B, hB, hmain⟩ :=
    exists_curvDerivNorm_bound_at_terminal_scalar_scale.{u}
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X A m
  refine ⟨B m * max A 1 * Real.sqrt (max A 1) ^ m,
    mul_nonneg (mul_nonneg (hB m) (by positivity)) (by positivity), ?_⟩
  filter_upwards [hmain eps heps hle sigma hsigma Phi hPhi X] with i hi
  exact fun p hp => hi (max A 1) (le_max_right _ _) p (hp.trans (le_max_left _ _)) m

private theorem exists_source_curvDerivNorm_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : (X.term i).M,
      CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) p ≤ B := by
  obtain ⟨C, hC⟩ := X.source_bound i
  let K : ℝ := max C 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hCK : C ≤ K ^ 2 := by
    have hCK : C ≤ K := le_max_left _ _
    nlinarith
  have hcarrier : Icc (-X.depth i) 0 ⊆ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hregular : Ico (-X.depth i) 0 ⊆ (X.interval i).regular := by
    rw [X.regular_eq i]
    intro t ht
    exact ⟨by linarith [ht.1, X.depth_pos i], ht.2⟩
  have hcomplete : RiemannianMetricComplete ((X.term i).S.metric 0) :=
    ⟨X.complete i 0 (hcarrier ⟨by linarith [X.depth_pos i], le_rfl⟩)⟩
  refine ⟨shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (K * (0 - -X.depth i))
      (Real.sqrt K / (4 * Real.exp
        ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * K * (0 - -X.depth i)))) *
      K / Real.sqrt (0 - -X.depth i) ^ m,
    div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
      (pow_nonneg (Real.sqrt_nonneg _) _), fun p => ?_⟩
  have hb := shi_curvDerivNorm_terminal_of_terminal_ball (X.term i).S (X.term i).isSolution
    (a := -X.depth i) (b := 0) (K := K) (R := 1) (by linarith [X.depth_pos i]) hK
    one_pos hcarrier hregular p (hcomplete.closedEBall_isCompact p 1) (by
      intro t ht y _
      exact (hC t (hcarrier ht) y).trans hCK) m
  simpa only [one_mul] using hb

private theorem exists_prefix_curvDerivNorm_bound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (N m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, i < N → ∀ p : (X.term i).M,
      CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) p ≤ B := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨B, hB, hb⟩ := ih
    obtain ⟨C, _, hc⟩ := exists_source_curvDerivNorm_bound X N m
    refine ⟨max B C, hB.trans (le_max_left _ _), fun i hi p => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact (hb i hlt p).trans (le_max_left _ _)
    · subst i
      exact (hc p).trans (le_max_right _ _)

theorem exists_curvDerivNorm_le_on_scalar_sublevel {kappa : ℝ} :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ A : ℝ, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p : (X.term i).M,
              (X.term i).S.scalar 0 p ≤ A →
                CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) p ≤ B := by
  obtain ⟨epsStar, hepsStar, htail⟩ :=
    exists_eventually_curvDerivNorm_le_on_scalar_sublevel
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X A m
  obtain ⟨B, hB, hb⟩ := htail eps heps hle sigma hsigma Phi hPhi X A m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨C, _, hc⟩ := exists_prefix_curvDerivNorm_bound X N m
  refine ⟨max B C, hB.trans (le_max_left _ _), fun i p hp => ?_⟩
  by_cases hi : i < N
  · exact (hc i hi p).trans (le_max_right _ _)
  · exact (hN i (le_of_not_gt hi) p hp).trans (le_max_left _ _)

theorem exists_terminalDerivativeBounds_of_boundedAtDistance {kappa : ℝ} :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            BoundedAtDistance X → TerminalDerivativeBounds X := by
  obtain ⟨epsStar, hepsStar, hbound⟩ := exists_curvDerivNorm_le_on_scalar_sublevel
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hb rho hrho m
  obtain ⟨A, hA⟩ := hb rho hrho
  obtain ⟨B, _, hB⟩ := hbound eps heps hle sigma hsigma Phi hPhi X A m
  exact ⟨B, fun i p hp => hB i p (hA i p hp)⟩

theorem exists_curvDerivNorm_bound_on_terminal_ball {kappa : ℝ} :
    ∃ epsStar rho : ℝ, 0 < epsStar ∧ 0 < rho ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ m : ℕ,
            ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ y : (X.term i).M,
              DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y ≤ rho →
                CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m ((X.term i).S.metric 0) y ≤ B := by
  obtain ⟨e₁, he₁, hsublevel⟩ := exists_curvDerivNorm_le_on_scalar_sublevel
  obtain ⟨e₂, c, _, he₂, hc, _, hprop⟩ := canonical_neighborhood_local_propagation
  refine ⟨min e₁ e₂, c / Real.sqrt 2, lt_min he₁ he₂, by positivity, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X m
  obtain ⟨B, hB, hb⟩ := hsublevel eps heps (hle.trans (min_le_left _ _))
    sigma hsigma Phi hPhi X 8 m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hprop eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi X)
  obtain ⟨C, _, hC⟩ := exists_prefix_curvDerivNorm_bound X N m
  refine ⟨max B C, hB.trans (le_max_left _ _), fun i y hy => ?_⟩
  by_cases hi : i < N
  · exact (hC i hi y).trans (le_max_right _ _)
  have hL : 1 + |(X.term i).S.scalar 0 (X.term i).basepoint| = 2 := by
    have hbase : (X.term i).S.scalar 0 (X.term i).basepoint = 1 := X.base_one i
    rw [hbase]
    norm_num
  have hmem : (y, (0 : ℝ)) ∈ frozenBackwardCylinder (X.term i).S (X.term i).basepoint 0 c c
      (1 + |(X.term i).S.scalar 0 (X.term i).basepoint|) := by
    rw [hL]
    have : PreconnectedSpace (X.term i).M := (X.connected i).toPreconnectedSpace
    refine ⟨?_, ⟨by linarith, le_rfl⟩⟩
    exact (ENNReal.le_ofReal_iff_toReal_le
      (riemannianEDistOf_ne_top ((X.term i).S.metric 0) (X.term i).basepoint y)
      (by positivity)).mpr hy
  have hs := (hN i (le_of_not_gt hi) 0
    ⟨by linarith [X.depth_pos i], le_rfl⟩ (X.term i).basepoint).2 y 0 hmem
  have hscalar : (X.term i).S.scalar 0 y ≤ 8 := by
    have hh := hs.2.1
    rw [hL] at hh
    norm_num at hh ⊢
    exact hh
  exact (hb i y hscalar).trans (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem NormalizedSequence.eventually_hasInjRadiusAt_on_closed_ball_of_curvature_bound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {kappa' : ℝ} (hnc : X.TerminalSliceNoncollapsed kappa') {r R C : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hbound : ∀ᶠ i in atTop, ∀ y, DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < R →
      CurvatureOperator.Derivatives.curvDerivNorm 0 ((X.term i).S.metric 0) y ≤ C) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ᶠ i in atTop, ∀ y : (X.term i).M,
      riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint y ≤ ENNReal.ofReal r →
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt ((X.term i).atTime 0) y eta := by
  obtain ⟨iota, hiota, hinj⟩ := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hnc.1
  let a : ℝ := min ((C ^ 2 + 1)⁻¹) (R - r)
  have ha : 0 < a := lt_min (by positivity) (sub_pos.mpr hrR)
  have haC : a ≤ (C ^ 2 + 1)⁻¹ := min_le_left _ _
  have habuffer : a ≤ R - r := min_le_right _ _
  have haone : a ≤ 1 := haC.trans
    ((inv_le_one₀ (by positivity : 0 < C ^ 2 + 1)).mpr (by nlinarith))
  have hac : a * C ^ 2 ≤ 1 := by
    calc
      _ ≤ (C ^ 2 + 1)⁻¹ * (C ^ 2 + 1) :=
        mul_le_mul haC (by linarith) (sq_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hascaled : a ^ 4 * C ^ 2 ≤ 1 := by
    calc
      _ = a ^ 3 * (a * C ^ 2) := by ring
      _ ≤ 1 ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ ha.le haone 3) hac
        (by positivity) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨iota * a, mul_pos hiota ha, ?_⟩
  filter_upwards [hnc.2, hbound] with i hi hbi y hy
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hcurv : ∀ z ∈ riemannianBallOf ((X.term i).S.metric 0) y a,
      a ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) z 4
        (metricRm04At ((X.term i).S.metric 0) z) ≤ 1 := by
    intro z hz
    have hz' : DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint z < R := by
      have hd : riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint z <
          ENNReal.ofReal R := by
        calc
          _ ≤ riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint y +
              riemannianEDistOf ((X.term i).S.metric 0) y z :=
            riemannianEDistOf_triangle _ _ _ _
          _ < ENNReal.ofReal r + ENNReal.ofReal a :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hy hz
          _ = ENNReal.ofReal (r + a) := (ENNReal.ofReal_add hr ha.le).symm
          _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.toReal_lt_toReal hd.ne_top ENNReal.ofReal_ne_top).mpr hd |>.trans_eq
        (ENNReal.toReal_ofReal (hr.trans hrR.le))
    have hj := hbi z hz'
    have hsq : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) z 4
        (metricRm04At ((X.term i).S.metric 0) z) ≤ C ^ 2 := by
      apply Analysis.le_sq_of_sqrt_le (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg _ _ _ _)
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) z 4
        (metricRm04 ((X.term i).S.metric 0) z)) ≤ C at hj
      rwa [metricRm04_apply] at hj
    exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg ha.le 4)).trans hascaled
  let B : Noncollapsing.FlowMetricBall (X.term i).S ⟨0, hzero⟩ := ⟨y, a, ha⟩
  have hvol := (hi _ rfl B haone hcurv).2
  have hvol' : ENNReal.ofReal (kappa' * a ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term i).M ((X.term i).S.metric 0)
        (riemannianBallOf ((X.term i).S.metric 0) y a) := by
    rw [ENNReal.ofReal_mul hnc.1.le, ENNReal.ofReal_pow ha.le]
    exact hvol
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.hasInjRadiusAt_of_expMap_injOn ((X.term i).atTime 0) y (mul_pos hiota ha)
    (hinj _ _ ⟨X.complete i 0 hzero⟩ y a ha hcurv hvol')

theorem exists_terminal_bidirectional_pairwise_metric_approximation_within_radius
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ rho : ℝ, 0 < rho →
              (∀ r : ℝ, 0 < r → r < rho → CurvatureBoundedWithin X r) →
              ∃ f : ℕ → ℕ, StrictMono f ∧
                ∀ r : ℝ, 0 < r → r < rho → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.metric 0)
                          ((X.term (f l)).S.metric 0)) ∧
                      Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f l)).S.metric 0)
                          (X.term (f l)).basepoint r)
                        eta p Ψ.symm ((X.term (f l)).S.metric 0)
                          ((X.term (f k)).S.metric 0)) := by
  obtain ⟨epsSub, hepsSub, hsublevel⟩ := exists_curvDerivNorm_le_on_scalar_sublevel
  obtain ⟨epsNC, hepsNC, hnc⟩ := exists_terminalSliceNoncollapsed.{u} hkappa
  refine ⟨min epsSub epsNC, lt_min hepsSub hepsNC, ?_⟩
  intro eps heps hle' sigma hsigma Phi hPhi X rho hrho hinner
  have hle : eps ≤ epsSub := hle'.trans (min_le_left _ _)
  obtain ⟨kappa', -, hncX⟩ := hnc Phi hPhi
  have hncX := hncX eps heps (hle'.trans (min_le_right _ _)) sigma X
  have hb : ∀ r : ℝ, 0 < r → r < rho → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i y, DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint y < r →
        CurvatureOperator.Derivatives.curvDerivNorm m ((X.term i).S.metric 0) y ≤ C := by
    intro r hr hrho m
    obtain ⟨A, hA⟩ := hinner r hr hrho
    obtain ⟨C, hC, hc⟩ := hsublevel eps heps hle sigma hsigma Phi hPhi X A m
    exact ⟨C, hC, fun i y hy => hc i y (hA i y hy)⟩
  let Y := X.toFlowSequence.atTime 0
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SeqMetricComplete Y := by
    constructor
    intro i
    apply X.complete i 0
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
    Y hcomplete X.connected hrho
  · intro r hr hrrho m
    obtain ⟨C, hC, hc⟩ := hb ((r + rho) / 2) (by linarith) (by linarith) m
    refine ⟨C, hC, Filter.Eventually.of_forall fun i y hy => hc i y ?_⟩
    exact (ENNReal.toReal_le_of_le_ofReal hr.le hy).trans_lt (by linarith)
  · intro r hr hrrho
    obtain ⟨C, _, hc⟩ := hb ((r + rho) / 2) (by linarith) (by linarith) 0
    exact X.eventually_hasInjRadiusAt_on_closed_ball_of_curvature_bound
      hncX hr.le (by linarith) (Eventually.of_forall hc)

theorem exists_terminal_pairwise_metric_approximation_within_radius
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ rho : ℝ, 0 < rho →
              (∀ r : ℝ, 0 < r → r < rho → CurvatureBoundedWithin X r) →
              ∃ f : ℕ → ℕ, StrictMono f ∧
                ∀ r : ℝ, 0 < r → r < rho → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.metric 0)
                          ((X.term (f l)).S.metric 0)) := by
  obtain ⟨epsStar, hepsStar, hcompare⟩ :=
    exists_terminal_bidirectional_pairwise_metric_approximation_within_radius hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X rho hrho hinner
  obtain ⟨f, hf, hpair⟩ := hcompare eps heps hle sigma hsigma Phi hPhi X rho hrho hinner
  refine ⟨f, hf, ?_⟩
  intro r hr hrrho eta heta heta1 p
  obtain ⟨N, hN⟩ := hpair r hr hrrho eta heta heta1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

theorem exists_terminal_pairwise_metric_approximation_of_not_boundedAtDistance
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → ∃ f : ℕ → ℕ, ∃ hf : StrictMono f,
              ∃ F : FiniteControlledRadius (X.reindex f hf),
                ∀ r : ℝ, 0 < r → r < F.radius → ∀ eta : ℝ, 0 < eta → eta < 1 → ∀ p : ℕ,
                  ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
                    ∃ Ψ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term (f k)).M (X.term (f l)).M ∞,
                      Ψ (X.term (f k)).basepoint = (X.term (f l)).basepoint ∧
                      Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
                        (riemannianClosedBallOf ((X.term (f k)).S.metric 0)
                          (X.term (f k)).basepoint r)
                        eta p Ψ ((X.term (f k)).S.metric 0)
                          ((X.term (f l)).S.metric 0)) := by
  obtain ⟨e₁, he₁, hpairs⟩ := exists_terminal_pairwise_metric_approximation_within_radius hkappa
  obtain ⟨e₂, r₀, he₂, hr₀, hsmall⟩ := exists_curvDerivNorm_bound_on_terminal_ball
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hnot
  obtain ⟨C, _, hc⟩ := hsmall eps heps (hle.trans (min_le_right _ _))
    sigma hsigma Phi hPhi X 0
  have hbounded : CurvatureBoundedWithin X r₀ := by
    refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * C, fun i y hy => ?_⟩
    have hj := hc i y hy.le
    change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S ((X.term i).S.metric 0) y 4
      (metricRm04 ((X.term i).S.metric 0) y)) ≤ C at hj
    rw [metricRm04_apply] at hj
    exact (le_abs_self _).trans ((scalar_abs_le_rm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric 0) y).trans
        (mul_le_mul_of_nonneg_left hj (by positivity)))
  obtain ⟨f, hf, ⟨F⟩⟩ := exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    (subsequenceCurvatureEscape_of_positiveDistanceCurvatureEscape X
      (positiveDistanceCurvatureEscape_of_curvatureBoundedWithin X hnot hr₀ hbounded))
  obtain ⟨g, hg, hp⟩ := hpairs eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi
    (X.reindex f hf) F.radius F.radius_pos F.inner_bound
  let F' : FiniteControlledRadius (X.reindex (f ∘ g) (hf.comp hg)) :=
    { radius := F.radius
      radius_pos := F.radius_pos
      inner_bound := fun r hr hrrho => by
        obtain ⟨A, hA⟩ := F.inner_bound r hr hrrho
        exact ⟨A, fun i y hy => hA (g i) y hy⟩
      points := fun i => F.points (g i)
      distance_limit := F.distance_limit.comp hg.tendsto_atTop
      curvature_limit := F.curvature_limit.comp hg.tendsto_atTop }
  exact ⟨f ∘ g, hf.comp hg, F', hp⟩

theorem exists_terminal_pointed_convergence_of_not_boundedAtDistance
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ¬ BoundedAtDistance X → ∃ f : ℕ → ℕ, ∃ hf : StrictMono f,
              ∃ F : FiniteControlledRadius (X.reindex f hf), ∃ r : ℕ → ℝ,
                (∀ k, 0 < r k ∧ r k < F.radius) ∧ Tendsto r atTop (nhds F.radius) ∧
                ∃ L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel),
                ∃ maps : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
                  ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (X.toFlowSequence.atTime 0) L f maps,
                  (∀ k, C.metrics.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData maps k) ∧
                  (∀ k, maps.target k = riemannianBallOf ((X.term (f k)).S.metric 0)
                    (X.term (f k)).basepoint (r k)) ∧
                  (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
                    ∀ x ∈ maps.source k, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
                      (1 - eta) * L.metric.inner x v v ≤
                        ((X.term (f k)).S.metric 0).inner (maps.partialDiffeomorph k x)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph k) x v)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph k) x v) ∧
                      ((X.term (f k)).S.metric 0).inner (maps.partialDiffeomorph k x)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph k) x v)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph k) x v) ≤
                        (1 + eta) * L.metric.inner x v v) ∧
                  (∀ R : ℝ, 0 ≤ R → R < F.radius →
                    IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
                  metricScalarAt L.metric L.basepoint = 1 ∧
                  ∀ (x : L.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                    0 ≤ metricRm04StandardAt L.metric x v w w v := by
  obtain ⟨epsStar, hepsStar, hpairs⟩ :=
    exists_terminal_pairwise_metric_approximation_of_not_boundedAtDistance hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X hnot
  obtain ⟨f, hf, F, hp⟩ := hpairs eps heps hle sigma hsigma Phi hPhi X hnot
  let Y := (X.toFlowSequence.atTime 0).subseq f
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SeqMetricComplete Y := by
    constructor
    intro k
    apply X.complete (f k) 0
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f k)], le_rfl⟩
  let P : ∀ k, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn (Y.obj k) := fun k =>
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.properMetricOn (Y.obj k) (hcomplete.complete k) (X.connected (f k))
  obtain ⟨g, hg, r, hr, hrT, L, maps, C, hcanonical, htargets, hmetrics⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.exists_pointed_convergence_within_radius (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P F.radius_pos (by
      intro r hr hrrho eta heta heta1 p
      obtain ⟨N, hN⟩ := hp r hr hrrho eta heta heta1 p
      refine ⟨N, fun k l hk hl => ?_⟩
      let : MetricSpace (X.term (f k)).M := (P k).ms
      let : MetricSpace (X.term (f l)).M := (P l).ms
      let : MetricSpace (Y.obj k).M := (P k).ms
      let : MetricSpace (Y.obj l).M := (P l).ms
      obtain ⟨Ψ, hbase, ⟨D⟩⟩ := hN k l hk hl
      refine ⟨Ψ, hbase, ⟨D.mono ?_ le_rfl heta1⟩⟩
      intro y hy
      change riemannianEDistOf ((Y.obj k).metric) (Y.obj k).basepoint y ≤ ENNReal.ofReal r
      have hreal : riemannianEDistOf (Y.obj k).metric (Y.obj k).basepoint y =
          ENNReal.ofReal (dist (Y.obj k).basepoint y) := (P k).realizes _ _
      rw [hreal]
      apply ENNReal.ofReal_le_ofReal
      change dist y (Y.obj k).basepoint ≤ r at hy
      exact (dist_comm (Y.obj k).basepoint y).le.trans hy)
  let F' : FiniteControlledRadius (X.reindex (f ∘ g) (hf.comp hg)) :=
    { radius := F.radius
      radius_pos := F.radius_pos
      inner_bound := fun r hr hrrho => by
        obtain ⟨A, hA⟩ := F.inner_bound r hr hrrho
        exact ⟨A, fun i y hy => hA (g i) y hy⟩
      points := fun i => F.points (g i)
      distance_limit := F.distance_limit.comp hg.tendsto_atTop
      curvature_limit := F.curvature_limit.comp hg.tendsto_atTop }
  refine ⟨f ∘ g, hf.comp hg, F', r, hr, hrT, L, maps.ofSeqSubseq f, C.ofSeqSubseq f, ?_, ?_, hmetrics, ?_, ?_, ?_⟩
  · intro k
    change (C.metrics.domain k).ofSeqSubseq f k = _
    rw [hcanonical k]
    rfl
  · intro k
    let : MetricSpace (Y.obj (g k)).M := (P (g k)).ms
    change maps.target k = riemannianBallOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint (r k)
    rw [htargets k]
    ext y
    change dist y (Y.obj (g k)).basepoint < r k ↔
      riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y < ENNReal.ofReal (r k)
    have hreal : riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y =
        ENNReal.ofReal (dist (Y.obj (g k)).basepoint y) := (P (g k)).realizes _ _
    rw [hreal, ENNReal.ofReal_lt_ofReal_iff (hr k).1, dist_comm]
  · intro R hR hRrho
    apply maps.isCompact_closed_ball_of_target_coverage (fun k => P (g k))
      (rho := F.radius) ?_ ?_ hR hRrho
    · intro S hS hSrho
      filter_upwards [hrT.eventually_const_lt hSrho] with k hk
      let : MetricSpace (Y.obj (g k)).M := (P (g k)).ms
      rw [htargets k]
      intro y hy
      have hreal : riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y =
          ENNReal.ofReal (dist (Y.obj (g k)).basepoint y) := (P (g k)).realizes _ _
      change riemannianEDistOf (Y.obj (g k)).metric (Y.obj (g k)).basepoint y ≤
        ENNReal.ofReal S at hy
      rw [hreal, ENNReal.ofReal_le_ofReal_iff hS.le] at hy
      change dist y (Y.obj (g k)).basepoint < r k
      rw [dist_comm]
      exact hy.trans_lt hk
    · intro eta heta
      obtain ⟨N, hN⟩ := hmetrics eta heta
      filter_upwards [eventually_ge_atTop N] with k hk
      exact fun x hx v => (hN k hk x hx v).2
  · apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains C.metrics hcanonical
    intro k
    exact X.base_one (f (g k))
  · apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.sectional_nonnegative_of_pointed_admissible_pinching C.metrics hcanonical hPhi
      (fun i => X.scale (f i)) (fun i => X.scale_pos (f i))
      ((X.scale_tendsto.comp hf.tendsto_atTop).comp hg.tendsto_atTop)
    intro i y
    apply X.pinching (f i) 0 ?_ y
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f i)], le_rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
