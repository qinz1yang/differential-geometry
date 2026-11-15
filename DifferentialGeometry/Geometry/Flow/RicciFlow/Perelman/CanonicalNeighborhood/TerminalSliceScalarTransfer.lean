module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Comparison.NormBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBoundReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciRiemannNorm
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Metric.Convergence.ScalarTransfer

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem ricci_quadratic_form_bound_of_slice_rm_bound
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
    [T2Space N]
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := N) D) {t C : ℝ}
    (hC : ∀ x : N, FlowMetricBall.rmNormSq S t x ≤ C) :
    ∀ (y : N) (v : TangentSpace Topology.Manifold.ThreeSpaceModel y),
      |ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y v v| ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C *
          (S.base.metric t).inner y v v := by
  intro y v
  have hN : Tensor0SBundle.normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y 4
      (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y) ≤ C := by
    simpa only [FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply] using hC y
  have hbase := abs_ricciTensor_apply_le_finrank_mul_norm
    (I := Topology.Manifold.ThreeSpaceModel) (M := N) (g := S.base.metric t) y v
  have hsqrt : Real.sqrt (Tensor0SBundle.normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y 4
      (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y)) ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt hN
  by_cases hn : Module.finrank ℝ ThreeSpace = 0
  · simpa [hn] using hbase
  · have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ ThreeSpace : ℝ) := Nat.cast_nonneg _
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ ThreeSpace : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hn2 : (Module.finrank ℝ ThreeSpace : ℝ) ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((Module.finrank ℝ ThreeSpace : ℝ) - 1)]
    have hcoef : (Module.finrank ℝ ThreeSpace : ℝ) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y 4
          (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y)) ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C := by
      calc
        (Module.finrank ℝ ThreeSpace : ℝ) *
            Real.sqrt (Tensor0SBundle.normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y 4
              (metricRm04At (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) y))
            ≤ (Module.finrank ℝ ThreeSpace : ℝ) * Real.sqrt C :=
          mul_le_mul_of_nonneg_left hsqrt hn0
        _ ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C :=
          mul_le_mul_of_nonneg_right hn2 (Real.sqrt_nonneg _)
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef
      (DifferentialGeometry.metric_inner_self_nonneg (S.base.metric t) y v))

theorem terminal_slice_scalar_transfer {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalSliceScalarTransfer.{u} kappa sigma Phi := by
  refine ⟨1, one_pos, ?_⟩
  intro eps heps hle
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro X L J B s hs K hK
  have hIcc : Set.Icc s s ⊆ J.carrier := by
    simpa only [Set.Icc_self, Set.singleton_subset_iff] using hs
  have hrs : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) :=
    ⟨MetricComplete.complete { L.space with metric := B.solution.base.metric s }
      (B.complete s hs)⟩
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl hIcc
  have hC' : ∀ x : L.space.M,
      FlowMetricBall.rmNormSq B.solution s x ≤ max C 0 := fun x =>
    (hC s (Set.left_mem_Icc.mpr le_rfl) x).trans (le_max_left _ _)
  set Kb : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt (max C 0) with hKbdef
  have hKb : ∀ (y : L.space.M) (v : TangentSpace Topology.Manifold.ThreeSpaceModel y),
      |ricciTensor (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) y v v| ≤
        Kb * (B.solution.base.metric s).inner y v v := by
    intro y v
    rw [hKbdef]
    exact ricci_quadratic_form_bound_of_slice_rm_bound B.solution hC' y v
  set nR : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) with hnR
  have hnR0 : 0 ≤ nR := Nat.cast_nonneg _
  set delta : ℝ := min 1 (min (1 / (2 * (nR + 1)))
    (1 / (4 * (nR ^ 2 * (864 + 2 * Kb) + 1)))) with hdeltadef
  have hdelta_pos : 0 < delta := by
    rw [hdeltadef]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hdelta_le_one : delta ≤ 1 := by rw [hdeltadef]; exact min_le_left _ _
  have hsmall : nR * delta ≤ 1 / 2 := by
    have h1 : delta ≤ 1 / (2 * (nR + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (0 : ℝ) < 2 * (nR + 1) := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    nlinarith only [hm, hdelta_pos.le]
  have hnum : nR ^ 2 * (864 + 2 * Kb) * delta ≤ 1 / 4 := by
    have h1 : delta ≤ 1 / (4 * (nR ^ 2 * (864 + 2 * Kb) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (0 : ℝ) < 4 * (nR ^ 2 * (864 + 2 * Kb) + 1) := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    have hpos : 0 ≤ nR ^ 2 * (864 + 2 * Kb) := by positivity
    nlinarith only [hm, hdelta_pos.le]
  set eps' : ℝ := min 1 (min delta (delta / (8 * nR + 8))) with heps'def
  have heps'_pos : 0 < eps' := by
    rw [heps'def]
    exact lt_min one_pos (lt_min hdelta_pos (by positivity))
  have heps'_le_delta : eps' ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have hdelta_le_half : delta ≤ 1 / 2 := by
    have h1 : delta ≤ 1 / (2 * (nR + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (1 : ℝ) / (2 * (nR + 1)) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left <;> linarith only [hnR0]
    exact h1.trans h2
  have heps'_le_half : eps' ≤ 1 / 2 := heps'_le_delta.trans hdelta_le_half
  have heps'_lambda : 4 * nR * (witnessLambda eps' - 1) ≤ delta := by
    have hlam := witnessLambda_sub_one_le heps'_pos.le heps'_le_half
    have h1 : eps' ≤ delta / (8 * nR + 8) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (0 : ℝ) < 8 * nR + 8 := by positivity
    have hm := (le_div_iff₀ h2).mp h1
    nlinarith only [hlam, hm, hnR0, heps'_pos.le]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (ι := ↥K)
    (fun p : ↥K => riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) (p : L.space.M) 1)
    (fun p => Geometry.Metric.isOpen_riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) (p : L.space.M) 1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) x x < ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr one_pos⟩)
  have hev : ∀ᶠ i in Filter.atTop, ∀ p ∈ t,
      riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) (p : L.space.M) 1 ⊆
          (L.maps.partialDiffeomorph (B.subseq i)).source ∧
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun t => B.solution.base.metric t)
          (fun t => (X.term (L.subseq (B.subseq i))).S.base.metric t)
          (L.maps.partialDiffeomorph (B.subseq i))
          (riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) (p : L.space.M) 1)
          (Set.Icc s s) 2 eps') := by
    rw [Filter.eventually_all_finset]
    intro p _
    have hball : IsCompact (riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s)
        (p : L.space.M) 1) :=
      RiemannianMetricComplete.closedEBall_isCompact hrs (p : L.space.M) 1
    filter_upwards [B.convergence (riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel)
      (B.solution.base.metric s) (p : L.space.M) 1) hball s s le_rfl hIcc 2 eps'
      heps'_pos] with i hi
    exact ⟨hi.2.1, hi.2.2⟩
  filter_upwards [hev] with i hi
  intro y hy
  obtain ⟨p, hp, hyp⟩ := by
    simpa only [Set.mem_iUnion] using ht hy
  obtain ⟨hp_mem, hne⟩ := hi p hp
  have hyc : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s)
      (p : L.space.M) 1 := by
    change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) (B.solution.base.metric s) (p : L.space.M) y ≤
      ENNReal.ofReal 1
    exact le_of_lt hyp
  have hsrc : y ∈ (L.maps.partialDiffeomorph (B.subseq i)).source := hp_mem hyc
  obtain ⟨Cm⟩ := hne
  have hb := Geometry.Metric.metricComparisonOn_scalar_sub_le_of_ball hrs (p := (p : L.space.M))
    (R := 1) one_pos (eps := eps') (heps0 := heps'_pos.le)
    (heps1 := by linarith only [heps'_le_half])
    (horder := by norm_num) (order := 2) Cm (Set.left_mem_Icc.mpr le_rfl)
    (hdelta0 := hdelta_pos.le) (hdelta1 := hdelta_le_one) (hsmall := hsmall)
    (hepsd := heps'_le_delta) (hlambda := heps'_lambda)
    (hKb := fun y' _ v => hKb y' v) y hsrc hyc
  rw [abs_sub_comm]
  exact hb.trans hnum

theorem uniform_moving_slice_propagation_of_recenteredSourceBound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsrc : RecenteredSourceBound.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            Geometry.Metric.metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C :=
  uniform_moving_slice_propagation_of_recenteredSourceBound_and_scalarTransfer hsrc
    terminal_slice_scalar_transfer

theorem uniform_moving_slice_propagation_of_canonical_beyondRadius
    {kappa sigma c : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (hc : 0 < c)
    (hlocal : TerminalLocalPropagationBound.{u} kappa c)
    (hfar : RecenteredScalarBoundBeyondRadius.{u} kappa sigma Phi 1) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            Geometry.Metric.metricDistance (B.solution.base.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C :=
  uniform_moving_slice_propagation_of_canonical_beyondRadius_and_scalarTransfer
    hsigma hPhi hc hlocal hfar terminal_slice_scalar_transfer

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
