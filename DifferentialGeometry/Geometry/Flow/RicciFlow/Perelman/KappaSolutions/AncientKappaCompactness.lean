module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

@[expose] public section

section AncientKappaSourceCapture

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem metricSourceCapture_of_convergesOn
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) ((ancientFlowSequence X).atTime 0)
      (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) f)
    (hcomplete : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) (L.S.base.metric 0))
    (hconv : ConvergesOn F L.S) :
    MetricSourceCapture F := by
  intro r hr
  set R : ℝ := 2 * r + 1 with hRdef
  have hR : 0 < R := add_pos (mul_pos two_pos hr) zero_lt_one
  have hK : IsCompact (riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (L.S.base.metric 0) L.basepoint R) :=
    RiemannianMetricComplete.closedEBall_isCompact (I := Topology.Manifold.ThreeSpaceModel) hcomplete L.basepoint R
  have hIcc : Icc (0 : ℝ) 0 ⊆ ancientTimeInterval.carrier := by
    intro s hs
    rw [ancientTimeInterval_carrier]
    exact hs.2
  have hev := hconv _ hK 0 0 le_rfl hIcc 0 (1 / 2) (by norm_num)
  filter_upwards [hev] with i hi
  obtain ⟨-, hsrc, ⟨C⟩⟩ := hi
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlower : ∀ y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (L.S.base.metric 0) L.basepoint R,
      ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel y,
        (L.S.base.metric 0).inner y v v ≤
          Real.sqrt 2 ^ 2 * ((X (f i)).S.base.metric 0).inner (F.partialDiffeomorph i y)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph i) y v)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph i) y v) := by
    intro y hy v
    have hh := (C.equivalence 0 ⟨le_rfl, le_rfl⟩ y hy v).1
    rw [C.pullback_eq 0 y hy (fun _ => v)] at hh
    have hh' : (1 - 1 / 2) * (L.S.base.metric 0).inner y v v ≤
        ((X (f i)).S.base.metric 0).inner (F.partialDiffeomorph i y)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph i) y v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph i) y v) := hh
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hh']
  have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (L.S.base.metric 0)
    ((X (f i)).S.base.metric 0) (F.partialDiffeomorph i) L.basepoint hR hsqrt hK hsrc hlower
  have hbase : F.partialDiffeomorph i L.basepoint = (X (f i)).basepoint := F.basepoint_map i
  have hr' : r ≤ R / Real.sqrt 2 := by
    rw [le_div_iff₀ hsqrt, hRdef]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith only [mul_le_mul_of_nonneg_left h2 hr.le]
  change riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) ((X (f i)).S.base.metric 0) (X (f i)).basepoint r ⊆
    F.partialDiffeomorph i '' (F.partialDiffeomorph i).source
  intro y hy
  have hy' : y ∈ riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) ((X (f i)).S.base.metric 0)
      (F.partialDiffeomorph i L.basepoint) (R / Real.sqrt 2) := by
    rw [hbase]
    exact DifferentialGeometry.riemannianBallOf_mono _ _ hr' hy
  obtain ⟨z, hz, hzy⟩ := hcap hy'
  exact ⟨z, hsrc hz, hzy⟩

theorem exists_ancientKappa_fixed_kappa_compactness_captured {kappa : ℝ}
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (hX : ∀ i, IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa (X i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) (X i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) (f : ℕ → ℕ),
      StrictMono f ∧ IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa L ∧
        PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) L 1 ∧
        ∃ F : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) ((ancientFlowSequence X).atTime 0)
          (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) f, MetricSourceCapture F ∧ ConvergesOn F L.S := by
  refine ancientKappa_fixed_kappa_compactness_of_capture X hX hbase ?_
  intro L f F hL hconv
  have h0 : (0 : ℝ) ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  have hcomplete : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) (L.S.base.metric 0) :=
    ⟨MetricComplete.complete _ (hL.complete 0 h0)⟩
  exact metricSourceCapture_of_convergesOn X L F hcomplete hconv

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end AncientKappaSourceCapture

section UniformVolumeCollapse

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private local instance flowMeasurable
    (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) :
    MeasurableSpace F.M := borel F.M
private local instance flowBorel
    (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) :
    BorelSpace F.M := ⟨rfl⟩

private theorem ancientKappa_ricciBoundedBelow_zero
    (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (hF : IsAncientKappaSolution kappa F) :
    RicciBoundedBelow (I := Topology.Manifold.ThreeSpaceModel) (F.S.base.metric 0) 0 := by
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel ∞ F.M := F.smooth
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel 3 F.M := inferInstance
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel 2 F.M := inferInstance
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel 1 F.M := inferInstance
  intro z v
  rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
  apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
  apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
    (I := Topology.Manifold.ThreeSpaceModel) (F.S.base.metric 0) z).mpr
  intro n c u w
  simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
    hF.nonnegativeCurvatureOperator 0 (by simp) z n c u w

theorem exists_normalized_ancient_kappa_volume_collapse_radius
    (kappa epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        riemannianVolumeMeasure (I := Topology.Manifold.ThreeSpaceModel) (M := F.M) (F.S.base.metric 0)
            (riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) (F.S.base.metric 0) F.basepoint A) ≤
          ENNReal.ofReal epsilon * ENNReal.ofReal (A ^ 3) := by
  classical
  let _ : FiniteDimensional ℝ ThreeSpace := inferInstance
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  by_contra hfailure
  push Not at hfailure
  let a : ℕ → ℝ := fun i => (i : ℝ) + 1
  have ha (i : ℕ) : 1 ≤ a i := by
    dsimp only [a]
    exact le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) i)
  have hcounter : ∀ i : ℕ,
      ∃ F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution kappa F ∧ PointedFlowScalarAtBase F 1 ∧
        ENNReal.ofReal epsilon * ENNReal.ofReal ((a i) ^ 3) <
          riemannianVolumeMeasure (I := Topology.Manifold.ThreeSpaceModel) (M := F.M) (F.S.base.metric 0)
            (riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) (F.S.base.metric 0) F.basepoint (a i)) := by
    intro i
    exact hfailure (a i) (ha i)
  choose X hX hbase hvolume using hcounter
  have hexpand : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro i
    dsimp only [a]
    exact le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨L, phi, hphi, Phi, hL, _, _, hconv, _⟩ :=
    exists_ancientKappa_fixed_kappa_compactness X hX hbase
  obtain ⟨C, hcanonical⟩ := hconv 0 le_rfl
  have hsourceComplete : SeqMetricComplete (I := Topology.Manifold.ThreeSpaceModel) ((ancientPointedFlowSeq X).atTime 0) :=
    ⟨fun i => (hX i).complete 0 (by simp)⟩
  have hRic : ∀ i : ℕ, RicciBoundedBelow (I := Topology.Manifold.ThreeSpaceModel) ((X i).S.base.metric 0) 0 := by
    intro i z v
    exact ancientKappa_ricciBoundedBelow_zero kappa (X i) (hX i) z v
  have hsourceVolume : ∀ i : ℕ,
      ENNReal.ofReal epsilon * ENNReal.ofReal ((a i) ^ Module.finrank ℝ ThreeSpace) ≤
        riemannianVolumeMeasure (I := Topology.Manifold.ThreeSpaceModel) (M := (X i).M) ((X i).S.base.metric 0)
          (riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) ((X i).S.base.metric 0) (X i).basepoint (a i)) := by
    intro i
    simpa only [hdim] using (hvolume i).le
  obtain ⟨_, havr, hnoncompact⟩ := Geometry.Comparison.Volume.pointed_ball_volume_lower_of_expanding_radii
    C hcanonical (hL.complete 0 (by simp)) hsourceComplete
      (fun i => (hX i).connected) hRic hphi a hexpand
      (ENNReal.ofReal epsilon) hsourceVolume
  have heps0 : ENNReal.ofReal epsilon ≠ 0 := (ENNReal.ofReal_pos.mpr hepsilon).ne'
  have hzero := ancientKappaThree_terminal_avr_eq_zero L hL hdim
    (hnoncompact heps0) L.basepoint
  change ENNReal.ofReal epsilon / DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ ThreeSpace) ≤
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := Topology.Manifold.ThreeSpaceModel) (L.S.base.metric 0) L.basepoint at havr
  rw [hzero] at havr
  exact (ENNReal.div_pos heps0 (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _)).not_ge havr

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end UniformVolumeCollapse
