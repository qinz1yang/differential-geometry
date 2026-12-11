module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SeedNormalizedSequence
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Analysis.Calculus.Inequalities
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private local instance seedInjMeasurableE : MeasurableSpace E := borel E
private local instance seedInjBorelE : BorelSpace E := ⟨rfl⟩

section OneFlow

variable {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance seedInjTopology : TopologicalSpace F.M := F.topology
local instance seedInjCharted : ChartedSpace H F.M := F.charted
local instance seedInjSmooth : IsManifold I ∞ F.M := F.smooth
local instance seedInjC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance seedInjT2 : T2Space F.M := F.t2
local instance seedInjSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance seedInjTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

private theorem seed_terminal_smallBall_volume (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3) (C rho : ℝ)
    (hunit : ∀ z : F.M,
      riemannianEDistOf (I := I) (F.S.metric 0) F.basepoint z <
        ENNReal.ofReal 1 → F.S.scalar 0 z ≤ C)
    (hrhoOne : rho ≤ 1) (hcontrol : rho ^ 4 * (3 * C ^ 2) ≤ 1)
    (s : ℝ) (hs : 0 < s) (hsrho : s ≤ rho) :
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ 3 ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
        (riemannianBallOf (I := I) (F.S.metric 0) F.basepoint s) := by
  have hzero : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  let B := PointedFlowData.baseFlowBall (I := I) F hzero s hs
  have hcurvature : B.IsSpatiallyRmControlled := by
    intro z hz
    change riemannianEDistOf (I := I) (F.S.metric 0) F.basepoint z <
      ENNReal.ofReal s at hz
    have hzUnit := hz.trans_le (ENNReal.ofReal_le_ofReal (hsrho.trans hrhoOne))
    have hRm := KLim.rmNormSq_le_of_terminal_scalar_le F hK hdim le_rfl z
      (hunit z hzUnit)
    change s ^ 4 * F.rmNormSq (I := I) 0 z ≤ 1
    calc
      _ ≤ s ^ 4 * (3 * C ^ 2) :=
        mul_le_mul_of_nonneg_left hRm (pow_nonneg hs.le 4)
      _ ≤ rho ^ 4 * (3 * C ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsrho 4)
          (mul_nonneg (by norm_num) (sq_nonneg C))
      _ ≤ 1 := hcontrol
  have hvolume := (hK.noncollapsed ⟨0, hzero⟩ B hcurvature).2
  change ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
      (riemannianBallOf (I := I) (F.S.metric 0) F.basepoint s) at hvolume
  simpa only [hdim] using hvolume

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem seed_terminal_hasInjRadiusAt (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3) (C : ℝ) (hC : 0 < C)
    (hunit : ∀ z : F.M,
      riemannianEDistOf (I := I) (F.S.metric 0) F.basepoint z <
        ENNReal.ofReal 1 → F.S.scalar 0 z ≤ C)
    (rho R : ℝ) (hrhoOne : rho ≤ 1) (hcontrol : rho ^ 4 * (3 * C ^ 2) ≤ 1)
    (hR : 0 < R) (hRrho : R ≤ rho)
    (hRpi : R ≤ Real.pi / Real.sqrt (2 * C + 1))
    (herror : ∀ a : ℝ, 0 ≤ a → a ≤ R →
      gronwallBound 0
        (max (Real.sqrt (Module.finrank ℝ E : ℝ) * (2 * C + 1) * a ^ 2) 1)
        (Real.sqrt (Module.finrank ℝ E : ℝ) * (2 * C + 1) * a ^ 2) 1 ≤ 1 / 4) :
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (F.atTime (I := I) 0) F.basepoint
      (selectedCGTInjRadius E kappa R) := by
  have hη : 0 < selectedCGTInjRadius E kappa R :=
    selectedCGTInjRadius_pos (E := E) hK.kappa_pos hR
  refine ⟨hη, ?_⟩
  intro hcomplete
  let Y := F.atTime (I := I) 0
  let _ : TopologicalSpace Y.M := Y.topology
  let _ : ChartedSpace H Y.M := Y.charted
  let _ : IsManifold I ∞ Y.M := Y.smooth
  let _ : IsManifold I 1 Y.M :=
    IsManifold.of_le (I := I) (M := Y.M) (n := ∞) (by decide)
  let _ : T2Space Y.M := Y.t2
  let _ : SigmaCompactSpace Y.M := Y.sigmaCompact
  let _ : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let _ : RiemannianBundle (fun y : Y.M => TangentSpace I y) := Y.riemBundle (I := I)
  let _ : (y : Y.M) → InnerProductSpace ℝ (TangentSpace I y) := Y.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let _ : EMetricSpace Y.M := Y.emetricSpace (I := I)
  have : IsRiemannianManifold I Y.M := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace Y.M := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let _ : ConnectedSpace Y.M := hK.connected
  let hEnorm : IsMetricNorm (I := I) Y.metric := by
    intro y v
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) Y.metric y v
  let g : SmoothRiemannianMetric I F.M := F.S.metric 0
  have hRm : ∀ y : Y.M,
      riemannianEDist I Y.basepoint y < ENNReal.ofReal rho →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) Y.metric y 4
        (metricRm04At (I := I) Y.metric y)) ≤ 2 * C + 1 := by
    intro y hy
    have hyOf : @riemannianEDistOf E _ _ H _ I Y.M Y.topology Y.charted Y.smooth
        Y.metric Y.basepoint y < ENNReal.ofReal rho := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) Y.metric hEnorm]
      exact hy
    change F.M at y
    change riemannianEDistOf (I := I) g F.basepoint y < ENNReal.ofReal rho at hyOf
    have hyUnit := hyOf.trans_le (ENNReal.ofReal_le_ofReal hrhoOne)
    have hsq := KLim.rmNormSq_le_of_terminal_scalar_le F hK hdim le_rfl y
      (hunit y hyUnit)
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
      (metricRm04 (I := I) g y) ≤ 3 * C ^ 2 at hsq
    rw [metricRm04_apply] at hsq
    change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 4
      (metricRm04At (I := I) g y)) ≤ 2 * C + 1
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, hsq.trans (by nlinarith [sq_nonneg C])⟩
  have hzero : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hRic : RicciBoundedBelow (I := I) Y.metric
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) := by
    intro y v
    change F.M at y
    change TangentSpace I y at v
    have hcone : metricAlgebraicCurvatureTensorAt (I := I) g y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) g y).mpr
      intro m c a b
      have hraw := hK.nonnegativeCurvatureOperator 0 hzero y m c a b
      change 0 ≤ ∑ j, ∑ l, c j * c l *
        (metricRm04 (I := I) g y) (vec4 (a j) (b j) (b l) (a l)) at hraw
      simpa only [metricRm04StandardAt_apply, metricRm04_apply] using hraw
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) g y hcone v
    change (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) *
      g.inner y v v ≤ ricciTensor (I := I) g y v v
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul,
      metricRicciAt_apply_eq_ricciTensor] using h
  have hs : 0 < R / 8 := by positivity
  have hsrho : R / 8 ≤ rho := by linarith
  have hvolOf := seed_terminal_smallBall_volume F hK hdim C rho hunit
    hrhoOne hcontrol (R / 8) hs hsrho
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := Y.M) Y.metric
        {y : Y.M | riemannianEDist I Y.basepoint y < ENNReal.ofReal (R / 8)} := by
    change ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ 3 ≤
      riemannianVolumeMeasure (I := I) (M := Y.M) Y.metric
        {y : Y.M | riemannianEDistOf (I := I) Y.metric Y.basepoint y <
          ENNReal.ofReal (R / 8)} at hvolOf
    simpa only [hdim, riemannianEDistOf_eq_riemannianEDist (I := I) Y.metric hEnorm]
      using hvolOf
  have hcgt := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.intrInj_ge_vol_of_ball (I := I) Y.metric hEnorm Y.basepoint
    (K := 2 * C + 1) (ρ := rho) (R := R) (by linarith) hR hRrho hRpi hRm herror
    (r₀ := R / 8) (s := R / 8) hs hs (by linarith) (by linarith)
    (q := 0) (by norm_num) hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  rw [hhalf, hadd] at hcgt
  have hinj := (selectedCGTInjRadius_le_quotient (E := E) hK.kappa_pos.le hR).trans hcgt
  convert hinj using 1
  rfl

end OneFlow

section Sequence

variable [I.Boundaryless] (X : PointedFlowSeq.{u, uE, uH} (I := I)) {kappa : ℝ}

def klimThreeBaseInjBoundOfUnitScalarBound [NeZero (Module.finrank ℝ E)]
    (hK : ∀ i, KLim kappa (X.term i)) (hdim : Module.finrank ℝ E = 3)
    (C : ℝ) (hC : 0 < C)
    (hunit : ∀ i,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      let _ : ChartedSpace H (X.term i).M := (X.term i).charted
      let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
      ∀ z : (X.term i).M,
        riemannianEDistOf (I := I) ((X.term i).S.metric 0)
          (X.term i).basepoint z < ENNReal.ofReal 1 → (X.term i).S.scalar 0 z ≤ C) :
    FlowScaleInjectivityBound (I := I) X := by
  classical
  let rho : ℝ := 1 / (4 * (C + 1))
  have hrho : 0 < rho := (DifferentialGeometry.Analysis.Calculus.seed_control_radius C hC).1
  have hrhoOne : rho ≤ 1 := (DifferentialGeometry.Analysis.Calculus.seed_control_radius C hC).2.1
  have hcontrol : rho ^ 4 * (3 * C ^ 2) ≤ 1 := (DifferentialGeometry.Analysis.Calculus.seed_control_radius C hC).2.2
  let hscale := Geometry.Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale (Module.finrank ℝ E)
    (R := rho) (K := 2 * C + 1) hrho (by linarith)
  let rJ : ℝ := hscale.choose
  have hrJ : 0 < rJ := hscale.choose_spec.1
  have hrJrho : rJ ≤ rho := hscale.choose_spec.2.1
  have herror := hscale.choose_spec.2.2
  let R : ℝ := min rJ (Real.pi / Real.sqrt (2 * C + 1))
  have hR : 0 < R := lt_min hrJ (div_pos Real.pi_pos (by positivity))
  have hRj : R ≤ rJ := min_le_left _ _
  refine
    { ρ := selectedCGTInjRadius E kappa R
      pos := selectedCGTInjRadius_pos (E := E) (hK 0).kappa_pos hR
      bound := ?_ }
  intro i
  exact seed_terminal_hasInjRadiusAt (X.term i) (hK i) hdim C hC (hunit i)
    rho R hrhoOne hcontrol hR (hRj.trans hrJrho) (min_le_right _ _)
    (fun a ha haR => herror a ha (haR.trans hRj))

def seedFlowBaseInjBound [NeZero (Module.finrank ℝ E)]
    (hK : ∀ i, KLim kappa (X.term i)) (hdim : Module.finrank ℝ E = 3)
    (hvolume : ∀ i, seedTerminalUnitVolume (X.term i) = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 / 2) :
    FlowScaleInjectivityBound (I := I) X := by
  classical
  let hconstants := exists_seed_local_curvature_constants (I := I) hdim kappa
  let C : ℝ → ℝ := hconstants.choose
  have hC : ∀ A, 0 < C A := hconstants.choose_spec.1
  have hbound := hconstants.choose_spec.2
  apply klimThreeBaseInjBoundOfUnitScalarBound X hK hdim (C 1) (hC 1)
  intro i
  dsimp only
  intro z hz
  exact (hbound X.D (X.term i) (hK i) (hvolume i) 1 z hz.le 0 le_rfl).1.2

theorem exists_seedFlow_ancient_limit
    (hD : X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hK : ∀ i, KLim kappa (X.term i)) (hdim : Module.finrank ℝ E = 3)
    (hvolume : ∀ i, seedTerminalUnitVolume (X.term i) = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 / 2) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C, _hC, hbound⟩ := exists_seed_local_curvature_constants (I := I) hdim kappa
  have hcomplete : FlowMetricComplete (I := I) X := ⟨fun i t ht => (hK i).complete t ht⟩
  have hlocalInput : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
            (X.term i).basepoint z ≤ ENNReal.ofReal A →
              (X.term i).rmNormSq (I := I) t z ≤ K := by
    intro A _hA T _hT
    refine ⟨3 * (C A) ^ 2, mul_nonneg (by norm_num) (sq_nonneg _),
      Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z hz
    exact (hbound X.D (X.term i) (hK i) (hvolume i) A z hz t ht.2).2
  have hlowerInput : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (X.term i).M, ∀ v : TangentSpace I z,
          c * ((X.term i).S.metric 0).inner z v v ≤
            ((X.term i).S.metric t).inner z v v := by
    intro T _hT
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z v
    simpa only [one_mul] using (hK i).metric_inner_le ht.2 le_rfl z v
  exact exists_local_ancient_flow_compactness X hD hcomplete
    (fun i => (hK i).connected) (seedFlowBaseInjBound X hK hdim hvolume)
    hlocalInput hlowerInput

end Sequence

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
