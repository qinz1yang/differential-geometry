module

public import DifferentialGeometry.Geometry.Riemannian.MinimizingCurve
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngleStability
public import DifferentialGeometry.Geometry.Comparison.Toponogov.PairedRayLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonDistanceConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedArmCapture
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

@[expose] public section

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N] [PreconnectedSpace N]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold Topology.Manifold.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.tendsto_composed_inverse_arm_distance_sub
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-B) 0) order eta))
    (a b : ∀ i, Topology.ThreeManifold.MinimizingArm ((S (phi i)).base.metric (t (phi i))) (x (phi i)))
    (ha : Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (a i).length) atTop atTop)
    (hb : Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (b i).length) atTop atTop)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed
      (F.partialDiffeomorph i) (W (phi i)).embedding
    let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
    Tendsto (fun i =>
      Geometry.Metric.metricDistance (L.S.base.metric 0)
        ((Psi i).symm ((a i).point (r / Real.sqrt (Q i))))
        ((Psi i).symm ((b i).point (s / Real.sqrt (Q i)))) -
      Geometry.Metric.metricDistance (rescaledMetric (S (phi i)) (t (phi i)) (Q i)
        (W (phi i)).scalar_pos 0)
        ((a i).point (r / Real.sqrt (Q i))) ((b i).point (s / Real.sqrt (Q i))))
      atTop (𝓝 0) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed
    (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  let A := max r s
  have hA : 0 ≤ A := hr.trans (le_max_left _ _)
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i)) (Q i) (W (phi i)).scalar_pos
  let y := fun i => (Psi i).symm ((a i).point (r / Real.sqrt (Q i)))
  let z := fun i => (Psi i).symm ((b i).point (s / Real.sqrt (Q i)))
  let K := riemannianClosedBallOf (L.S.base.metric 0) L.basepoint (4 * (A + 1))
  obtain ⟨hK, hcapture⟩ := WindowedModelWitness.eventually_composed_minimizingArm_prefix_capture hS W hdelta
    hreg L hcomplete hphi F hcmp A hA
  have hcaptured : ∀ᶠ i in atTop,
      y i ∈ K ∧ z i ∈ K ∧
        Psi i (y i) = (a i).point (r / Real.sqrt (Q i)) ∧
        Psi i (z i) = (b i).point (s / Real.sqrt (Q i)) := by
    filter_upwards [hcapture, ha.eventually_ge_atTop r, hb.eventually_ge_atTop s] with i hi hai hbi
    have hq : 0 < Real.sqrt (Q i) := Real.sqrt_pos.mpr (W (phi i)).scalar_pos
    have har : r / Real.sqrt (Q i) ∈ Icc 0 (a i).length :=
      ⟨div_nonneg hr hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hai)⟩
    have hbs : s / Real.sqrt (Q i) ∈ Icc 0 (b i).length :=
      ⟨div_nonneg hs hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hbi)⟩
    have hcar := hi.2.2 (a i) _ har (by
      change Real.sqrt (Q i) * (r / Real.sqrt (Q i)) ≤ A
      rw [mul_div_cancel₀ _ hq.ne']
      exact le_max_left _ _)
    have hcbs := hi.2.2 (b i) _ hbs (by
      change Real.sqrt (Q i) * (s / Real.sqrt (Q i)) ≤ A
      rw [mul_div_cancel₀ _ hq.ne']
      exact le_max_right _ _)
    exact ⟨(hcar.2.2 _ ⟨har.1, le_rfl⟩).2.1,
      (hcbs.2.2 _ ⟨hbs.1, le_rfl⟩).2.1,
      (hcar.2.2 _ ⟨har.1, le_rfl⟩).2.2.2,
      (hcbs.2.2 _ ⟨hbs.1, le_rfl⟩).2.2.2⟩
  have he := Geometry.Metric.Comparison.tendsto_metricDistance_sub_of_comparisons L.S.base.metric g Psi
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)
    (⟨MetricComplete.complete _ hcomplete⟩ : RiemannianMetricComplete (L.S.base.metric 0))
    (fun eps heps K' hK' => WindowedModelWitness.eventually_composed_comparison hS W hdelta hreg L hcomplete
      hphi F hcmp hK' zero_lt_one 0 heps) hK y z (hcaptured.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
  have he' := he.neg
  simp only [neg_zero] at he'
  apply he'.congr'
  filter_upwards [hcaptured] with i hi
  change -(Geometry.Metric.metricDistance (g i 0) (Psi i (y i)) (Psi i (z i)) -
    Geometry.Metric.metricDistance (L.S.base.metric 0) (y i) (z i)) = _
  rw [hi.2.2.1, hi.2.2.2, neg_sub]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold Topology.Manifold.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.exists_composed_original_arm_rays
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-B) 0) order eta))
    (arms : ∀ i, Fin 2 →
      Topology.ThreeManifold.MinimizingArm ((S (phi i)).base.metric (t (phi i))) (x (phi i)))
    (hlength : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms i j).length) atTop atTop)
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      theta ≤ comparisonAngle r r
        (Geometry.Metric.metricDistance (rescaledMetric (S (phi i)) (t (phi i))
          ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos 0)
          ((arms i 0).point (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))
          ((arms i 1).point (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))))))) :
    let Psi : ∀ i, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel L.M (M (phi i)) ∞ := fun i => Geometry.Metric.partialDiffeomorphTransMixed
      (F.partialDiffeomorph i) (W (phi i)).embedding
    let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
    ∃ rays : Fin 2 × ℝ≥0 → L.M,
      MapClusterPt rays atTop
        (fun i z => (Psi i).symm ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt (Q i)))) ∧
      (∀ j, rays (j, 0) = L.basepoint) ∧
      (∀ j s t, Geometry.Metric.metricDistance (L.S.base.metric 0) (rays (j, s)) (rays (j, t)) =
        |(s : ℝ) - t|) ∧
      ∀ r : ℝ≥0, 0 < r → theta / 2 ≤ comparisonAngle r r
        (Geometry.Metric.metricDistance (L.S.base.metric 0) (rays (0, r)) (rays (1, r))) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : Nonempty L.M := ⟨L.basepoint⟩
  let _ : ConnectedSpace L.M := ⟨inferInstance⟩
  let P := properMetricOn (L.atTime 0) hcomplete
    (inferInstanceAs (ConnectedSpace L.M))
  let m : MetricSpace L.M := P.ms.replaceTopology (ProperMetricOn.top_eq _ P).symm
  let _ : MetricSpace L.M := m
  have hm : m = P.ms := MetricSpace.replaceTopology_eq _ _
  let _ : ProperSpace L.M := by
    change @ProperSpace L.M m.toPseudoMetricSpace
    rw [hm]
    exact P.proper
  have hrealizes (y z : L.M) :
      riemannianEDistOf (L.S.base.metric 0) y z = ENNReal.ofReal (dist y z) := P.realizes y z
  have hdist (y z : L.M) : Geometry.Metric.metricDistance (L.S.base.metric 0) y z = dist y z := by
    exact (congrArg ENNReal.toReal (hrealizes y z)).trans
      (ENNReal.toReal_ofReal dist_nonneg)
  let Psi : ∀ i, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel L.M (M (phi i)) ∞ := fun i => Geometry.Metric.partialDiffeomorphTransMixed
    (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i)) (Q i) (W (phi i)).scalar_pos 0
  let f : ℕ → Fin 2 × ℝ≥0 → L.M := fun i z =>
    (Psi i).symm ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt (Q i)))
  have hq (i : ℕ) : 0 < Real.sqrt (Q i) := Real.sqrt_pos.mpr (W (phi i)).scalar_pos
  have hzero : ∀ i j, f i (j, 0) = L.basepoint := by
    intro i j
    have hbase : Psi i L.basepoint = x (phi i) := by
      change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      exact (W (phi i)).base_map
    have hp : L.basepoint ∈ (Psi i).source := by
      refine ⟨F.base_mem i, ?_⟩
      change F.map i L.basepoint ∈ (W (phi i)).embedding.source
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      apply (W (phi i)).buffered_ball
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    change (Psi i).symm ((arms i j).point ((0 : ℝ) / Real.sqrt (Q i))) = L.basepoint
    rw [zero_div, (arms i j).start, ← hbase]
    exact (Psi i).left_inv' hp
  have hpair (j : Fin 2) (r s : ℝ≥0) : ∀ᶠ i in atTop,
      Geometry.Metric.metricDistance (g i)
        ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
        ((arms i j).point ((s : ℝ) / Real.sqrt (Q i))) = |(r : ℝ) - s| := by
    filter_upwards [(hlength j).eventually_ge_atTop (r : ℝ),
      (hlength j).eventually_ge_atTop (s : ℝ)] with i hi hj
    have hr : (r : ℝ) / Real.sqrt (Q i) ∈ Icc 0 (arms i j).length :=
      ⟨div_nonneg r.coe_nonneg (hq i).le, (div_le_iff₀ (hq i)).mpr (by simpa only [mul_comm] using hi)⟩
    have hs : (s : ℝ) / Real.sqrt (Q i) ∈ Icc 0 (arms i j).length :=
      ⟨div_nonneg s.coe_nonneg (hq i).le, (div_le_iff₀ (hq i)).mpr (by simpa only [mul_comm] using hj)⟩
    change (riemannianEDistOf (rescaledMetric _ _ _ _ 0) _ _).toReal = _
    rw [edistOf_rescaledMetric_zero, Topology.ThreeManifold.MinimizingArm.edistOf_eq (arms i j) hr hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq i).le, ENNReal.toReal_ofReal (abs_nonneg _),
      ← sub_div, abs_div, abs_of_pos (hq i), mul_div_cancel₀ _ (hq i).ne']
  have hsub (j k : Fin 2) (r s : ℝ≥0) :
      Tendsto (fun i => Geometry.Metric.metricDistance (L.S.base.metric 0) (f i (j, r)) (f i (k, s)) -
        Geometry.Metric.metricDistance (g i) ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i k).point ((s : ℝ) / Real.sqrt (Q i)))) atTop (𝓝 0) :=
    WindowedModelWitness.tendsto_composed_inverse_arm_distance_sub
      hS W hdelta hreg L hcomplete hphi F hcmp (fun i => arms i j) (fun i => arms i k)
      (hlength j) (hlength k) r.coe_nonneg s.coe_nonneg
  have hpairs : ∀ j : Fin 2, ∀ r s : ℝ≥0,
      Tendsto (fun i => dist (f i (j, r)) (f i (j, s))) atTop (𝓝 (dist r s)) := by
    intro j r s
    have he := hsub j j r s
    have hs : Tendsto (fun i => Geometry.Metric.metricDistance (g i)
        ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
        ((arms i j).point ((s : ℝ) / Real.sqrt (Q i)))) atTop (𝓝 (dist r s)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hpair j r s] with i hi
      simpa only [NNReal.dist_eq] using hi.symm
    have hh := (he.add hs).congr' (Eventually.of_forall fun i =>
      (sub_add_cancel _ _).trans (hdist (f i (j, r)) (f i (j, s))))
    simpa only [zero_add] using hh
  have hangle' : ∀ r : ℝ≥0, 0 < r → ∀ᶠ i in atTop,
      theta / 2 ≤ comparisonAngle r r (dist (f i (0, r)) (f i (1, r))) := by
    intro r hr
    have hb : ∀ᶠ i in atTop,
        0 ≤ Geometry.Metric.metricDistance (g i) ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))) ∧
        Geometry.Metric.metricDistance (g i) ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))) ≤ 2 * r := by
      filter_upwards [hpair 0 0 r, hpair 1 0 r] with i h0 h1
      simp only [NNReal.coe_zero, zero_div, (arms i 0).start, (arms i 1).start,
        zero_sub, abs_neg, abs_of_nonneg r.coe_nonneg] at h0 h1
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      have htri := riemannianEDistOf_triangle (g i)
        ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))) (x (phi i))
        ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i)))
      rw [riemannianEDistOf_comm (g i)
        ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))) (x (phi i))] at htri
      have hfinite {d : ℝ≥0∞} (hd : d.toReal = (r : ℝ)) : d ≠ ⊤ := by
        intro htop
        exact (ne_of_gt (show (0 : ℝ) < r from hr))
          (hd.symm.trans ((congrArg ENNReal.toReal htop).trans ENNReal.toReal_top))
      have hfin0 := hfinite h0
      have hfin1 := hfinite h1
      have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin0, hfin1⟩) htri
      rw [ENNReal.toReal_add hfin0 hfin1] at ht
      change _ ≤ Geometry.Metric.metricDistance (g i) _ _ + Geometry.Metric.metricDistance (g i) _ _ at ht
      rw [h0, h1] at ht
      simpa only [two_mul, Geometry.Metric.metricDistance] using ht
    have he := hsub 0 1 r r
    have ht := eventually_comparisonAngle_half_lt_of_sub_tendsto_zero hr htheta hb
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) he (hangle r hr)
    filter_upwards [ht] with i hi
    have hi' : theta / 2 ≤ comparisonAngle r r
        (Geometry.Metric.metricDistance (L.S.base.metric 0) (f i (0, r)) (f i (1, r))) := hi.le
    simpa only [hdist] using hi'
  obtain ⟨rays, hcluster, hiso, hbase, hang⟩ :=
    exists_isometric_rays_of_approximate_rays_comparisonAngle_lower f L.basepoint (theta / 2)
      hzero hpairs hangle'
  refine ⟨rays, hcluster, hbase, ?_, ?_⟩
  · intro j r s
    exact (hdist _ _).trans (((hiso j).dist_eq r s).trans (NNReal.dist_eq r s))
  · simpa only [hdist] using hang

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end

end
