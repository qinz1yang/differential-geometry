module

public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section
open DifferentialGeometry.CheegerGromovCompactness

open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem cylinder_metric_zero_eq_round (C : CylinderReference) :
    C.metric 0 = Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hC := C.inner_eq 0 le_rfl z v w
  apply hC.trans
  rw [Geometry.Metric.roundCylinderMetric_inner (E := ThreeSpace) (n := 2)]
  simp only [sub_zero, mul_one]
  rfl

theorem exists_pos_le_spatialNeck_normalized_ball_volume {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {p : M}
          (nk : SpatialNeck g eps p) (z : Cylinder),
          |z.2| + ρ < eps⁻¹ →
          ENNReal.ofReal v ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M
            (scaleMetric (metricScalarAt g p) nk.Q_pos g)
            (riemannianBallOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) (nk.map z) ρ) := by
  obtain ⟨v, hv, hvol⟩ := Geometry.Measure.exists_pos_le_riemannianVolumeMeasure_roundCylinder_ball
    (E := ThreeSpace) (n := 2) (by positivity : 0 < ρ / 4)
  refine ⟨v / 4, by positivity, ?_⟩
  intro M _ _ _ _ _ g eps p nk z hz
  let h := nk.cylinder.metric 0
  let gn := scaleMetric (metricScalarAt g p) nk.Q_pos g
  let U : Set Cylinder := univ ×ˢ Ioo (-eps⁻¹) eps⁻¹
  let K := riemannianClosedBallOf h z (ρ / 4)
  have hsub : riemannianClosedBallOf h z ρ ⊆ U := by
    intro y hy
    have hh := nk.cylinder.closedBall_subset_slab z hρ.le hy
    exact ⟨mem_univ _, by constructor <;> linarith [hh.2.1, hh.2.2, neg_abs_le z.2, le_abs_self z.2]⟩
  have hKsub : K ⊆ U := by
    intro y hy
    exact hsub (hy.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hK : IsCompact K := nk.cylinder.isCompact_closedBall z (by positivity)
  have hge := Metric.Comparison.MetricComparisonOn.volume_image_ge nk.map nk.comparison
    (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)) nk.eps_pos.le (by linarith [nk.eps_small])
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKsub
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hge
  have hreference : ENNReal.ofReal v ≤ riemannianVolumeMeasure CylinderModel Cylinder h K := by
    have hh := hvol z
    rw [← cylinder_metric_zero_eq_round nk.cylinder] at hh
    exact hh.trans (measure_mono (show riemannianBallOf (nk.cylinder.metric 0) z (ρ / 4) ⊆ K from
      by
        intro y hy
        change riemannianEDistOf (nk.cylinder.metric 0) z y ≤ ENNReal.ofReal (ρ / 4)
        exact hy.le))
  have hfactor : (1 / 4 : ℝ) ≤ Real.sqrt ((1-eps)^3) := by
    have heps : eps < 1 / 11 := nk.eps_small
    have he : 1 / 2 ≤ 1 - eps := by linarith
    have hs := Real.sq_sqrt (show 0 ≤ (1-eps)^3 by positivity)
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) he 3
    nlinarith [Real.sqrt_nonneg ((1-eps)^3)]
  have himage : nk.map '' K ⊆ riemannianBallOf gn (nk.map z) ρ := by
    rintro _ ⟨y, hy, rfl⟩
    have hupper : ∀ q ∈ riemannianClosedBallOf h z ρ, ∀ v : TangentSpace CylinderModel q,
        gn.inner (nk.map q) (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map q v) (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map q v) ≤
          (2 : ℝ)^2 * h.inner q v v := by
      intro q hq v
      have hh := (nk.comparison.equivalence 0 (by simp) q (hsub hq) v).2
      rw [nk.comparison.pullback_eq 0 q (hsub hq) (fun _ => v)] at hh
      have hnn : 0 ≤ h.inner q v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (h.pos q v hv).le
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [nk.eps_small]) hnn)
    have hd := Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball h gn nk.map z y
      hρ (by norm_num : (0 : ℝ) < 2) (hsub.trans nk.domain) hupper
      (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)))
    apply hd.trans_lt
    calc ENNReal.ofReal 2 * riemannianEDistOf h z y
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (ρ / 4) := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal (ρ / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)
  calc ENNReal.ofReal (v / 4)
      = ENNReal.ofReal (1/4 : ℝ) * ENNReal.ofReal v := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.sqrt ((1-eps)^3)) * riemannianVolumeMeasure CylinderModel Cylinder h K :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) hreference
    _ ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gn (nk.map '' K) := hge
    _ ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gn (riemannianBallOf gn (nk.map z) ρ) :=
      measure_mono himage

theorem exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {p : M}
          (nk : SpatialNeck g eps p) (z : Cylinder) (r : ℝ),
          0 < r → r ≤ 1 → |z.2| + r < eps⁻¹ →
          ENNReal.ofReal (v * r ^ 3) ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M
            (scaleMetric (metricScalarAt g p) nk.Q_pos g)
            (riemannianBallOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) (nk.map z) r) := by
  obtain ⟨ν, hν, hvol⟩ :=
    Geometry.Measure.exists_pos_mul_cube_le_riemannianVolumeMeasure_roundCylinder_ball
      (E := ThreeSpace)
  refine ⟨ν / 256, by positivity, ?_⟩
  intro M _ _ _ _ _ g eps p nk z r hr hrone hz
  let h := nk.cylinder.metric 0
  let gn := scaleMetric (metricScalarAt g p) nk.Q_pos g
  let U : Set Cylinder := univ ×ˢ Ioo (-eps⁻¹) eps⁻¹
  let K := riemannianClosedBallOf h z (r / 4)
  have hsub : riemannianClosedBallOf h z r ⊆ U := by
    intro y hy
    have hh := nk.cylinder.closedBall_subset_slab z hr.le hy
    exact ⟨mem_univ _, by constructor <;> linarith only [hz, hh.2.1, hh.2.2, neg_abs_le z.2, le_abs_self z.2]⟩
  have hKsub : K ⊆ U := by
    intro y hy
    exact hsub (hy.trans (ENNReal.ofReal_le_ofReal (by linarith only [hr])))
  have hK : IsCompact K := nk.cylinder.isCompact_closedBall z (by positivity)
  have hge := Metric.Comparison.MetricComparisonOn.volume_image_ge nk.map nk.comparison
    (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)) nk.eps_pos.le (by linarith only [nk.eps_small])
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKsub
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hge
  have hreference : ENNReal.ofReal (ν * (r / 4) ^ 3) ≤ riemannianVolumeMeasure CylinderModel Cylinder h K := by
    have hh := hvol z (r / 4) (by positivity) (by linarith only [hrone])
    rw [← cylinder_metric_zero_eq_round nk.cylinder] at hh
    exact hh.trans (measure_mono (show riemannianBallOf (nk.cylinder.metric 0) z (r / 4) ⊆ K from
      by
        intro y hy
        change riemannianEDistOf (nk.cylinder.metric 0) z y ≤ ENNReal.ofReal (r / 4)
        exact hy.le))
  have hfactor : (1 / 4 : ℝ) ≤ Real.sqrt ((1-eps)^3) := by
    have heps : eps < 1 / 11 := nk.eps_small
    have he : 1 / 2 ≤ 1 - eps := by linarith only [heps]
    have hs := Real.sq_sqrt (show 0 ≤ (1-eps)^3 by positivity)
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) he 3
    nlinarith only [hs, hcube, Real.sqrt_nonneg ((1-eps)^3)]
  have himage : nk.map '' K ⊆ riemannianBallOf gn (nk.map z) r := by
    rintro _ ⟨y, hy, rfl⟩
    have hupper : ∀ q ∈ riemannianClosedBallOf h z r, ∀ v : TangentSpace CylinderModel q,
        gn.inner (nk.map q) (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map q v) (mfderiv CylinderModel Topology.Manifold.ThreeSpaceModel nk.map q v) ≤
          (2 : ℝ)^2 * h.inner q v v := by
      intro q hq v
      have hh := (nk.comparison.equivalence 0 (by simp) q (hsub hq) v).2
      rw [nk.comparison.pullback_eq 0 q (hsub hq) (fun _ => v)] at hh
      have hnn : 0 ≤ h.inner q v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (h.pos q v hv).le
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [nk.eps_small]) hnn)
    have hd := Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball h gn nk.map z y
      hr (by norm_num : (0 : ℝ) < 2) (hsub.trans nk.domain) hupper
      (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith only [hr])))
    apply hd.trans_lt
    calc ENNReal.ofReal 2 * riemannianEDistOf h z y
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (r / 4) := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith only [hr])
  calc ENNReal.ofReal ((ν / 256) * r ^ 3)
      = ENNReal.ofReal (1/4 : ℝ) * ENNReal.ofReal (ν * (r / 4) ^ 3) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.sqrt ((1-eps)^3)) * riemannianVolumeMeasure CylinderModel Cylinder h K :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) hreference
    _ ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gn (nk.map '' K) := hge
    _ ≤ riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel M gn (riemannianBallOf gn (nk.map z) r) :=
      measure_mono himage

open DifferentialGeometry.Tensor0SBundle

end DifferentialGeometry.Geometry.Neck
