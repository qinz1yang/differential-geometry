module

public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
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

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace


namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_pos_le_spatialNeck_normalized_ball_volume {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}
          (nk : SpatialNeck g eps p) (z : Cylinder),
          |z.2| + ρ < eps⁻¹ →
          ENNReal.ofReal v ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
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
  have hge := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.volume_image_ge nk.map nk.comparison
    (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)) nk.eps_pos.le (by linarith [nk.eps_small])
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKsub
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hge
  have hreference : ENNReal.ofReal v ≤ riemannianVolumeMeasure CylinderModel Cylinder h K := by
    have hh := hvol z
    rw [← CylinderReference.metric_zero_eq_roundCylinder nk.cylinder] at hh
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
        gn.inner (nk.map q) (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map q v) (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map q v) ≤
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
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (nk.map '' K) := hge
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (riemannianBallOf gn (nk.map z) ρ) :=
      measure_mono himage

theorem exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}
          (nk : SpatialNeck g eps p) (z : Cylinder) (r : ℝ),
          0 < r → r ≤ 1 → |z.2| + r < eps⁻¹ →
          ENNReal.ofReal (v * r ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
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
  have hge := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.volume_image_ge nk.map nk.comparison
    (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)) nk.eps_pos.le (by linarith only [nk.eps_small])
    (isOpen_univ.prod isOpen_Ioo) Subset.rfl nk.domain hK hKsub
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hge
  have hreference : ENNReal.ofReal (ν * (r / 4) ^ 3) ≤ riemannianVolumeMeasure CylinderModel Cylinder h K := by
    have hh := hvol z (r / 4) (by positivity) (by linarith only [hrone])
    rw [← CylinderReference.metric_zero_eq_roundCylinder nk.cylinder] at hh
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
        gn.inner (nk.map q) (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map q v) (mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map q v) ≤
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
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (nk.map '' K) := hge
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (riemannianBallOf gn (nk.map z) r) :=
      measure_mono himage

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

theorem exists_pos_le_normalizedNeck_ball_volume {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {δ eps : ℝ} {k : ℕ}
          (N : StaticCap.NormalizedNeck g δ k), δ ≤ eps → eps < 1 / 11 → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ {a : ℝ}, 0 < a → 2*a + ρ < eps⁻¹ →
          ∀ x ∈ riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center a,
            ENNReal.ofReal v ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
              (scaleMetric N.scale N.scale_pos g)
              (riemannianBallOf (scaleMetric N.scale N.scale_pos g) x ρ) := by
  obtain ⟨v,hv,hvol⟩ := Geometry.Neck.exists_pos_le_spatialNeck_normalized_ball_volume.{u} hρ
  refine ⟨v,hv,?_⟩
  intro M _ _ _ _ _ g δ eps k N hδ heps hk a ha hfit x hx
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hδ heps hk
  have hQ := Real.sqrt_pos.mpr N.scale_pos
  have hball := riemannianClosedBallOf_scaleMetric N.scale N.scale_pos g N.center
    (a / Real.sqrt N.scale)
  have hcancel : Real.sqrt N.scale * (a / Real.sqrt N.scale) = a := by field_simp
  rw [hcancel] at hball
  rw [hball] at hx
  have hsqrt : 1 / 2 < Real.sqrt (1-eps) := by
    have hh := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
    nlinarith [Real.sqrt_nonneg (1-eps)]
  have hsmall : 2*a < eps⁻¹ := by linarith
  have hcapture := nk.ball_subset_image_slab (by positivity : 0 < 2*a) hsmall
  have hin : x ∈ riemannianBallOf g N.center
      ((2*a)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
    rw [← N.scale_scalar]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by nlinarith) hQ))
  obtain ⟨z,hz,rfl⟩ := hcapture hin
  have hh := hvol nk z (by
    have hzabs : |z.2| ≤ 2*a := abs_le.mpr hz.2
    linarith)
  simpa only [← N.scale_scalar] using hh

theorem exists_pos_mul_cube_le_normalizedNeck_ball_volume :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {δ eps : ℝ} {k : ℕ}
          (N : StaticCap.NormalizedNeck g δ k), δ ≤ eps → eps < 1 / 11 → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ {a r : ℝ}, 0 < a → 0 < r → r ≤ 1 → 2*a + r < eps⁻¹ →
          ∀ x ∈ riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center a,
            ENNReal.ofReal (v * r ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
              (scaleMetric N.scale N.scale_pos g)
              (riemannianBallOf (scaleMetric N.scale N.scale_pos g) x r) := by
  obtain ⟨v,hv,hvol⟩ := Geometry.Neck.exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume.{u}
  refine ⟨v,hv,?_⟩
  intro M _ _ _ _ _ g δ eps k N hδ heps hk a r ha hr hrone hfit x hx
  obtain ⟨nk,_,_⟩ := N.exists_spatialNeck hδ heps hk
  have hQ := Real.sqrt_pos.mpr N.scale_pos
  have hball := riemannianClosedBallOf_scaleMetric N.scale N.scale_pos g N.center
    (a / Real.sqrt N.scale)
  have hcancel : Real.sqrt N.scale * (a / Real.sqrt N.scale) = a := by field_simp
  rw [hcancel] at hball
  rw [hball] at hx
  have hsqrt : 1 / 2 < Real.sqrt (1-eps) := by
    have hh := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
    nlinarith [Real.sqrt_nonneg (1-eps)]
  have hsmall : 2*a < eps⁻¹ := by linarith
  have hcapture := nk.ball_subset_image_slab (by positivity : 0 < 2*a) hsmall
  have hin : x ∈ riemannianBallOf g N.center
      ((2*a)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
    rw [← N.scale_scalar]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by nlinarith) hQ))
  obtain ⟨z,hz,rfl⟩ := hcapture hin
  have hh := hvol nk z r hr hrone (by
    have hzabs : |z.2| ≤ 2*a := abs_le.mpr hz.2
    linarith)
  simpa only [← N.scale_scalar] using hh

private theorem sqrt_mul_radius_le_three_of_curvature_bound
    {R A r : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hscalar : R ≤ 9 * Real.sqrt A) (hcurv : r ^ 4 * A ≤ 1) :
    Real.sqrt R * r ≤ 3 := by
  have hsA : (r ^ 2 * Real.sqrt A) ^ 2 ≤ 1 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt hA]
    exact hcurv
  have hsmall : r ^ 2 * Real.sqrt A ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg A)]
  have hscaled := mul_le_mul_of_nonneg_right hscalar (sq_nonneg r)
  have hsR : (Real.sqrt R * r) ^ 2 ≤ 9 := by
    rw [mul_pow, Real.sq_sqrt hR]
    nlinarith
  nlinarith

theorem exists_pos_mul_cube_le_spatialNeck_ball_volume_of_curvature_bound :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M},
          SpatialNeck g eps p → ∀ r : ℝ, 0 < r →
          r ^ 4 * normSq0S g p 4 (metricRm04At g p) ≤ 1 →
          ENNReal.ofReal (κ * r ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g (riemannianBallOf g p r) := by
  obtain ⟨ν, hν, hvol⟩ := Geometry.Neck.exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume.{u}
  refine ⟨ν / 27, by positivity, ?_⟩
  intro M _ _ _ _ _ g eps p nk r hr htest
  let Q := metricScalarAt g p
  let ρ := Real.sqrt Q * r
  let gn := scaleMetric Q nk.Q_pos g
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr nk.Q_pos) hr
  have hscalar : Q ≤ 9 * Real.sqrt (normSq0S g p 4 (metricRm04At g p)) := by
    have hh := (le_abs_self (metricScalarAt g p)).trans (scalar_abs_le_rm g p)
    change Q ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * _ at hh
    norm_num [ThreeSpace] at hh
    exact hh
  have hρ3 : ρ ≤ 3 := sqrt_mul_radius_le_three_of_curvature_bound nk.Q_pos.le
    (normSq0S_nonneg _ _ _ _) hscalar htest
  have hmargin : (3 : ℝ) < eps⁻¹ := by
    apply (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
    linarith [nk.eps_small]
  have hnormalized : ENNReal.ofReal ((ν / 27) * ρ ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (riemannianBallOf gn p ρ) := by
    by_cases hρ1 : ρ ≤ 1
    · have h0 := hvol nk (nk.center, 0) ρ hρ hρ1 (by simp only [abs_zero, zero_add]; exact hρ3.trans_lt hmargin)
      rw [nk.center_eq] at h0
      exact (ENNReal.ofReal_le_ofReal (by nlinarith [pow_pos hρ 3])).trans h0
    · have h0 := hvol nk (nk.center, 0) 1 (by norm_num) le_rfl (by
        simp only [abs_zero, zero_add]
        linarith)
      rw [nk.center_eq] at h0
      have hpow : ρ ^ 3 ≤ 27 := by
        have hh := pow_le_pow_left₀ hρ.le hρ3 3
        norm_num at hh
        exact hh
      calc
        ENNReal.ofReal ((ν / 27) * ρ ^ 3) ≤ ENNReal.ofReal ν :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
        _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (riemannianBallOf gn p 1) := by simpa only [one_pow, mul_one] using h0
        _ ≤ _ := measure_mono (riemannianBallOf_mono gn p (lt_of_not_ge hρ1).le)
  have hball : riemannianBallOf gn p ρ = riemannianBallOf g p r :=
    riemannianBallOf_scaleMetric Q nk.Q_pos g p r
  rw [hball, volume_scale_apply] at hnormalized
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hnormalized
  have hcoef : ENNReal.ofReal ((ν / 27) * ρ ^ 3) =
      ENNReal.ofReal (Real.sqrt Q) ^ 3 * ENNReal.ofReal ((ν / 27) * r ^ 3) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) _)]
    congr 1
    dsimp only [ρ]
    ring
  rw [hcoef] at hnormalized
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr nk.Q_pos)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp hnormalized

theorem exists_pos_le_spatialNeck_unit_slab_volume :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
        {B K : ℝ}, 1 ≤ B → metricScalarAt g p ≤ B →
          Real.sqrt (normSq0S g p 4 (metricRm04 g p)) ≤ K →
          ENNReal.ofReal (κ * (2 * (K + B + 1))⁻¹ ^ 3) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g (nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨κ, hκ, hvol⟩ := exists_pos_mul_cube_le_spatialNeck_ball_volume_of_curvature_bound.{u}
  refine ⟨κ, hκ, ?_⟩
  intro M _ _ _ _ _ g eps p nk B K hB hQB hRm
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans hRm
  set s := K + B + 1 with hs
  have hs2 : 2 ≤ s := by linarith
  set r := (2 * s)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hrs : r * (2 * s) = 1 := inv_mul_cancel₀ (by positivity)
  have hN := normSq0S_nonneg g p 4 (metricRm04 g p)
  have hNK : normSq0S g p 4 (metricRm04 g p) ≤ K ^ 2 := by
    have h := Real.sq_sqrt hN
    nlinarith [Real.sqrt_nonneg (normSq0S g p 4 (metricRm04 g p))]
  have htest : r ^ 4 * normSq0S g p 4 (metricRm04At g p) ≤ 1 := by
    rw [← metricRm04_apply]
    have hKs : K ^ 2 ≤ s ^ 2 := by nlinarith
    have h1 : r ^ 4 * normSq0S g p 4 (metricRm04 g p) ≤ r ^ 4 * s ^ 2 :=
      mul_le_mul_of_nonneg_left (hNK.trans hKs) (by positivity)
    have h2 : r ^ 4 * s ^ 2 ≤ 1 := by
      have hrs' : r * s = 1 / 2 := by linarith
      have : r ^ 4 * s ^ 2 = (r * s) ^ 2 * r ^ 2 := by ring
      rw [this, hrs']
      have hr1 : r ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hball := hvol nk r hr0 htest
  have hQ := nk.Q_pos
  have hsmall : (1 : ℝ) < eps⁻¹ := by
    have h := (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small] :
      eps < (1 : ℝ)⁻¹)
    exact h
  have hsub := nk.ball_subset_image_slab (r := 1) (by norm_num) hsmall
  have hrad : r ≤ 1 * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g p) := by
    have hsq : Real.sqrt (metricScalarAt g p) ≤ B := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eps) := by
      apply Real.le_sqrt_of_sq_le
      linarith [nk.eps_small]
    have hroot := Real.sqrt_pos.mpr hQ
    rw [one_mul, le_div_iff₀ hroot]
    have hrB : r * B ≤ 1 / 2 := by
      have : r * B ≤ r * s := mul_le_mul_of_nonneg_left (by linarith) hr0.le
      linarith
    calc r * Real.sqrt (metricScalarAt g p) ≤ r * B := mul_le_mul_of_nonneg_left hsq hr0.le
      _ ≤ 1 / 2 := hrB
      _ ≤ Real.sqrt (1 - eps) := hhalf
  exact hball.trans (MeasureTheory.measure_mono
    ((riemannianBallOf_mono g p hrad).trans (by simpa only [neg_one_mul] using hsub)))

end DifferentialGeometry.Geometry.Neck
