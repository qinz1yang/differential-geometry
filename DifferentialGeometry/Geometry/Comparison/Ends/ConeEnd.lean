module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Metric.Segment
public import DifferentialGeometry.Geometry.Neck.PuncturedConeEnd

public section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_open_pathConnected_guard_of_puncturedConeEnd :
    ∀ (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel) (rho : ℝ) (hrho : 0 < rho)
      (ray : C(Ico (0 : ℝ) rho, Pl.M)),
      (let _ : EMetricSpace Pl.M := Pl.emetricSpace;
        metricScalarAt Pl.metric Pl.basepoint = 1 ∧
        (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
          algebraicCurvatureOperatorNonnegativeCone) ∧
        (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho →
          IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
        Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
        Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
          (cocompact Pl.M) ∧
        (∀ y : Pl.M, ¬ Tendsto ray
          (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
        Tendsto (fun v => metricScalarAt Pl.metric (ray v))
          (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
        ∀ᶠ v : Ico (0 : ℝ) rho in
            comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
          Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) →
    ∃ W : TopologicalSpace.Opens Pl.M, ∃ hWc : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hWc
      let _ : PseudoMetricSpace W := (Pl.metric.restrictOpen W).toPseudoMetricSpace
      let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
      ∃ (qW : UniformSpace.Completion W) (delta : ℝ), 0 < delta ∧
        IsCompact (Metric.closedBall qW delta) ∧
        Metric.closedBall qW delta ⊆
          insert qW (range (fun z : W => (z : UniformSpace.Completion W))) ∧
        Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation qW delta) ∧
        ∃ xW : ℕ → W, Tendsto (fun n => (xW n : UniformSpace.Completion W)) atTop (𝓝 qW) ∧
          Tendsto (fun n => metricScalarAt Pl.metric (xW n : Pl.M)) atTop atTop ∧
          ∃ c : ℝ, 0 < c ∧
            (∀ᶠ n in atTop, c ≤ metricScalarAt Pl.metric (xW n : Pl.M) *
              dist (xW n : UniformSpace.Completion W) qW ^ 2) ∧
            ∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt Pl.metric (xW n : Pl.M) *
              dist (xW n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
  intro Pl rho hrho ray h
  let _ : EMetricSpace Pl.M := Pl.emetricSpace
  obtain ⟨_hbase, hnonneg, hradial, _hcompact, hray, _hray0, _hcoc, _hmiss, hblow,
    hnecks⟩ := h
  have hfin : ∀ a b : Pl.M, edist a b ≠ ⊤ := by
    intro a b
    apply ne_top_of_le_ne_top _ (edist_triangle_left a b Pl.basepoint)
    exact ENNReal.add_ne_top.mpr ⟨(hradial a).ne_top, (hradial b).ne_top⟩
  let _ : MetricSpace Pl.M := EMetricSpace.toMetricSpace hfin
  have hsec : ∀ (z : Pl.M) (v w : TangentSpace ThreeModel z),
      0 ≤ metricRm04StandardAt Pl.metric z v w w v := by
    intro z v w
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      Pl.metric z (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])).mp (hnonneg z) v w
  obtain ⟨qc, hqc, _⟩ := Geometry.exists_completion_endpoint_of_isometry hrho hray
  obtain ⟨W, hWc, hrest⟩ :=
    Geometry.Neck.exists_punctured_cone_end_of_spatial_necks Pl.metric (fun _ _ => rfl)
      hrho (by norm_num) (by norm_num) hsec ray hray hblow qc hqc hnecks
  let _ : PathConnectedSpace W := hWc
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (Pl.metric.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : MetricSpace W := mW
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let _ : WeakPseudoEMetricSpace W :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  obtain ⟨qW, delta, hdelta, _, _, hK, hcover, xW, _, _, _, hxW, _,
    hQW, hlowerW, hupperW, hcone⟩ := hrest
  have hQW' : Tendsto (fun n => metricScalarAt Pl.metric (xW n : Pl.M)) atTop atTop := by
    simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hQW
  have hlower' : ∀ᶠ n in atTop, ((2 * (1 / 4000000 : ℝ))⁻¹) ^ 2 / 8 ≤
      metricScalarAt Pl.metric (xW n : Pl.M) *
        dist (xW n : UniformSpace.Completion W) qW ^ 2 :=
    Eventually.of_forall fun n => by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hlowerW n
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt Pl.metric (xW n : Pl.M) *
      dist (xW n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
    obtain ⟨B, _, hB⟩ := hupperW
    exact ⟨B, by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hB⟩
  exact ⟨W, hWc, qW, delta, hdelta, hK, hcover, hcone, xW, hxW, hQW',
    ((2 * (1 / 4000000 : ℝ))⁻¹) ^ 2 / 8, by norm_num, hlower', hupper'⟩

end DifferentialGeometry.Geometry.Comparison
