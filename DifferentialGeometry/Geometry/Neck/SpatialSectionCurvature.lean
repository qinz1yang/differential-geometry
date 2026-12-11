module

public import DifferentialGeometry.Geometry.Curvature.RestrictedRoundCylinderSectional
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck


open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

private theorem metricRm04_cylindricalChart_eq
    (nk : SpatialNeck g eps p) (x : nk.cylindricalChart.domain)
    (u v w z : TangentSpace Geometry.Neck.CylinderModel x) :
    metricRm04StandardAt
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (scaleMetric nk.cylindricalChart.scale nk.cylindricalChart.scale_pos
            (g.restrictOpen nk.cylindricalChart.target)) nk.cylindricalChart.chart) x u v w z =
      metricScalarAt g p * metricRm04StandardAt g (nk.map x.val)
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val u) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val v)
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val w) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val z) := by
  let C := nk.cylindricalChart
  have h₁ := metricRm04Standard_pullbackCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart x u v w z
  have h₂ := DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale C.scale C.scale_pos (g.restrictOpen C.target) (C.chart x)
    (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x u) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x v)
    (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x w) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x z)
  have h₃ := metricRm04StandardAt_restrictOpen g C.target (C.chart x)
    (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x u) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x v)
    (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x w) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x z)
  simp only [mfderiv_subtype_val_apply] at h₃
  have hd (a : TangentSpace Geometry.Neck.CylinderModel x) :
      mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x a = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val a :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo nk.map nk.domain x a
  have h := h₁.trans (h₂.trans (congrArg (C.scale * ·) h₃))
  rw [hd, hd, hd, hd] at h
  exact h

private theorem metricRm04_map_horizontal_lower_bound
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    (x : nk.cylindricalChart.domain) (u v : TangentSpace SphereModel x.val.1) :
    metricScalarAt g p / 16 *
      (g.inner (nk.map x.val) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0))
          (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0)) *
        g.inner (nk.map x.val) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0))
          (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0)) -
        (g.inner (nk.map x.val) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0))
          (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0))) ^ 2) ≤
      metricRm04StandardAt g (nk.map x.val)
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0)) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0))
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0)) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0)) := by
  change EuclideanSpace ℝ (Fin 2) at u v
  let C := nk.cylindricalChart
  let G := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m G
      ((Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain)
      ((Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain) x ≤ eps :=
    nk.cylindricalChart_metricCloseOn x (Set.mem_univ x)
  have hbound := metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    C.domain G x heps hsmall u v
  have hd (a : TangentSpace Geometry.Neck.CylinderModel x) :
      mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.chart x a = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val a :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo nk.map nk.domain x a
  have hinner (a b : TangentSpace Geometry.Neck.CylinderModel x) :
      G.inner x a b = metricScalarAt g p * g.inner (nk.map x.val)
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val a) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val b) := by
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
    rfl
  have hRm : metricRm04StandardAt G x (u, 0) (v, 0) (v, 0) (u, 0) =
      metricScalarAt g p * metricRm04StandardAt g (nk.map x.val)
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0)) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0))
        (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (v, 0)) (mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map x.val (u, 0)) := by
    exact metricRm04_cylindricalChart_eq nk x (u, 0) (v, 0) (v, 0) (u, 0)
  erw [hRm, hinner, hinner, hinner] at hbound
  apply (mul_le_mul_iff_right₀ nk.Q_pos).mp
  convert hbound using 1
  ring

theorem SpatialNeck.metricRm04_section_lower_bound
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Set.Ioo (-eps⁻¹) eps⁻¹)
    (q : Sphere 2) (u v : TangentSpace SphereModel q) :
    let f : Sphere 2 → M := fun z => nk.map (z, s)
    metricScalarAt g p / 16 *
      (g.inner (f q) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q u) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q u) *
        g.inner (f q) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q v) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q v) -
        (g.inner (f q) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q u) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q v)) ^ 2) ≤
      metricRm04StandardAt g (f q)
        (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q u) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q v)
        (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q v) (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f q u) := by
  dsimp only
  change EuclideanSpace ℝ (Fin 2) at u v
  let x : nk.cylindricalChart.domain := ⟨(q, s), Set.mem_univ q, hs⟩
  have hsource : (q, s) ∈ nk.map.source := nk.domain ⟨Set.mem_univ q, hs⟩
  have hd (a : TangentSpace SphereModel q) :
      mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => nk.map (z, s)) q a =
        mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map (q, s) (a, 0) := by
    change EuclideanSpace ℝ (Fin 2) at a
    have hinc : ContMDiff SphereModel Geometry.Neck.CylinderModel ∞ (fun z : Sphere 2 => (z, s)) :=
      contMDiff_id.prodMk contMDiff_const
    change mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map ∘ fun z : Sphere 2 => (z, s)) q a = _
    erw [mfderiv_comp_apply q (nk.map.mdifferentiableAt (by decide) hsource)
      (hinc.mdifferentiableAt (by decide)), mfderiv_prod_left]
    rfl
  erw [hd, hd]
  exact metricRm04_map_horizontal_lower_bound nk heps x u v

end DifferentialGeometry.Geometry.Neck
