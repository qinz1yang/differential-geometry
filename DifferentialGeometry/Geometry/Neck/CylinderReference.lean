module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff ENNReal EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

abbrev SphereModel := 𝓡 2

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

abbrev CylinderModel := SphereModel.prod 𝓘(ℝ, ℝ)

structure CylinderReference where
  metric : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  inner_eq : ∀ s ≤ 0, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
    (metric s).inner y v w =
      2 * (1 - s) * inner ℝ
        (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 v.1)
        (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 w.1) + v.2 * w.2


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CylinderReference.height_edist_le (C : CylinderReference) (x y : Cylinder) :
    ENNReal.ofReal |x.2 - y.2| ≤ riemannianEDistOf (C.metric 0) x y := by
  apply ofReal_abs_sub_le_riemannianEDistOf (C.metric 0) Prod.snd contMDiff_snd
  intro z v
  change (show ℝ from mfderiv CylinderModel 𝓘(ℝ, ℝ) Prod.snd z v) *
    (show ℝ from mfderiv CylinderModel 𝓘(ℝ, ℝ) Prod.snd z v) ≤ _
  rw [mfderiv_snd, C.inner_eq 0 le_rfl]
  change v.2 * v.2 ≤ 2 * (1 - 0) * inner ℝ
    (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1)
    (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1) + v.2 * v.2
  nlinarith [real_inner_self_nonneg (x :=
    (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) z.1 v.1))]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CylinderReference.axial_metricPathELength_le (C : CylinderReference) (p : Sphere 2)
    (a b : ℝ) :
    metricPathELength (C.metric 0) (fun u : ℝ => ((p, u) : Cylinder)) a b ≤
      ENNReal.ofReal (b - a) := by
  have hderiv : ∀ u : ℝ,
      mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1 =
        ((0, 1) : TangentSpace CylinderModel ((p, u) : Cylinder)) := by
    intro u
    rw [mfderiv_prod_right (x₀ := p) (y₀ := u)]
    rfl
  have hinner : ∀ u : ℝ, (C.metric 0).inner ((p, u) : Cylinder)
      (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)
      (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1) = 1 := by
    intro u
    have h := C.inner_eq 0 le_rfl ((p, u) : Cylinder)
      (((0, 1)) : TangentSpace CylinderModel ((p, u) : Cylinder))
      (((0, 1)) : TangentSpace CylinderModel ((p, u) : Cylinder))
    rw [hderiv u]
    rw [h]
    change 2 * (1 - 0) * inner ℝ
        (show ThreeSpace from
          (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) (p, u).1)
            (0 : TangentSpace SphereModel (p, u).1))
        (show ThreeSpace from
          (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) (p, u).1)
            (0 : TangentSpace SphereModel (p, u).1)) + (1 : ℝ) * 1 = 1
    have hX : (show ThreeSpace from
        (mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) (p, u).1)
          (0 : TangentSpace SphereModel (p, u).1)) = (0 : ThreeSpace) := by
      simp
      rfl
    rw [hX]
    simp
  rw [metricPathELength_eq]
  refine le_of_eq ?_
  calc ∫⁻ u in Set.Ioo a b, ENNReal.ofReal (Real.sqrt
        ((C.metric 0).inner ((p, u) : Cylinder)
          (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)
          (mfderiv 𝓘(ℝ, ℝ) CylinderModel (fun v : ℝ => ((p, v) : Cylinder)) u 1)))
      = ∫⁻ _u in Set.Ioo a b, ENNReal.ofReal 1 := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        rw [hinner u, Real.sqrt_one]
    _ = ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp

theorem CylinderReference.axial_edist_le (C : CylinderReference) (p : Sphere 2) (a b : ℝ) :
    riemannianEDistOf (C.metric 0) (p, a) (p, b) ≤ ENNReal.ofReal |a - b| := by
  have hforward (a b : ℝ) (hab : a ≤ b) :
      riemannianEDistOf (C.metric 0) (p, a) (p, b) ≤ ENNReal.ofReal (b - a) := by
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) CylinderModel 1 (fun s : ℝ => (p, s)) (Icc a b) :=
      contMDiffOn_const.prodMk contMDiffOn_id
    exact (edistOf_le_metricPathELength (C.metric 0) hab hcurve).trans
      (C.axial_metricPathELength_le p a b)
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hforward a b hab
  · rw [riemannianEDistOf_comm]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hba)] using hforward b a hba

universe u

theorem frontier_image_univ_prod_Icc_eq_image_endpoints {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] {a b : ℝ} (hab : a ≤ b)
    (Φ : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
    (hsub : Set.univ ×ˢ Set.Icc a b ⊆ Φ.source)
    (hci : IsClosed (Φ '' (Set.univ ×ˢ Set.Icc a b))) :
    frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) = Φ '' (Set.univ ×ˢ ({a, b} : Set ℝ)) := by
  have h := Φ.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
    (isClosed_univ.prod isClosed_Icc) hci
  simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, frontier_univ_prod_eq,
    frontier_Icc hab] using h.symm

end DifferentialGeometry.Geometry.Neck
