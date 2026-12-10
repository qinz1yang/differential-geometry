module

public import DifferentialGeometry.Geometry.Metric.Collar.CollarMetricControl
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem collarSectionDiameter_exists :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (C : Neck.CylinderReference) (h : ℝ → SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder)
        (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder M ∞)
        (U : Set Neck.Cylinder) (times : Set ℝ) (order : ℕ) (eps z : ℝ),
        DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps →
        eps ≤ 1 → 0 ∈ times → U ⊆ F.source → (∀ y : Sphere 2, (y, z) ∈ U) →
          ∀ x y : Sphere 2,
          riemannianEDistOf (g 0) (F (x, z)) (F (y, z)) ≤ ENNReal.ofReal D := by
  obtain ⟨B, hB, hpaths⟩ := Metric.exists_roundSphere_path_length_bound
  refine ⟨2 * B, by positivity, ?_⟩
  intro M _ _ _ _ _ C h g F U times order eps z cmp hmetric heps heps1 hzero hsource hlevel x y
  obtain ⟨gamma, hstart, hend, hgamma, hlen⟩ := hpaths x y
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 (fun s : ℝ => (gamma s, z)) (Set.Icc 0 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Set.Icc (0 : ℝ) 1, (gamma s, z) ∈ U := fun s _ => hlevel (gamma s)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1
      ((F : Neck.Cylinder → M) ∘ (fun s : ℝ => (gamma s, z))) (Set.Icc 0 1) :=
    (F.contMDiffOn_toFun.of_le (by simp)).comp hcyl fun s hs => hsource (hinside s hs)
  have hdist := edistOf_le_metricPathELength (g 0) (by norm_num : (0 : ℝ) ≤ 1) hcomp
  simp only [Function.comp_apply, hstart, hend] at hdist
  have hlen' := (collar_pathELength_bounds C g F cmp hmetric heps hzero hsource
    hcyl hinside).2
  have htrans := C.transverse_length_le z hgamma
  have hsqrt : ENNReal.ofReal (Real.sqrt (1 + eps)) ≤ ENNReal.ofReal (Real.sqrt 2) :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))
  calc riemannianEDistOf (g 0) (F (x, z)) (F (y, z))
      ≤ metricPathELength (g 0) ((F : Neck.Cylinder → M) ∘
          (fun s : ℝ => (gamma s, z))) 0 1 := hdist
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
          metricPathELength (C.metric 0) (fun s : ℝ => (gamma s, z)) 0 1 := hlen'
    _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          (ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal B) :=
          mul_le_mul' hsqrt (htrans.trans (mul_le_mul' le_rfl hlen.le))
    _ = ENNReal.ofReal (2 * B) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num)]

theorem collarAxialBound_exists :
    ∃ V : ℝ, 0 < V ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (C : Neck.CylinderReference) (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
        (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder M ∞) (U : Set Neck.Cylinder) (times : Set ℝ)
        (order : ℕ) (eps : ℝ) (h : ℝ → SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder),
        DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps →
        eps ≤ 1 → 0 ∈ times → U ⊆ F.source →
        Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆ U →
          ∀ (p : Sphere 2) (k : ℝ), |k| ≤ 10 →
            riemannianEDistOf (g 0) (F (p, k)) (F (p, 0)) ≤ ENNReal.ofReal V := by
  refine ⟨Real.sqrt 2 * 10, by positivity, ?_⟩
  intro M _ _ _ _ _ C g F U times order eps h cmp hmetric heps heps1 hzero hsource hslab p k hk
  refine (Neck.collar_axial_edist_le (M := M) C g F cmp hmetric heps hzero hsource hslab p
    (Set.mem_Icc.mpr (abs_le.mp hk))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (1 + eps) * |k| ≤ Real.sqrt 2 * |k| :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg k)
    _ ≤ Real.sqrt 2 * 10 := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg 2)

end DifferentialGeometry.Geometry.Comparison
