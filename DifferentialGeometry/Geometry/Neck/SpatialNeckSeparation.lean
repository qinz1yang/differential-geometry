module

public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck.SpatialNeck

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {x y : M}

private theorem central_sphere_mem_region (nk : SpatialNeck g eps x)
    {z : M} (hz : z ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ))) :
    z ∈ nk.cylindricalChart.region univ := by
  obtain ⟨q, hq, rfl⟩ := hz
  have hsrc : q ∈ nk.cylindricalChart.domain := by
    have hq0 : q.2 = 0 := hq.2
    have hi := inv_pos.mpr nk.eps_pos
    exact ⟨hq.1, by rw [hq0]; constructor <;> linarith⟩
  exact ⟨nk.cylindricalChart.chart ⟨q, hsrc⟩, ⟨⟨q, hsrc⟩, mem_univ _, rfl⟩, rfl⟩

variable [T2Space M]

theorem disjoint_central_spheres_of_edist_gt
    (nk₀ : SpatialNeck g eps x) (nk₁ : SpatialNeck g eps y)
    (hsmall : eps < 1 / 1000000)
    (hfar : ENNReal.ofReal (21 / Real.sqrt (metricScalarAt g x)) < riemannianEDistOf g x y) :
    Disjoint (nk₀.map '' (univ ×ˢ ({0} : Set ℝ)))
      (nk₁.map '' (univ ×ˢ ({0} : Set ℝ))) := by
  apply Set.disjoint_left.mpr
  intro z hz₀ hz₁
  have hratio := nk₀.cylindricalChart.scale_ratio_of_metricCloseOn nk₁.cylindricalChart g
    eps (by linarith only [hsmall]) nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn z
    (central_sphere_mem_region nk₀ hz₀) (central_sphere_mem_region nk₁ hz₁)
  change |metricScalarAt g x / metricScalarAt g y - 1| ≤ 17292 * eps at hratio
  have hQ : metricScalarAt g x ≤ 4 * metricScalarAt g y := by
    have hh : metricScalarAt g x / metricScalarAt g y ≤ 4 := by
      linarith only [hsmall, (abs_le.mp hratio).2]
    exact (div_le_iff₀ nk₁.Q_pos).mp hh
  have hsQ : Real.sqrt (metricScalarAt g x) ≤ 2 * Real.sqrt (metricScalarAt g y) := by
    calc
      Real.sqrt (metricScalarAt g x) ≤ Real.sqrt (4 * metricScalarAt g y) :=
        Real.sqrt_le_sqrt hQ
      _ = 2 * Real.sqrt (metricScalarAt g y) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
  have hdiv : 7 / Real.sqrt (metricScalarAt g y) ≤ 14 / Real.sqrt (metricScalarAt g x) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr nk₁.Q_pos) (Real.sqrt_pos.mpr nk₀.Q_pos)).mpr
    linarith only [hsQ]
  have hother := (nk₁.central_sphere_subset_closedBall hz₁).trans (ENNReal.ofReal_le_ofReal hdiv)
  rw [riemannianEDistOf_comm g y z] at hother
  have hh := (riemannianEDistOf_triangle g x z y).trans
    (add_le_add (nk₀.central_sphere_subset_closedBall hz₀) hother)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div] at hh
  norm_num only at hh
  exact (not_lt_of_ge hh) hfar

end DifferentialGeometry.Geometry.Neck.SpatialNeck
