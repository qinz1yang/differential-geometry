module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderOppositeBusemann
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.OppositeSumDifferentiability

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Metric

abbrev CylinderBusemannDifferentiability.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderBusemannDifferentiability.Cyl3 := CylinderBusemannDifferentiability.Sphere3 × ℝ
abbrev CylinderBusemannDifferentiability.ICyl3 := (𝓡 2).prod 𝓘(ℝ)

private local instance : NeZero
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_differentiable_opposite_busemann_functions_on_cylinder
    (g : SmoothRiemannianMetric CylinderBusemannDifferentiability.ICyl3 CylinderBusemannDifferentiability.Cyl3)
    (hcomplete : RiemannianMetricComplete g)
    (hRic : ∀ y : CylinderBusemannDifferentiability.Cyl3, ∀ v : TangentSpace CylinderBusemannDifferentiability.ICyl3 y, 0 ≤ ricciTensor g y v v) :
    ∃ gamma : ℝ → CylinderBusemannDifferentiability.Cyl3,
      ContMDiff 𝓘(ℝ, ℝ) CylinderBusemannDifferentiability.ICyl3 ∞ gamma ∧ IsGeodesic g gamma ∧
      (gamma 0).2 = 0 ∧
      (∀ s t : ℝ,
        riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : CylinderBusemannDifferentiability.Cyl3 → ℝ := fun y ↦ ⨅ t : ℝ,
        (riemannianEDistOf g y (gamma t)).toReal - t
      let bminus : CylinderBusemannDifferentiability.Cyl3 → ℝ := fun y ↦ ⨅ t : ℝ,
        (riemannianEDistOf g y (gamma (-t))).toReal - t
      Continuous bplus ∧ Continuous bminus ∧
      (∀ s : ℝ, bplus (gamma s) = -s ∧ bminus (gamma s) = s) ∧
      (∀ y : CylinderBusemannDifferentiability.Cyl3, bplus y + bminus y = 0) ∧
      MDifferentiable CylinderBusemannDifferentiability.ICyl3 𝓘(ℝ, ℝ) bplus ∧ MDifferentiable CylinderBusemannDifferentiability.ICyl3 𝓘(ℝ, ℝ) bminus := by
  have hsphereConnected : IsConnected
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderBusemannDifferentiability.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace CylinderBusemannDifferentiability.Cyl3 := inferInstance
  obtain ⟨gamma, hsmooth, hgeo, hheight, hline, hplusCont, hminusCont, hsigned, hsum⟩ :=
    exists_opposite_busemann_functions_on_cylinder g hcomplete hRic
  have hdiff := intrinsic_busemann_mdifferentiable_of_opposite_sum_zero
    g hcomplete hRic gamma hline hsum
  exact ⟨gamma, hsmooth, hgeo, hheight, hline, hplusCont, hminusCont,
    hsigned, hsum, hdiff.1, hdiff.2⟩

end DifferentialGeometry.Geometry.Metric

end
