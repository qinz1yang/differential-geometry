module

public import DifferentialGeometry.Analysis.Elliptic.Barrier.StrongMinimumUpperSupport
public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderBusemannSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Metric

abbrev CylinderOppositeBusemann.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderOppositeBusemann.Cyl3 := CylinderOppositeBusemann.Sphere3 × ℝ
abbrev CylinderOppositeBusemann.ICyl3 := (𝓡 2).prod 𝓘(ℝ)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_opposite_busemann_functions_on_cylinder
    (g : SmoothRiemannianMetric CylinderOppositeBusemann.ICyl3 CylinderOppositeBusemann.Cyl3)
    (hcomplete : RiemannianMetricComplete g)
    (hRic : ∀ y : CylinderOppositeBusemann.Cyl3, ∀ v : TangentSpace CylinderOppositeBusemann.ICyl3 y, 0 ≤ ricciTensor g y v v) :
    ∃ gamma : ℝ → CylinderOppositeBusemann.Cyl3,
      ContMDiff 𝓘(ℝ, ℝ) CylinderOppositeBusemann.ICyl3 ∞ gamma ∧ IsGeodesic g gamma ∧
      (gamma 0).2 = 0 ∧
      (∀ s t : ℝ,
        riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : CylinderOppositeBusemann.Cyl3 → ℝ := fun x ↦
        ⨅ t : ℝ, (riemannianEDistOf g x (gamma t)).toReal - t
      let bminus : CylinderOppositeBusemann.Cyl3 → ℝ := fun x ↦
        ⨅ t : ℝ, (riemannianEDistOf g x (gamma (-t))).toReal - t
      Continuous bplus ∧ Continuous bminus ∧
      (∀ s : ℝ, bplus (gamma s) = -s ∧ bminus (gamma s) = s) ∧
      (∀ x : CylinderOppositeBusemann.Cyl3, bplus x + bminus x = 0) := by
  have hsphereConnected : IsConnected
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderOppositeBusemann.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace CylinderOppositeBusemann.Cyl3 := inferInstance
  obtain ⟨gamma, hsmooth, hgeo, hheight, hline, hdata⟩ :=
    exists_opposite_busemann_sum_upper_supports_on_cylinder g hcomplete hRic
  rcases hdata with ⟨hplusCont, hminusCont, hsigned, huCont, hnonneg, hzero, hsupport⟩
  refine ⟨gamma, hsmooth, hgeo, hheight, hline, hplusCont, hminusCont, hsigned, ?_⟩
  exact DifferentialGeometry.Analysis.eq_zero_of_laplacian_upper_supports g _
    huCont hnonneg hsupport (gamma 0) (hzero 0)

end DifferentialGeometry.Geometry.Metric

end
