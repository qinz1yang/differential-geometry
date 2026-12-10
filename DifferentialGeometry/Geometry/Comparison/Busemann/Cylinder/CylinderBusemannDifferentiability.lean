module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderOppositeBusemann
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.OppositeSumDifferentiability
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderBusemann
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannUnitSupport
public import DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder.CylinderMinimizingLine
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedRay

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

abbrev CylinderBusemannDifferentiability.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderBusemannDifferentiability.Cyl3 := CylinderBusemannDifferentiability.Sphere3 × ℝ
abbrev CylinderBusemannDifferentiability.ICyl3 := (𝓡 2).prod 𝓘(ℝ)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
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
  have hdiff := Busemann.Ray.intrinsic_busemann_mdifferentiable_of_opposite_sum_zero
    g hcomplete hRic gamma hline hsum
  exact ⟨gamma, hsmooth, hgeo, hheight, hline, hplusCont, hminusCont,
    hsigned, hsum, hdiff.1, hdiff.2⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.Sphere3 := Metric.sphere (0 : E3) 1
abbrev C := CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.Sphere3 × ℝ
abbrev CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel := (𝓡 2).prod 𝓘(ℝ)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_busemann_unit_upper_supports_on_cylinder
    (g : SmoothRiemannianMetric CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel C) (hcomplete : RiemannianMetricComplete g)
    (hRic : ∀ x : C, ∀ v : TangentSpace CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel x, 0 ≤ ricciTensor g x v v) :
    ∃ gamma : ℝ → C,
      ContMDiff 𝓘(ℝ, ℝ) CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel ∞ gamma ∧ IsGeodesic g gamma ∧
      (gamma 0).2 = 0 ∧
      (∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : C → ℝ := fun y ↦ ⨅ t : ℝ,
        (riemannianEDistOf g y (gamma t)).toReal - t
      let bminus : C → ℝ := fun y ↦ ⨅ t : ℝ,
        (riemannianEDistOf g y (gamma (-t))).toReal - t
      Continuous bplus ∧ Continuous bminus ∧
      (∀ s : ℝ, bplus (gamma s) = -s ∧ bminus (gamma s) = s) ∧
      ∀ x : C, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ (phiPlus phiMinus : C → ℝ) (U : Set C),
          IsOpen U ∧ x ∈ U ∧
          ContMDiffOn CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel 𝓘(ℝ, ℝ) ∞ phiPlus U ∧
          ContMDiffOn CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.CylinderModel 𝓘(ℝ, ℝ) ∞ phiMinus U ∧
          phiPlus x = bplus x ∧ phiMinus x = bminus x ∧
          (∀ y ∈ U, bplus y ≤ phiPlus y) ∧
          (∀ y ∈ U, bminus y ≤ phiMinus y) ∧
          laplacian (leviCivitaConnection g) g phiPlus x ≤ epsilon ∧
          laplacian (leviCivitaConnection g) g phiMinus x ≤ epsilon ∧
          g.inner x (gradientFun g phiPlus x) (gradientFun g phiPlus x) = 1 ∧
          g.inner x (gradientFun g phiMinus x) (gradientFun g phiMinus x) = 1 := by
  have hsphereConnected : IsConnected (Metric.sphere (0 : E3) 1) := by
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderBusemannDifferentiability.CylinderBusemannUnitSupport.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace C := inferInstance
  obtain ⟨gamma, hsmooth, hgeo, hzero, hline, hdata⟩ :=
    exists_busemann_functions_on_cylinder g hcomplete
  rcases hdata with ⟨hp, hm, _hpLip, _hmLip, _hpLimit, _hmLimit, hsigned, _hsum⟩
  have hreverse (s t : ℝ) :
      riemannianEDistOf g (gamma (-s)) (gamma (-t)) = ENNReal.ofReal |s - t| := by
    rw [hline]
    have hneg : -s - -t = -(s - t) := by ring
    rw [hneg, abs_neg]
  refine ⟨gamma, hsmooth, hgeo, hzero, hline, hp, hm, hsigned, ?_⟩
  intro x epsilon hepsilon
  obtain ⟨phiPlus, Uplus, hpOpen, hpMem, hpSmooth, hpEq, hpUpper, hpLap, hpUnit⟩ :=
    Busemann.Ray.busemannFunction_exists_smooth_unit_upper_support g hcomplete hRic
      gamma hline x epsilon hepsilon
  obtain ⟨phiMinus, Uminus, hmOpen, hmMem, hmSmooth, hmEq, hmUpper, hmLap, hmUnit⟩ :=
    Busemann.Ray.busemannFunction_exists_smooth_unit_upper_support g hcomplete hRic
      (fun t : ℝ ↦ gamma (-t)) hreverse x epsilon hepsilon
  exact ⟨phiPlus, phiMinus, Uplus ∩ Uminus, hpOpen.inter hmOpen, ⟨hpMem, hmMem⟩,
    hpSmooth.mono inter_subset_left, hmSmooth.mono inter_subset_right,
    hpEq, hmEq, (fun y hy ↦ hpUpper y hy.1), (fun y hy ↦ hmUpper y hy.2),
    hpLap, hmLap, hpUnit, hmUnit⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

end

end

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Geodesic.Equation
namespace DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

abbrev CylinderBusemannDifferentiability.CylinderCalibratedRay.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3 := CylinderCalibratedRay.Sphere3 × ℝ
abbrev CylinderBusemannDifferentiability.CylinderCalibratedRay.ICyl3 := (𝓡 2).prod 𝓘(ℝ)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_line_and_calibrated_rays_on_cylinder
    (g : SmoothRiemannianMetric CylinderBusemannDifferentiability.CylinderCalibratedRay.ICyl3 CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3) (hcomplete : RiemannianMetricComplete g) :
    ∃ gamma : ℝ → CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3,
      ContMDiff 𝓘(ℝ, ℝ) CylinderBusemannDifferentiability.CylinderCalibratedRay.ICyl3 ∞ gamma ∧ IsGeodesic g gamma ∧ (gamma 0).2 = 0 ∧
      (∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) ∧
      ∀ x : CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3, ∃ sigma : ℝ → CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3,
        ContMDiff 𝓘(ℝ, ℝ) CylinderBusemannDifferentiability.CylinderCalibratedRay.ICyl3 ∞ sigma ∧ IsGeodesic g sigma ∧ sigma 0 = x ∧
        (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
          riemannianEDistOf g (sigma s) (sigma t) = ENNReal.ofReal |s - t|) ∧
        let bplus : CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3 → ℝ := fun y ↦ ⨅ t : ℝ, (riemannianEDistOf g y (gamma t)).toReal - t
        ∀ s : ℝ, 0 ≤ s → bplus (sigma s) = bplus x - s := by
  have hsphereConnected : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderBusemannDifferentiability.CylinderCalibratedRay.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace CylinderBusemannDifferentiability.CylinderCalibratedRay.Cyl3 := inferInstance
  obtain ⟨gamma, hsmooth, hgeo, hzero, hline⟩ := exists_minimizing_line_on_cylinder g hcomplete
  exact ⟨gamma, hsmooth, hgeo, hzero, hline,
    fun x ↦ Busemann.Ray.CalibratedRay.exists_calibrated_ray_of_complete_metric g hcomplete gamma hline x⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

end

end


end
