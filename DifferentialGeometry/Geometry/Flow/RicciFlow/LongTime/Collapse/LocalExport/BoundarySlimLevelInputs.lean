module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelOrientation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalSlimValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Geometry.Fibration.OriginalSlabs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

namespace SlimCentreOn

theorem standard_level_embedding (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) (oM : DifferentialGeometry.ManifoldOrientation (𝓡 3) X 3) :
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : ClosureSphere.{0} → X,
      IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a}) ∨
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : Topology.Torus → X,
      IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a}) := by
  have hr := hρ j
  have hball1e6 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (10 ^ 6 * Δ) =
      @ball X mX.toPseudoMetricSpace j ((10 ^ 6 * Δ) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((10 ^ 6 * Δ) * ρ j)
    have hrad : (ρ j)⁻¹ * ((10 ^ 6 * Δ) * ρ j) = (10 ^ 6 * Δ) := by field_simp
    simpa [hrad] using h
  have hset : ∀ a : ℝ, {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace
      j (10 ^ 6 * Δ) ∧ c.coord x = a} =
        {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a} := by
    intro a
    ext x
    exact and_congr_left' (Set.ext_iff.mp hball1e6 x)
  let P := c.zeroLevelChart
  let PM := c.model
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  obtain ⟨Q⟩ := SlimProductModel.nonempty_slimSurfaceFactor_of_oriented_source hK hΔ PM oM
  rcases P.toSlimChart.exists_standard_level_embedding.{0} hK hΔ PM Q with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e, he, hre⟩ := h a ha
    exact ⟨e, he, hre.trans (hset a)⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨e, he, hre⟩ := h a ha
    exact ⟨e, he, hre.trans (hset a)⟩

end SlimCentreOn

end DifferentialGeometry.Geometry.Collapse
