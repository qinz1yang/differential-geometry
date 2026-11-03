module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryFlowJacobi

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N] [interiorT2 : T2Space N]

theorem boundaryFlowJacobi_smooth (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ)
    (t₀ : ℝ) (ht₀ : (σ 0, t₀) ∈ g.geodesicFlowDomain) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨boundaryFlowVariation g σ 0 t,
        boundaryFlowJacobiField g σ t⟩ : TangentBundle I N)) t₀ := by
  change ContMDiffAt 𝓘(ℝ) I.tangent ∞
    (fun t => (⟨(g.geodesicFlow (σ 0) t).proj,
      mfderiv 𝓘(ℝ) I (fun s => (g.geodesicFlow (σ s) t).proj) 0 1⟩ : TangentBundle I N)) t₀
  exact DifferentialGeometry.Geometry.Riemannian.Geodesic.contMDiffAt_geodesicFlowVariation
    g σ hσ t₀ ht₀

theorem boundaryFlowJacobi_fiber_smooth (g : SmoothRiemannianMetric I N) (p : N)
    (u w : TangentSpace I p) (t₀ : ℝ)
    (ht₀ : ((⟨p, u⟩ : TangentBundle I N), t₀) ∈ g.geodesicFlowDomain) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨boundaryFlowVariation g
        (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) 0 t,
        boundaryFlowJacobiField g
          (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) t⟩ : TangentBundle I N)) t₀ := by
  let σ : ℝ → TangentBundle I N := fun s => ⟨p, u + s • w⟩
  have hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ :=
    (DifferentialGeometry.contMDiff_tangentFiber (I := I) p).comp
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
  have hdom : (σ 0, t₀) ∈ g.geodesicFlowDomain := by
    simpa only [σ, zero_smul, add_zero] using ht₀
  exact boundaryFlowJacobi_smooth g σ hσ t₀ hdom

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
