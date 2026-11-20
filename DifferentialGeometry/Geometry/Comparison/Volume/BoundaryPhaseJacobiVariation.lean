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

end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N] [interiorT2 : T2Space N]

theorem boundary_phase_local_variation_jacobi (g : SmoothRiemannianMetric I N)
    (W : Opens E) (σ : E → TangentBundle I N)
    (hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W) (v₀ w : E) (hv₀ : v₀ ∈ W) :
    ∃ ζ : ℝ → TangentBundle I N,
      ContMDiff 𝓘(ℝ) I.tangent ∞ ζ ∧ ζ 0 = σ v₀ ∧
      ζ =ᶠ[𝓝 (0 : ℝ)] (fun s : ℝ => σ (v₀ + s • w)) ∧
      ∀ t : ℝ, (ζ 0, t) ∈ g.geodesicFlowDomain →
        IsJacobiAt g (fun s => boundaryFlowVariation g ζ 0 s)
          (boundaryFlowJacobiField g ζ) t ∧
        ContMDiffAt 𝓘(ℝ) I.tangent ∞
          (fun s => (⟨boundaryFlowVariation g ζ 0 s,
            boundaryFlowJacobiField g ζ s⟩ : TangentBundle I N)) t := by
  let D : Set ℝ := {s | v₀ + s • w ∈ W}
  have hDopen : IsOpen D := W.isOpen.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hDzero : (0 : ℝ) ∈ D := by
    change v₀ + (0 : ℝ) • w ∈ W
    simpa only [zero_smul, add_zero] using hv₀
  obtain ⟨φ, hφ, hφid, hrange⟩ :=
    DifferentialGeometry.exists_contDiff_eventuallyEq_id_range_subset
      (hDopen.mem_nhds hDzero)
  let curve : ℝ → E := fun s => v₀ + φ s • w
  have hcurve : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ curve :=
    (contDiff_const.add (hφ.smul contDiff_const)).contMDiff
  have hcurveW (s : ℝ) : curve s ∈ W := hrange ⟨s, rfl⟩
  let ζ : ℝ → TangentBundle I N := fun s => σ (curve s)
  have hζ : ContMDiff 𝓘(ℝ) I.tangent ∞ ζ := by
    intro s
    exact (hσ.contMDiffAt (W.isOpen.mem_nhds (hcurveW s))).comp s hcurve.contMDiffAt
  have hzero : ζ 0 = σ v₀ := by
    simp only [ζ, curve, hφid.eq_of_nhds, id_eq, zero_smul, add_zero]
  have hev : ζ =ᶠ[𝓝 (0 : ℝ)] (fun s : ℝ => σ (v₀ + s • w)) := by
    filter_upwards [hφid] with s hs
    simp only [ζ, curve, hs, id_eq]
  refine ⟨ζ, hζ, hzero, hev, ?_⟩
  intro t ht
  exact ⟨boundaryFlowJacobiAt g ζ hζ t ht, boundaryFlowJacobi_smooth g ζ hζ t ht⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
