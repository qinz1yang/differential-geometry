import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Variation
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray
import DifferentialGeometry.Geometry.Geodesic.Jacobi.FlowVariation

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N] [interiorT2 : T2Space N]

def boundaryFlowVariation (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (s t : ℝ) : N := (g.geodesicFlow (σ s) t).proj

noncomputable def boundaryFlowJacobiField (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (t : ℝ) : TangentSpace I (boundaryFlowVariation g σ 0 t) :=
  mfderiv 𝓘(ℝ) I (fun s => boundaryFlowVariation g σ s t) 0 1

theorem boundaryFlowJacobiAt (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ)
    (t₀ : ℝ) (ht₀ : (σ 0, t₀) ∈ g.geodesicFlowDomain) :
    IsJacobiAt g (fun t => boundaryFlowVariation g σ 0 t)
      (boundaryFlowJacobiField g σ) t₀ := by
  change IsJacobiAt g (fun t => (g.geodesicFlow (σ 0) t).proj)
    (fun t => mfderiv 𝓘(ℝ) I (fun s => (g.geodesicFlow (σ s) t).proj) 0 1) t₀
  exact isJacobiAt_geodesicFlowVariation g σ hσ t₀ ht₀

theorem boundaryFlowJacobi_fiber (g : SmoothRiemannianMetric I N) (p : N)
    (u w : TangentSpace I p) (t₀ : ℝ)
    (ht₀ : ((⟨p, u⟩ : TangentBundle I N), t₀) ∈ g.geodesicFlowDomain) :
    IsJacobiAt g
      (fun t => boundaryFlowVariation g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) 0 t)
      (boundaryFlowJacobiField g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N))) t₀ := by
  let σ : ℝ → TangentBundle I N := fun s => ⟨p, u + s • w⟩
  have hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ :=
    (DifferentialGeometry.contMDiff_tangentFiber (I := I) p).comp
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
  have hdom : (σ 0, t₀) ∈ g.geodesicFlowDomain := by
    simpa only [σ, zero_smul, add_zero] using ht₀
  have hjac := boundaryFlowJacobiAt g σ hσ t₀ hdom
  exact hjac

omit interiorT2 in
theorem boundaryFlowJacobi_fiber_zero (g : SmoothRiemannianMetric I N) (p : N)
    (u w : TangentSpace I p) :
    (boundaryFlowJacobiField g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) 0 : E) = 0 := by
  have hcurve : (fun s : ℝ => (g.geodesicFlow (⟨p, u + s • w⟩ : TangentBundle I N) 0).proj) =
      fun _s : ℝ => p := by
    funext s
    exact congrArg (fun z : TangentBundle I N => z.proj)
      (g.geodesicFlow_zero (r := ⊤) le_top (⟨p, u + s • w⟩ : TangentBundle I N))
  have hvalue := congrArg (fun f : ℝ → N => (mfderiv 𝓘(ℝ) I f 0 (1 : ℝ) : E)) hcurve
  have hconstant : (mfderiv 𝓘(ℝ) I (fun _s : ℝ => p) 0 (1 : ℝ) : E) = 0 := by
    rw [mfderiv_const]
    rfl
  exact hvalue.trans hconstant

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
