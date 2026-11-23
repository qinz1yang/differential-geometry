module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryFlowJacobi
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorEquation
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalPhaseSeed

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

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundary_original_phase_angular_jacobi (g : SmoothRiemannianMetric I M)
    (V : Opens (E × ℝ)) (R : E × ℝ → M)
    (hR : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ R V)
    (henter : ∀ q ∈ V, I.IsInteriorPoint (R q))
    (hgeo : ∀ q ∈ V, HasGeodesicEquationAt g (fun t => R (q.1, t)) q.2)
    (v₀ : E) (a : ℝ) (hva : (v₀, a) ∈ V) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ seed : TangentBundle 𝓘(ℝ, E) U, ∃ ε : ℝ, 0 < ε ∧
      ∀ w : E, ∃ ζ : ℝ → TangentBundle 𝓘(ℝ, E) U,
      ζ 0 = seed ∧ ContMDiff 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞ ζ ∧
      (∀ t ∈ Metric.ball (0 : ℝ) ε,
        (ζ 0, t) ∈ k.geodesicFlowDomain ∧
        ((boundaryFlowVariation k ζ 0 t : U) : M) = R (v₀, t + a) ∧
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (boundaryFlowVariation k ζ 0 t)
          (boundaryFlowJacobiField k ζ t) : E) =
          mfderiv 𝓘(ℝ) I (fun s : ℝ => R (v₀ + s • w, t + a)) 0 (1 : ℝ)) ∧
      ∀ t : ℝ, (ζ 0, t) ∈ k.geodesicFlowDomain →
        IsJacobiAt k (fun s => boundaryFlowVariation k ζ 0 s)
          (boundaryFlowJacobiField k ζ) t ∧
        ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun s => (⟨boundaryFlowVariation k ζ 0 s,
            boundaryFlowJacobiField k ζ s⟩ : TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨σ, W, ε, hW, hε, hσ, _hbase, hmatch⟩ :=
    boundary_original_phase_flow_matches g V R hR henter hgeo v₀ a hva
  refine ⟨σ v₀, ε, hε, ?_⟩
  intro w
  obtain ⟨ζ, hζ, hζzero, hζgerm, hJac⟩ :=
    boundary_phase_local_variation_jacobi k W σ hσ v₀ w hW
  let D : Set ℝ := {s | v₀ + s • w ∈ W}
  have hDopen : IsOpen D := W.isOpen.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hDzero : (0 : ℝ) ∈ D := by
    change v₀ + (0 : ℝ) • w ∈ W
    simpa only [zero_smul, add_zero] using hW
  have hrange : ∀ᶠ s in 𝓝 (0 : ℝ), v₀ + s • w ∈ W := hDopen.mem_nhds hDzero
  have hpointGerm (t : ℝ) (ht : t ∈ Metric.ball 0 ε) :
      (fun s => ((boundaryFlowVariation k ζ s t : U) : M)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => R (v₀ + s • w, t + a)) := by
    filter_upwards [hζgerm, hrange] with s hs hsw
    change ((k.geodesicFlow (ζ s) t).proj : M) = R (v₀ + s • w, t + a)
    rw [hs]
    exact (hmatch (v₀ + s • w) hsw t ht).2
  have hval := DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val
    I ∞ (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  have hproj : ContMDiff (𝓘(ℝ, E)).tangent 𝓘(ℝ, E) ∞
      (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) U → U) :=
    contMDiff_proj (TangentSpace 𝓘(ℝ, E) : U → Type _)
  have hfoot := hproj.comp_contMDiffOn (k.contMDiffOn_geodesicFlow (r := ⊤) le_top)
  have kopen := k.isOpen_geodesicFlowDomain (r := ⊤) le_top
  refine ⟨ζ, hζzero, hζ, ?_, hJac⟩
  intro t ht
  have hdom : (ζ 0, t) ∈ k.geodesicFlowDomain := by
    rw [hζzero]
    exact (hmatch v₀ hW t ht).1
  have hpoint : ((boundaryFlowVariation k ζ 0 t : U) : M) = R (v₀, t + a) := by
    simpa only [zero_smul, add_zero] using (hpointGerm t ht).eq_of_nhds
  have hphase : ContMDiff 𝓘(ℝ) ((𝓘(ℝ, E)).tangent.prod 𝓘(ℝ)) ∞
      (fun s : ℝ => (ζ s, t)) := hζ.prodMk contMDiff_const
  have hnew : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun s => boundaryFlowVariation k ζ s t) 0 :=
    (hfoot.contMDiffAt (kopen.mem_nhds hdom)).comp (f := fun s : ℝ => (ζ s, t)) 0
      hphase.contMDiffAt
  have hvalAt : MDifferentiableAt 𝓘(ℝ, E) I (Subtype.val : U → M)
      (boundaryFlowVariation k ζ 0 t) :=
    (hval.contMDiffAt (x := boundaryFlowVariation k ζ 0 t)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ) hvalAt (hnew.mdifferentiableAt (by simp))
  have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
  have hchain : (mfderiv 𝓘(ℝ) I (fun s => ((boundaryFlowVariation k ζ s t : U) : M))
      0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (boundaryFlowVariation k ζ 0 t)
        (boundaryFlowJacobiField k ζ t) := happ
  have hder : mfderiv 𝓘(ℝ) I (fun s => ((boundaryFlowVariation k ζ s t : U) : M)) 0 =
      mfderiv 𝓘(ℝ) I (fun s : ℝ => R (v₀ + s • w, t + a)) 0 :=
    (hpointGerm t ht).mfderiv_eq
  have hderApplied := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hder
  exact ⟨hdom, hpoint, hchain.symm.trans hderApplied⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
