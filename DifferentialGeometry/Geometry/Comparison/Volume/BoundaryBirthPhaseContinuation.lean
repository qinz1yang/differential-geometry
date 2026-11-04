module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryJointJacobiFrame
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseJacobiLinearFrame
public import DifferentialGeometry.Geometry.Geodesic.Flow.Phase
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirth_phase_continuation (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let _interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let _interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ V : Opens (E × ℝ), ∀ ρ : E × ℝ → U,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V →
      (∀ q ∈ V, HasGeodesicEquationAt k (fun r => ρ (q.1, r)) q.2) →
      ∀ (v₀ : E) (a : ℝ), (v₀, a) ∈ V →
        ∃ σ : E → TangentBundle 𝓘(ℝ, E) U, ∃ W : Opens E, ∃ ε : ℝ,
          v₀ ∈ W ∧ 0 < ε ∧ ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
          (∀ v ∈ W, (v, a) ∈ V ∧ (σ v).proj = ρ (v, a)) ∧
          (∀ v ∈ W, ∀ s ∈ Metric.ball (0 : ℝ) ε,
            (σ v, s) ∈ k.geodesicFlowDomain ∧
            boundaryPhasePoint k σ v s = ρ (v, s + a) ∧
            ∀ w : E, (boundaryPhaseJacobiLinear k σ v s w : E) =
              boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v (s + a) w) ∧
          ∀ v ∈ W, ∀ w : E, ∀ t : ℝ, (σ v, t) ∈ k.geodesicFlowDomain →
            IsJacobiAt k (fun r => boundaryPhasePoint k σ v r)
                (fun r => boundaryPhaseJacobiLinear k σ v r w) t ∧
              ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                (fun r => (⟨boundaryPhasePoint k σ v r,
                  boundaryPhaseJacobiLinear k σ v r w⟩ : TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let _interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let _interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hgeo v₀ a hva
  obtain ⟨σ, W, ε, hv, hε, hσ, hbase, _hvel, hmatch, _hinit⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Geodesic.exists_geodesicFlowPhase_eqOn
      (g := k) (V := V) (ρ := ρ) hρ hgeo hva
  refine ⟨σ, W, ε, hv, hε, hσ, hbase, ?_, ?_⟩
  · intro v hv s hs
    obtain ⟨hdom, hpoint, hjac⟩ := hmatch v hv s hs
    exact ⟨hdom, hpoint, hjac⟩
  · intro v hv w t ht
    exact DifferentialGeometry.Geometry.Riemannian.Geodesic.isJacobiAt_geodesicFlowPhase
      (g := k) (W := W) (σ := σ) hσ hv w t ht

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
