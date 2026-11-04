module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryJointJacobiFrame
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseJacobiLinearFrame
public import DifferentialGeometry.Geometry.Geodesic.Flow.Phase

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

theorem boundaryBirth_phase_initial_frame (g : SmoothRiemannianMetric I M) :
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
          (∀ u ∈ W, ((σ u).snd : E) =
            curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) ∧
          ∀ u ∈ W, ∀ w : E,
            (boundaryPhaseJacobiLinear k σ u 0 w : E) =
                boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u a w ∧
              covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                  (fun r => boundaryPhaseJacobiLinear k σ u r w) 0 =
                covDerivAlong k (fun r => ρ (u, r))
                  (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r w) a := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let _interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let _interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hgeo v₀ a hva
  obtain ⟨σ, W, ε, hv, hε, hσ, hbase, hvel, hmatch, hinit⟩ :=
    DifferentialGeometry.Geometry.Riemannian.Geodesic.exists_geodesicFlowPhase_eqOn
      (g := k) (V := V) (ρ := ρ) hρ hgeo hva
  refine ⟨σ, W, ε, hv, hε, hσ, hbase, ?_, hvel, hinit⟩
  intro v hv s hs
  obtain ⟨hdom, hpoint, hjac⟩ := hmatch v hv s hs
  exact ⟨hdom, hpoint, hjac⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
