module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorEquation
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalPhaseSeed
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseJacobiLinearFrame

public section

section BoundaryOriginalLinearJacobi

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundary_original_phase_linear_jacobi (g : SmoothRiemannianMetric I M)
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
    ∃ σ : E → TangentBundle 𝓘(ℝ, E) U, ∃ W : Opens E, ∃ ε : ℝ,
      v₀ ∈ W ∧ 0 < ε ∧ ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
      (∀ t ∈ Metric.ball (0 : ℝ) ε,
        (σ v₀, t) ∈ k.geodesicFlowDomain ∧
        ((boundaryPhasePoint k σ v₀ t : U) : M) = R (v₀, t + a) ∧
        ∀ w : E,
          (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) (boundaryPhasePoint k σ v₀ t)
            (boundaryPhaseJacobiLinear k σ v₀ t w) : E) =
            mfderiv 𝓘(ℝ, E) I (fun v => R (v, t + a)) v₀ w) ∧
      ∀ w : E, ∀ t : ℝ, (σ v₀, t) ∈ k.geodesicFlowDomain →
        Variation.Jacobi.IsJacobiAt k (fun s => boundaryPhasePoint k σ v₀ s)
          (fun s => boundaryPhaseJacobiLinear k σ v₀ s w) t ∧
        ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun s => (⟨boundaryPhasePoint k σ v₀ s,
            boundaryPhaseJacobiLinear k σ v₀ s w⟩ : TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨σ, W, ε, hW, hε, hσ, _hbase, hmatch⟩ :=
    boundary_original_phase_flow_matches g V R hR henter hgeo v₀ a hva
  refine ⟨σ, W, ε, hW, hε, hσ, ?_,
    boundaryPhaseJacobiLinear_jacobi k W σ hσ v₀ hW⟩
  intro t ht
  have hdom := (hmatch v₀ hW t ht).1
  have hpoint := (hmatch v₀ hW t ht).2
  refine ⟨hdom, hpoint, ?_⟩
  intro w
  have hnew := boundaryPhasePoint_smoothAt k W σ hσ v₀ t hW hdom
  have hval := DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val
    I ∞ (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  have hvalAt := (hval.contMDiffAt (x := boundaryPhasePoint k σ v₀ t)).mdifferentiableAt
    (by simp)
  have hcomp := mfderiv_comp v₀ hvalAt (hnew.mdifferentiableAt (by simp))
  have happ := congrArg (fun A : E →L[ℝ] E => A w) hcomp
  have hgerm : (fun v => ((boundaryPhasePoint k σ v t : U) : M)) =ᶠ[𝓝 v₀]
      (fun v => R (v, t + a)) := by
    filter_upwards [W.isOpen.mem_nhds hW] with v hv
    exact (hmatch v hv t ht).2
  have hder : mfderiv 𝓘(ℝ, E) I
      (fun v => ((boundaryPhasePoint k σ v t : U) : M)) v₀ =
      mfderiv 𝓘(ℝ, E) I (fun v => R (v, t + a)) v₀ := hgerm.mfderiv_eq
  exact happ.symm.trans (congrArg (fun A : E →L[ℝ] E => A w) hder)

end DifferentialGeometry.Geometry.Comparison.Volume

end

end BoundaryOriginalLinearJacobi

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundary_original_phase_density_jacobi (g : SmoothRiemannianMetric I M)
    (V : Opens (E × ℝ)) (R : E × ℝ → M)
    (hR : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ R V)
    (henter : ∀ q ∈ V, I.IsInteriorPoint (R q))
    (hgeo : ∀ q ∈ V, HasGeodesicEquationAt g (fun t => R (q.1, t)) q.2)
    (v₀ : E) (a : ℝ) (hva : (v₀, a) ∈ V) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ σ : E → TangentBundle 𝓘(ℝ, E) U, ∃ W : Opens E, ∃ ε : ℝ,
      v₀ ∈ W ∧ 0 < ε ∧ ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
      (∀ e : Fin 2 → E, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        (σ v₀, t) ∈ k.geodesicFlowDomain ∧
        ((boundaryPhasePoint k σ v₀ t : U) : M) = R (v₀, t + a) ∧
        curveDensity g (fun r => R (v₀, r + a))
          (fun i r => mfderiv 𝓘(ℝ, E) I (fun v => R (v, r + a)) v₀ (e i)) t =
          curveDensity k (fun r => boundaryPhasePoint k σ v₀ r)
            (fun i r => boundaryPhaseJacobiLinear k σ v₀ r (e i)) t) ∧
      ∀ w : E, ∀ t : ℝ, (σ v₀, t) ∈ k.geodesicFlowDomain →
        Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ v₀ r)
          (fun r => boundaryPhaseJacobiLinear k σ v₀ r w) t ∧
        ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun r => (⟨boundaryPhasePoint k σ v₀ r,
            boundaryPhaseJacobiLinear k σ v₀ r w⟩ : TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨σ, W, ε, hW, hε, hσ, hmatch, hJac⟩ :=
    boundary_original_phase_linear_jacobi g V R hR henter hgeo v₀ a hva
  refine ⟨σ, W, ε, hW, hε, hσ, ?_, hJac⟩
  intro e t ht
  obtain ⟨hdom, hpoint, hder⟩ := hmatch t ht
  refine ⟨hdom, hpoint, ?_⟩
  unfold curveDensity
  apply congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt A.det)
  ext i j
  simp only [curveGram, Matrix.of_apply]
  have hmetric := boundaryInteriorAtlasMetric_inner g (boundaryPhasePoint k σ v₀ t)
    (boundaryPhaseJacobiLinear k σ v₀ t (e i)) (boundaryPhaseJacobiLinear k σ v₀ t (e j))
  rw [hder (e i), hder (e j)] at hmetric
  rw [hpoint] at hmetric
  exact hmetric.symm

end DifferentialGeometry.Geometry.Comparison.Volume
