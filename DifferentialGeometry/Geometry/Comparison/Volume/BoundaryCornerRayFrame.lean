module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleJacobiFrame
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorChartMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryJointJacobiFrame
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.VariationPairing
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryCommonPoleFamily
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseJacobiLinearFrame
public import DifferentialGeometry.Geometry.Geodesic.Flow.Phase
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryBirthRadialPairing
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalPoleContinuity
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseBirthDensity
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOriginalChartNormalFrame
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
public import DifferentialGeometry.Geometry.Geodesic.ParallelNormal
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Curve.Reparametrization
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem boundaryPoleJacobiLinear_wronskian_zero
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w z : E) (t : ℝ)
    (ht : ((⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E), t) ∈ G.geodesicFlowDomain) :
    Variation.Jacobi.jacobiWronskian G (boundaryPoleFlowFamily G y v)
      (fun r => boundaryPoleJacobiLinear (E := E) G y v r w)
      (fun r => boundaryPoleJacobiLinear (E := E) G y v r z) t = 0 := by
  let γ := boundaryPoleFlowFamily G y v
  let s := maximalIntegralCurveInterval G.geodesicSpray
    (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E)
  have hzero : (0 : ℝ) ∈ s := G.mem_geodesicFlowDomain_zero (r := ⊤) le_top _
  have hs : Convex ℝ s := ordConnected_maximalIntegralCurveInterval.convex
  have hfield (u : E) (a : ℝ) (ha : a ∈ s) :
      ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun r => (⟨γ r, boundaryPoleJacobiLinear (E := E) G y v r u⟩ :
          TangentBundle 𝓘(ℝ, E) E)) a :=
    (boundaryPoleJacobiLinear_jacobi (E := E) G y v u a ha).2
  have hγ (a : ℝ) (ha : a ∈ s) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) 1 γ a :=
    ((contMDiff_proj (TangentSpace 𝓘(ℝ, E) : E → Type _)).contMDiffAt.comp a
      (hfield 0 a ha)).of_le (by norm_num)
  have hJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent
        (fun r => (⟨γ r, boundaryPoleJacobiLinear (E := E) G y v r u⟩ :
          TangentBundle 𝓘(ℝ, E) E)) a :=
    (hfield u a ha).mdifferentiableAt (by simp)
  have hDJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent
        (fun r => (⟨γ r, covDerivAlong G γ
          (fun r => boundaryPoleJacobiLinear (E := E) G y v r u) r⟩ :
          TangentBundle 𝓘(ℝ, E) E)) a := by
    have hregular := Derivative.contMDiffAt_covDerivAlong G (m := 1) (n := 2)
      (by norm_num) ((hfield u a ha).of_le (by norm_num))
    exact hregular.mdifferentiableAt (by norm_num)
  have hJac (u : E) (a : ℝ) (ha : a ∈ interior s) :
      Variation.Jacobi.IsJacobiAt G γ (fun r => boundaryPoleJacobiLinear (E := E) G y v r u) a := by
    have ham : a ∈ s := interior_subset ha
    exact (boundaryPoleJacobiLinear_jacobi (E := E) G y v u a ham).1
  exact Variation.Jacobi.jacobiWronskian_eq_zero_of_isJacobiAt G γ
    (fun r => boundaryPoleJacobiLinear (E := E) G y v r w)
    (fun r => boundaryPoleJacobiLinear (E := E) G y v r z)
    hs hγ (hJ w) (hJ z) (hDJ w) (hDJ z) (hJac w) (hJac z) hzero ht
    (boundaryPoleJacobiLinear_initial (E := E) G y v w).1
    (boundaryPoleJacobiLinear_initial (E := E) G y v z).1

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_common_wronskian_frame (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          (∀ q ∈ V, ∀ w : E,
            Variation.Jacobi.IsJacobiAt k (fun r => ρ (q.1, r))
                (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2 ∧
              ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                (fun r => (⟨ρ (q.1, r), boundaryJointJacobiLinear
                  (I := 𝓘(ℝ, E)) ρ q.1 r w⟩ : TangentBundle 𝓘(ℝ, E) U)) q.2) ∧
          (∀ q ∈ V, ∀ w z : E,
            Variation.Jacobi.jacobiWronskian k (fun r => ρ (q.1, r))
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w)
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r z) q.2 = 0) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε, (v, t) ∈ V := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, hbirth⟩ :=
    exists_boundary_common_pole_family g p b hb
  let y := extChartAt I p p
  have hgeo : ∀ q ∈ V, HasGeodesicEquationAt k (fun r => ρ (q.1, r)) q.2 :=
    fun q hq => (hall q hq).2.2.2
  have hpair := boundaryBirthJacobi_covariant_pairing g p G O hG V ρ hρ
    (fun q hq => ⟨(hall q hq).2.1, (hall q hq).2.2.1⟩)
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_, ?_, hbirth⟩
  · intro q hq w
    exact boundaryJointJacobiLinear_jacobi k V ρ hρ hgeo q.1 w q.2 hq
  · intro q hq w z
    let γ := fun r => ρ (q.1, r)
    let Jw := fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w
    let Jz := fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r z
    let Γ := boundaryPoleFlowFamily G y q.1
    let Pw := fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r w
    let Pz := fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r z
    have hleft := hpair q hq w z
    have hright : k.inner (γ q.2) (Jw q.2) (covDerivAlong k γ Jz q.2) =
        G.inner (Γ q.2) (covDerivAlong G Γ Pz q.2) (Pw q.2) :=
      (k.symm (γ q.2) (Jw q.2) (covDerivAlong k γ Jz q.2)).trans (hpair q hq z w)
    have hzero := boundaryPoleJacobiLinear_wronskian_zero G y q.1 w z q.2 (hall q hq).1
    change Variation.Jacobi.jacobiWronskian k γ Jw Jz q.2 = 0
    calc
      _ = G.inner (Γ q.2) (covDerivAlong G Γ Pw q.2) (Pz q.2) -
          G.inner (Γ q.2) (covDerivAlong G Γ Pz q.2) (Pw q.2) :=
        congrArg₂ (fun a b : ℝ => a - b) hleft hright
      _ = Variation.Jacobi.jacobiWronskian G Γ Pw Pz q.2 :=
        congrArg (fun a : ℝ => G.inner (Γ q.2) (covDerivAlong G Γ Pw q.2) (Pz q.2) - a)
          (G.symm (Γ q.2) (covDerivAlong G Γ Pz q.2) (Pw q.2))
      _ = 0 := hzero

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

section NativePhase

variable {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless] {N : Type*} [interiorTopology : TopologicalSpace N]
  [interiorCharts : ChartedSpace H N] [interiorSmooth : IsManifold I ∞ N]
  [interiorT2 : T2Space N]

theorem boundaryPhaseJacobiLinear_wronskian_constant (g : SmoothRiemannianMetric I N)
    (W : Opens E) (σ : E → TangentBundle I N)
    (hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W) (v : E) (hv : v ∈ W)
    (w z : E) (t : ℝ) (ht : (σ v, t) ∈ g.geodesicFlowDomain) :
    Variation.Jacobi.jacobiWronskian g (fun r => boundaryPhasePoint g σ v r)
        (fun r => boundaryPhaseJacobiLinear g σ v r w)
        (fun r => boundaryPhaseJacobiLinear g σ v r z) t =
      Variation.Jacobi.jacobiWronskian g (fun r => boundaryPhasePoint g σ v r)
        (fun r => boundaryPhaseJacobiLinear g σ v r w)
        (fun r => boundaryPhaseJacobiLinear g σ v r z) 0 := by
  let γ := fun r => boundaryPhasePoint g σ v r
  let s := maximalIntegralCurveInterval g.geodesicSpray (σ v)
  have hzero : (0 : ℝ) ∈ s := g.mem_geodesicFlowDomain_zero (r := ⊤) le_top _
  have hs : Convex ℝ s := ordConnected_maximalIntegralCurveInterval.convex
  have hfield (u : E) (a : ℝ) (ha : a ∈ s) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun r => (⟨γ r, boundaryPhaseJacobiLinear g σ v r u⟩ : TangentBundle I N)) a :=
    (boundaryPhaseJacobiLinear_jacobi g W σ hσ v hv u a ha).2
  have hγ (a : ℝ) (ha : a ∈ s) : ContMDiffAt 𝓘(ℝ) I 1 γ a :=
    ((contMDiff_proj (TangentSpace I : N → Type _)).contMDiffAt.comp a
      (hfield 0 a ha)).of_le (by norm_num)
  have hJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun r => (⟨γ r, boundaryPhaseJacobiLinear g σ v r u⟩ : TangentBundle I N)) a :=
    (hfield u a ha).mdifferentiableAt (by simp)
  have hDJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun r => (⟨γ r, covDerivAlong g γ
          (fun r => boundaryPhaseJacobiLinear g σ v r u) r⟩ : TangentBundle I N)) a := by
    have hregular := Derivative.contMDiffAt_covDerivAlong g (m := 1) (n := 2)
      (by norm_num) ((hfield u a ha).of_le (by norm_num))
    exact hregular.mdifferentiableAt (by norm_num)
  have hJac (u : E) (a : ℝ) (ha : a ∈ interior s) :
      Variation.Jacobi.IsJacobiAt g γ (fun r => boundaryPhaseJacobiLinear g σ v r u) a := by
    have ham : a ∈ s := interior_subset ha
    exact (boundaryPhaseJacobiLinear_jacobi g W σ hσ v hv u a ham).1
  exact Variation.Jacobi.jacobiWronskian_eq_of_isJacobiAt g γ
    (fun r => boundaryPhaseJacobiLinear g σ v r w)
    (fun r => boundaryPhaseJacobiLinear g σ v r z)
    hs hγ (hJ w) (hJ z) (hDJ w) (hDJ z) (hJac w) (hJac z) (a := 0) (t := t) hzero ht

end NativePhase

section OriginalBirth

open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Boundary.Model

variable {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_common_phase_wronskian (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ a : ℝ, 0 < a ∧ ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
              ∃ W : Opens E, ∃ ε : ℝ, v ∈ W ∧ 0 < ε ∧
                ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ u ∈ W, (u, a) ∈ V ∧ (σ u).proj = ρ (u, a)) ∧
                (∀ u ∈ W, ∀ r ∈ Metric.ball (0 : ℝ) ε,
                  (σ u, r) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ u r = ρ (u, r + a) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ u r w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) w) ∧
                ∀ u ∈ W, ∀ w z : E, ∀ t : ℝ, (σ u, t) ∈ k.geodesicFlowDomain →
                  Variation.Jacobi.jacobiWronskian k (fun r => boundaryPhasePoint k σ u r)
                    (fun r => boundaryPhaseJacobiLinear k σ u r w)
                    (fun r => boundaryPhaseJacobiLinear k σ u r z) t = 0 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, _hJac, hWr, hbirth⟩ :=
    exists_boundary_common_wronskian_frame g p b hb
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hin
  obtain ⟨δ, hδ, hentry⟩ := hbirth v hin
  let a := δ / 2
  have ha : (v, a) ∈ V := hentry a ⟨by dsimp only [a]; linarith,
    by dsimp only [a]; linarith⟩
  obtain ⟨σ, W, ε, hv, hε, hσ, hseed, hmatch, _hPhaseJac⟩ :=
    boundaryBirth_phase_continuation g V ρ hρ
      (fun q hq => (hall q hq).2.2.2) v a ha
  refine ⟨a, by dsimp only [a]; linarith, σ, W, ε, hv, hε, hσ, hseed, hmatch, ?_⟩
  intro u hu w z t ht
  have hball : (0 : ℝ) ∈ Metric.ball 0 ε := by simpa using hε
  have hcurve : (fun r => boundaryPhasePoint k σ u r) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => ρ (u, r + a)) :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hball)
      (fun r hr => (hmatch u hu r hr).2.1)
  have hcov (d : E) : covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
      (fun r => boundaryPhaseJacobiLinear k σ u r d) 0 =
      covDerivAlong k (fun r => ρ (u, r))
        (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) a := by
    have hfield : ∀ᶠ r in 𝓝 (0 : ℝ), (boundaryPhaseJacobiLinear k σ u r d : E) =
        boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) d :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hball)
        (fun r hr => (hmatch u hu r hr).2.2 d)
    have htransport := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve k
      (fun r => boundaryPhaseJacobiLinear k σ u r d)
      (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) d) hcurve hfield
    have hshift := DifferentialGeometry.Geometry.Connection.ParallelTransport.covDeriv_comp_affine k
      (fun r => ρ (u, r))
      (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) 1 a 0
    have hshiftLiteral : covDerivAlong k (fun r => ρ (u, r + a))
        (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) d) 0 =
        covDerivAlong k (fun r => ρ (u, r))
          (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) a := by
      have hcurveShift : (fun r => ρ (u, 1 * r + a)) =ᶠ[𝓝 (0 : ℝ)]
          (fun r => ρ (u, r + a)) := Eventually.of_forall (fun r =>
        congrArg (fun t : ℝ => ρ (u, t))
          (congrArg (fun t : ℝ => t + a) (one_mul r)))
      have hfieldShift : ∀ᶠ r in 𝓝 (0 : ℝ),
          (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (1 * r + a) d : E) =
            boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) d :=
        Eventually.of_forall (fun r => congrArg
          (fun t : ℝ => (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u t d : E))
          (congrArg (fun t : ℝ => t + a) (one_mul r)))
      have hleft := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve k
        (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (1 * r + a) d)
        (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) d)
        hcurveShift hfieldShift
      have htime : (1 : ℝ) * 0 + a = a := by ring
      have hright : (1 : ℝ) • covDerivAlong k (fun r => ρ (u, r))
          (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) (1 * 0 + a) =
          covDerivAlong k (fun r => ρ (u, r))
            (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) a :=
        (one_smul ℝ _).trans (congrArg (fun t : ℝ =>
          (covDerivAlong k (fun r => ρ (u, r))
            (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d) t : E)) htime)
      exact hleft.symm.trans (hshift.trans hright)
    exact htransport.trans hshiftLiteral
  have hpoint : boundaryPhasePoint k σ u 0 = ρ (u, a) := by
    simpa only [zero_add] using (hmatch u hu 0 hball).2.1
  have hfield (d : E) : (boundaryPhaseJacobiLinear k σ u 0 d : E) =
      boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u a d := by
    exact ((hmatch u hu 0 hball).2.2 d).trans (congrArg
      (fun r : ℝ => (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r d : E))
      (zero_add a))
  let γ := fun r => boundaryPhasePoint k σ u r
  let Jw := fun r => boundaryPhaseJacobiLinear k σ u r w
  let Jz := fun r => boundaryPhaseJacobiLinear k σ u r z
  let γ₀ := fun r => ρ (u, r)
  let Pw := fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r w
  let Pz := fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r z
  have hleft := congrArg₂ (fun x y : E => k.inner (γ 0) x y) (hcov w) (hfield z)
  have hright := congrArg₂ (fun x y : E => k.inner (γ 0) x y) (hfield w) (hcov z)
  have hleftPoint := congrArg (fun x : U => k.inner x
    (covDerivAlong k γ₀ Pw a) (Pz a)) hpoint
  have hrightPoint := congrArg (fun x : U => k.inner x
    (Pw a) (covDerivAlong k γ₀ Pz a)) hpoint
  have hinitial : Variation.Jacobi.jacobiWronskian k γ Jw Jz 0 = Variation.Jacobi.jacobiWronskian k γ₀ Pw Pz a :=
    congrArg₂ (fun x y : ℝ => x - y) (hleft.trans hleftPoint) (hright.trans hrightPoint)
  exact (boundaryPhaseJacobiLinear_wronskian_constant k W σ hσ u hu w z t ht).trans
    (hinitial.trans (hWr (u, a) (hseed u hu).1 w z))

end OriginalBirth

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

section NativePhase

variable {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless] {N : Type*} [interiorTopology : TopologicalSpace N]
  [interiorCharts : ChartedSpace H N] [interiorSmooth : IsManifold I ∞ N]
  [interiorT2 : T2Space N]

theorem boundaryPhaseJacobiLinear_radial_pairing (g : SmoothRiemannianMetric I N)
    (W : Opens E) (σ : E → TangentBundle I N)
    (hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W) (v : E) (hv : v ∈ W)
    (w : E) (t : ℝ) (ht : (σ v, t) ∈ g.geodesicFlowDomain) :
    let γ := fun r => boundaryPhasePoint g σ v r
    let J := fun r => boundaryPhaseJacobiLinear g σ v r w
    g.inner (γ t) (J t) (curveVelocity (I := I) γ t) =
        g.inner (γ 0) (J 0) (curveVelocity (I := I) γ 0) +
          t * g.inner (γ 0) (covDerivAlong g γ J 0) (curveVelocity (I := I) γ 0) ∧
      g.inner (γ t) (covDerivAlong g γ J t) (curveVelocity (I := I) γ t) =
        g.inner (γ 0) (covDerivAlong g γ J 0) (curveVelocity (I := I) γ 0) := by
  dsimp only
  let γ := fun r => boundaryPhasePoint g σ v r
  let s := maximalIntegralCurveInterval g.geodesicSpray (σ v)
  have hzero : (0 : ℝ) ∈ s := g.mem_geodesicFlowDomain_zero (r := ⊤) le_top _
  have hs : Convex ℝ s := ordConnected_maximalIntegralCurveInterval.convex
  have hfield (u : E) (a : ℝ) (ha : a ∈ s) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun r => (⟨γ r, boundaryPhaseJacobiLinear g σ v r u⟩ : TangentBundle I N)) a :=
    (boundaryPhaseJacobiLinear_jacobi g W σ hσ v hv u a ha).2
  have hγ (a : ℝ) (ha : a ∈ s) : ContMDiffAt 𝓘(ℝ) I 2 γ a :=
    ((contMDiff_proj (TangentSpace I : N → Type _)).contMDiffAt.comp a
      (hfield 0 a ha)).of_le (by norm_num)
  have hJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun r => (⟨γ r, boundaryPhaseJacobiLinear g σ v r u⟩ : TangentBundle I N)) a :=
    (hfield u a ha).mdifferentiableAt (by simp)
  have hDJ (u : E) (a : ℝ) (ha : a ∈ s) :
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun r => (⟨γ r, covDerivAlong g γ
          (fun r => boundaryPhaseJacobiLinear g σ v r u) r⟩ : TangentBundle I N)) a := by
    have hregular := Derivative.contMDiffAt_covDerivAlong g (m := 1) (n := 2)
      (by norm_num) ((hfield u a ha).of_le (by norm_num))
    exact hregular.mdifferentiableAt (by norm_num)
  have hJac (u : E) (a : ℝ) (ha : a ∈ interior s) :
      Variation.Jacobi.IsJacobiAt g γ (fun r => boundaryPhaseJacobiLinear g σ v r u) a := by
    have ham : a ∈ s := interior_subset ha
    exact (boundaryPhaseJacobiLinear_jacobi g W σ hσ v hv u a ham).1
  have hgeo : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn g γ
      (interior s) := by
    intro a ha
    have ham : a ∈ s := interior_subset ha
    have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
      g (σ v).proj (σ v).snd
    exact (hi.isGeodesicAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds ham)).hasGeodesicEquationAt
  have hlinear := Variation.Jacobi.inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ
    (fun r => boundaryPhaseJacobiLinear g σ v r w)
    hs hγ hgeo (hJ w) (hDJ w) (hJac w) (a := 0) (t := t) hzero ht
  have hderiv := Variation.Jacobi.inner_covDerivAlong_curveVelocity_eq_of_isJacobiAt g γ
    (fun r => boundaryPhaseJacobiLinear g σ v r w)
    hs hγ hgeo (hJ w) (hDJ w) (hJac w) (a := 0) (t := t) hzero ht
  exact ⟨by simpa only [sub_zero] using hlinear, hderiv⟩

theorem boundaryPhasePoint_velocity (g : SmoothRiemannianMetric I N)
    (σ : E → TangentBundle I N) (v : E) (t : ℝ)
    (ht : (σ v, t) ∈ g.geodesicFlowDomain) :
    (curveVelocity (I := I) (fun r => boundaryPhasePoint g σ v r) t : E) =
      (g.geodesicFlow (σ v) t).snd := by
  have hMF := g.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top ht
  have hh := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hMF.mfderiv
  change (curveVelocity (I := I) (fun r => boundaryPhasePoint g σ v r) t : E) =
    (1 : ℝ) • (g.geodesicFlow (σ v) t).snd at hh
  simpa only [one_smul] using hh

theorem boundaryPhasePoint_velocity_norm (g : SmoothRiemannianMetric I N)
    (σ : E → TangentBundle I N) (v : E) (t : ℝ)
    (ht : (σ v, t) ∈ g.geodesicFlowDomain) :
    g.inner (boundaryPhasePoint g σ v t)
        (curveVelocity (I := I) (fun r => boundaryPhasePoint g σ v r) t)
        (curveVelocity (I := I) (fun r => boundaryPhasePoint g σ v r) t) =
      g.inner (σ v).proj (σ v).snd (σ v).snd := by
  have hv := boundaryPhasePoint_velocity g σ v t ht
  have hm := congrArg₂ (fun x y : E => g.inner (boundaryPhasePoint g σ v t) x y) hv hv
  exact hm.trans (g.inner_geodesicFlow_eq (r := ⊤) le_top (σ v) t ht)

end NativePhase

section OriginalBirth

open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Boundary.Model

variable {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_common_phase_frame (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ a : ℝ, 0 < a ∧ ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
              ∃ W : Opens E, ∃ ε : ℝ, v ∈ W ∧ 0 < ε ∧
                ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ u ∈ W, (u, a) ∈ V ∧ (σ u).proj = ρ (u, a)) ∧
                (∀ u ∈ W, ∀ r ∈ Metric.ball (0 : ℝ) ε,
                  (σ u, r) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ u r = ρ (u, r + a) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ u r w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) w) ∧
                ∀ u ∈ W, ∀ t : ℝ, (σ u, t) ∈ k.geodesicFlowDomain →
                  k.inner (boundaryPhasePoint k σ u t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) =
                    G.inner (extChartAt I p p) u u ∧
                  (∀ w : E, G.inner (extChartAt I p p) w u = 0 →
                    k.inner (boundaryPhasePoint k σ u t) (boundaryPhaseJacobiLinear k σ u t w)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) = 0 ∧
                      k.inner (boundaryPhasePoint k σ u t)
                        (covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                          (fun r => boundaryPhaseJacobiLinear k σ u r w) t)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                        = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k (fun r => boundaryPhasePoint k σ u r)
                    (fun r => boundaryPhaseJacobiLinear k σ u r w)
                    (fun r => boundaryPhaseJacobiLinear k σ u r z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ u r)
                      (fun r => boundaryPhaseJacobiLinear k σ u r w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ u r, boundaryPhaseJacobiLinear k σ u r w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, _hJac, hWr, hbirth⟩ :=
    exists_boundary_common_wronskian_frame g p b hb
  let y := extChartAt I p p
  have hdata : ∀ q ∈ V,
      ((⟨y, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈ G.geodesicFlowDomain ∧
      boundaryPoleFlowFamily G y q.1 q.2 ∈ (O : Set E) ∩ interior (extChartAt I p).target ∧
      (ρ q : M) = (extChartAt I p).symm (boundaryPoleFlowFamily G y q.1 q.2) :=
    fun q hq => ⟨(hall q hq).1, (hall q hq).2.1, (hall q hq).2.2.1⟩
  have hnorm := boundaryBirth_velocity_norm g p G O hG V ρ hρ hdata
  have hbornPair := boundaryBirthJacobi_radial_pairing g p G O hG V ρ hρ hdata
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hin
  obtain ⟨δ, hδ, hentry⟩ := hbirth v hin
  let a := δ / 2
  have ha : (v, a) ∈ V := hentry a ⟨by dsimp only [a]; linarith,
    by dsimp only [a]; linarith⟩
  obtain ⟨σ, W, ε, hv, hε, hσ, hseed, hmatch, hseedVel, hjet⟩ :=
    boundaryBirth_phase_initial_frame g V ρ hρ
      (fun q hq => (hall q hq).2.2.2) v a ha
  refine ⟨a, by dsimp only [a]; linarith, σ, W, ε, hv, hε, hσ, hseed, hmatch, ?_⟩
  intro u hu t ht
  let γ := fun r => boundaryPhasePoint k σ u r
  let γ₀ := fun r => ρ (u, r)
  let J := fun (w : E) (r : ℝ) => boundaryPhaseJacobiLinear k σ u r w
  let P := fun (w : E) (r : ℝ) => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r w
  have hzero := k.geodesicFlow_zero (r := ⊤) le_top (σ u)
  have hpoint : γ 0 = ρ (u, a) :=
    (congrArg (fun x : TangentBundle 𝓘(ℝ, E) U => x.proj) hzero).trans (hseed u hu).2
  have hvelocity : (curveVelocity (I := 𝓘(ℝ, E)) γ 0 : E) =
      curveVelocity (I := 𝓘(ℝ, E)) γ₀ a :=
    (boundaryPhasePoint_velocity k σ u 0
      (k.mem_geodesicFlowDomain_zero (r := ⊤) le_top (σ u))).trans
      ((congrArg (fun x : TangentBundle 𝓘(ℝ, E) U => (x.snd : E)) hzero).trans (hseedVel u hu))
  have hleft (w : E) : k.inner (γ 0) (J w 0) (curveVelocity (I := 𝓘(ℝ, E)) γ 0) =
      a * G.inner y w u := by
    have hm := congrArg₂ (fun x z : E => k.inner (γ 0) x z) (hjet u hu w).1 hvelocity
    have hp := congrArg (fun x : U => k.inner x (P w a)
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) hpoint
    exact (hm.trans hp).trans (hbornPair (u, a) (hseed u hu).1 w).1
  have hright (w : E) : k.inner (γ 0) (covDerivAlong k γ (J w) 0)
      (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = G.inner y w u := by
    have hm := congrArg₂ (fun x z : E => k.inner (γ 0) x z) (hjet u hu w).2 hvelocity
    have hp := congrArg (fun x : U => k.inner x (covDerivAlong k γ₀ (P w) a)
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) hpoint
    exact (hm.trans hp).trans (hbornPair (u, a) (hseed u hu).1 w).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := congrArg₂ (fun x z : E => k.inner (σ u).proj x z)
      (hseedVel u hu) (hseedVel u hu)
    have hp := congrArg (fun x : U => k.inner x
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a) (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) (hseed u hu).2
    exact (boundaryPhasePoint_velocity_norm k σ u t ht).trans
      ((hm.trans hp).trans (hnorm (u, a) (hseed u hu).1))
  · intro w hperp
    have hh := boundaryPhaseJacobiLinear_radial_pairing k W σ hσ u hu w t ht
    have hzeroLeft : k.inner (γ 0) (J w 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 :=
      (hleft w).trans ((congrArg (fun x : ℝ => a * x) hperp).trans (mul_zero a))
    have hzeroRight : k.inner (γ 0) (covDerivAlong k γ (J w) 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 := (hright w).trans hperp
    have hzeroAffine : k.inner (γ 0) (J w 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) +
        t * k.inner (γ 0) (covDerivAlong k γ (J w) 0)
          (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 := by
      calc
        _ = (0 : ℝ) + t * 0 :=
          congrArg₂ (fun x z : ℝ => x + t * z) hzeroLeft hzeroRight
        _ = 0 := by ring
    exact ⟨hh.1.trans hzeroAffine, hh.2.trans hzeroRight⟩
  · intro w z
    have hl := congrArg₂ (fun x z : E => k.inner (γ 0) x z)
      (hjet u hu w).2 (hjet u hu z).1
    have hr := congrArg₂ (fun x z : E => k.inner (γ 0) x z)
      (hjet u hu w).1 (hjet u hu z).2
    have hlp := congrArg (fun x : U => k.inner x (covDerivAlong k γ₀ (P w) a) (P z a)) hpoint
    have hrp := congrArg (fun x : U => k.inner x (P w a) (covDerivAlong k γ₀ (P z) a)) hpoint
    have hinit : Variation.Jacobi.jacobiWronskian k γ (J w) (J z) 0 =
        Variation.Jacobi.jacobiWronskian k γ₀ (P w) (P z) a :=
      congrArg₂ (fun x z : ℝ => x - z) (hl.trans hlp) (hr.trans hrp)
    exact (boundaryPhaseJacobiLinear_wronskian_constant k W σ hσ u hu w z t ht).trans
      (hinit.trans (hWr (u, a) (hseed u hu).1 w z))
  · intro w
    exact boundaryPhaseJacobiLinear_jacobi k W σ hσ u hu w t ht

end OriginalBirth

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_common_pole_initial_frame (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ioo 0 δ,
              ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
              ∃ W : Opens E, ∃ ε : ℝ, v ∈ W ∧ 0 < ε ∧
                ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ u ∈ W, (u, a) ∈ V ∧ (σ u).proj = ρ (u, a)) ∧
                (∀ u ∈ W, ∀ r ∈ Metric.ball (0 : ℝ) ε,
                  (σ u, r) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ u r = ρ (u, r + a) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ u r w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) w) ∧
                (∀ t ∈ Ioo 0 δ, (v, t) ∈ V) ∧
                Tendsto (fun t : ℝ => ((boundaryPhasePoint k σ v (t - a) : U) : M))
                  (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
                (∀ u ∈ W, σ u = DifferentialGeometry.velocityLift
                  (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) ∧
                (∀ t ∈ Ioo 0 δ, (σ v, t - a) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ v (t - a) = ρ (v, t) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ v (t - a) w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v t w) ∧
                (∀ e : Fin 2 → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  Tendsto (fun t : ℝ => Variation.Jacobi.Gram.curveDensity k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2)
                    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) ∧
                ∀ u ∈ W, ∀ t : ℝ, (σ u, t) ∈ k.geodesicFlowDomain →
                  k.inner (boundaryPhasePoint k σ u t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) =
                    G.inner (extChartAt I p p) u u ∧
                  (∀ w : E, G.inner (extChartAt I p p) w u = 0 →
                    k.inner (boundaryPhasePoint k σ u t) (boundaryPhaseJacobiLinear k σ u t w)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) = 0 ∧
                      k.inner (boundaryPhasePoint k σ u t)
                        (covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                          (fun r => boundaryPhaseJacobiLinear k σ u r w) t)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                        = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k (fun r => boundaryPhasePoint k σ u r)
                    (fun r => boundaryPhaseJacobiLinear k σ u r w)
                    (fun r => boundaryPhaseJacobiLinear k σ u r z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ u r)
                      (fun r => boundaryPhaseJacobiLinear k σ u r w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ u r, boundaryPhaseJacobiLinear k σ u r w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, _hJac, hWr, hbirth⟩ :=
    exists_boundary_common_wronskian_frame g p b hb
  let y := extChartAt I p p
  have hdata : ∀ q ∈ V,
      ((⟨y, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈ G.geodesicFlowDomain ∧
      boundaryPoleFlowFamily G y q.1 q.2 ∈ (O : Set E) ∩ interior (extChartAt I p).target ∧
      (ρ q : M) = (extChartAt I p).symm (boundaryPoleFlowFamily G y q.1 q.2) :=
    fun q hq => ⟨(hall q hq).1, (hall q hq).2.1, (hall q hq).2.2.1⟩
  have hnorm := boundaryBirth_velocity_norm g p G O hG V ρ hρ hdata
  have hbornPair := boundaryBirthJacobi_radial_pairing g p G O hG V ρ hρ hdata
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hin
  obtain ⟨δ, hδ, hentry⟩ := hbirth v hin
  let a := δ / 2
  have ha : (v, a) ∈ V := hentry a ⟨by dsimp only [a]; linarith,
    by dsimp only [a]; linarith⟩
  obtain ⟨σ, W, ε, hv, hε, hσ, hseed, hmatch, hseedVel, hjet⟩ :=
    boundaryBirth_phase_initial_frame g V ρ hρ
      (fun q hq => (hall q hq).2.2.2) v a ha
  have haI : a ∈ Ioo 0 δ :=
    ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have hlift (u : E) (hu : u ∈ W) : σ u = DifferentialGeometry.velocityLift
      (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a := by
    apply Bundle.TotalSpace.ext (hseed u hu).2
    exact heq_of_eq (hseedVel u hu)
  have hPole := boundaryPhase_original_birth_limit g p G V ρ hρ
    (fun q hq => (hall q hq).2.2.1) (fun q hq => (hall q hq).2.2.2)
    v δ a σ W hv haI hentry hlift
  have hfullBirth := boundaryBirth_angular_continuation k V ρ hρ
    (fun q hq => (hall q hq).2.2.2) σ W hv haI hentry hlift
  have hlimit := (boundaryPhase_birth_density_limit g p G O hG V ρ hρ
    (fun q hq => ⟨(hall q hq).2.1, (hall q hq).2.2.1⟩)
    (fun q hq => (hall q hq).2.2.2) v δ a σ W hv haI hentry hlift).2
  refine ⟨δ, hδ, a, haI, σ, W, ε, hv, hε, hσ, hseed, hmatch, hentry, hPole, hlift,
    hfullBirth, hlimit, ?_⟩
  intro u hu t ht
  let γ := fun r => boundaryPhasePoint k σ u r
  let γ₀ := fun r => ρ (u, r)
  let J := fun (w : E) (r : ℝ) => boundaryPhaseJacobiLinear k σ u r w
  let P := fun (w : E) (r : ℝ) => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r w
  have hzero := k.geodesicFlow_zero (r := ⊤) le_top (σ u)
  have hpoint : γ 0 = ρ (u, a) :=
    (congrArg (fun x : TangentBundle 𝓘(ℝ, E) U => x.proj) hzero).trans (hseed u hu).2
  have hvelocity : (curveVelocity (I := 𝓘(ℝ, E)) γ 0 : E) =
      curveVelocity (I := 𝓘(ℝ, E)) γ₀ a :=
    (boundaryPhasePoint_velocity k σ u 0
      (k.mem_geodesicFlowDomain_zero (r := ⊤) le_top (σ u))).trans
      ((congrArg (fun x : TangentBundle 𝓘(ℝ, E) U => (x.snd : E)) hzero).trans (hseedVel u hu))
  have hleft (w : E) : k.inner (γ 0) (J w 0) (curveVelocity (I := 𝓘(ℝ, E)) γ 0) =
      a * G.inner y w u := by
    have hm := congrArg₂ (fun x z : E => k.inner (γ 0) x z) (hjet u hu w).1 hvelocity
    have hp := congrArg (fun x : U => k.inner x (P w a)
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) hpoint
    exact (hm.trans hp).trans (hbornPair (u, a) (hseed u hu).1 w).1
  have hright (w : E) : k.inner (γ 0) (covDerivAlong k γ (J w) 0)
      (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = G.inner y w u := by
    have hm := congrArg₂ (fun x z : E => k.inner (γ 0) x z) (hjet u hu w).2 hvelocity
    have hp := congrArg (fun x : U => k.inner x (covDerivAlong k γ₀ (P w) a)
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) hpoint
    exact (hm.trans hp).trans (hbornPair (u, a) (hseed u hu).1 w).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := congrArg₂ (fun x z : E => k.inner (σ u).proj x z)
      (hseedVel u hu) (hseedVel u hu)
    have hp := congrArg (fun x : U => k.inner x
      (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a) (curveVelocity (I := 𝓘(ℝ, E)) γ₀ a)) (hseed u hu).2
    exact (boundaryPhasePoint_velocity_norm k σ u t ht).trans
      ((hm.trans hp).trans (hnorm (u, a) (hseed u hu).1))
  · intro w hperp
    have hh := boundaryPhaseJacobiLinear_radial_pairing k W σ hσ u hu w t ht
    have hzeroLeft : k.inner (γ 0) (J w 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 :=
      (hleft w).trans ((congrArg (fun x : ℝ => a * x) hperp).trans (mul_zero a))
    have hzeroRight : k.inner (γ 0) (covDerivAlong k γ (J w) 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 := (hright w).trans hperp
    have hzeroAffine : k.inner (γ 0) (J w 0)
        (curveVelocity (I := 𝓘(ℝ, E)) γ 0) +
        t * k.inner (γ 0) (covDerivAlong k γ (J w) 0)
          (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 := by
      calc
        _ = (0 : ℝ) + t * 0 :=
          congrArg₂ (fun x z : ℝ => x + t * z) hzeroLeft hzeroRight
        _ = 0 := by ring
    exact ⟨hh.1.trans hzeroAffine, hh.2.trans hzeroRight⟩
  · intro w z
    have hl := congrArg₂ (fun x z : E => k.inner (γ 0) x z)
      (hjet u hu w).2 (hjet u hu z).1
    have hr := congrArg₂ (fun x z : E => k.inner (γ 0) x z)
      (hjet u hu w).1 (hjet u hu z).2
    have hlp := congrArg (fun x : U => k.inner x (covDerivAlong k γ₀ (P w) a) (P z a)) hpoint
    have hrp := congrArg (fun x : U => k.inner x (P w a) (covDerivAlong k γ₀ (P z) a)) hpoint
    have hinit : Variation.Jacobi.jacobiWronskian k γ (J w) (J z) 0 =
        Variation.Jacobi.jacobiWronskian k γ₀ (P w) (P z) a :=
      congrArg₂ (fun x z : ℝ => x - z) (hl.trans hlp) (hr.trans hrp)
    exact (boundaryPhaseJacobiLinear_wronskian_constant k W σ hσ u hu w z t ht).trans
      (hinit.trans (hWr (u, a) (hseed u hu).1 w z))
  · intro w
    exact boundaryPhaseJacobiLinear_jacobi k W σ hσ u hu w t ht

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem geodesicFlowDomain_univ_of_complete
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete G) :
    G.geodesicFlowDomain = univ := by
  let _bundle : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.toRiemannianMetric⟩
  let _continuous : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let := (DifferentialGeometry.inducedEMetricSpace (I := 𝓘(ℝ, E)) G).toPseudoEMetricSpace
  let := ‹PseudoEMetricSpace E›.toUniformSpace
  have hcompleteE : CompleteSpace E := hcomplete.complete
  exact Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ_of_isMetricNorm G
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (I := 𝓘(ℝ, E)) G)

theorem boundaryPoleFlowFamily_complete
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete G)
    (y v : E) :
    (∀ t : ℝ, ((⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E), t) ∈ G.geodesicFlowDomain) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (boundaryPoleFlowFamily G y v) ∧
    IsGeodesicOn (I := 𝓘(ℝ, E)) G (boundaryPoleFlowFamily G y v) univ ∧
    boundaryPoleFlowFamily G y v 0 = y ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (boundaryPoleFlowFamily G y v) 0 1 = v ∧
    ∀ t : ℝ, G.inner (boundaryPoleFlowFamily G y v t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (boundaryPoleFlowFamily G y v) t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (boundaryPoleFlowFamily G y v) t 1) =
      G.inner y v v := by
  have hdom := geodesicFlowDomain_univ_of_complete G hcomplete
  have hmem (t : ℝ) : ((⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E), t) ∈ G.geodesicFlowDomain := by
    rw [hdom]
    exact mem_univ _
  obtain ⟨_hopen, hF⟩ := boundaryPoleFlowFamily_smooth G y
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (boundaryPoleFlowFamily G y v) := by
    intro t
    have hfq := hF.contMDiffAt (_hopen.mem_nhds (show (v, t) ∈ {q : E × ℝ |
      ((⟨y, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈ G.geodesicFlowDomain} from hmem t))
    exact hfq.comp (f := fun s : ℝ => (v, s)) t
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hgeo : IsGeodesicOn (I := 𝓘(ℝ, E)) G (boundaryPoleFlowFamily G y v) univ := by
    intro t _ht
    have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow G y v
    exact (hi.isGeodesicAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds (hmem t))).hasGeodesicEquationAt
  obtain ⟨hzero, hderiv⟩ := boundaryPoleFlowFamily_initial G y v
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (boundaryPoleFlowFamily G y v) 0 1 = v := by
    rw [mfderiv_eq_fderiv, hderiv.hasFDerivAt.fderiv]
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  refine ⟨hmem, hsmooth, hgeo, hzero, hvel, ?_⟩
  intro t
  have hconst := HopfRinow.isGeodesicOn_speedSq_const (I := 𝓘(ℝ, E)) G (s := univ)
    (t₀ := t) (t₁ := 0) isOpen_univ hgeo (hsmooth.of_le (by norm_num)).contMDiffOn (subset_univ _)
  rw [hconst, hvel, hzero]

end Flow

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [DecidableEq ι]

theorem exists_pole_parallel_normal_frame_of_basis
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (τ : ℝ → E) (L : ℝ)
    (hL : 0 < L) (hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) ∞ τ)
    (hgeo : IsGeodesicOn (I := 𝓘(ℝ, E)) G τ (Icc 0 L))
    (e : ι → TangentSpace 𝓘(ℝ, E) (τ 0))
    (heON : ∀ i j, G.inner (τ 0) (e i) (e j) = if i = j then 1 else 0)
    (heperp : ∀ i, G.inner (τ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ 0 1) (e i) = 0) :
    ∃ Z : ι → ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (τ t),
      (∀ i, Z i 0 = e i) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L →
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun s => (⟨τ s, Z i s⟩ : TangentBundle 𝓘(ℝ, E) E)) t) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L → covDerivAlong G τ (Z i) t = 0) ∧
      (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
        G.inner (τ t) (Z i t) (Z j t) = if i = j then 1 else 0) ∧
      (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i,
        G.inner (τ t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ t 1) (Z i t) = 0) := by
  exact Geodesic.exists_parallel_orthonormal_normal_frame (I := 𝓘(ℝ, E)) G τ hL hτ hgeo e heON heperp

end Frame

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [DecidableEq ι]

theorem originalCorner_pole_frame_of_basis
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ v w : E,
      G.inner y v w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y v w)
    (a L : ℝ) (ha : 0 < a) (haL : a < L)
    (ρ : ℝ → DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M))
    (τ : ℝ → E)
    (hρchart : ∀ s ∈ Ioo (-a) (L - a), (ρ s : M) ∈
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source)
    (hcoord : ∀ s ∈ Ioo (-a) (L - a), extChartAt I p (ρ s : M) = τ (s + a))
    (hρO : ∀ s ∈ Ioo (-a) (L - a), τ (s + a) ∈ O)
    (hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) ∞ τ)
    (hgeo : IsGeodesicOn (I := 𝓘(ℝ, E)) G τ (Icc 0 L))
    (hunit : ∀ t, t ∈ Icc (0 : ℝ) L →
      G.inner (τ t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ t 1) = 1)
    (e : ι → TangentSpace 𝓘(ℝ, E) (τ 0))
    (heON : ∀ i j, G.inner (τ 0) (e i) (e j) = if i = j then 1 else 0)
    (heperp : ∀ i, G.inner (τ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ 0 1) (e i) = 0) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞,
    ∃ Z : ι → ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (τ t),
      Φ.source = {z : U | (z : M) ∈
        (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
          extChartAt I p (z : M) ∈ O} ∧
      (∀ z ∈ Φ.source, Φ z = extChartAt I p (z : M)) ∧
      (∀ z ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
        k.inner z v w = G.inner (Φ z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w)) ∧
      (∀ i, Z i 0 = e i) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L →
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun s => (⟨τ s, Z i s⟩ : TangentBundle 𝓘(ℝ, E) E)) t) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L → covDerivAlong G τ (Z i) t = 0) ∧
      (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
        G.inner (τ t) (Z i t) (Z j t) = if i = j then 1 else 0) ∧
      (∀ s, s ∈ Ioo (-a) (L - a) → Φ.symm (τ (s + a)) = ρ s) ∧
      (∀ i s, s ∈ Ioo (-a) (L - a) →
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun r => (⟨Φ.symm (τ (r + a)),
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (r + a)) (Z i (r + a))⟩ :
            TangentBundle 𝓘(ℝ, E) U)) s) ∧
      (∀ i s, s ∈ Ioo (-a) (L - a) →
        covDerivAlong k (fun r => Φ.symm (τ (r + a)))
          (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (r + a)) (Z i (r + a)))
          s = 0) ∧
      (∀ s, s ∈ Ioo (-a) (L - a) → ∀ i j,
        k.inner (Φ.symm (τ (s + a)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (s + a)) (Z i (s + a)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (s + a)) (Z j (s + a))) =
          if i = j then 1 else 0) ∧
      (∀ s, s ∈ Ioo (-a) (L - a) → ∀ i,
        k.inner (Φ.symm (τ (s + a)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (s + a)) (Z i (s + a)))
          (curveVelocity (I := 𝓘(ℝ, E)) (fun r => Φ.symm (τ (r + a))) s) = 0) ∧
      (∀ s, s ∈ Ioo (-a) (L - a) →
        k.inner (Φ.symm (τ (s + a)))
          (curveVelocity (I := 𝓘(ℝ, E)) (fun r => Φ.symm (τ (r + a))) s)
          (curveVelocity (I := 𝓘(ℝ, E)) (fun r => Φ.symm (τ (r + a))) s) = 1) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  let J : Set ℝ := Ioo (-a) (L - a)
  have hL : 0 < L := lt_trans ha haL
  have hzero : (0 : ℝ) ∈ J := by
    dsimp [J]
    constructor <;> linarith
  obtain ⟨Z, hZ0, hZbundle, hZpar, hZON, hZperp⟩ :=
    exists_pole_parallel_normal_frame_of_basis G τ L hL hτ hgeo e heON heperp
  let W : ι → ∀ s, TangentSpace 𝓘(ℝ, E) (τ (s + a)) := fun i s => Z i (s + a)
  have htime (s : ℝ) (hs : s ∈ J) : s + a ∈ Icc (0 : ℝ) L := by
    dsimp [J] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift (s : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun r : ℝ => r + a) s := contMDiffAt_id.add contMDiffAt_const
  have hδ (s : ℝ) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (fun r => τ (r + a)) s :=
    ((hτ.contMDiffAt (x := s + a)).comp s (hshift s)).mdifferentiableAt (by norm_num)
  have hW (i : ι) (s : ℝ) (hs : s ∈ J) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun r => (⟨τ (r + a), W i r⟩ : TangentBundle 𝓘(ℝ, E) E)) s :=
    (hZbundle i (s + a) (htime s hs)).comp s (hshift s)
  have hZdiff (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      DifferentiableAt ℝ (chartRepAt (I := 𝓘(ℝ, E)) τ (Z i) t) t :=
    Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((hZbundle i t ht).of_le (by norm_num))
  have hpar (i : ι) (s : ℝ) (hs : s ∈ J) :
      covDerivAlong G (fun r => τ (r + a)) (W i) s = 0 := by
    have hcomp := Derivative.covDerivAlong_comp G τ (Z i) (fun r => r + a) s
      ((hτ.contMDiffAt (x := s + a)).mdifferentiableAt (by norm_num))
      (hZdiff i (s + a) (htime s hs)) (differentiableAt_id.add_const a)
    have hder : deriv (fun r : ℝ => r + a) s = 1 :=
      ((hasDerivAt_id s).add_const a).deriv
    rw [hZpar i (s + a) (htime s hs), hder] at hcomp
    simpa only [one_smul, smul_zero] using hcomp
  have hvel (s : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (fun r => τ (r + a)) s 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ (s + a) 1 :=
    DifferentialGeometry.Geometry.mfderiv_comp_add_apply_one s a
      ((hτ.contMDiffAt (x := s + a)).mdifferentiableAt (by norm_num))
  have hWperp (s : ℝ) (hs : s ∈ J) (i : ι) :
      G.inner (τ (s + a))
        (W i s) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (fun r => τ (r + a)) s 1) = 0 := by
    rw [hvel s]
    exact (G.symm (τ (s + a)) (W i s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ (s + a) 1)).trans (hZperp (s + a) (htime s hs) i)
  have hWunit (s : ℝ) (hs : s ∈ J) :
      G.inner (τ (s + a))
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (fun r => τ (r + a)) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) (fun r => τ (r + a)) s 1) = 1 := by
    rw [hvel s]
    exact hunit (s + a) (htime s hs)
  obtain ⟨Φ, hΦsource, hΦmap, hΦmetric, hΦinv, hΦpar, hΦON, hΦperp, hΦunit⟩ :=
    originalCorner_extension_normal_frame g p G O hG ρ
      (fun s => τ (s + a)) J hρchart hcoord hρO (fun s _ => hδ s) W
      (fun i s hs => (hW i s hs).of_le (by norm_num)) hpar
      (fun s hs i j => hZON (s + a) (htime s hs) i j) hWperp hWunit
      (ρ 0) (hρchart 0 hzero) (hcoord 0 hzero) (hρO 0 hzero)
  have hS (s : ℝ) (hs : s ∈ J) : ρ s ∈ {z : U | (z : M) ∈
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
        extChartAt I p (z : M) ∈ O} :=
    ⟨hρchart s hs, by rw [hcoord s hs]; exact hρO s hs⟩
  have hsource (s : ℝ) (hs : s ∈ J) : ρ s ∈ Φ.source := by
    rw [hΦsource]
    exact hS s hs
  have htarget (s : ℝ) (hs : s ∈ J) : τ (s + a) ∈ Φ.target := by
    have hmap : Φ (ρ s) = extChartAt I p (ρ s : M) := hΦmap (ρ s) (hS s hs)
    have htarget' : extChartAt I p (ρ s : M) ∈ Φ.target := by
      rw [← hmap]
      exact Φ.map_source (hsource s hs)
    rw [hcoord s hs] at htarget'
    exact htarget'
  have hFbundle (i : ι) (s : ℝ) (hs : s ∈ J) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun r => (⟨Φ.symm (τ (r + a)),
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U) (τ (r + a)) (Z i (r + a))⟩ :
          TangentBundle 𝓘(ℝ, E) U)) s := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ.symm : E → U) (τ (s + a)) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (htarget s hs))
    have hT : ContMDiffAt (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)).tangent ∞
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U))
        (⟨τ (s + a), W i s⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      DifferentialGeometry.VectorField.contMDiffAt_tangentMap hsymm (by norm_num)
    exact hT.comp s (hW i s hs)
  refine ⟨Φ, Z, hΦsource, ?_, ?_, hZ0, hZbundle, hZpar, hZON, hΦinv, hFbundle, hΦpar,
    hΦON, hΦperp, hΦunit⟩
  · intro z hz
    rw [hΦsource] at hz
    exact hΦmap z hz
  · intro z hz v w
    rw [hΦsource] at hz
    exact hΦmetric z hz v w

end Chart

section Binding

open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

omit ambientDimension in
private theorem cornerRayBinding_transfer_frame
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {ι : Type*} [DecidableEq ι]
    (k : SmoothRiemannianMetric 𝓘(ℝ, E) N) (c c' : ℝ → N) (F : ι → ℝ → E)
    (J : Set ℝ) (hJ : IsOpen J) (heq : ∀ r ∈ J, c r = c' r)
    (hsm : ∀ i r, r ∈ J → ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun q => (⟨c q, F i q⟩ : TangentBundle 𝓘(ℝ, E) N)) r)
    (hpar : ∀ i r, r ∈ J → covDerivAlong k c (F i) r = 0)
    (hON : ∀ r, r ∈ J → ∀ i j,
      k.inner (c r) (F i r) (F j r) = if i = j then 1 else 0)
    (hperp : ∀ r, r ∈ J → ∀ i,
      k.inner (c r) (F i r) (curveVelocity (I := 𝓘(ℝ, E)) c r) = 0) :
    (∀ i r, r ∈ J → ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun q => (⟨c' q, F i q⟩ : TangentBundle 𝓘(ℝ, E) N)) r) ∧
    (∀ i r, r ∈ J → covDerivAlong k c' (F i) r = 0) ∧
    (∀ r, r ∈ J → ∀ i j,
      k.inner (c' r) (F i r) (F j r) = if i = j then 1 else 0) ∧
    (∀ r, r ∈ J → ∀ i,
      k.inner (c' r) (F i r) (curveVelocity (I := 𝓘(ℝ, E)) c' r) = 0) := by
  have hev (r : ℝ) (hr : r ∈ J) : c =ᶠ[𝓝 r] c' := by
    filter_upwards [hJ.mem_nhds hr] with q hq
    exact heq q hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i r hr
    refine (hsm i r hr).congr_of_eventuallyEq ?_
    exact (hev r hr).mono fun q hq =>
      (congrArg (fun x : N => (⟨x, F i q⟩ : TangentBundle 𝓘(ℝ, E) N)) hq).symm
  · intro i r hr
    exact (Derivative.covDerivAlong_congr_curve k (γ := c) (γ' := c') (F i) (F i)
      (hev r hr) (Eventually.of_forall fun _ => rfl)).symm.trans (hpar i r hr)
  · intro r hr i j
    exact (congrArg (fun x : N => k.inner x (F i r) (F j r)) (heq r hr)).symm.trans
      (hON r hr i j)
  · intro r hr i
    have hvel : (curveVelocity (I := 𝓘(ℝ, E)) c r : E) =
        (curveVelocity (I := 𝓘(ℝ, E)) c' r : E) := by
      unfold curveVelocity
      rw [(hev r hr).mfderiv_eq]
      rfl
    exact ((congrArg (fun x : N => k.inner x (F i r)
      (curveVelocity (I := 𝓘(ℝ, E)) c' r)) (heq r hr)).symm.trans
      ((congrArg (fun w : E => k.inner (c r) (F i r) w) hvel).symm)).trans
        (hperp r hr i)

theorem exists_boundary_corner_ray_pole_frame (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ioo 0 δ,
              ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
              ∃ W : Opens E, ∃ ε : ℝ, v ∈ W ∧ 0 < ε ∧
                ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ u ∈ W, (u, a) ∈ V ∧ (σ u).proj = ρ (u, a)) ∧
                (∀ u ∈ W, ∀ r ∈ Metric.ball (0 : ℝ) ε,
                  (σ u, r) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ u r = ρ (u, r + a) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ u r w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) w) ∧
                (∀ t ∈ Ioo 0 δ, (v, t) ∈ V) ∧
                Tendsto (fun t : ℝ => ((boundaryPhasePoint k σ v (t - a) : U) : M))
                  (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
                (∀ u ∈ W, σ u = DifferentialGeometry.velocityLift
                  (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) ∧
                (∀ t ∈ Ioo 0 δ, (σ v, t - a) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ v (t - a) = ρ (v, t) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ v (t - a) w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v t w) ∧
                (∀ e : Fin 2 → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  Tendsto (fun t : ℝ => Variation.Jacobi.Gram.curveDensity k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2)
                    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) ∧
                (∀ u ∈ W, ∀ t : ℝ, (σ u, t) ∈ k.geodesicFlowDomain →
                  k.inner (boundaryPhasePoint k σ u t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) =
                    G.inner (extChartAt I p p) u u ∧
                  (∀ w : E, G.inner (extChartAt I p p) w u = 0 →
                    k.inner (boundaryPhasePoint k σ u t) (boundaryPhaseJacobiLinear k σ u t w)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) = 0 ∧
                      k.inner (boundaryPhasePoint k σ u t)
                        (covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                          (fun r => boundaryPhaseJacobiLinear k σ u r w) t)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                        = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k (fun r => boundaryPhasePoint k σ u r)
                    (fun r => boundaryPhaseJacobiLinear k σ u r w)
                    (fun r => boundaryPhaseJacobiLinear k σ u r z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ u r)
                      (fun r => boundaryPhaseJacobiLinear k σ u r w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ u r, boundaryPhaseJacobiLinear k σ u r w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t) ∧
                (G.inner (extChartAt I p p) v v = 1 →
                  ∀ e : Fin (Module.finrank ℝ E - 1) → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  (∀ i, G.inner (extChartAt I p p) v (e i) = 0) →
                  ∃ L : ℝ, a < L ∧ L < δ ∧
                  ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞,
                  ∃ Z : Fin (Module.finrank ℝ E - 1) → ∀ t : ℝ,
                    TangentSpace 𝓘(ℝ, E) (boundaryPoleFlowFamily G (extChartAt I p p) v t),
                    Φ.source = {z : U | (z : M) ∈
                      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
                        extChartAt I p (z : M) ∈ O} ∧
                    (∀ z ∈ Φ.source, Φ z = extChartAt I p (z : M)) ∧
                    (∀ z ∈ Φ.source, ∀ x w : TangentSpace 𝓘(ℝ, E) z,
                      k.inner z x w = G.inner (Φ z)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z x)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w)) ∧
                    (∀ i, Z i 0 = e i) ∧
                    (∀ i t, t ∈ Icc (0 : ℝ) L →
                      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
                        (fun s => (⟨boundaryPoleFlowFamily G (extChartAt I p p) v s, Z i s⟩ :
                          TangentBundle 𝓘(ℝ, E) E)) t) ∧
                    (∀ i t, t ∈ Icc (0 : ℝ) L →
                      covDerivAlong G (boundaryPoleFlowFamily G (extChartAt I p p) v)
                        (Z i) t = 0) ∧
                    (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
                      G.inner (boundaryPoleFlowFamily G (extChartAt I p p) v t)
                        (Z i t) (Z j t) = if i = j then 1 else 0) ∧
                    (∀ r ∈ Ioo (-a) (L - a), (σ v, r) ∈ k.geodesicFlowDomain ∧
                      Φ.symm (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) =
                        boundaryPhasePoint k σ v r) ∧
                    (∀ i r, r ∈ Ioo (-a) (L - a) →
                      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
                        (fun q => (⟨boundaryPhasePoint k σ v q,
                          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                            (boundaryPoleFlowFamily G (extChartAt I p p) v (q + a))
                            (Z i (q + a))⟩ : TangentBundle 𝓘(ℝ, E) U)) r) ∧
                    (∀ i r, r ∈ Ioo (-a) (L - a) →
                      covDerivAlong k (fun q => boundaryPhasePoint k σ v q)
                        (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (q + a))
                          (Z i (q + a))) r = 0) ∧
                    (∀ r, r ∈ Ioo (-a) (L - a) → ∀ i j,
                      k.inner (boundaryPhasePoint k σ v r)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z i (r + a)))
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z j (r + a))) =
                        if i = j then 1 else 0) ∧
                    (∀ r, r ∈ Ioo (-a) (L - a) → ∀ i,
                      k.inner (boundaryPhasePoint k σ v r)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z i (r + a)))
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun q => boundaryPhasePoint k σ v q) r) =
                        0)) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k : SmoothRiemannianMetric 𝓘(ℝ, E) U := boundaryInteriorAtlasMetric g
  obtain ⟨G, hGdata⟩ := exists_boundary_common_pole_initial_frame g p b hb
  have hcomplete := hGdata.1
  obtain ⟨O, hOdata⟩ := hGdata.2
  have hpO := hOdata.1
  have hG := hOdata.2.1
  obtain ⟨V, ρ, hρdata⟩ := hOdata.2.2
  have hρ := hρdata.1
  have hall := hρdata.2.1
  have hbirth := hρdata.2.2
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hv
  obtain ⟨δ, hδdata⟩ := hbirth v hv
  have hδ := hδdata.1
  obtain ⟨a, hadata⟩ := hδdata.2
  have ha := hadata.1
  obtain ⟨σ, W, ε, hdata⟩ := hadata.2
  have hvW := hdata.1
  have hε := hdata.2.1
  have hσ := hdata.2.2.1
  have hWV := hdata.2.2.2.1
  have hflow := hdata.2.2.2.2.1
  have hvV := hdata.2.2.2.2.2.1
  have hpole := hdata.2.2.2.2.2.2.1
  have hσvel := hdata.2.2.2.2.2.2.2.1
  have hphase := hdata.2.2.2.2.2.2.2.2.1
  have hdens := hdata.2.2.2.2.2.2.2.2.2.1
  have hphys := hdata.2.2.2.2.2.2.2.2.2.2
  refine ⟨δ, hδ, a, ha, σ, W, ε, hvW, hε, hσ, hWV, hflow, hvV, hpole, hσvel, hphase, hdens,
    hphys, ?_⟩
  intro hunit e heON heperp
  let y := extChartAt I p p
  have hy : y = extChartAt I p p := rfl
  have hcompleteFlow := boundaryPoleFlowFamily_complete G hcomplete y v
  have hτ := hcompleteFlow.2.1
  have hgeo := hcompleteFlow.2.2.1
  have hτ0 := hcompleteFlow.2.2.2.1
  have hτ'0 := hcompleteFlow.2.2.2.2.1
  have hspeed := hcompleteFlow.2.2.2.2.2
  let τ := boundaryPoleFlowFamily G y v
  have hτdef : τ = boundaryPoleFlowFamily G y v := rfl
  change τ 0 = y at hτ0
  let L : ℝ := (a + δ) / 2
  have hLdef : L = (a + δ) / 2 := rfl
  have haL : a < L := by rw [hLdef]; linarith only [ha.2]
  have hLδ : L < δ := by rw [hLdef]; linarith only [ha.2]
  have hpos : 0 < a := ha.1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) : r + a ∈ Ioo (0 : ℝ) δ :=
    ⟨by linarith only [hr.1], by linarith only [hr.2, hLδ]⟩
  have hshift (r : ℝ) : r + a - a = r := add_sub_cancel_right r a
  have hphase' (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) :
      (σ v, r) ∈ k.geodesicFlowDomain ∧ boundaryPhasePoint k σ v r = ρ (v, r + a) := by
    have h := hphase (r + a) (htime r hr)
    exact ⟨(hshift r) ▸ h.1,
      (congrArg (boundaryPhasePoint k σ v) (hshift r)).symm.trans h.2.1⟩
  have hallv (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) :
      τ (r + a) ∈ (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ (v, r + a) : M) = (extChartAt I p).symm (τ (r + a)) := by
    have h := hall (v, r + a) (hvV (r + a) (htime r hr))
    exact ⟨h.2.1, h.2.2.1⟩
  have hambient (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) :
      ((boundaryPhasePoint k σ v r : U) : M) = (extChartAt I p).symm (τ (r + a)) :=
    (congrArg (fun x : U => (x : M)) (hphase' r hr).2).trans (hallv r hr).2
  have hρchart (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) :
      ((boundaryPhasePoint k σ v r : U) : M) ∈
        (DifferentialGeometry.Manifold.interiorChart I ∞ p).source :=
    (hambient r hr).symm ▸
      (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target (hallv r hr).1.2
  have hcoord (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) :
      extChartAt I p ((boundaryPhasePoint k σ v r : U) : M) = τ (r + a) :=
    (congrArg (extChartAt I p) (hambient r hr)).trans
      ((extChartAt I p).right_inv (interior_subset (hallv r hr).1.2))
  have hρO (r : ℝ) (hr : r ∈ Ioo (-a) (L - a)) : τ (r + a) ∈ O := (hallv r hr).1.1
  have hunitτ : ∀ t, t ∈ Icc (0 : ℝ) L →
      G.inner (τ t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ t 1) = 1 :=
    fun t _ => (hspeed t).trans hunit
  have heON' : ∀ i j, G.inner (τ 0) (e i) (e j) = if i = j then 1 else 0 :=
    fun i j => (congrArg (fun x : E => G.inner x (e i) (e j)) hτ0).trans (heON i j)
  have heperp' : ∀ i, G.inner (τ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) τ 0 1) (e i) = 0 :=
    fun i => (congrArg₂ (fun x w : E => G.inner x w (e i)) hτ0 hτ'0).trans (heperp i)
  obtain ⟨Φ, Z, hframe⟩ :=
    originalCorner_pole_frame_of_basis g p G O hG a L hpos haL
      (fun r => boundaryPhasePoint k σ v r) τ hρchart hcoord hρO hτ
      (fun t _ => hgeo t (mem_univ t)) hunitτ (fun i => e i) heON' heperp'
  have hsrc := hframe.1
  have hmap := hframe.2.1
  have hmet := hframe.2.2.1
  have hZ0 := hframe.2.2.2.1
  have hZsm := hframe.2.2.2.2.1
  have hZpar := hframe.2.2.2.2.2.1
  have hZON := hframe.2.2.2.2.2.2.1
  have hinv := hframe.2.2.2.2.2.2.2.1
  have hFsm := hframe.2.2.2.2.2.2.2.2.1
  have hFpar := hframe.2.2.2.2.2.2.2.2.2.1
  have hFON := hframe.2.2.2.2.2.2.2.2.2.2.1
  have hFperp := hframe.2.2.2.2.2.2.2.2.2.2.2.1
  have htransfer := cornerRayBinding_transfer_frame k
    (fun q => Φ.symm (τ (q + a))) (fun q => boundaryPhasePoint k σ v q)
    (fun i q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
      (τ (q + a)) (Z i (q + a))) (Ioo (-a) (L - a)) isOpen_Ioo hinv
    hFsm hFpar hFON hFperp
  exact ⟨L, haL, hLδ, Φ, Z, hsrc, hmap, hmet, hZ0, hZsm, hZpar, hZON,
    fun r hr => ⟨(hphase' r hr).1, hinv r hr⟩, htransfer⟩

end Binding

end DifferentialGeometry.Geometry.Comparison.Volume

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem exists_smooth_clamp {c d ε : ℝ} (hcd : c ≤ d) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ∈ Ioo (c - ε) (d + ε), φ t = t) ∧
      ∀ t, φ t ∈ Icc (c - 2 * ε) (d + 2 * ε) := by
  let m : ℝ := (c + d) / 2
  let h : ℝ := (d - c) / 2
  have hh : 0 ≤ h := by dsimp [h]; linarith
  let f : ContDiffBump m := ⟨h + ε, h + 2 * ε, by linarith, by linarith⟩
  refine ⟨fun t => m + f t * (t - m), ?_, ?_, ?_⟩
  · exact contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const))
  · intro t ht
    have hball : t ∈ Metric.closedBall m f.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(h + ε) ≤ t - m ∧ t - m ≤ h + ε
      dsimp [m, h]
      constructor <;> linarith [ht.1, ht.2]
    change m + f t * (t - m) = t
    rw [f.one_of_mem_closedBall hball]
    linarith
  · intro t
    have hbound : |f t * (t - m)| ≤ h + 2 * ε := by
      by_cases hsupp : t ∈ Metric.ball m f.rOut
      · rw [Metric.mem_ball, Real.dist_eq] at hsupp
        rw [abs_mul, abs_of_nonneg f.nonneg]
        calc
          f t * |t - m| ≤ 1 * |t - m| :=
            mul_le_mul_of_nonneg_right f.le_one (abs_nonneg _)
          _ ≤ h + 2 * ε := by
            rw [one_mul]
            exact hsupp.le
      · have hzero : f t = 0 := by
          have hnot : t ∉ Function.support f := by
            rw [f.support_eq]
            exact hsupp
          simpa [Function.mem_support] using hnot
        rw [hzero, zero_mul, abs_zero]
        linarith
    rw [abs_le] at hbound
    change c - 2 * ε ≤ m + f t * (t - m) ∧ m + f t * (t - m) ≤ d + 2 * ε
    dsimp [m, h] at hbound ⊢
    constructor <;> linarith [hbound.1, hbound.2]

section FlowCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

theorem flowCurve_contMDiffAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : TangentBundle 𝓘(ℝ, E) N) {r : ℝ} (hr : (w, r) ∈ g.geodesicFlowDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => (g.geodesicFlow w s).proj) r := by
  have hphase : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, E)).tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun s : ℝ => (w, s)) := contMDiff_const.prodMk contMDiff_id
  have hflow := (g.contMDiffOn_geodesicFlow (r := ⊤) le_top).contMDiffAt
    ((g.isOpen_geodesicFlowDomain (r := ⊤) le_top).mem_nhds hr)
  have hproj : ContMDiff (𝓘(ℝ, E)).tangent 𝓘(ℝ, E) ∞
      (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) N → N) :=
    contMDiff_proj (TangentSpace 𝓘(ℝ, E) : N → Type _)
  exact hproj.contMDiffAt.comp r (hflow.comp r hphase.contMDiffAt)

theorem flowCurve_geodesic (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : TangentBundle 𝓘(ℝ, E) N) {r : ℝ} (hr : (w, r) ∈ g.geodesicFlowDomain) :
    HasGeodesicEquationAt g (fun s => (g.geodesicFlow w s).proj) r := by
  obtain ⟨x, u⟩ := w
  exact ((g.isGeodesicOnWithInitial_geodesicFlow x u).isGeodesicAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds hr)).hasGeodesicEquationAt

theorem exists_flowCurve_clamp (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : TangentBundle 𝓘(ℝ, E) N) {T : ℝ} (hT : 0 ≤ T)
    (hdom : ∀ r ∈ Icc (0 : ℝ) T, (w, r) ∈ g.geodesicFlowDomain) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ Γ ∧
      (∀ r ∈ Ioo (-ε) (T + ε), Γ r = (g.geodesicFlow w r).proj) ∧
      IsGeodesicOn (I := 𝓘(ℝ, E)) g Γ (Icc 0 T) := by
  let S : Set ℝ := {r | (w, r) ∈ g.geodesicFlowDomain}
  have hSopen : IsOpen S := (g.isOpen_geodesicFlowDomain (r := ⊤) le_top).preimage
    (continuous_const.prodMk continuous_id)
  have hSconn : S.OrdConnected := by
    have hpre : IsPreconnected S := by
      obtain ⟨x, u⟩ := w
      exact isPreconnected_maximalIntegralCurveInterval
    exact hpre.ordConnected
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hSopen 0 (hdom 0 ⟨le_rfl, hT⟩)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hSopen T (hdom T ⟨hT, le_rfl⟩)
  let ε : ℝ := min ε₀ ε₁ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεle₀ : 2 * ε < ε₀ := by
    dsimp [ε]; linarith [min_le_left ε₀ ε₁, lt_min hε₀ hε₁]
  have hεle₁ : 2 * ε < ε₁ := by
    dsimp [ε]; linarith [min_le_right ε₀ ε₁, lt_min hε₀ hε₁]
  have hleft : -(2 * ε) ∈ S := hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    exact hεle₀)
  have hright : T + 2 * ε ∈ S := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hεle₁)
  have hIcc : Icc (0 - 2 * ε) (T + 2 * ε) ⊆ S := by
    rw [zero_sub]
    exact hSconn.out hleft hright
  obtain ⟨φ, hφ, hφid, hφrange⟩ := exists_smooth_clamp hT hε
  let Γ₀ : ℝ → N := fun s => (g.geodesicFlow w s).proj
  refine ⟨ε, hε, fun s => Γ₀ (φ s), ?_, ?_, ?_⟩
  · intro s
    have hmem : φ s ∈ S := hIcc (hφrange s)
    exact (flowCurve_contMDiffAt g w hmem).comp s
      (hφ.contMDiff.contMDiffAt (x := s))
  · intro s hs
    change Γ₀ (φ s) = Γ₀ s
    rw [hφid s (by simpa only [zero_sub] using hs)]
  · intro s hs
    have hsmem : s ∈ Ioo (0 - ε) (T + ε) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq : (fun q => Γ₀ (φ q)) =ᶠ[𝓝 s] Γ₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hsmem] with q hq
      rw [hφid q hq]
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at heq.eq_of_nhds heq
      (flowCurve_geodesic g w (hdom s hs))

theorem flowCurve_frame_continuation (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : TangentBundle 𝓘(ℝ, E) N) {ι : Type*} [DecidableEq ι] {lo r₁ T : ℝ}
    (hlo : lo < 0) (hr₁ : 0 < r₁) (hT : 0 < T)
    (hdom : ∀ r ∈ Icc (0 : ℝ) T, (w, r) ∈ g.geodesicFlowDomain)
    (F₀ : ι → ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) ((g.geodesicFlow w r).proj))
    (hF₀sm : ∀ i r, r ∈ Ioo lo r₁ →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun q => (⟨(g.geodesicFlow w q).proj, F₀ i q⟩ : TangentBundle 𝓘(ℝ, E) N)) r)
    (hF₀par : ∀ i r, r ∈ Ioo lo r₁ →
      covDerivAlong g (fun q => (g.geodesicFlow w q).proj) (F₀ i) r = 0)
    (hF₀ON : ∀ r, r ∈ Ioo lo r₁ → ∀ i j,
      g.inner ((g.geodesicFlow w r).proj) (F₀ i r) (F₀ j r) = if i = j then 1 else 0)
    (hF₀perp : ∀ r, r ∈ Ioo lo r₁ → ∀ i,
      g.inner ((g.geodesicFlow w r).proj) (F₀ i r)
        (curveVelocity (I := 𝓘(ℝ, E)) (fun q => (g.geodesicFlow w q).proj) r) = 0) :
    ∃ F : ι → ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) ((g.geodesicFlow w r).proj),
      (∀ i r, r ∈ Ioo lo (min r₁ T) → F i r = F₀ i r) ∧
      (∀ i r, r ∈ Ioo lo T →
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
          (fun q => (⟨(g.geodesicFlow w q).proj, F i q⟩ : TangentBundle 𝓘(ℝ, E) N)) r) ∧
      (∀ i r, r ∈ Ioo lo T →
        covDerivAlong g (fun q => (g.geodesicFlow w q).proj) (F i) r = 0) ∧
      (∀ r, r ∈ Ioo lo T → ∀ i j,
        g.inner ((g.geodesicFlow w r).proj) (F i r) (F j r) = if i = j then 1 else 0) ∧
      (∀ r, r ∈ Ioo lo T → ∀ i,
        g.inner ((g.geodesicFlow w r).proj) (F i r)
          (curveVelocity (I := 𝓘(ℝ, E)) (fun q => (g.geodesicFlow w q).proj) r) = 0) := by
  classical
  obtain ⟨ε, hε, Γ, hΓ, hΓeq, hΓgeo⟩ := exists_flowCurve_clamp g w hT.le hdom
  set Γ₀ : ℝ → N := fun q => (g.geodesicFlow w q).proj with hΓ₀
  have hbase : ∀ {x x' : N}, x = x' → ∀ u u' : E, g.inner x u u' = g.inner x' u u' := by
    intro x x' h u u'
    subst h
    rfl
  have hev (r : ℝ) (hr : r ∈ Ioo (-ε) (T + ε)) : Γ =ᶠ[𝓝 r] Γ₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact hΓeq q hq
  have hvel (r : ℝ) (hr : r ∈ Ioo (-ε) (T + ε)) :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ r 1 : E) =
        (curveVelocity (I := 𝓘(ℝ, E)) Γ₀ r : E) := by
    unfold curveVelocity
    rw [(hev r hr).mfderiv_eq]
    rfl
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) (T + ε) := ⟨by linarith, by linarith⟩
  have h0r : (0 : ℝ) ∈ Ioo lo r₁ := ⟨hlo, hr₁⟩
  have hONΓ (i j : ι) :
      g.inner (Γ 0) (F₀ i 0) (F₀ j 0) = if i = j then 1 else 0 :=
    (hbase (hΓeq 0 h0ε) _ _).trans (hF₀ON 0 h0r i j)
  have hnormal (i : ι) :
      g.inner (Γ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ 0 1) (F₀ i 0) = 0 := by
    have h := hF₀perp 0 h0r i
    rw [← hvel 0 h0ε] at h
    exact (hbase (hΓeq 0 h0ε) _ _).trans ((g.symm _ _ _).trans h)
  obtain ⟨V, hV0, hVsm, hVpar, hVON, hVperp⟩ :=
    Geodesic.exists_parallel_orthonormal_normal_frame (I := 𝓘(ℝ, E)) g Γ hT hΓ hΓgeo
      (fun i => F₀ i 0) (fun i j => hONΓ i j) (fun i => hnormal i)
  have hVdiff (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      DifferentiableAt ℝ (chartRepAt (I := 𝓘(ℝ, E)) Γ (V i) t) t :=
    Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((hVsm i t ht).of_le (by norm_num))
  let s₁ : ℝ := min r₁ T
  have hs₁ : 0 < s₁ := lt_min hr₁ hT
  have hs₁r : s₁ ≤ r₁ := min_le_left _ _
  have hs₁T : s₁ ≤ T := min_le_right _ _
  have hF₀bundleΓ (i : ι) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) s₁) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun q => (⟨Γ q, F₀ i q⟩ : TangentBundle 𝓘(ℝ, E) N)) t := by
    have htε : t ∈ Ioo (-ε) (T + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (hF₀sm i t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htε] with q hq
    exact congrArg (fun x : N => (⟨x, (F₀ i q : E)⟩ : TangentBundle 𝓘(ℝ, E) N)) (hΓeq q hq)
  have hagree (i : ι) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) s₁) : V i t = F₀ i t := by
    have hsub : ∀ q ∈ Icc (0 : ℝ) t, q ∈ Ico (0 : ℝ) s₁ :=
      fun q hq => ⟨hq.1, lt_of_le_of_lt hq.2 ht.2⟩
    have hsubT : ∀ q ∈ Icc (0 : ℝ) t, q ∈ Icc (0 : ℝ) T :=
      fun q hq => ⟨hq.1, by linarith [hq.2, ht.2]⟩
    have hF₀diff : ∀ q ∈ Icc (0 : ℝ) t,
        DifferentiableAt ℝ (chartRepAt (I := 𝓘(ℝ, E)) Γ (F₀ i) q) q := fun q hq =>
      Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
        ((hF₀bundleΓ i q (hsub q hq)).of_le (by norm_num))
    have hF₀parΓ : ∀ q ∈ Icc (0 : ℝ) t, covDerivAlong g Γ (F₀ i) q = 0 := by
      intro q hq
      have hqε : q ∈ Ioo (-ε) (T + ε) :=
        ⟨by linarith [hq.1], by linarith [hq.2, ht.2]⟩
      have h := Derivative.covDerivAlong_congr_curve g (γ := Γ) (γ' := Γ₀) (F₀ i) (F₀ i) (hev q hqε)
        (Eventually.of_forall fun _ => rfl)
      rw [hF₀par i q ⟨by linarith [hq.1], by linarith [hq.2, ht.2]⟩] at h
      exact h
    exact Connection.ParallelTransport.Construction.parallel_transport_unique_of_eq_at_point g Γ (N := 2) le_rfl
      (hΓ.of_le (by norm_num)) (V i) (F₀ i) (fun q hq => hVdiff i q (hsubT q hq)) hF₀diff
      (fun q hq => hVpar i q (hsubT q hq)) hF₀parΓ ⟨le_rfl, ht.1⟩ (hV0 i) t ⟨ht.1, le_rfl⟩
  let F : ι → ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (Γ₀ r) := fun i r =>
    if r < s₁ / 2 then (F₀ i r : E) else (V i r : E)
  have hFA (i : ι) (r : ℝ) (hr : r ∈ Ioo lo s₁) : F i r = F₀ i r := by
    change (if r < s₁ / 2 then (F₀ i r : E) else (V i r : E)) = F₀ i r
    by_cases hrs : r < s₁ / 2
    · simp only [hrs, ↓reduceIte]
    · simp only [hrs, ↓reduceIte]
      exact hagree i r ⟨by linarith [not_lt.mp hrs], hr.2⟩
  have hFB (i : ι) (r : ℝ) (hr : r ∈ Ioo (s₁ / 2) T) : F i r = V i r := by
    change (if r < s₁ / 2 then (F₀ i r : E) else (V i r : E)) = V i r
    simp only [not_lt.mpr hr.1.le, ↓reduceIte]
    rfl
  have hcases (r : ℝ) (hr : r ∈ Ioo lo T) : r ∈ Ioo lo s₁ ∨ r ∈ Ioo (s₁ / 2) T := by
    by_cases hrs : r < s₁
    · exact Or.inl ⟨hr.1, hrs⟩
    · exact Or.inr ⟨by linarith [not_lt.mp hrs], hr.2⟩
  have hBε (r : ℝ) (hr : r ∈ Ioo (s₁ / 2) T) : r ∈ Ioo (-ε) (T + ε) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hBT (r : ℝ) (hr : r ∈ Ioo (s₁ / 2) T) : r ∈ Icc (0 : ℝ) T :=
    ⟨by linarith [hr.1], hr.2.le⟩
  refine ⟨F, fun i r hr => hFA i r hr, ?_, ?_, ?_, ?_⟩
  · intro i r hr
    rcases hcases r hr with hA | hB
    · refine (hF₀sm i r ⟨hA.1, lt_of_lt_of_le hA.2 hs₁r⟩).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hA] with q hq
      rw [hFA i q hq]
    · refine (hVsm i r (hBT r hB)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hB, isOpen_Ioo.mem_nhds (hBε r hB)] with q hq hqε
      rw [hFB i q hq]
      exact congrArg (fun x : N => (⟨x, (V i q : E)⟩ : TangentBundle 𝓘(ℝ, E) N))
        (hΓeq q hqε).symm
  · intro i r hr
    rcases hcases r hr with hA | hB
    · rw [Connection.ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq g Γ₀ (W := F₀ i) (by
        filter_upwards [isOpen_Ioo.mem_nhds hA] with q hq
        exact hFA i q hq)]
      exact hF₀par i r ⟨hA.1, lt_of_lt_of_le hA.2 hs₁r⟩
    · have h := Derivative.covDerivAlong_congr_curve g (γ := Γ₀) (γ' := Γ) (F i) (V i)
        (hev r (hBε r hB)).symm (by
          filter_upwards [isOpen_Ioo.mem_nhds hB] with q hq
          rw [hFB i q hq])
      rw [hVpar i r (hBT r hB)] at h
      exact h
  · intro r hr i j
    rcases hcases r hr with hA | hB
    · rw [hFA i r hA, hFA j r hA]
      exact hF₀ON r ⟨hA.1, lt_of_lt_of_le hA.2 hs₁r⟩ i j
    · rw [hFB i r hB, hFB j r hB]
      exact (hbase (hΓeq r (hBε r hB)) _ _).symm.trans (hVON r (hBT r hB) i j)
  · intro r hr i
    rcases hcases r hr with hA | hB
    · rw [hFA i r hA]
      exact hF₀perp r ⟨hA.1, lt_of_lt_of_le hA.2 hs₁r⟩ i
    · rw [hFB i r hB]
      rw [← hvel r (hBε r hB)]
      exact (g.symm (Γ₀ r) (V i r) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ r 1)).trans
        (((hbase (hΓeq r (hBε r hB)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ r 1) (V i r)).symm).trans
          (hVperp r (hBT r hB) i))

end FlowCurve

section Binding

open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_corner_ray_frame (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ioo 0 δ,
              ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
              ∃ W : Opens E, ∃ ε : ℝ, v ∈ W ∧ 0 < ε ∧
                ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ u ∈ W, (u, a) ∈ V ∧ (σ u).proj = ρ (u, a)) ∧
                (∀ u ∈ W, ∀ r ∈ Metric.ball (0 : ℝ) ε,
                  (σ u, r) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ u r = ρ (u, r + a) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ u r w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u (r + a) w) ∧
                (∀ t ∈ Ioo 0 δ, (v, t) ∈ V) ∧
                Tendsto (fun t : ℝ => ((boundaryPhasePoint k σ v (t - a) : U) : M))
                  (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
                (∀ u ∈ W, σ u = DifferentialGeometry.velocityLift
                  (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) ∧
                (∀ t ∈ Ioo 0 δ, (σ v, t - a) ∈ k.geodesicFlowDomain ∧
                  boundaryPhasePoint k σ v (t - a) = ρ (v, t) ∧
                  ∀ w : E, (boundaryPhaseJacobiLinear k σ v (t - a) w : E) =
                    boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v t w) ∧
                (∀ e : Fin 2 → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  Tendsto (fun t : ℝ => Variation.Jacobi.Gram.curveDensity k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2)
                    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) ∧
                (∀ u ∈ W, ∀ t : ℝ, (σ u, t) ∈ k.geodesicFlowDomain →
                  k.inner (boundaryPhasePoint k σ u t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                      (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) =
                    G.inner (extChartAt I p p) u u ∧
                  (∀ w : E, G.inner (extChartAt I p p) w u = 0 →
                    k.inner (boundaryPhasePoint k σ u t) (boundaryPhaseJacobiLinear k σ u t w)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t) = 0 ∧
                      k.inner (boundaryPhasePoint k σ u t)
                        (covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                          (fun r => boundaryPhaseJacobiLinear k σ u r w) t)
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun r => boundaryPhasePoint k σ u r) t)
                        = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k (fun r => boundaryPhasePoint k σ u r)
                    (fun r => boundaryPhaseJacobiLinear k σ u r w)
                    (fun r => boundaryPhaseJacobiLinear k σ u r z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ u r)
                      (fun r => boundaryPhaseJacobiLinear k σ u r w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ u r, boundaryPhaseJacobiLinear k σ u r w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t) ∧
                (G.inner (extChartAt I p p) v v = 1 →
                  ∀ e : Fin (Module.finrank ℝ E - 1) → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  (∀ i, G.inner (extChartAt I p p) v (e i) = 0) →
                  ∃ L : ℝ, a < L ∧ L < δ ∧
                  ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞,
                  ∃ Z : Fin (Module.finrank ℝ E - 1) → ∀ t : ℝ,
                    TangentSpace 𝓘(ℝ, E) (boundaryPoleFlowFamily G (extChartAt I p p) v t),
                    Φ.source = {z : U | (z : M) ∈
                      (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
                        extChartAt I p (z : M) ∈ O} ∧
                    (∀ z ∈ Φ.source, Φ z = extChartAt I p (z : M)) ∧
                    (∀ z ∈ Φ.source, ∀ x w : TangentSpace 𝓘(ℝ, E) z,
                      k.inner z x w = G.inner (Φ z)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z x)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z w)) ∧
                    (∀ i, Z i 0 = e i) ∧
                    (∀ i t, t ∈ Icc (0 : ℝ) L →
                      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
                        (fun s => (⟨boundaryPoleFlowFamily G (extChartAt I p p) v s, Z i s⟩ :
                          TangentBundle 𝓘(ℝ, E) E)) t) ∧
                    (∀ i t, t ∈ Icc (0 : ℝ) L →
                      covDerivAlong G (boundaryPoleFlowFamily G (extChartAt I p p) v)
                        (Z i) t = 0) ∧
                    (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
                      G.inner (boundaryPoleFlowFamily G (extChartAt I p p) v t)
                        (Z i t) (Z j t) = if i = j then 1 else 0) ∧
                    (∀ r ∈ Ioo (-a) (L - a), (σ v, r) ∈ k.geodesicFlowDomain ∧
                      Φ.symm (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) =
                        boundaryPhasePoint k σ v r) ∧
                    (∀ i r, r ∈ Ioo (-a) (L - a) →
                      ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
                        (fun q => (⟨boundaryPhasePoint k σ v q,
                          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                            (boundaryPoleFlowFamily G (extChartAt I p p) v (q + a))
                            (Z i (q + a))⟩ : TangentBundle 𝓘(ℝ, E) U)) r) ∧
                    (∀ i r, r ∈ Ioo (-a) (L - a) →
                      covDerivAlong k (fun q => boundaryPhasePoint k σ v q)
                        (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (q + a))
                          (Z i (q + a))) r = 0) ∧
                    (∀ r, r ∈ Ioo (-a) (L - a) → ∀ i j,
                      k.inner (boundaryPhasePoint k σ v r)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z i (r + a)))
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z j (r + a))) =
                        if i = j then 1 else 0) ∧
                    (∀ r, r ∈ Ioo (-a) (L - a) → ∀ i,
                      k.inner (boundaryPhasePoint k σ v r)
                        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                          (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z i (r + a)))
                        (curveVelocity (I := 𝓘(ℝ, E)) (fun q => boundaryPhasePoint k σ v q) r) =
                        0) ∧
                    (∀ T : ℝ, 0 < T →
                      (∀ r ∈ Icc (0 : ℝ) T, (σ v, r) ∈ k.geodesicFlowDomain) →
                      ∃ F : Fin (Module.finrank ℝ E - 1) → ∀ r : ℝ,
                        TangentSpace 𝓘(ℝ, E) (boundaryPhasePoint k σ v r),
                        (∀ i r, r ∈ Ioo (-a) (min (L - a) T) →
                          F i r = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
                            (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a))
                            (Z i (r + a))) ∧
                        (∀ i r, r ∈ Ioo (-a) T →
                          ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
                            (fun q => (⟨boundaryPhasePoint k σ v q, F i q⟩ :
                              TangentBundle 𝓘(ℝ, E) U)) r) ∧
                        (∀ i r, r ∈ Ioo (-a) T →
                          covDerivAlong k (fun q => boundaryPhasePoint k σ v q) (F i) r = 0) ∧
                        (∀ r, r ∈ Ioo (-a) T → ∀ i j,
                          k.inner (boundaryPhasePoint k σ v r) (F i r) (F j r) =
                            if i = j then 1 else 0) ∧
                        (∀ r, r ∈ Ioo (-a) T → ∀ i,
                          k.inner (boundaryPhasePoint k σ v r) (F i r)
                            (curveVelocity (I := 𝓘(ℝ, E))
                              (fun q => boundaryPhasePoint k σ v q) r) = 0))) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, hbirth⟩ :=
    exists_boundary_corner_ray_pole_frame g p b hb
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hv
  obtain ⟨δ, hδ, a, ha, σ, W, ε, hvW, hε, hσ, hWV, hflow, hvV, hpole, hσvel, hphase, hdens,
    hphys, hframe⟩ := hbirth v hv
  refine ⟨δ, hδ, a, ha, σ, W, ε, hvW, hε, hσ, hWV, hflow, hvV, hpole, hσvel, hphase, hdens,
    hphys, ?_⟩
  intro hunit e heON heperp
  obtain ⟨L, haL, hLδ, Φ, Z, hsrc, hmap, hmet, hZ0, hZsm, hZpar, hZON, hdom, hFsm, hFpar,
    hFON, hFperp⟩ := hframe hunit e heON heperp
  refine ⟨L, haL, hLδ, Φ, Z, hsrc, hmap, hmet, hZ0, hZsm, hZpar, hZON, hdom, hFsm, hFpar,
    hFON, hFperp, ?_⟩
  intro T hT hdomT
  exact flowCurve_frame_continuation k (σ v) (lo := -a) (r₁ := L - a) (T := T)
    (by linarith [ha.1]) (by linarith) hT hdomT
    (fun i r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm : E → U)
      (boundaryPoleFlowFamily G (extChartAt I p p) v (r + a)) (Z i (r + a)))
    hFsm hFpar hFON hFperp

end Binding

end DifferentialGeometry.Geometry.Comparison.Volume

end
