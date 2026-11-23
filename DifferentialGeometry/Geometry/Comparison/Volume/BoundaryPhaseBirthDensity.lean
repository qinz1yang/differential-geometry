module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryBirthAngularContinuation
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorChartMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryJointJacobiFrame
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleJacobiFrame
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleGramLimit

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirthJacobi_gram_density
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ w z : E,
      G.inner y w z = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y w z) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ V : Opens (E × ℝ), ∀ ρ : E × ℝ → U,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V →
      (∀ q ∈ V, boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      (∀ q ∈ V, ∀ w z : E,
        k.inner (ρ q) (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w)
          (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 z) =
          G.inner (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)
            (boundaryPoleJacobiLinear G (extChartAt I p p) q.1 q.2 w)
            (boundaryPoleJacobiLinear G (extChartAt I p p) q.1 q.2 z)) ∧
      ∀ q ∈ V, ∀ e : Fin 2 → E,
        curveDensity k (fun r => ρ (q.1, r))
          (fun i r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r (e i)) q.2 =
          curveDensity G (boundaryPoleFlowFamily G (extChartAt I p p) q.1)
            (fun i r => boundaryPoleJacobiLinear G (extChartAt I p p) q.1 r (e i)) q.2 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall
  let y := extChartAt I p p
  let F := fun x : U => extChartAt I p (x : M)
  let S := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
    F x ∈ O}
  obtain ⟨_hS, _hF, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hpoint (q : E × ℝ) (hq : q ∈ V) :
      F (ρ q) = boundaryPoleFlowFamily G y q.1 q.2 := by
    change extChartAt I p (ρ q : M) = _
    rw [(hall q hq).2]
    exact (extChartAt I p).right_inv (interior_subset (hall q hq).1.2)
  have hsource (q : E × ℝ) (hq : q ∈ V) : ρ q ∈ S := by
    have hx := (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target
      (hall q hq).1.2
    exact ⟨(hall q hq).2.symm ▸ hx, (hpoint q hq).symm ▸ (hall q hq).1.1⟩
  have hgram (q : E × ℝ) (hq : q ∈ V) (w z : E) :
      k.inner (ρ q) (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w)
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 z) =
        G.inner (boundaryPoleFlowFamily G y q.1 q.2)
          (boundaryPoleJacobiLinear G y q.1 q.2 w)
          (boundaryPoleJacobiLinear G y q.1 q.2 z) := by
    have hm := hmetric (ρ q) (hsource q hq)
      (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w)
      (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 z)
    have hmap := (boundaryBirthJacobi_tangent_map g p G O hG V ρ hρ hall q hq).1
    rw [hmap w, hmap z] at hm
    have hp := congrArg (fun x : E => G.inner x
      (boundaryPoleJacobiLinear (E := E) G y q.1 q.2 w : E)
      (boundaryPoleJacobiLinear (E := E) G y q.1 q.2 z : E)) (hpoint q hq)
    exact hm.trans hp
  refine ⟨hgram, ?_⟩
  intro q hq e
  unfold curveDensity
  apply congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt A.det)
  ext i j
  exact hgram q hq (e i) (e j)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryPhase_birth_density_limit
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ w z : E,
      G.inner y w z = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y w z) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ V : Opens (E × ℝ), ∀ ρ : E × ℝ → U,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V →
      (∀ q ∈ V, boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      (∀ q ∈ V, HasGeodesicEquationAt k (fun r => ρ (q.1, r)) q.2) →
      ∀ (v : E) (δ a : ℝ) (σ : E → TangentBundle 𝓘(ℝ, E) U) (W : Opens E),
        v ∈ W → a ∈ Ioo 0 δ → (∀ r ∈ Ioo 0 δ, (v, r) ∈ V) →
        (∀ u ∈ W, σ u = DifferentialGeometry.velocityLift
          (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) →
        (∀ t ∈ Ioo 0 δ, (σ v, t - a) ∈ k.geodesicFlowDomain) ∧
        ∀ e : Fin 2 → E,
          (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
          Tendsto (fun t : ℝ => curveDensity k
            (fun r => boundaryPhasePoint k σ v (r - a))
            (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall hgeo v δ a σ W hv ha hbirth hseed
  have hmatch := boundaryBirth_angular_continuation k V ρ hρ hgeo σ W hv ha hbirth hseed
  have hdensity := (boundaryBirthJacobi_gram_density g p G O hG V ρ hρ hall).2
  refine ⟨fun t ht => (hmatch t ht).1, ?_⟩
  intro e hON
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ := by
    have hδ : 0 < δ := lt_trans ha.1 ha.2
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht htδ
    exact ⟨ht, htδ⟩
  have heq : (fun t : ℝ => curveDensity k
      (fun r => boundaryPhasePoint k σ v (r - a))
      (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun t : ℝ => curveDensity G (boundaryPoleFlowFamily G (extChartAt I p p) v)
        (fun i r => boundaryPoleJacobiLinear G (extChartAt I p p) v r (e i)) t / t ^ 2) := by
    filter_upwards [hnear] with t ht
    have hp := (hmatch t ht).2.1
    have hcol := (hmatch t ht).2.2
    have hborn : curveDensity k (fun r => boundaryPhasePoint k σ v (r - a))
        (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t =
        curveDensity k (fun r => ρ (v, r))
          (fun i r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v r (e i)) t := by
      unfold curveDensity
      apply congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt A.det)
      ext i j
      have hc := congrArg₂ (fun w z : E => k.inner (boundaryPhasePoint k σ v (t - a)) w z)
        (hcol (e i)) (hcol (e j))
      have hb := congrArg (fun x : U => k.inner x
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v t (e i) : E)
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ v t (e j) : E)) hp
      exact hc.trans hb
    exact congrArg (fun d : ℝ => d / t ^ 2)
      (hborn.trans (hdensity (v, t) (hbirth t ht) e))
  exact (boundaryPoleJacobiLinear_density_div_sq_tendsto G (extChartAt I p p)
    v e hON).congr' heq.symm

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
