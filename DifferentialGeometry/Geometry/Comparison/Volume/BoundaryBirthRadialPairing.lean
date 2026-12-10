module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Orthogonality
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorChartMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryJointJacobiFrame
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleJacobiFrame
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem boundaryPoleJacobiLinear_velocity_pairing
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E) (t : ℝ)
    (ht : ((⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E), t) ∈ G.geodesicFlowDomain) :
    G.inner (boundaryPoleFlowFamily G y v t)
        (boundaryPoleJacobiLinear (E := E) G y v t w)
        (curveVelocity (I := 𝓘(ℝ, E)) (boundaryPoleFlowFamily G y v) t) = t * G.inner y w v ∧
      G.inner (boundaryPoleFlowFamily G y v t)
        (covDerivAlong G (boundaryPoleFlowFamily G y v)
          (fun r => boundaryPoleJacobiLinear (E := E) G y v r w) t)
        (curveVelocity (I := 𝓘(ℝ, E)) (boundaryPoleFlowFamily G y v) t) = G.inner y w v := by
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
  have hγ (a : ℝ) (ha : a ∈ s) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) 2 γ a :=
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
  have hgeo : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn G γ
      (interior s) := by
    intro a ha
    have ham : a ∈ s := interior_subset ha
    have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow G y v
    exact (hi.isGeodesicAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds ham)).hasGeodesicEquationAt
  have hvel : (curveVelocity (I := 𝓘(ℝ, E)) γ 0 : E) = v := by
    have hMF : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
      (boundaryPoleFlowFamily_initial (E := E) G y v).2.hasFDerivAt.hasMFDerivAt
    have hh := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hMF.mfderiv
    change (curveVelocity (I := 𝓘(ℝ, E)) γ 0 : E) = (1 : ℝ) • v at hh
    simpa only [one_smul] using hh
  have hbase : γ 0 = y := (boundaryPoleFlowFamily_initial (E := E) G y v).1
  have hinit := boundaryPoleJacobiLinear_initial (E := E) G y v w
  have hstart : G.inner (γ 0)
      (covDerivAlong G γ (fun r => boundaryPoleJacobiLinear (E := E) G y v r w) 0)
      (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = G.inner y w v := by
    rw [hinit.2, hvel, hbase]
  have hinnerZero : G.inner (γ 0) (0 : E)
      (curveVelocity (I := 𝓘(ℝ, E)) γ 0) = 0 := by
    have hz := (G.inner (γ 0)).map_zero
    have hzApplied := congrArg
      (fun A : TangentSpace 𝓘(ℝ, E) (γ 0) →L[ℝ] ℝ =>
        A (curveVelocity (I := 𝓘(ℝ, E)) γ 0)) hz
    exact hzApplied
  have hlinear := Variation.Jacobi.inner_curveVelocity_eq_add_mul_of_isJacobiAt G γ
    (fun r => boundaryPoleJacobiLinear (E := E) G y v r w)
    hs hγ hgeo (hJ w) (hDJ w) (hJac w) (a := 0) (t := t) hzero ht
  have hderiv := Variation.Jacobi.inner_covDerivAlong_curveVelocity_eq_of_isJacobiAt G γ
    (fun r => boundaryPoleJacobiLinear (E := E) G y v r w)
    hs hγ hgeo (hJ w) (hDJ w) (hJac w) (a := 0) (t := t) hzero ht
  refine ⟨?_, hderiv.trans hstart⟩
  simp only [hinit.1, hinnerZero, zero_add, sub_zero, hstart] at hlinear
  exact hlinear

theorem boundaryPoleJacobiLinear_perpendicular
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (y v w : E)
    (hperp : G.inner y w v = 0) (t : ℝ)
    (ht : ((⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E), t) ∈ G.geodesicFlowDomain) :
    G.inner (boundaryPoleFlowFamily G y v t)
        (boundaryPoleJacobiLinear (E := E) G y v t w)
        (curveVelocity (I := 𝓘(ℝ, E)) (boundaryPoleFlowFamily G y v) t) = 0 ∧
      G.inner (boundaryPoleFlowFamily G y v t)
        (covDerivAlong G (boundaryPoleFlowFamily G y v)
          (fun r => boundaryPoleJacobiLinear (E := E) G y v r w) t)
        (curveVelocity (I := 𝓘(ℝ, E)) (boundaryPoleFlowFamily G y v) t) = 0 := by
  have hh := boundaryPoleJacobiLinear_velocity_pairing (E := E) G y v w t ht
  simpa only [hperp, mul_zero] using hh

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirthJacobi_radial_pairing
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
      (∀ q ∈ V,
        ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
          G.geodesicFlowDomain ∧
        boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      ∀ q ∈ V, ∀ w : E,
        k.inner (ρ q) (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w)
            (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) =
          q.2 * G.inner (extChartAt I p p) w q.1 ∧
        k.inner (ρ q)
            (covDerivAlong k (fun r => ρ (q.1, r))
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2)
            (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) =
          G.inner (extChartAt I p p) w q.1 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall q hq w
  let y := extChartAt I p p
  let F := fun x : U => extChartAt I p (x : M)
  obtain ⟨_hS, _hF, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hpoint : F (ρ q) = boundaryPoleFlowFamily G y q.1 q.2 := by
    change extChartAt I p (ρ q : M) = _
    rw [(hall q hq).2.2]
    exact (extChartAt I p).right_inv (interior_subset (hall q hq).2.1.2)
  have hsource : (ρ q : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
      F (ρ q) ∈ O := by
    have hx := (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target
      (hall q hq).2.1.2
    exact ⟨(hall q hq).2.2.symm ▸ hx, hpoint.symm ▸ (hall q hq).2.1.1⟩
  have hmap := boundaryBirthJacobi_tangent_map g p G O hG V ρ hρ
    (fun a ha => (hall a ha).2) q hq
  let γ := fun r => ρ (q.1, r)
  let J := fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w
  let Γ := boundaryPoleFlowFamily G y q.1
  let P := fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r w
  have hleft := hmetric (ρ q) hsource (J q.2) (curveVelocity (I := 𝓘(ℝ, E)) γ q.2)
  have hright := hmetric (ρ q) hsource (covDerivAlong k γ J q.2)
    (curveVelocity (I := 𝓘(ℝ, E)) γ q.2)
  have hleftMap := congrArg₂ (fun a b : E => G.inner (F (ρ q)) a b)
    (hmap.1 w) hmap.2.1
  have hrightMap := congrArg₂ (fun a b : E => G.inner (F (ρ q)) a b)
    (hmap.2.2 w) hmap.2.1
  have hleftPoint := congrArg (fun a : E => G.inner a (P q.2)
    (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2)) hpoint
  have hrightPoint := congrArg (fun a : E => G.inner a (covDerivAlong G Γ P q.2)
    (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2)) hpoint
  have hpole := boundaryPoleJacobiLinear_velocity_pairing G y q.1 w q.2 (hall q hq).1
  exact ⟨(hleft.trans (hleftMap.trans hleftPoint)).trans hpole.1,
    (hright.trans (hrightMap.trans hrightPoint)).trans hpole.2⟩

theorem boundaryBirthJacobi_perpendicular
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
      (∀ q ∈ V,
        ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
          G.geodesicFlowDomain ∧
        boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      ∀ q ∈ V, ∀ w : E, G.inner (extChartAt I p p) w q.1 = 0 →
        k.inner (ρ q) (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w)
            (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) =
          0 ∧
        k.inner (ρ q)
            (covDerivAlong k (fun r => ρ (q.1, r))
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2)
            (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) =
          0 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall q hq w hperp
  have hh := boundaryBirthJacobi_radial_pairing g p G O hG V ρ hρ hall q hq w
  simpa only [hperp, mul_zero] using hh

theorem boundaryBirth_velocity_norm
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
      (∀ q ∈ V,
        ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
          G.geodesicFlowDomain ∧
        boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      ∀ q ∈ V, k.inner (ρ q)
          (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2)
          (curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) =
        G.inner (extChartAt I p p) q.1 q.1 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall q hq
  let y := extChartAt I p p
  let F := fun x : U => extChartAt I p (x : M)
  obtain ⟨_hS, _hF, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hpoint : F (ρ q) = boundaryPoleFlowFamily G y q.1 q.2 := by
    change extChartAt I p (ρ q : M) = _
    rw [(hall q hq).2.2]
    exact (extChartAt I p).right_inv (interior_subset (hall q hq).2.1.2)
  have hsource : (ρ q : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
      F (ρ q) ∈ O := by
    have hx := (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target
      (hall q hq).2.1.2
    exact ⟨(hall q hq).2.2.symm ▸ hx, hpoint.symm ▸ (hall q hq).2.1.1⟩
  have hmap := boundaryBirthJacobi_tangent_map g p G O hG V ρ hρ
    (fun a ha => (hall a ha).2) q hq
  let γ := fun r => ρ (q.1, r)
  let Γ := boundaryPoleFlowFamily G y q.1
  have hmetricNorm := hmetric (ρ q) hsource
    (curveVelocity (I := 𝓘(ℝ, E)) γ q.2) (curveVelocity (I := 𝓘(ℝ, E)) γ q.2)
  have hnormMap := congrArg₂ (fun a b : E => G.inner (F (ρ q)) a b)
    hmap.2.1 hmap.2.1
  have hnormPoint := congrArg (fun a : E => G.inner a
    (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2) (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2)) hpoint
  let seed : TangentBundle 𝓘(ℝ, E) E := ⟨y, q.1⟩
  have hMF := G.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top (hall q hq).1
  have hvel : (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2 : E) =
      (G.geodesicFlow seed q.2).snd := by
    have hh := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hMF.mfderiv
    change (curveVelocity (I := 𝓘(ℝ, E)) Γ q.2 : E) =
      (1 : ℝ) • (G.geodesicFlow seed q.2).snd at hh
    simpa only [one_smul] using hh
  have henergy := G.inner_geodesicFlow_eq (r := ⊤) le_top seed q.2 (hall q hq).1
  have hvelInner := congrArg₂ (fun a b : E => G.inner (Γ q.2) a b) hvel hvel
  exact (hmetricNorm.trans (hnormMap.trans hnormPoint)).trans (hvelInner.trans henergy)

end DifferentialGeometry.Geometry.Comparison.Volume
