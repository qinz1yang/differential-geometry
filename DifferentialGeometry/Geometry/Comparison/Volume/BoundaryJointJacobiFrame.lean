module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Variation
public import DifferentialGeometry.Geometry.Geodesic.Equation.FromIntegralCurve
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorChartMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPoleJacobiFrame
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.VariationPairing
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPhaseJacobiLinearFrame
public import DifferentialGeometry.Geometry.Geodesic.Flow.Phase
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N] [interiorT2 : T2Space N]

noncomputable def boundaryJointJacobiLinear (F : E × ℝ → N) (v : E) (t : ℝ) :
    E →L[ℝ] TangentSpace I (F (v, t)) :=
  mfderiv 𝓘(ℝ, E) I (fun u => F (u, t)) v

omit ambientFinite modelBoundaryless interiorT2 in
theorem boundaryJointJacobiLinear_smoothAt (V : Opens (E × ℝ)) (F : E × ℝ → N)
    (hF : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ F V) (v w : E) (t : ℝ)
    (ht : (v, t) ∈ V) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun r => (⟨F (v, r), boundaryJointJacobiLinear (I := I) F v r w⟩ :
        TangentBundle I N)) t := by
  let K := 𝓘(ℝ, E).prod 𝓘(ℝ)
  let L : ℝ → TangentBundle K (E × ℝ) := fun r => ⟨(v, r), (w, 0)⟩
  have hL : ContMDiff 𝓘(ℝ) K.tangent ∞ L := by
    have hzero : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞
        (fun r : ℝ => (⟨r, 0⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)
    have hpair : ContMDiff 𝓘(ℝ) ((𝓘(ℝ, E)).tangent.prod (𝓘(ℝ)).tangent) ∞
        (fun r : ℝ => ((⟨v, w⟩ : TangentBundle 𝓘(ℝ, E) E),
          (⟨r, 0⟩ : TangentBundle 𝓘(ℝ) ℝ))) :=
      contMDiff_const.prodMk hzero
    exact (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (M := E) (M' := ℝ)).comp hpair
  have hmap : ContMDiffOn K.tangent I.tangent ∞ (tangentMapWithin K I F V)
      ((TotalSpace.proj : TangentBundle K (E × ℝ) → E × ℝ) ⁻¹' V) :=
    hF.contMDiffOn_tangentMapWithin (by simp) V.isOpen.uniqueMDiffOn
  have hopen : IsOpen ((TotalSpace.proj : TangentBundle K (E × ℝ) → E × ℝ) ⁻¹' V) :=
    V.isOpen.preimage
      (contMDiff_proj (n := ∞) (IB := K) (TangentSpace K : (E × ℝ) → Type _)).continuous
  have hQ : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun r => tangentMapWithin K I F V (L r)) t :=
    (hmap.contMDiffAt (hopen.mem_nhds ht)).comp (f := L) t hL.contMDiffAt
  have hnear : ∀ᶠ r in 𝓝 t, (v, r) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
  have hev : (fun r => tangentMapWithin K I F V (L r)) =ᶠ[𝓝 t]
      (fun r => (⟨F (v, r), boundaryJointJacobiLinear (I := I) F v r w⟩ :
        TangentBundle I N)) := by
    filter_upwards [hnear] with r hr
    have hfull : MDifferentiableAt K I F (v, r) :=
      (hF.contMDiffAt (V.isOpen.mem_nhds hr)).mdifferentiableAt (by simp)
    have hwithin := tangentMapWithin_eq_tangentMap (p := L r)
      (V.isOpen.uniqueMDiffOn (v, r) hr) hfull
    rw [hwithin]
    have hincl : HasMFDerivAt 𝓘(ℝ, E) K (fun u : E => (u, r)) v
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) :=
      (hasMFDerivAt_id v).prodMk (hasMFDerivAt_const r v)
    have hcomp := mfderiv_comp v hfull hincl.mdifferentiableAt
    rw [hincl.mfderiv] at hcomp
    have happ := congrArg (fun A : E →L[ℝ] E => A w) hcomp
    have hvalue : (mfderiv 𝓘(ℝ, E) I (fun u : E => F (u, r)) v w : E) =
        mfderiv K I F (v, r) (w, 0) := happ
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq hvalue.symm
  exact hQ.congr_of_eventuallyEq hev.symm

omit ambientFinite modelBoundaryless interiorSmooth interiorT2 in
private theorem jointLinear_angular (V : Opens (E × ℝ)) (F : E × ℝ → N)
    (hF : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ F V) (v w : E) (t : ℝ)
    (ht : (v, t) ∈ V) :
    (mfderiv 𝓘(ℝ) I (fun s : ℝ => F (v + s • w, t)) 0 (1 : ℝ) : E) =
      boundaryJointJacobiLinear (I := I) F v t w := by
  have hpoint : ContMDiffAt 𝓘(ℝ, E) I ∞ (fun u : E => F (u, t)) v :=
    (hF.contMDiffAt (V.isOpen.mem_nhds ht)).comp (f := fun u : E => (u, t)) v
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hline : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hlineMF := hline.hasFDerivAt.hasMFDerivAt
  have hlineApplied : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s : ℝ => v + s • w)
      0 (1 : ℝ) : E) = w := by
    have hh := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hlineMF.mfderiv
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s : ℝ => v + s • w)
      0 (1 : ℝ) : E) = (1 : ℝ) • w at hh
    exact hh.trans (one_smul ℝ w)
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hpoint.mdifferentiableAt (by simp)) hlineMF.mdifferentiableAt
    (show v + (0 : ℝ) • w = v by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [hlineApplied] at hchain
  exact hchain

theorem boundaryJointJacobiLinear_jacobi (g : SmoothRiemannianMetric I N)
    (V : Opens (E × ℝ)) (F : E × ℝ → N)
    (hF : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ F V)
    (hgeo : ∀ q ∈ V, HasGeodesicEquationAt g (fun r => F (q.1, r)) q.2)
    (v w : E) (t : ℝ) (ht : (v, t) ∈ V) :
    IsJacobiAt g (fun r => F (v, r))
      (fun r => boundaryJointJacobiLinear (I := I) F v r w) t ∧
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun r => (⟨F (v, r), boundaryJointJacobiLinear (I := I) F v r w⟩ :
        TangentBundle I N)) t := by
  refine ⟨?_, boundaryJointJacobiLinear_smoothAt V F hF v w t ht⟩
  let K := 𝓘(ℝ).prod 𝓘(ℝ)
  let A : ℝ × ℝ → E × ℝ := fun q => (v + q.1 • w, q.2)
  let D : Set (ℝ × ℝ) := A ⁻¹' V
  let Fs : ℝ × ℝ → N := fun q => F (A q)
  have hline : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => v + s • w) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hA : ContMDiff K (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞ A :=
    (hline.comp contMDiff_fst).prodMk contMDiff_snd
  have hDopen : IsOpen D := V.isOpen.preimage hA.continuous
  have hDzero : (0, t) ∈ D := by
    change (v + (0 : ℝ) • w, t) ∈ V
    simpa only [zero_smul, add_zero] using ht
  have hFs : ContMDiffOn K I ∞ Fs D := hF.comp hA.contMDiffOn (fun q hq => hq)
  obtain ⟨φ, ψ, hφ, hψ, hφid, hψid, hrange⟩ :=
    DifferentialGeometry.exists_contDiff_prodMap_range_subset (hDopen.mem_nhds hDzero)
  let Fhat : ℝ → ℝ → N := fun s r => Fs (φ s, ψ r)
  have hψtime : ψ t = t := hψid.eq_of_nhds
  have hphase : ContMDiff K K ∞ (fun q : ℝ × ℝ => (φ q.1, ψ q.2)) :=
    (hφ.contMDiff.comp contMDiff_fst).prodMk (hψ.contMDiff.comp contMDiff_snd)
  have hFhat : ContMDiff K I ∞ (fun q : ℝ × ℝ => Fhat q.1 q.2) := by
    intro q
    have hq : (φ q.1, ψ q.2) ∈ D := hrange ⟨q, rfl⟩
    exact (hFs.contMDiffAt (hDopen.mem_nhds hq)).comp
      (f := fun z : ℝ × ℝ => (φ z.1, ψ z.2)) q hphase.contMDiffAt
  have hvariation : Variation.Coordinates.IsSmoothVariation Fhat := hFhat.of_le ENat.LEInfty.out
  have hzero : ∀ s : ℝ, covDerivAlong g (fun r => Fhat s r)
      (fun r => mfderiv 𝓘(ℝ) I (fun u => Fhat s u) r 1) t = 0 := by
    intro s
    have hdom : (φ s, t) ∈ D := by
      have hd : (φ s, ψ t) ∈ D := hrange ⟨(s, t), rfl⟩
      rwa [hψtime] at hd
    have hg := hgeo (v + φ s • w, t) hdom
    have hev : (fun r => Fhat s r) =ᶠ[𝓝 t] (fun r => F (v + φ s • w, r)) := by
      filter_upwards [hψid] with r hr
      simp only [Fhat, Fs, A, hr, id_eq]
    have hgeoHat := HasGeodesicEquationAt.congr_of_eventuallyEq_at hev.eq_of_nhds hev hg
    have hslice : ContMDiffAt 𝓘(ℝ) I 2 (fun r => Fhat s r) t :=
      (hFhat.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.of_le (by norm_num)
    exact Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g _ t hslice hgeoHat
  have hjac := isJacobiAt_variationField_of_covDerivAlong_velocity_eq_zero
    g Fhat hvariation t hzero
  have hnear : ∀ᶠ r in 𝓝 t, (v, r) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
  have hfield : (fun r => (⟨Fhat 0 r,
      mfderiv 𝓘(ℝ) I (fun s => Fhat s r) 0 1⟩ : TangentBundle I N)) =ᶠ[𝓝 t]
      (fun r => (⟨F (v, r), boundaryJointJacobiLinear (I := I) F v r w⟩ :
        TangentBundle I N)) := by
    filter_upwards [hψid, hnear] with r hr hvr
    have hspatial : (fun s => Fhat s r) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => F (v + s • w, r)) := by
      filter_upwards [hφid] with s hs
      simp only [Fhat, Fs, A, hs, hr, id_eq]
    have hder : mfderiv 𝓘(ℝ) I (fun s => Fhat s r) 0 =
        mfderiv 𝓘(ℝ) I (fun s : ℝ => F (v + s • w, r)) 0 := hspatial.mfderiv_eq
    have happ := congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) hder
    have hvalue := happ.trans (jointLinear_angular V F hF v w r hvr)
    apply TotalSpace.ext
    · exact hspatial.eq_of_nhds.trans
        (congrArg (fun u : E => F (u, r)) (show v + (0 : ℝ) • w = v by simp))
    · exact heq_of_eq hvalue
  exact hjac.congr_of_eventuallyEq hfield

end DifferentialGeometry.Geometry.Comparison.Volume
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirthJacobi_covariant_pairing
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
      ∀ q ∈ V, ∀ w z : E,
        k.inner (ρ q)
            (covDerivAlong k (fun r => ρ (q.1, r))
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2)
            (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 z) =
          G.inner (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)
            (covDerivAlong G (boundaryPoleFlowFamily G (extChartAt I p p) q.1)
              (fun r => boundaryPoleJacobiLinear (E := E) G (extChartAt I p p) q.1 r w) q.2)
            (boundaryPoleJacobiLinear (E := E) G (extChartAt I p p) q.1 q.2 z) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall q hq w z
  let y := extChartAt I p p
  let F := fun x : U => extChartAt I p (x : M)
  let S := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
    F x ∈ O}
  obtain ⟨hS, hF, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hpoint (a : E × ℝ) (ha : a ∈ V) :
      F (ρ a) = boundaryPoleFlowFamily G y a.1 a.2 := by
    change extChartAt I p (ρ a : M) = _
    rw [(hall a ha).2]
    exact (extChartAt I p).right_inv (interior_subset (hall a ha).1.2)
  have hsource : ρ q ∈ S := by
    have hx := (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target
      (hall q hq).1.2
    change (ρ q : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
      F (ρ q) ∈ O
    exact ⟨(hall q hq).2.symm ▸ hx, (hpoint q hq).symm ▸ (hall q hq).1.1⟩
  have hη := hρ.contMDiffAt (V.isOpen.mem_nhds hq)
  have hnat := Connection.ParallelTransport.Naturality.inner_covDerivAlong_parameter_derivative_map_of_local_isometry_on
    k G hS hF hmetric hη hsource w z
  have htime : ∀ᶠ r in 𝓝 q.2, (q.1, r) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
  have hcurve : (fun r => F (ρ (q.1, r))) =ᶠ[𝓝 q.2]
      boundaryPoleFlowFamily G y q.1 := by
    filter_upwards [htime] with r hr
    exact hpoint (q.1, r) hr
  have hcolumn (u : E) (r : ℝ) (hr : (q.1, r) ∈ V) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, r))) q.1 u : E) =
        boundaryPoleJacobiLinear (E := E) G y q.1 r u := by
    have hnear : ∀ᶠ a in 𝓝 q.1, (a, r) ∈ V :=
      (V.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hr
    have heq : (fun a => F (ρ (a, r))) =ᶠ[𝓝 q.1]
        (fun a => boundaryPoleFlowFamily G y a r) := by
      filter_upwards [hnear] with a ha
      exact hpoint (a, r) ha
    have hd := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    exact congrArg (fun A : E →L[ℝ] E => A u) hd
  have hfield : ∀ᶠ r in 𝓝 q.2,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, r))) q.1 w : E) =
        boundaryPoleJacobiLinear (E := E) G y q.1 r w := by
    filter_upwards [htime] with r hr
    exact hcolumn w r hr
  have hcov := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve G
    (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, r))) q.1 w)
    (fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r w) hcurve hfield
  change G.inner (F (ρ q))
    (covDerivAlong G (fun r => F (ρ (q.1, r)))
      (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, r))) q.1 w) q.2)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, q.2))) q.1 z) =
      k.inner (ρ q) (covDerivAlong k (fun r => ρ (q.1, r))
        (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2)
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 z) at hnat
  have hboth := congrArg₂ (fun a b : E => G.inner (F (ρ q)) a b)
    hcov (hcolumn z q.2 hq)
  have hbase := congrArg (fun a : E => G.inner a
    (covDerivAlong G (boundaryPoleFlowFamily G y q.1)
      (fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r w) q.2)
    (boundaryPoleJacobiLinear (E := E) G y q.1 q.2 z)) (hpoint q hq)
  exact hnat.symm.trans (hboth.trans hbase)

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirth_phase_continuation (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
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
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hgeo v₀ a hva
  obtain ⟨σ, W, ε, hv, hε, hσ, hbase, _hvel, hmatch, _hinit⟩ :=
    DifferentialGeometry.Geometry.Geodesic.Flow.exists_geodesicFlowPhase_eqOn
      (g := k) (V := V) (ρ := ρ) hρ hgeo hva
  refine ⟨σ, W, ε, hv, hε, hσ, hbase, ?_, ?_⟩
  · intro v hv s hs
    obtain ⟨hdom, hpoint, hjac⟩ := hmatch v hv s hs
    exact ⟨hdom, hpoint, hjac⟩
  · intro v hv w t ht
    exact DifferentialGeometry.Geometry.Geodesic.Flow.isJacobiAt_geodesicFlowPhase
      (g := k) (W := W) (σ := σ) hσ hv w t ht

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirth_phase_initial_frame (g : SmoothRiemannianMetric I M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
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
            Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (u, r)) a) ∧
          ∀ u ∈ W, ∀ w : E,
            (boundaryPhaseJacobiLinear k σ u 0 w : E) =
                boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u a w ∧
              covDerivAlong k (fun r => boundaryPhasePoint k σ u r)
                  (fun r => boundaryPhaseJacobiLinear k σ u r w) 0 =
                covDerivAlong k (fun r => ρ (u, r))
                  (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ u r w) a := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hgeo v₀ a hva
  obtain ⟨σ, W, ε, hv, hε, hσ, hbase, hvel, hmatch, hinit⟩ :=
    DifferentialGeometry.Geometry.Geodesic.Flow.exists_geodesicFlowPhase_eqOn
      (g := k) (V := V) (ρ := ρ) hρ hgeo hva
  refine ⟨σ, W, ε, hv, hε, hσ, hbase, ?_, hvel, hinit⟩
  intro v hv s hs
  obtain ⟨hdom, hpoint, hjac⟩ := hmatch v hv s hs
  exact ⟨hdom, hpoint, hjac⟩

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryBirthJacobi_tangent_map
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
    let F := fun x : U => extChartAt I p (x : M)
    ∀ V : Opens (E × ℝ), ∀ ρ : E × ℝ → U,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V →
      (∀ q ∈ V, boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
          (O : Set E) ∩ interior (extChartAt I p).target ∧
        (ρ q : M) = (extChartAt I p).symm
          (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)) →
      ∀ q ∈ V,
        (∀ w : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ q)
            (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 q.2 w) : E) =
          boundaryPoleJacobiLinear (E := E) G (extChartAt I p p) q.1 q.2 w) ∧
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ q)
            (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E)) (fun r => ρ (q.1, r)) q.2) : E) =
          Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
            (boundaryPoleFlowFamily G (extChartAt I p p) q.1) q.2) ∧
        ∀ w : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ q)
            (covDerivAlong k (fun r => ρ (q.1, r))
              (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) q.2) : E) =
          covDerivAlong G (boundaryPoleFlowFamily G (extChartAt I p p) q.1)
            (fun r => boundaryPoleJacobiLinear (E := E) G (extChartAt I p p) q.1 r w) q.2 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro V ρ hρ hall q hq
  let y := extChartAt I p p
  let F := fun x : U => extChartAt I p (x : M)
  let S := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
    F x ∈ O}
  obtain ⟨hS, hF, hmetric⟩ := boundaryInteriorChart_metric_isometry g p G O hG
  have hpoint (a : E × ℝ) (ha : a ∈ V) :
      F (ρ a) = boundaryPoleFlowFamily G y a.1 a.2 := by
    change extChartAt I p (ρ a : M) = _
    rw [(hall a ha).2]
    exact (extChartAt I p).right_inv (interior_subset (hall a ha).1.2)
  have hsource (a : E × ℝ) (ha : a ∈ V) : ρ a ∈ S := by
    have hx := (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_target
      (hall a ha).1.2
    change (ρ a : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
      F (ρ a) ∈ O
    exact ⟨(hall a ha).2.symm ▸ hx, (hpoint a ha).symm ▸ (hall a ha).1.1⟩
  have htime : ∀ᶠ r in 𝓝 q.2, (q.1, r) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
  have hcurve : (fun r => F (ρ (q.1, r))) =ᶠ[𝓝 q.2]
      boundaryPoleFlowFamily G y q.1 := by
    filter_upwards [htime] with r hr
    exact hpoint (q.1, r) hr
  have hcompositeColumn (u : E) (r : ℝ) (hr : (q.1, r) ∈ V) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => F (ρ (a, r))) q.1 u : E) =
        boundaryPoleJacobiLinear (E := E) G y q.1 r u := by
    have hnear : ∀ᶠ a in 𝓝 q.1, (a, r) ∈ V :=
      (V.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hr
    have heq : (fun a => F (ρ (a, r))) =ᶠ[𝓝 q.1]
        (fun a => boundaryPoleFlowFamily G y a r) := by
      filter_upwards [hnear] with a ha
      exact hpoint (a, r) ha
    have hd := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    exact congrArg (fun A : E →L[ℝ] E => A u) hd
  have hmapColumn (u : E) (r : ℝ) (hr : (q.1, r) ∈ V) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ (q.1, r))
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r u) : E) =
        boundaryPoleJacobiLinear (E := E) G y q.1 r u := by
    have hslice : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a => ρ (a, r)) q.1 :=
      (hρ.contMDiffAt (V.isOpen.mem_nhds hr)).comp q.1
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have hFAt := (hF ⟨ρ (q.1, r), hsource (q.1, r) hr⟩).contMDiffAt
    have hcomp := mfderiv_comp q.1 (hFAt.mdifferentiableAt (by simp))
      (hslice.mdifferentiableAt (by simp))
    have hcompApplied := congrArg (fun A : E →L[ℝ] E => A u) hcomp
    exact hcompApplied.symm.trans (hcompositeColumn u r hr)
  have hγ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun r => ρ (q.1, r)) q.2 :=
    (hρ.contMDiffAt (V.isOpen.mem_nhds hq)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hFAt := (hF ⟨ρ q, hsource q hq⟩).contMDiffAt
  refine ⟨(fun w => hmapColumn w q.2 hq), ?_, ?_⟩
  · have hcomp := mfderiv_comp q.2 (hFAt.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))
    have hcompApplied := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
    have hder := hcurve.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E))
    have hderApplied := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hder
    exact hcompApplied.symm.trans hderApplied
  · intro w
    have hfield := boundaryJointJacobiLinear_smoothAt V ρ hρ q.1 w q.2 hq
    have hdiff := Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      (hfield.of_le (by norm_num))
    have hnat := Connection.ParallelTransport.Naturality.covDerivAlong_map_of_local_isometry_on k G hS hF hmetric
      (fun r => ρ (q.1, r))
      (fun r => boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w)
      (hsource q hq) hγ hdiff
    have hmapped : ∀ᶠ r in 𝓝 q.2,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ (q.1, r))
          (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w) : E) =
          boundaryPoleJacobiLinear (E := E) G y q.1 r w := by
      filter_upwards [htime] with r hr
      exact hmapColumn w r hr
    have hcov := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve G
      (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (ρ (q.1, r))
        (boundaryJointJacobiLinear (I := 𝓘(ℝ, E)) ρ q.1 r w))
      (fun r => boundaryPoleJacobiLinear (E := E) G y q.1 r w) hcurve hmapped
    exact hnat.trans hcov

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
