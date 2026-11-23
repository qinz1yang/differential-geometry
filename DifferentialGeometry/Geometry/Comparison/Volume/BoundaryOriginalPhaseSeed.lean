module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Analysis.Calculus.Smoothness.AnisotropicJoint
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorEquation
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPolePositiveFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M]

theorem boundary_original_phase_seed (V : Opens (E × ℝ)) (R : E × ℝ → M)
    (hR : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ R V)
    (henter : ∀ q ∈ V, I.IsInteriorPoint (R q)) (v₀ : E) (a : ℝ) (hva : (v₀, a) ∈ V) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    letI := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    ∃ ρ : E × ℝ → U, ∃ σ : E → TangentBundle 𝓘(ℝ, E) U,
      (∀ q ∈ V, (ρ q : M) = R q) ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ {v : E | (v, a) ∈ V} ∧
      ∀ v : E, (v, a) ∈ V → (σ v).proj = ρ (v, a) ∧
        ((σ v).snd : E) = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) a (1 : ℝ) := by
  classical
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  let p : U := ⟨R (v₀, a), henter (v₀, a) hva⟩
  let ρ : E × ℝ → U := fun q => if hq : I.IsInteriorPoint (R q) then ⟨R q, hq⟩ else p
  have hρval (q : E × ℝ) (hq : q ∈ V) : (ρ q : M) = R q := by
    dsimp only [ρ]
    rw [dite_eq_left (henter q hq)]
  let K := 𝓘(ℝ, E).prod 𝓘(ℝ)
  have hρ : ContMDiffOn K 𝓘(ℝ, E) ∞ ρ V := by
    intro q hq
    have hev : (fun z => (ρ z : M)) =ᶠ[𝓝 q] R :=
      eventually_of_mem (V.isOpen.mem_nhds hq) (fun z hz => hρval z hz)
    have hold : ContMDiffAt K I ∞ ρ q :=
      (ContMDiffAt.subtypeVal_comp_iff U ρ q).mp
        ((hR.contMDiffAt (V.isOpen.mem_nhds hq)).congr_of_eventuallyEq hev)
    exact (Φ.contMDiff.contMDiffAt.comp q hold).contMDiffWithinAt
  let L : E → TangentBundle K (E × ℝ) := fun v => ⟨(v, a), (0, 1)⟩
  have hL : ContMDiff 𝓘(ℝ, E) K.tangent ∞ L := by
    have hzero : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun v : E => (⟨v, 0⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : E → Type _)
    have hpair : ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).tangent.prod (𝓘(ℝ)).tangent) ∞
        (fun v : E => ((⟨v, 0⟩ : TangentBundle 𝓘(ℝ, E) E),
          (⟨a, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ))) :=
      hzero.prodMk contMDiff_const
    exact (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (M := E) (M' := ℝ)).comp hpair
  let σ : E → TangentBundle 𝓘(ℝ, E) U := fun v => tangentMapWithin K 𝓘(ℝ, E) ρ V (L v)
  have hmap : ContMDiffOn K.tangent (𝓘(ℝ, E)).tangent ∞
      (tangentMapWithin K 𝓘(ℝ, E) ρ V)
      ((TotalSpace.proj : TangentBundle K (E × ℝ) → E × ℝ) ⁻¹' V) :=
    hρ.contMDiffOn_tangentMapWithin (by simp) V.isOpen.uniqueMDiffOn
  have hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ {v : E | (v, a) ∈ V} :=
    hmap.comp hL.contMDiffOn (fun v hv => hv)
  refine ⟨ρ, σ, hρval, hρ, hσ, ?_⟩
  intro v hv
  have hfull : MDifferentiableAt K 𝓘(ℝ, E) ρ (v, a) :=
    (hρ.contMDiffAt (V.isOpen.mem_nhds hv)).mdifferentiableAt (by simp)
  have hwithin := tangentMapWithin_eq_tangentMap (p := L v)
    (V.isOpen.uniqueMDiffOn (v, a) hv) hfull
  have hseed : ((σ v).snd : E) = mfderiv K 𝓘(ℝ, E) ρ (v, a) (0, 1) :=
    congrArg (fun z : TangentBundle 𝓘(ℝ, E) U => (z.snd : E)) hwithin
  have hincl : HasMFDerivAt 𝓘(ℝ) K (fun t : ℝ => (v, t)) a
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const v a).prodMk (hasMFDerivAt_id a)
  have hcomp := mfderiv_comp a hfull hincl.mdifferentiableAt
  rw [hincl.mfderiv] at hcomp
  have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
  have hvalue : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) a (1 : ℝ) : E) =
      mfderiv K 𝓘(ℝ, E) ρ (v, a) (0, 1) := happ
  exact ⟨rfl, hseed.trans hvalue.symm⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundary_original_phase_flow_matches (g : SmoothRiemannianMetric I M)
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
      (∀ v ∈ W, ((σ v).proj : M) = R (v, a)) ∧
      ∀ v ∈ W, ∀ s ∈ Metric.ball (0 : ℝ) ε,
        (σ v, s) ∈ k.geodesicFlowDomain ∧
        ((k.geodesicFlow (σ v) s).proj : M) = R (v, s + a) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨ρ, σ, hρval, hρ, hσ, hseed⟩ :=
    boundary_original_phase_seed V R hR henter v₀ a hva
  let W : Set E := {v | (v, a) ∈ V}
  have hWopen : IsOpen W := V.isOpen.preimage (continuous_id.prodMk continuous_const)
  let K := 𝓘(ℝ, E).prod 𝓘(ℝ)
  let P : Set (E × ℝ) := W ×ˢ univ
  let phase : E × ℝ → TangentBundle 𝓘(ℝ, E) U × ℝ := fun q => (σ q.1, q.2)
  have hphase : ContMDiffOn K ((𝓘(ℝ, E)).tangent.prod 𝓘(ℝ)) ∞ phase P :=
    (hσ.comp contMDiff_fst.contMDiffOn (fun q hq => hq.1)).prodMk
      contMDiff_snd.contMDiffOn
  have hPopen : IsOpen P := hWopen.prod isOpen_univ
  have kopen := k.isOpen_geodesicFlowDomain (r := ⊤) le_top
  let S : Set (E × ℝ) := (P ∩ phase ⁻¹' k.geodesicFlowDomain) ∩
    (fun q : E × ℝ => (q.1, q.2 + a)) ⁻¹' V
  have hSopen : IsOpen S :=
    (hphase.continuousOn.isOpen_inter_preimage hPopen kopen).inter
      (V.isOpen.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  have hSzero : (v₀, 0) ∈ S :=
    ⟨⟨⟨hva, mem_univ 0⟩, k.mem_geodesicFlowDomain_zero (r := ⊤) le_top (σ v₀)⟩,
      by
        change (v₀, 0 + a) ∈ V
        simpa only [zero_add] using hva⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hSopen.mem_nhds hSzero)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  let Z : Opens E := ⟨interior A, isOpen_interior⟩
  have hZzero : v₀ ∈ Z := mem_interior_iff_mem_nhds.mpr hA
  have hcommon (v : E) (hv : v ∈ Z) (s : ℝ) (hs : s ∈ Metric.ball 0 ε) :
      (σ v, s) ∈ k.geodesicFlowDomain ∧ (v, s + a) ∈ V := by
    have hq : (v, s) ∈ S := hAB ⟨interior_subset hv, hεB hs⟩
    exact ⟨hq.1.2, hq.2⟩
  have hZsub : (Z : Set E) ⊆ W := by
    intro v hv
    have hq : (v, (0 : ℝ)) ∈ S :=
      hAB ⟨interior_subset hv, hεB (Metric.mem_ball_self hε)⟩
    exact hq.1.1.1
  refine ⟨σ, Z, ε, hZzero, hε, hσ.mono hZsub, ?_, ?_⟩
  · intro v hv
    exact (congrArg (fun x : U => (x : M)) (hseed v (hZsub hv)).1).trans
      (hρval (v, a) (hZsub hv))
  · intro v hv
    let γ : ℝ → U := fun s => ρ (v, s + a)
    let η : ℝ → U := fun s => (k.geodesicFlow (σ v) s).proj
    have hflow (s : ℝ) (hs : s ∈ Metric.ball 0 ε) :
        (σ v, s) ∈ k.geodesicFlowDomain := (hcommon v hv s hs).1
    have hγsmooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ (Metric.ball 0 ε) := by
      intro s hs
      have hρat : ContMDiffAt K 𝓘(ℝ, E) ∞ ρ (v, s + a) :=
        hρ.contMDiffAt (V.isOpen.mem_nhds (hcommon v hv s hs).2)
      have hh : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ s :=
        hρat.comp (f := fun t : ℝ => (v, t + a)) s
          (contMDiff_const.prodMk (contMDiff_id.add contMDiff_const)).contMDiffAt
      exact hh.contMDiffWithinAt
    have hγval (s : ℝ) (hs : s ∈ Metric.ball 0 ε) : (γ s : M) = R (v, s + a) :=
      hρval (v, s + a) (hcommon v hv s hs).2
    have hγgeo : IsGeodesicOn k γ (Metric.ball 0 ε) := by
      intro s hs
      have hev : (fun t => (γ t : M)) =ᶠ[𝓝 s] (fun t => R (v, t + a)) :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) (fun t ht => hγval t ht)
      have hshift : HasGeodesicEquationAt g (fun t => R (v, t + a)) s := by
        simpa only [one_mul] using hasGeodesicEquationAt_comp_affine
          (c := 1) (d := a) (t := s)
          (by simpa only [one_mul] using hgeo (v, s + a) (hcommon v hv s hs).2)
      have horig := HasGeodesicEquationAt.congr_of_eventuallyEq_at
        hev.eq_of_nhds hev hshift
      exact (boundaryInteriorAtlas_geodesicEquation_iff g γ s
        (hγsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hs))).mpr horig
    have hηgeo : IsGeodesicOn k η (Metric.ball 0 ε) := by
      intro s hs
      have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
        k (σ v).proj (σ v).snd
      exact (hi.isGeodesicAt
        (isOpen_maximalIntegralCurveInterval.mem_nhds (hflow s hs))).hasGeodesicEquationAt
    have hηcont : ContinuousOn η (Metric.ball 0 ε) := by
      intro s hs
      exact (k.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top
        (hflow s hs)).continuousAt.continuousWithinAt
    have hinitial : η 0 = γ 0 := by
      have hn := congrArg (fun q : TangentBundle 𝓘(ℝ, E) U => q.proj)
        (k.geodesicFlow_zero (r := ⊤) le_top (σ v))
      exact hn.trans (by simpa only [γ, zero_add] using (hseed v (hZsub hv)).1)
    have hvη : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ) : E) = (σ v).snd := by
      have hn := (k.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top
        (hflow 0 (Metric.mem_ball_self hε))).mfderiv
      have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hn
      have ha : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ) : E) =
          (k.geodesicFlow (σ v) 0).snd := by
        change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ) : E) =
          (1 : ℝ) • (k.geodesicFlow (σ v) 0).snd at happ
        simpa only [one_smul] using happ
      exact ha.trans (congrArg (fun q : TangentBundle 𝓘(ℝ, E) U => (q.snd : E))
        (k.geodesicFlow_zero (r := ⊤) le_top (σ v)))
    have hρslice : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) a :=
      ((hρ.contMDiffAt (V.isOpen.mem_nhds (hZsub hv))).comp
        (f := fun t : ℝ => (v, t)) a
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    have hshift : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t + a) 0
        (ContinuousLinearMap.id ℝ ℝ) := by
      have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t + a) 0
          (ContinuousLinearMap.id ℝ ℝ + (0 : ℝ →L[ℝ] ℝ)) :=
        (hasMFDerivAt_id (0 : ℝ)).add (hasMFDerivAt_const a (0 : ℝ))
      simpa only [add_zero] using hadd
    have hρshift : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) (0 + a) := by
      simpa only [zero_add] using hρslice
    have hcomp := mfderiv_comp (0 : ℝ) hρshift hshift.mdifferentiableAt
    rw [hshift.mfderiv] at hcomp
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
    have hvγ : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) a (1 : ℝ) := by
      change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t => ρ (v, t)) (0 + a) (1 : ℝ) at happ
      have hpoint := congrArg
        (fun t : ℝ => (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r => ρ (v, r)) t (1 : ℝ) : E))
        (zero_add a)
      exact happ.trans hpoint
    have hvelocity : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) :=
      hvη.trans ((hseed v (hZsub hv)).2.trans hvγ.symm)
    have heq := geo_eqOn_of_initial k Metric.isOpen_ball
      (convex_ball (0 : ℝ) ε).isPreconnected (Metric.mem_ball_self hε)
      hηgeo hγgeo hηcont hγsmooth.continuousOn hinitial hvelocity
    intro s hs
    exact ⟨hflow s hs, (congrArg (fun x : U => (x : M)) (heq hs)).trans (hγval s hs)⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end

end
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_pole_interior_family (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) (v : E)
    (hin : ∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
      v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) :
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
        ∃ ε : ℝ, 0 < ε ∧ ∃ V : Opens (E × ℝ),
          (∀ t ∈ Ioo 0 ε, (v, t) ∈ V) ∧ ∃ ρ : E × ℝ → U,
            ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
            ∀ q ∈ V,
              ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
                G.geodesicFlowDomain ∧
              boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
                (O : Set E) ∩ interior (extChartAt I p).target ∧
              (ρ q : M) = (extChartAt I p).symm
                (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
              HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2 := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let interiorCharts := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let interiorSmooth := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, ε, hε, V, hcenter, hall, hsmooth⟩ :=
    exists_boundary_pole_positive_family g p b hb v hin
  let R : E × ℝ → M := fun q => (extChartAt I p).symm
    (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2)
  have henter : ∀ q ∈ V, I.IsInteriorPoint (R q) := fun q hq => (hall q hq).2.2.1
  have hmid : ε / 2 ∈ Ioo 0 ε := by constructor <;> linarith
  obtain ⟨ρ, _σ, hval, hρ, _hσ, _hseed⟩ :=
    boundary_original_phase_seed V R hsmooth henter v (ε / 2) (hcenter (ε / 2) hmid)
  refine ⟨G, hcomplete, O, hpO, hG, ε, hε, V, hcenter, ρ, hρ, ?_⟩
  intro q hq
  refine ⟨(hall q hq).1, (hall q hq).2.1, hval q hq, ?_⟩
  have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun t => ρ (q.1, t)) q.2 :=
    (hρ.contMDiffAt (V.isOpen.mem_nhds hq)).comp
      (f := fun t : ℝ => (q.1, t)) q.2
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hnear : ∀ᶠ t in 𝓝 q.2, (q.1, t) ∈ V :=
    (V.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
  have hev : (fun t => ((ρ (q.1, t) : U) : M)) =ᶠ[𝓝 q.2]
      (fun t => R (q.1, t)) := by
    filter_upwards [hnear] with t ht
    exact hval (q.1, t) ht
  have horig := HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hev.eq_of_nhds hev (hall q hq).2.2.2
  exact (boundaryInteriorAtlas_geodesicEquation_iff g (fun t => ρ (q.1, t)) q.2 hslice).mpr
    horig

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end

end
