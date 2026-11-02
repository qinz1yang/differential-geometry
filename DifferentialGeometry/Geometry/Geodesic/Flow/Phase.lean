import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam
import DifferentialGeometry.Geometry.Geodesic.Jacobi.FlowVariation
import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_geodesicFlowPhase_eqOn
    (g : SmoothRiemannianMetric I M) {V : Opens (E × ℝ)} {ρ : E × ℝ → M}
    (hρ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) I ∞ ρ V)
    (hgeo : ∀ q ∈ V, HasGeodesicEquationAt g (fun r => ρ (q.1, r)) q.2)
    {v₀ : E} {a : ℝ} (hva : (v₀, a) ∈ V) :
    ∃ σ : E → TangentBundle I M, ∃ W : Opens E, ∃ ε : ℝ,
      v₀ ∈ W ∧ 0 < ε ∧ ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W ∧
      (∀ v ∈ W, (v, a) ∈ V ∧ (σ v).proj = ρ (v, a)) ∧
      (∀ v ∈ W, (σ v).snd = curveVelocity (I := I) (fun r => ρ (v, r)) a) ∧
      (∀ v ∈ W, ∀ s ∈ Metric.ball (0 : ℝ) ε,
        (σ v, s) ∈ g.geodesicFlowDomain ∧
        (g.geodesicFlow (σ v) s).proj = ρ (v, s + a) ∧
        ∀ w : E,
          (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) s).proj) v w : E) =
            (mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, s + a)) v w : E)) ∧
      (∀ v ∈ W, ∀ w : E,
        (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) 0).proj) v w : E) =
            (mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, a)) v w : E) ∧
          covDerivAlong g (fun r => (g.geodesicFlow (σ v) r).proj)
              (fun r => mfderiv 𝓘(ℝ, E) I
                (fun u => (g.geodesicFlow (σ u) r).proj) v w) 0 =
            covDerivAlong g (fun r => ρ (v, r))
              (fun r => mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r)) v w) a) := by
  let K := 𝓘(ℝ, E).prod 𝓘(ℝ)
  let W₀ : Opens E := ⟨{v : E | (v, a) ∈ V},
    V.isOpen.preimage (continuous_id.prodMk continuous_const)⟩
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
  let σ : E → TangentBundle I M := fun v => tangentMapWithin K I ρ V (L v)
  have hmap : ContMDiffOn K.tangent I.tangent ∞
      (tangentMapWithin K I ρ V)
      ((TotalSpace.proj : TangentBundle K (E × ℝ) → E × ℝ) ⁻¹' V) :=
    hρ.contMDiffOn_tangentMapWithin (by simp) V.isOpen.uniqueMDiffOn
  have hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W₀ :=
    hmap.comp hL.contMDiffOn (fun v hv => hv)
  have hseed (v : E) (hv : v ∈ W₀) :
      (σ v).proj = ρ (v, a) ∧
        ((σ v).snd : E) = mfderiv 𝓘(ℝ) I (fun t => ρ (v, t)) a (1 : ℝ) := by
    have hfull : MDifferentiableAt K I ρ (v, a) :=
      (hρ.contMDiffAt (V.isOpen.mem_nhds hv)).mdifferentiableAt (by simp)
    have hwithin := tangentMapWithin_eq_tangentMap (p := L v)
      (V.isOpen.uniqueMDiffOn (v, a) hv) hfull
    have hproj : (σ v).proj = ρ (v, a) := by
      change (tangentMapWithin K I ρ V (L v)).proj = ρ (v, a)
      rw [hwithin]
      rfl
    have hvel : ((σ v).snd : E) = mfderiv K I ρ (v, a) (0, 1) := by
      change (tangentMapWithin K I ρ V (L v)).snd = _
      rw [hwithin]
      rfl
    have hincl : HasMFDerivAt 𝓘(ℝ) K (fun t : ℝ => (v, t)) a
        ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const v a).prodMk (hasMFDerivAt_id a)
    have hcomp := mfderiv_comp a hfull hincl.mdifferentiableAt
    rw [hincl.mfderiv] at hcomp
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
    have hvalue : (mfderiv 𝓘(ℝ) I (fun t => ρ (v, t)) a (1 : ℝ) : E) =
        mfderiv K I ρ (v, a) (0, 1) := happ
    exact ⟨hproj, hvel.trans hvalue.symm⟩
  have hseedVel (v : E) (hv : v ∈ W₀) :
      (σ v).snd = curveVelocity (I := I) (fun r => ρ (v, r)) a := by
    have h := (hseed v hv).2
    simpa only [curveVelocity] using h
  obtain ⟨Z, hZ₀, hZW, ε, hε, hZ⟩ :
      ∃ Z : Opens E, v₀ ∈ Z ∧ (Z : Set E) ⊆ W₀ ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ v ∈ Z, ∀ s : ℝ, s ∈ Metric.ball (0 : ℝ) ε →
          (σ v, s) ∈ g.geodesicFlowDomain ∧ (v, s + a) ∈ V := by
    let P : Set (E × ℝ) := (W₀ : Set E) ×ˢ univ
    let phase : E × ℝ → TangentBundle I M × ℝ := fun q => (σ q.1, q.2)
    have hphase : ContMDiffOn K (I.tangent.prod 𝓘(ℝ)) ∞ phase P :=
      (hσ.comp contMDiff_fst.contMDiffOn (fun q hq => hq.1)).prodMk
        contMDiff_snd.contMDiffOn
    have hPopen : IsOpen P := W₀.isOpen.prod isOpen_univ
    have kopen := g.isOpen_geodesicFlowDomain (r := ⊤) le_top
    let S : Set (E × ℝ) := (P ∩ phase ⁻¹' g.geodesicFlowDomain) ∩
      (fun q : E × ℝ => (q.1, q.2 + a)) ⁻¹' V
    have hSopen : IsOpen S :=
      (hphase.continuousOn.isOpen_inter_preimage hPopen kopen).inter
        (V.isOpen.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    have hSzero : (v₀, 0) ∈ S :=
      ⟨⟨⟨hva, mem_univ 0⟩, g.mem_geodesicFlowDomain_zero (r := ⊤) le_top (σ v₀)⟩,
        by
          change (v₀, 0 + a) ∈ V
          simpa only [zero_add] using hva⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hSopen.mem_nhds hSzero)
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
    let Z : Opens E := ⟨interior A, isOpen_interior⟩
    have hZ₀ : v₀ ∈ Z := mem_interior_iff_mem_nhds.mpr hA
    have hZW : (Z : Set E) ⊆ W₀ := by
      intro v hv
      have hq : (v, (0 : ℝ)) ∈ S :=
        hAB ⟨interior_subset hv, hεB (Metric.mem_ball_self hε)⟩
      exact hq.1.1.1
    refine ⟨Z, hZ₀, hZW, ε, hε, ?_⟩
    intro v hv s hs
    have hq : (v, s) ∈ S := hAB ⟨interior_subset hv, hεB hs⟩
    exact ⟨hq.1.2, hq.2⟩
  have hmatchBase : ∀ v ∈ Z, ∀ s ∈ Metric.ball (0 : ℝ) ε,
      (σ v, s) ∈ g.geodesicFlowDomain ∧
        (g.geodesicFlow (σ v) s).proj = ρ (v, s + a) := by
    intro v hv s hs
    have hdom := (hZ v hv) s hs
    let γ : ℝ → M := fun s => ρ (v, s + a)
    let η : ℝ → M := fun s => (g.geodesicFlow (σ v) s).proj
    have hflow (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) ε) :
        (σ v, s) ∈ g.geodesicFlowDomain := (hZ v hv s hs).1
    have hγsmooth : ContMDiffOn 𝓘(ℝ) I ∞ γ (Metric.ball (0 : ℝ) ε) := by
      intro s hs
      have hρat : ContMDiffAt K I ∞ ρ (v, s + a) :=
        hρ.contMDiffAt (V.isOpen.mem_nhds (hZ v hv s hs).2)
      have hh : ContMDiffAt 𝓘(ℝ) I ∞ γ s :=
        hρat.comp (f := fun t : ℝ => (v, t + a)) s
          (contMDiff_const.prodMk (contMDiff_id.add contMDiff_const)).contMDiffAt
      exact hh.contMDiffWithinAt
    have hγgeo : IsGeodesicOn g γ (Metric.ball (0 : ℝ) ε) := by
      intro s hs
      have hshift : HasGeodesicEquationAt g (fun t => ρ (v, t + a)) s := by
        simpa only [one_mul] using hasGeodesicEquationAt_comp_affine
          (c := 1) (d := a) (t := s)
          (by simpa only [one_mul] using hgeo (v, s + a) (hZ v hv s hs).2)
      have hev : γ =ᶠ[𝓝 s] (fun t : ℝ => ρ (v, t + a)) :=
        Eventually.of_forall (fun t => rfl)
      exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
        hev.eq_of_nhds hev hshift
    have hηgeo : IsGeodesicOn g η (Metric.ball (0 : ℝ) ε) := by
      intro s hs
      have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
        g (σ v).proj (σ v).snd
      exact (hi.isGeodesicAt
        (isOpen_maximalIntegralCurveInterval.mem_nhds (hflow s hs))).hasGeodesicEquationAt
    have hηcont : ContinuousOn η (Metric.ball (0 : ℝ) ε) := by
      intro s hs
      exact (g.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top
        (hflow s hs)).continuousAt.continuousWithinAt
    have hinitial : η 0 = γ 0 := by
      have hn := congrArg (fun q : TangentBundle I M => q.proj)
        (g.geodesicFlow_zero (r := ⊤) le_top (σ v))
      exact hn.trans (by simpa only [γ, zero_add] using (hseed v (hZW hv)).1)
    have hvη : (mfderiv 𝓘(ℝ) I η 0 (1 : ℝ) : E) = (σ v).snd := by
      have hn := (g.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top
        (hflow 0 (Metric.mem_ball_self hε))).mfderiv
      have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hn
      have ha : (mfderiv 𝓘(ℝ) I η 0 (1 : ℝ) : E) =
          (g.geodesicFlow (σ v) 0).snd := by
        change (mfderiv 𝓘(ℝ) I η 0 (1 : ℝ) : E) =
          (1 : ℝ) • (g.geodesicFlow (σ v) 0).snd at happ
        simpa only [one_smul] using happ
      exact ha.trans (congrArg (fun q : TangentBundle I M => (q.snd : E))
        (g.geodesicFlow_zero (r := ⊤) le_top (σ v)))
    have hρat : ContMDiffAt K I ∞ ρ (v, a) := by
      simpa only [zero_add] using
        hρ.contMDiffAt (V.isOpen.mem_nhds (hZ v hv 0 (Metric.mem_ball_self hε)).2)
    have hρslice : MDifferentiableAt 𝓘(ℝ) I (fun t => ρ (v, t)) a :=
      (hρat.comp (f := fun t : ℝ => (v, t)) a
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    have hshift : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t + a) 0
        (ContinuousLinearMap.id ℝ ℝ) := by
      have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t + a) 0
          (ContinuousLinearMap.id ℝ ℝ + (0 : ℝ →L[ℝ] ℝ)) :=
        (hasMFDerivAt_id (0 : ℝ)).add (hasMFDerivAt_const a (0 : ℝ))
      simpa only [add_zero] using hadd
    have hρshift : MDifferentiableAt 𝓘(ℝ) I (fun t => ρ (v, t)) (0 + a) := by
      simpa only [zero_add] using hρslice
    have hcomp := mfderiv_comp (0 : ℝ) hρshift hshift.mdifferentiableAt
    rw [hshift.mfderiv] at hcomp
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
    have hvγ : (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) I (fun t => ρ (v, t)) a (1 : ℝ) := by
      change (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) I (fun t => ρ (v, t)) (0 + a) (1 : ℝ) at happ
      have hpoint := congrArg
        (fun t : ℝ => (mfderiv 𝓘(ℝ) I (fun r => ρ (v, r)) t (1 : ℝ) : E))
        (zero_add a)
      exact happ.trans hpoint
    have hvelocity : (mfderiv 𝓘(ℝ) I η 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) :=
      hvη.trans ((hseed v (hZW hv)).2.trans hvγ.symm)
    have heq := DifferentialGeometry.Geometry.Riemannian.Exponential.geo_eqOn_of_initial
      g Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected
      (Metric.mem_ball_self hε) hηgeo hγgeo hηcont hγsmooth.continuousOn
      hinitial hvelocity
    exact ⟨hdom.1, heq hs⟩
  have hmatchJac : ∀ v ∈ Z, ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ w : E,
      (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) s).proj) v w : E) =
        (mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, s + a)) v w : E) := by
    intro v hv s hs w
    have hEq : (fun u : E => (g.geodesicFlow (σ u) s).proj) =ᶠ[𝓝 v]
        (fun u : E => ρ (u, s + a)) :=
      eventually_of_mem (Z.isOpen.mem_nhds hv)
        (fun u hu => (hmatchBase u hu s hs).2)
    exact congrArg (fun A : E →L[ℝ] TangentSpace I (ρ (v, s + a)) => A w)
      (hEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I))
  have hmatch : ∀ v ∈ Z, ∀ s ∈ Metric.ball (0 : ℝ) ε,
      (σ v, s) ∈ g.geodesicFlowDomain ∧
        (g.geodesicFlow (σ v) s).proj = ρ (v, s + a) ∧
        ∀ w : E,
          (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) s).proj) v w : E) =
            (mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, s + a)) v w : E) := by
    intro v hv s hs
    exact ⟨(hmatchBase v hv s hs).1, (hmatchBase v hv s hs).2,
      hmatchJac v hv s hs⟩
  refine ⟨σ, Z, ε, hZ₀, hε, hσ.mono hZW, ?_, ?_, hmatch, ?_⟩
  · intro v hv
    have hmem : (v, a) ∈ V := by
      simpa only [zero_add] using (hZ v hv 0 (Metric.mem_ball_self hε)).2
    exact ⟨hmem, (hseed v (hZW hv)).1⟩
  · intro v hv
    exact hseedVel v (hZW hv)
  · intro v hv w
    have hball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by simpa using hε
    have hcurve : (fun r : ℝ => (g.geodesicFlow (σ v) r).proj) =ᶠ[𝓝 (0 : ℝ)]
        (fun r : ℝ => ρ (v, r + a)) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hball)
        (fun r hr => (hmatchBase v hv r hr).2)
    have hfield : ∀ᶠ r in 𝓝 (0 : ℝ),
        (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) r).proj) v w : E) =
          (mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r + a)) v w : E) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hball)
        (fun r hr => hmatchJac v hv r hr w)
    have htransport := covDerivAlong_congr_curve g
      (fun r : ℝ => mfderiv 𝓘(ℝ, E) I
        (fun u => (g.geodesicFlow (σ u) r).proj) v w)
      (fun r : ℝ => mfderiv 𝓘(ℝ, E) I
        (fun u => ρ (u, r + a)) v w) hcurve hfield
    have hshift := covDeriv_comp_affine g (fun r : ℝ => ρ (v, r))
      (fun r : ℝ => mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r)) v w) 1 a 0
    have hfun1 : (fun s : ℝ => ρ (v, 1 * s + a)) =
        (fun r : ℝ => ρ (v, r + a)) := by
      funext s
      rw [one_mul]
    have hfun2 : (fun s : ℝ => mfderiv 𝓘(ℝ, E) I
        (fun u => ρ (u, 1 * s + a)) v w) =
        (fun r : ℝ => mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r + a)) v w) := by
      funext s
      rw [one_mul]
    rw [hfun1, hfun2] at hshift
    have hshift' : covDerivAlong g (fun r : ℝ => ρ (v, r + a))
        (fun r : ℝ => mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r + a)) v w) 0 =
        covDerivAlong g (fun r : ℝ => ρ (v, r))
          (fun r : ℝ => mfderiv 𝓘(ℝ, E) I (fun u => ρ (u, r)) v w) a := by
      have hindex : 1 * 0 + a = a := by ring
      rw [hindex] at hshift
      rw [show (0 : ℝ) + a = a from zero_add a]
      simpa only [one_mul, one_smul] using hshift
    refine ⟨?_, htransport.trans hshift'⟩
    have hfun : (fun u : E => ρ (u, 0 + a)) = (fun u : E => ρ (u, a)) := by
      funext u
      rw [zero_add]
    have h := hmatchJac v hv 0 hball w
    rw [hfun] at h
    exact h

omit [NeZero (Module.finrank ℝ E)] in
private theorem mfderiv_geodesicFlowPhase_line
    (g : SmoothRiemannianMetric I M) {W : Opens E} {σ : E → TangentBundle I M}
    (hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W) {v : E} (hv : v ∈ W)
    (w : E) (t : ℝ) (ht : (σ v, t) ∈ g.geodesicFlowDomain) :
    (mfderiv 𝓘(ℝ) I (fun r : ℝ => (g.geodesicFlow (σ (v + r • w)) t).proj)
        0 (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) t).proj) v w : E) := by
  have hflow : ContMDiffAt I.tangent I.tangent ∞
      (fun p : TangentBundle I M => g.geodesicFlow p t) (σ v) :=
    ((g.contMDiffOn_geodesicFlow (r := ⊤) le_top).contMDiffAt
      ((g.isOpen_geodesicFlowDomain (r := ⊤) le_top).mem_nhds ht)).comp
      (σ v) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hproj : ContMDiff I.tangent I ∞
      (TotalSpace.proj : TangentBundle I M → M) :=
    contMDiff_proj (TangentSpace I : M → Type _)
  have hproj' : ContMDiffAt I.tangent I ∞
      (fun p : TangentBundle I M => (g.geodesicFlow p t).proj) (σ v) :=
    ContMDiffAt.comp (σ v) hproj.contMDiffAt hflow
  have hpoint : MDifferentiableAt 𝓘(ℝ, E) I
      (fun u => (g.geodesicFlow (σ u) t).proj) v :=
    (ContMDiffAt.comp v hproj'
      (hσ.contMDiffAt (W.isOpen.mem_nhds hv))).mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ => v + r • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hlineMF := hline.hasFDerivAt.hasMFDerivAt
  have hlineApplied : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r : ℝ => v + r • w)
      0 (1 : ℝ) : E) = w := by
    have hh := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hlineMF.mfderiv
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r : ℝ => v + r • w)
      0 (1 : ℝ) : E) = (1 : ℝ) • w at hh
    exact hh.trans (one_smul ℝ w)
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
    hpoint hlineMF.mdifferentiableAt
    (show v + (0 : ℝ) • w = v by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [hlineApplied] at hchain
  exact hchain

omit [NeZero (Module.finrank ℝ E)] in
theorem isJacobiAt_geodesicFlowPhase
    (g : SmoothRiemannianMetric I M) {W : Opens E} {σ : E → TangentBundle I M}
    (hσ : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ σ W) {v : E} (hv : v ∈ W) :
    ∀ w : E, ∀ t : ℝ, (σ v, t) ∈ g.geodesicFlowDomain →
      IsJacobiAt g (fun s => (g.geodesicFlow (σ v) s).proj)
        (fun s => mfderiv 𝓘(ℝ, E) I
          (fun u => (g.geodesicFlow (σ u) s).proj) v w) t ∧
      ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s => (⟨(g.geodesicFlow (σ v) s).proj,
          mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) s).proj) v w⟩ :
            TangentBundle I M)) t := by
  intro w t ht
  let path : ℝ → TangentBundle I M := fun r => σ (v + r • w)
  let U : Set ℝ := {r : ℝ | v + r • w ∈ W}
  let line : ℝ → E := fun r => v + r • w
  have hline : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ line :=
    contMDiff_const.add (contMDiff_id.smul contMDiff_const)
  have hUopen : IsOpen U := W.isOpen.preimage hline.continuous
  have h0U : (0 : ℝ) ∈ U := by
    change v + (0 : ℝ) • w ∈ W
    simpa only [zero_smul, add_zero] using hv
  have hpath : ContMDiffOn 𝓘(ℝ) I.tangent ∞ path U :=
    hσ.comp hline.contMDiffOn (fun r hr => hr)
  obtain ⟨φ, hφ, hφid, hφrange⟩ :=
    DifferentialGeometry.exists_contDiff_eventuallyEq_id_range_subset (hUopen.mem_nhds h0U)
  let η : ℝ → TangentBundle I M := fun r => path (φ r)
  have hη : ContMDiff 𝓘(ℝ) I.tangent ∞ η :=
    hpath.comp_contMDiff hφ.contMDiff (fun r => hφrange ⟨r, rfl⟩)
  have hηeq : η =ᶠ[𝓝 (0 : ℝ)] path := by
    filter_upwards [hφid] with r hr
    simp only [η, hr, id_eq]
  have hη0 : η 0 = σ v := by
    have h := hηeq.eq_of_nhds
    simpa only [path, zero_smul, add_zero] using h
  have hdom : (η 0, t) ∈ g.geodesicFlowDomain := by
    rw [hη0]
    exact ht
  have hjac := isJacobiAt_geodesicFlowVariation g η hη t hdom
  have hcont := contMDiffAt_geodesicFlowVariation g η hη t hdom
  have hfield : (fun s : ℝ => (mfderiv 𝓘(ℝ) I
      (fun r : ℝ => (g.geodesicFlow (η r) s).proj) 0 (1 : ℝ) : E)) =ᶠ[𝓝 t]
      (fun s : ℝ => (mfderiv 𝓘(ℝ, E) I
        (fun u => (g.geodesicFlow (σ u) s).proj) v w : E)) := by
    filter_upwards [((g.isOpen_geodesicFlowDomain (r := ⊤) le_top).preimage
      (continuous_const.prodMk continuous_id)).mem_nhds ht] with s hs
    have hηderiv : (mfderiv 𝓘(ℝ) I
        (fun r : ℝ => (g.geodesicFlow (η r) s).proj) 0 (1 : ℝ) : E) =
        (mfderiv 𝓘(ℝ) I
          (fun r : ℝ => (g.geodesicFlow (path r) s).proj) 0 (1 : ℝ) : E) := by
      have hev : (fun r : ℝ => (g.geodesicFlow (η r) s).proj) =ᶠ[𝓝 (0 : ℝ)]
          (fun r : ℝ => (g.geodesicFlow (path r) s).proj) := by
        filter_upwards [hηeq] with r hr
        rw [hr]
      exact congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ))
        (hev.mfderiv_eq (I := 𝓘(ℝ)) (I' := I))
    exact hηderiv.trans (mfderiv_geodesicFlowPhase_line g hσ hv w s hs)
  have hfieldTB : (fun s : ℝ => (⟨(g.geodesicFlow (η 0) s).proj,
      mfderiv 𝓘(ℝ) I (fun r : ℝ => (g.geodesicFlow (η r) s).proj) 0 (1 : ℝ)⟩ :
        TangentBundle I M)) =ᶠ[𝓝 t]
      (fun s : ℝ => (⟨(g.geodesicFlow (σ v) s).proj,
        mfderiv 𝓘(ℝ, E) I (fun u => (g.geodesicFlow (σ u) s).proj) v w⟩ :
          TangentBundle I M)) := by
    filter_upwards [hfield] with s hs
    apply TotalSpace.ext
    · rw [hη0]
    · exact heq_of_eq hs
  refine ⟨hjac.congr_of_eventuallyEq hfieldTB,
    hcont.congr_of_eventuallyEq hfieldTB.symm⟩

end DifferentialGeometry.Geometry.Riemannian.Geodesic
