module

public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem isJacobiAt_geodesicFlowVariation (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ)
    (t₀ : ℝ) (ht₀ : (σ 0, t₀) ∈ g.geodesicFlowDomain) :
    IsJacobiAt g (fun t => (g.geodesicFlow (σ 0) t).proj)
      (fun t => mfderiv 𝓘(ℝ) I (fun s => (g.geodesicFlow (σ s) t).proj) 0 1) t₀ := by
  let F : ℝ → ℝ → N := fun s t => (g.geodesicFlow (σ s) t).proj
  let D : Set (ℝ × ℝ) := {q | (σ q.1, q.2) ∈ g.geodesicFlowDomain}
  have hphase : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (I.tangent.prod 𝓘(ℝ)) ∞
      (fun q : ℝ × ℝ => (σ q.1, q.2)) :=
    (hσ.comp contMDiff_fst).prodMk contMDiff_snd
  have hopen := g.isOpen_geodesicFlowDomain (r := ⊤) le_top
  have hDopen : IsOpen D := hopen.preimage hphase.continuous
  have hDzero : (0, t₀) ∈ D := ht₀
  obtain ⟨φ, ψ, hφ, hψ, hφid, hψid, hrange⟩ :=
    DifferentialGeometry.exists_contDiff_prodMap_range_subset (hDopen.mem_nhds hDzero)
  let Fhat : ℝ → ℝ → N := fun s t => F (φ s) (ψ t)
  have hψtime : ψ t₀ = t₀ := hψid.eq_of_nhds
  have hphaseHat : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (I.tangent.prod 𝓘(ℝ)) ∞
      (fun q : ℝ × ℝ => (σ (φ q.1), ψ q.2)) :=
    (hσ.comp (hφ.contMDiff.comp contMDiff_fst)).prodMk
      (hψ.contMDiff.comp contMDiff_snd)
  have hproj : ContMDiff I.tangent I ∞ (TotalSpace.proj : TangentBundle I N → N) :=
    contMDiff_proj (TangentSpace I : N → Type _)
  have hfoot := hproj.comp_contMDiffOn (g.contMDiffOn_geodesicFlow (r := ⊤) le_top)
  have hFhat : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun q : ℝ × ℝ => Fhat q.1 q.2) := by
    intro q
    have hq : (σ (φ q.1), ψ q.2) ∈ g.geodesicFlowDomain := hrange ⟨q, rfl⟩
    exact (hfoot.contMDiffAt (hopen.mem_nhds hq)).comp
      (f := fun z : ℝ × ℝ => (σ (φ z.1), ψ z.2)) q hphaseHat.contMDiffAt
  have hvariation : IsSmoothVariation Fhat := hFhat.of_le ENat.LEInfty.out
  have hzero : ∀ s : ℝ, covDerivAlong g (fun t => Fhat s t)
      (fun t => mfderiv 𝓘(ℝ) I (fun u => Fhat s u) t 1) t₀ = 0 := by
    intro s
    have hdom : (σ (φ s), t₀) ∈ g.geodesicFlowDomain := by
      have hd : (σ (φ s), ψ t₀) ∈ g.geodesicFlowDomain := hrange ⟨(s, t₀), rfl⟩
      rwa [hψtime] at hd
    have hnative : Geodesic.Equation.HasGeodesicEquationAt g
        (fun t => (g.geodesicFlow (σ (φ s)) t).proj) t₀ := by
      let z := σ (φ s)
      have hi := Bundle.ContMDiffRiemannianMetric.isGeodesicOnWithInitial_geodesicFlow
        g z.proj z.snd
      exact (hi.isGeodesicAt
        (isOpen_maximalIntegralCurveInterval.mem_nhds hdom)).hasGeodesicEquationAt
    have hev : (fun t => Fhat s t) =ᶠ[𝓝 t₀]
        (fun t => (g.geodesicFlow (σ (φ s)) t).proj) := by
      filter_upwards [hψid] with t ht
      simp only [Fhat, F, ht, id_eq]
    have hgeo := Geodesic.Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      hev.eq_of_nhds hev hnative
    have hslice : ContMDiffAt 𝓘(ℝ) I 2 (fun t => Fhat s t) t₀ :=
      (hFhat.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.of_le (by norm_num)
    exact Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g _ t₀ hslice hgeo
  have hjac := isJacobiAt_variationField_of_covDerivAlong_velocity_eq_zero
    g Fhat hvariation t₀ hzero
  have hfield : (fun t => (⟨Fhat 0 t,
      mfderiv 𝓘(ℝ) I (fun s => Fhat s t) 0 1⟩ : TangentBundle I N)) =ᶠ[𝓝 t₀]
      (fun t => (⟨F 0 t,
        mfderiv 𝓘(ℝ) I (fun s => F s t) 0 1⟩ : TangentBundle I N)) := by
    filter_upwards [hψid] with t ht
    have hspatial : (fun s => Fhat s t) =ᶠ[𝓝 (0 : ℝ)] (fun s => F s t) := by
      filter_upwards [hφid] with s hs
      simp only [Fhat, hs, ht, id_eq]
    have hder : mfderiv 𝓘(ℝ) I (fun s => Fhat s t) 0 =
        mfderiv 𝓘(ℝ) I (fun s => F s t) 0 := hspatial.mfderiv_eq
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A 1) hder
    apply TotalSpace.ext
    · exact hspatial.eq_of_nhds
    · exact heq_of_eq happ
  exact hjac.congr_of_eventuallyEq hfield

theorem contMDiffAt_geodesicFlowVariation (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ)
    (t₀ : ℝ) (ht₀ : (σ 0, t₀) ∈ g.geodesicFlowDomain) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨(g.geodesicFlow (σ 0) t).proj,
        mfderiv 𝓘(ℝ) I (fun s => (g.geodesicFlow (σ s) t).proj) 0 1⟩ :
          TangentBundle I N)) t₀ := by
  let K := 𝓘(ℝ).prod 𝓘(ℝ)
  let F : ℝ × ℝ → N := fun q => (g.geodesicFlow (σ q.1) q.2).proj
  let D : Set (ℝ × ℝ) := {q | (σ q.1, q.2) ∈ g.geodesicFlowDomain}
  have hphase : ContMDiff K (I.tangent.prod 𝓘(ℝ)) ∞
      (fun q : ℝ × ℝ => (σ q.1, q.2)) :=
    (hσ.comp contMDiff_fst).prodMk contMDiff_snd
  have hopen := g.isOpen_geodesicFlowDomain (r := ⊤) le_top
  have hDopen : IsOpen D := hopen.preimage hphase.continuous
  have hproj : ContMDiff I.tangent I ∞ (TotalSpace.proj : TangentBundle I N → N) :=
    contMDiff_proj (TangentSpace I : N → Type _)
  have hF : ContMDiffOn K I ∞ F D :=
    (hproj.comp_contMDiffOn (g.contMDiffOn_geodesicFlow (r := ⊤) le_top)).comp
      hphase.contMDiffOn (fun q hq => hq)
  let L : ℝ → TangentBundle K (ℝ × ℝ) := fun t => ⟨(0, t), (1, 0)⟩
  have hL : ContMDiff 𝓘(ℝ) K.tangent ∞ L := by
    have hzero : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞
        (fun t : ℝ => (⟨t, 0⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)
    have hpair : ContMDiff 𝓘(ℝ) ((𝓘(ℝ)).tangent.prod (𝓘(ℝ)).tangent) ∞
        (fun t : ℝ => ((⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ),
          (⟨t, 0⟩ : TangentBundle 𝓘(ℝ) ℝ))) :=
      contMDiff_const.prodMk hzero
    exact (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (M := ℝ) (M' := ℝ)).comp hpair
  have hmap : ContMDiffOn K.tangent I.tangent ∞ (tangentMapWithin K I F D)
      ((TotalSpace.proj : TangentBundle K (ℝ × ℝ) → ℝ × ℝ) ⁻¹' D) :=
    hF.contMDiffOn_tangentMapWithin (by simp) hDopen.uniqueMDiffOn
  have hsource : IsOpen ((TotalSpace.proj : TangentBundle K (ℝ × ℝ) → ℝ × ℝ) ⁻¹' D) :=
    hDopen.preimage
      (contMDiff_proj (n := ∞) (IB := K) (TangentSpace K : (ℝ × ℝ) → Type _)).continuous
  have hLtime : L t₀ ∈ (TotalSpace.proj ⁻¹' D) := ht₀
  have hQ : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t => tangentMapWithin K I F D (L t)) t₀ :=
    (hmap.contMDiffAt (hsource.mem_nhds hLtime)).comp (f := L) t₀ hL.contMDiffAt
  have htime : {t : ℝ | (0, t) ∈ D} ∈ 𝓝 t₀ :=
    (hDopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds ht₀
  have hev : (fun t => tangentMapWithin K I F D (L t)) =ᶠ[𝓝 t₀]
      (fun t => (⟨F (0, t),
        mfderiv 𝓘(ℝ) I (fun s => F (s, t)) 0 1⟩ : TangentBundle I N)) := by
    filter_upwards [htime] with t ht
    have hfull : MDifferentiableAt K I F (0, t) :=
      (hF.contMDiffAt (hDopen.mem_nhds ht)).mdifferentiableAt (by simp)
    have hwithin := tangentMapWithin_eq_tangentMap (p := L t)
      (hDopen.uniqueMDiffOn (0, t) ht) hfull
    rw [hwithin]
    have hincl : HasMFDerivAt 𝓘(ℝ) K (fun s : ℝ => (s, t)) (0 : ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
      (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const t (0 : ℝ))
    have hcomp := mfderiv_comp (0 : ℝ) hfull hincl.mdifferentiableAt
    rw [hincl.mfderiv] at hcomp
    have happ := congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) hcomp
    have hvalue : (mfderiv 𝓘(ℝ) I (fun s : ℝ => F (s, t))
        0 (1 : ℝ) : E) = mfderiv K I F (0, t) (1, 0) := happ
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq hvalue.symm
  exact hQ.congr_of_eventuallyEq hev.symm

end DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
