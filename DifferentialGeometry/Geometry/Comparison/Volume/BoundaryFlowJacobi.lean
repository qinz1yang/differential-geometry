module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.FlowVariation
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N] [interiorT2 : T2Space N]

def boundaryFlowVariation (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (s t : ℝ) : N := (g.geodesicFlow (σ s) t).proj

noncomputable def boundaryFlowJacobiField (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (t : ℝ) : TangentSpace I (boundaryFlowVariation g σ 0 t) :=
  mfderiv 𝓘(ℝ) I (fun s => boundaryFlowVariation g σ s t) 0 1

theorem boundaryFlowJacobiAt (g : SmoothRiemannianMetric I N)
    (σ : ℝ → TangentBundle I N) (hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ)
    (t₀ : ℝ) (ht₀ : (σ 0, t₀) ∈ g.geodesicFlowDomain) :
    IsJacobiAt g (fun t => boundaryFlowVariation g σ 0 t)
      (boundaryFlowJacobiField g σ) t₀ := by
  change IsJacobiAt g (fun t => (g.geodesicFlow (σ 0) t).proj)
    (fun t => mfderiv 𝓘(ℝ) I (fun s => (g.geodesicFlow (σ s) t).proj) 0 1) t₀
  exact isJacobiAt_geodesicFlowVariation g σ hσ t₀ ht₀

theorem boundaryFlowJacobi_fiber (g : SmoothRiemannianMetric I N) (p : N)
    (u w : TangentSpace I p) (t₀ : ℝ)
    (ht₀ : ((⟨p, u⟩ : TangentBundle I N), t₀) ∈ g.geodesicFlowDomain) :
    IsJacobiAt g
      (fun t => boundaryFlowVariation g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) 0 t)
      (boundaryFlowJacobiField g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N))) t₀ := by
  let σ : ℝ → TangentBundle I N := fun s => ⟨p, u + s • w⟩
  have hσ : ContMDiff 𝓘(ℝ) I.tangent ∞ σ :=
    (DifferentialGeometry.contMDiff_tangentFiber (I := I) p).comp
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
  have hdom : (σ 0, t₀) ∈ g.geodesicFlowDomain := by
    simpa only [σ, zero_smul, add_zero] using ht₀
  have hjac := boundaryFlowJacobiAt g σ hσ t₀ hdom
  exact hjac

omit interiorT2 in
theorem boundaryFlowJacobi_fiber_zero (g : SmoothRiemannianMetric I N) (p : N)
    (u w : TangentSpace I p) :
    (boundaryFlowJacobiField g (fun s : ℝ => (⟨p, u + s • w⟩ : TangentBundle I N)) 0 : E) = 0 := by
  have hcurve : (fun s : ℝ => (g.geodesicFlow (⟨p, u + s • w⟩ : TangentBundle I N) 0).proj) =
      fun _s : ℝ => p := by
    funext s
    exact congrArg (fun z : TangentBundle I N => z.proj)
      (g.geodesicFlow_zero (r := ⊤) le_top (⟨p, u + s • w⟩ : TangentBundle I N))
  have hvalue := congrArg (fun f : ℝ → N => (mfderiv 𝓘(ℝ) I f 0 (1 : ℝ) : E)) hcurve
  have hconstant : (mfderiv 𝓘(ℝ) I (fun _s : ℝ => p) 0 (1 : ℝ) : E) = 0 := by
    rw [mfderiv_const]
    rfl
  exact hvalue.trans hconstant

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem boundary_normal_hessian
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u a : E → ℝ)
    (ν : ∀ x : E, TangentSpace 𝓘(ℝ, E) x) (p : E)
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hν : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun x => (⟨x, ν x⟩ : TangentBundle 𝓘(ℝ, E) E)) p)
    (hdual : ∀ᶠ x in 𝓝 p, mvfderiv 𝓘(ℝ, E) u x = (-a x) • metricFlat g ν x)
    (v w : E) :
    abstractHessian g u p v w =
      -mvfderiv 𝓘(ℝ, E) a p v * g.inner p (ν p) w -
        a p * g.inner p (leviCivitaConnection g ν p v) w := by
  let D := cotangentCov (leviCivitaConnection g)
  have hdu : MDiffAtCotangent (mvfderiv 𝓘(ℝ, E) u) p :=
    (cotangentCov_mvfderiv_smooth hu.contMDiff p).mdifferentiableAt (by simp)
  have hflat : MDiffAtCotangent (metricFlat g ν) p := metricFlat_mdiff g hν
  have hna : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun x => -a x) p :=
    ha.neg.contMDiff.mdifferentiableAt (by simp)
  have hscaled : MDiffAtCotangent ((fun x => -a x) • metricFlat g ν) p :=
    hna.smul_section hflat
  have hcongr := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdu hscaled
    Filter.univ_mem hdual
  have hD := D.isCovariantDerivativeOnUniv.leibniz hflat hna
  have hda : mvfderiv 𝓘(ℝ, E) (fun x => -a x) p = -mvfderiv 𝓘(ℝ, E) a p :=
    mvfderiv_neg
  let vT : TangentSpace 𝓘(ℝ, E) p := v
  let wT : TangentSpace 𝓘(ℝ, E) p := w
  have hcalc := congrArg
    (fun B : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ => B vT wT)
    (hcongr.trans hD)
  rw [hda] at hcalc
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, smul_eq_mul, metricFlat_apply] at hcalc
  have hduality := cotangentCov_metricDuality g hν vT wT
  change D (metricFlat g ν) p vT wT = _ at hduality
  rw [hduality] at hcalc
  exact hcalc.trans (by dsimp only [vT, wT]; ring)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem boundary_hessian_negative_of_normal_derivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u a : E → ℝ)
    (ν : ∀ x : E, TangentSpace 𝓘(ℝ, E) x) (p : E)
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hν : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun x => (⟨x, ν x⟩ : TangentBundle 𝓘(ℝ, E) E)) p)
    (hdual : ∀ᶠ x in 𝓝 p, mvfderiv 𝓘(ℝ, E) u x = (-a x) • metricFlat g ν x)
    (hapos : 0 < a p)
    (hII : ∀ v : E, fderiv ℝ u p v = 0 → v ≠ 0 →
      0 < g.inner p (leviCivitaConnection g ν p v) v) :
    ∀ v : E, fderiv ℝ u p v = 0 → v ≠ 0 → abstractHessian g u p v v < 0 := by
  intro v htangent hv
  have hmv : mvfderiv 𝓘(ℝ, E) u p v = fderiv ℝ u p v := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    rfl
  have hpdual : mvfderiv 𝓘(ℝ, E) u p = (-a p) • metricFlat g ν p :=
    Filter.Eventually.self_of_nhds
      (p := fun x : E => mvfderiv 𝓘(ℝ, E) u x = (-a x) • metricFlat g ν x) (x := p) hdual
  have hpair := congrArg (fun B : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ => B v) hpdual
  have horth : g.inner p (ν p) v = 0 := by
    change mvfderiv 𝓘(ℝ, E) u p v = -a p * g.inner p (ν p) v at hpair
    rw [hmv, htangent] at hpair
    exact (mul_eq_zero.mp hpair.symm).resolve_left (neg_ne_zero.mpr hapos.ne')
  have hformula := boundary_normal_hessian g u a ν p hu ha hν hdual v v
  rw [horth, mul_zero, zero_sub] at hformula
  rw [hformula]
  exact neg_neg_of_pos (mul_pos hapos (hII v htangent hv))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
