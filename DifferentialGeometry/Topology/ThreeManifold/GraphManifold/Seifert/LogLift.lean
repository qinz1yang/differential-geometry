module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.LogPointDeriv
public import DifferentialGeometry.Geometry.Thurston.Models
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelCharts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section
open Complex Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped ContDiff ComplexConjugate Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

private theorem injective_of_det_ne_zero {A : ℂ →L[ℝ] ℂ} (h : A.det ≠ 0) :
    Function.Injective A := by
  have hu : IsUnit (A : ℂ →ₗ[ℝ] ℂ) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact ((Module.End.isUnit_iff _).1 hu).1

private theorem finrank_complex_prod_real : Module.finrank ℝ (ℂ × ℝ) = 3 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem isLocalDiffeomorphAt_logLift {f : ℂ → ℂ} {θ : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hθ : ContDiffOn ℝ ∞ θ O) {p₀ : ModelCoordinates}
    (hp₀ : (logPoint p₀ : ℂ) ∈ O) (hdet : (fderiv ℝ f (logPoint p₀)).det ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞
      (fun p : ModelCoordinates => (f (logPoint p), p 2 - θ (logPoint p))) p₀ := by
  set L : ModelCoordinates → ℂ := fun p => (logPoint p : ℂ)
  have hLc : ContDiff ℝ ∞ L := contDiff_coe_logPoint
  set S : Set ModelCoordinates := L ⁻¹' O
  have hS : IsOpen S := hO.preimage hLc.continuous
  have hK : ContDiffOn ℝ ∞ (fun p : ModelCoordinates => (f (L p), p 2 - θ (L p))) S :=
    (hf.comp hLc.contDiffOn (mapsTo_preimage L O)).prodMk
      ((DifferentialGeometry.Geometry.CoordinateMetrics.coord 2).contDiff.contDiffOn.sub (hθ.comp hLc.contDiffOn (mapsTo_preimage L O)))
  refine isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv hS hp₀
    (contMDiffOn_iff_contDiffOn.2 hK) ?_
  have hfd : HasFDerivAt f (fderiv ℝ f (L p₀)) (L p₀) :=
    ((hf.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
  have hθd : HasFDerivAt θ (fderiv ℝ θ (L p₀)) (L p₀) :=
    ((hθ.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt L (logPointDeriv p₀) p₀ := hasFDerivAt_logPoint p₀
  have h1 := hfd.comp p₀ hL
  have h2 := ((DifferentialGeometry.Geometry.CoordinateMetrics.coord 2).hasFDerivAt (x := p₀)).sub (hθd.comp p₀ hL)
  have hK' : HasFDerivAt (fun p : ModelCoordinates => (f (L p), p 2 - θ (L p)))
      ((fderiv ℝ f (L p₀) ∘L logPointDeriv p₀).prod
        (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2 - fderiv ℝ θ (L p₀) ∘L logPointDeriv p₀)) p₀ := h1.prodMk h2
  rw [hK'.hasMFDerivAt.mfderiv]
  have hA : Function.Injective
      ((fderiv ℝ f (L p₀) ∘L logPointDeriv p₀).prod
        (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2 - fderiv ℝ θ (L p₀) ∘L logPointDeriv p₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : fderiv ℝ f (L p₀) (logPointDeriv p₀ v) = 0 := congrArg Prod.fst hv
    have hv2 : v 2 - fderiv ℝ θ (L p₀) (logPointDeriv p₀ v) = 0 := congrArg Prod.snd hv
    have hdz : logPointDeriv p₀ v = 0 :=
      Seifert.injective_of_det_ne_zero hdet (hv1.trans (map_zero _).symm)
    obtain ⟨h0, h1'⟩ := eq_zero_of_logPointDeriv_eq_zero hdz
    rw [hdz, map_zero, sub_zero] at hv2
    ext i
    fin_cases i
    · exact h0
    · exact h1'
    · exact hv2
  exact ⟨(LinearEquiv.ofBijective
    (((fderiv ℝ f (L p₀) ∘L logPointDeriv p₀).prod
      (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2 - fderiv ℝ θ (L p₀) ∘L logPointDeriv p₀)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ)
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_euclideanSpace_fin.trans finrank_complex_prod_real.symm)
      (f := (((fderiv ℝ f (L p₀) ∘L logPointDeriv p₀).prod
        (DifferentialGeometry.Geometry.CoordinateMetrics.coord 2 - fderiv ℝ θ (L p₀) ∘L logPointDeriv p₀)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ))).mp hA⟩).toContinuousLinearEquiv,
    by ext x; rfl⟩

end DifferentialGeometry.Analysis
