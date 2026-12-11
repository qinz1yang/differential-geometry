module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Geometry.Measure.Area.Pullback
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Topology.Diffeomorph.Flow
public import DifferentialGeometry.Analysis.InnerProductSpace.TwoDimensionalArea

public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

private theorem tangentTwoJacobian_eq_reference_mul
    {A H S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] {I : ModelWithCorners ℝ A H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (g₀ g₁ : SmoothRiemannianMetric I S) (z : S)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace I z))
    (hb : ∀ i j, g₀.inner z (b i) (b j) = if i = j then 1 else 0)
    (v w : TangentSpace I z) :
    tangentTwoJacobian g₁ v w =
      tangentTwoJacobian g₀ v w * tangentTwoJacobian g₁ (b 0) (b 1) := by
  have h := DifferentialGeometry.Analysis.InnerProductSpace.tangentTwoJacobian_eq_mul_of_orthonormalBasis
    (g₀ := (g₀.inner z).toBilinForm)
    (g₁ := (g₁.inner z).toBilinForm)
    (fun v w => g₁.symm z v w) b hb v w
  simpa only [tangentTwoJacobian,
    DifferentialGeometry.Analysis.InnerProductSpace.twoJacobianOf,
    ContinuousLinearMap.toBilinForm_apply] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem tangentTwoJacobian_induced_complex_basis
    (N : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q)) (z : N) :
    tangentTwoJacobian (g.pullback (fun q : N => U q) hU hi)
      (x := z) (1 : ℂ) Complex.I = riemannianAreaDensity g U z := by
  let L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q : N => U q) z
  let P : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ)
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (U z)
  have hLP : L = P := DifferentialGeometry.mfderiv_restrict_open
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) U N z
  change Real.sqrt (B (L 1) (L 1) * B (L Complex.I) (L Complex.I) -
      B (L 1) (L Complex.I) ^ 2) =
    Real.sqrt (B (P 1) (P 1) * B (P Complex.I) (P Complex.I) -
      B (P 1) (P Complex.I) ^ 2)
  rw [hLP]

theorem compactSupportFlow_density_eq_mul_fixed_frame [T2Space M]
    (N : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (z : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hb : ∀ i j, (g.pullback (fun q : N => U q) hU hi).inner z (b i) (b j) =
      if i = j then 1 else 0)
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : M => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hXc : HasCompactSupport X) :
    let Φ := Diffeomorph.compactSupportFlow X hX hXc
    let G := fun t => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (Φ t)).pullback
      (fun q : N => U q) hU hi
    (∀ t, riemannianAreaDensity g (Φ t ∘ U) z = riemannianAreaDensity g U z *
      tangentTwoJacobian (G t) (b 0) (b 1)) ∧
      ∀ t, deriv (deriv (fun s => riemannianAreaDensity g (Φ s ∘ U) z)) t =
        riemannianAreaDensity g U z *
          deriv (deriv (fun s => tangentTwoJacobian (G s) (b 0) (b 1))) t := by
  let Φ := Diffeomorph.compactSupportFlow X hX hXc
  let gD := g.pullback (fun q : N => U q) hU hi
  let G := fun t => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (Φ t)).pullback
    (fun q : N => U q) hU hi
  have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z :=
    DifferentialGeometry.mdifferentiableAt_subtype_iff.mp
      (hU.mdifferentiableAt (x := z) (by simp))
  have hscale (t : ℝ) : riemannianAreaDensity g (Φ t ∘ U) z =
      riemannianAreaDensity g U z * tangentTwoJacobian (G t) (b 0) (b 1) := by
    calc
      riemannianAreaDensity g (Φ t ∘ U) z =
          riemannianAreaDensity (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (Φ t)) U z :=
        (riemannianAreaDensity_pullback g (Φ t) hUd).symm
      _ = tangentTwoJacobian (G t) (x := z) (1 : ℂ) Complex.I :=
        (tangentTwoJacobian_induced_complex_basis N
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g (Φ t)) U hU hi z).symm
      _ = tangentTwoJacobian gD (x := z) (1 : ℂ) Complex.I *
          tangentTwoJacobian (G t) (b 0) (b 1) :=
        tangentTwoJacobian_eq_reference_mul gD (G t) z b hb (1 : ℂ) Complex.I
      _ = _ := by rw [tangentTwoJacobian_induced_complex_basis N g U hU hi z]
  refine ⟨hscale, ?_⟩
  have hfun := funext hscale
  intro t
  rw [hfun, deriv_const_mul_field', deriv_const_mul_field]

end DifferentialGeometry.Geometry
