module

public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Coefficients
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientLeadingPlane
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

set_option autoImplicit false

noncomputable section

open Set Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem chartLeadingPlaneProjection_center_conductivity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {p x : M}
    (hsrc : x ∈ (chartAt E p).source)
    {b : Fin (Module.finrank ℝ E) → ℂ} (hb : b ≠ 0)
    (hnull : (∑ i, ∑ j, (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g p x i j : ℂ) * b i * b j) = 0)
    {N : E} (hN : chartLeadingPlaneProjection g p x b N = 0)
    (hunit : chartGramBilin g p x N N = 1) :
    let lift : ℂ → E := fun w => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (w * b i).re)
    let G : (ℂ →L[ℝ] ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ell i j =>
      chartGramBilin g p x
        (lift (![1, Complex.I] i) + ell (![1, Complex.I] i) • N)
        (lift (![1, Complex.I] j) + ell (![1, Complex.I] j) • N)
    let A : (ℂ →L[ℝ] ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ell =>
      Analysis.planarConductivity (G ell 0 0) (G ell 1 1) (G ell 0 1)
    A 0 = 1 ∧ HasFDerivAt A
      (0 : (ℂ →L[ℝ] ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (0 : ℂ →L[ℝ] ℝ) := by
  let lift : ℂ → E := fun w => (Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.symm
    (fun i => (2 : ℝ) * (w * b i).re)
  let G : (ℂ →L[ℝ] ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ell i j =>
    chartGramBilin g p x
      (lift (![1, Complex.I] i) + ell (![1, Complex.I] i) • N)
      (lift (![1, Complex.I] j) + ell (![1, Complex.I] j) • N)
  let A : (ℂ →L[ℝ] ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ell =>
    Analysis.planarConductivity (G ell 0 0) (G ell 1 1) (G ell 0 1)
  change A 0 = 1 ∧ HasFDerivAt A
    (0 : (ℂ →L[ℝ] ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (0 : ℂ →L[ℝ] ℝ)
  obtain ⟨κ, hκ, hgram⟩ :=
    chartLeadingPlaneProjection_lift_normal_gram g hsrc hb hnull hN hunit
  have h00 (ell : ℂ →L[ℝ] ℝ) : G ell 0 0 = κ + (ell 1) ^ 2 := by
    simpa [G, lift, pow_two] using hgram 1 1 (ell 1) (ell 1)
  have h11 (ell : ℂ →L[ℝ] ℝ) : G ell 1 1 = κ + (ell Complex.I) ^ 2 := by
    simpa [G, lift, pow_two] using
      hgram Complex.I Complex.I (ell Complex.I) (ell Complex.I)
  have h01 (ell : ℂ →L[ℝ] ℝ) : G ell 0 1 = ell 1 * ell Complex.I := by
    simpa [G, lift] using hgram 1 Complex.I (ell 1) (ell Complex.I)
  have hA : A = fun ell => Analysis.planarConductivity
      (κ + (ell 1) ^ 2) (κ + (ell Complex.I) ^ 2) (ell 1 * ell Complex.I) := by
    funext ell
    dsimp only [A]
    rw [h00, h11, h01]
  rw [hA]
  obtain ⟨hcenter, hderiv⟩ := Analysis.planarConductivity_isotropic_hasFDerivAt κ hκ
  have h1 : HasFDerivAt (fun ell : ℂ →L[ℝ] ℝ => ell 1)
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) (0 : ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt
  have hI : HasFDerivAt (fun ell : ℂ →L[ℝ] ℝ => ell Complex.I)
      (ContinuousLinearMap.apply ℝ ℝ Complex.I) (0 : ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt
  have hinner : HasFDerivAt (fun ell : ℂ →L[ℝ] ℝ => (ell 1, ell Complex.I))
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).prod
        (ContinuousLinearMap.apply ℝ ℝ Complex.I)) (0 : ℂ →L[ℝ] ℝ) :=
    h1.prodMk hI
  constructor
  · exact hcenter
  · change HasFDerivAt (fun ell : ℂ →L[ℝ] ℝ => fun i j =>
      Analysis.planarConductivity (κ + (ell 1) ^ 2) (κ + (ell Complex.I) ^ 2)
        (ell 1 * ell Complex.I) i j)
      (0 : (ℂ →L[ℝ] ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ)) 0
    have hderivPi : HasFDerivAt (fun p : ℝ × ℝ => fun i j =>
        Analysis.planarConductivity (κ + p.1 ^ 2) (κ + p.2 ^ 2) (p.1 * p.2) i j)
        (0 : (ℝ × ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ)) 0 := hderiv
    have hderiv0 : HasFDerivAt (fun p : ℝ × ℝ => fun i j =>
        Analysis.planarConductivity (κ + p.1 ^ 2) (κ + p.2 ^ 2) (p.1 * p.2) i j)
        (0 : (ℝ × ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ))
        ((0 : ℂ →L[ℝ] ℝ) 1, (0 : ℂ →L[ℝ] ℝ) Complex.I) := by
      convert hderivPi using 1
    exact HasFDerivAt.comp (G := Fin 2 → Fin 2 → ℝ)
      (f := fun ell : ℂ →L[ℝ] ℝ => (ell 1, ell Complex.I))
      (x := (0 : ℂ →L[ℝ] ℝ)) hderiv0 hinner

end DifferentialGeometry.Geometry
