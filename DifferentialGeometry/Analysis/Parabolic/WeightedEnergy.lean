module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedFlux
public import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
public import DifferentialGeometry.Geometry.TensorField.Smoothness
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedLaplacian

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

noncomputable def cutoffGradientTerm
    (χ : C^∞⟮I, M; ℝ⟯)
    (S : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4) (x : M) :
    Tensor0SSpace 5 I x :=
  (covGradBundleEquiv (I := I) (M := M) 0 4 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
    (unitZeroSec (I := I) (M := M) x)

theorem cutoff_energy_deriv_le
    (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (U : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5)
    (F : (x : M) → Tensor0SSpace 4 I x)
    (Sdot : ℝ → (x : M) → Tensor0SSpace 4 I x)
    (energy : ℝ → ℝ) (ρ rateRest R : ℝ → M → ℝ)
    {t ε δ η C_A C_U C_rem C_rest : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (hSdot : ∀ x : M,
      Sdot t x = roughLap0SField (I := I) g S x + covDiv0SField (I := I) g U x + F x)
    (hR : ∀ x : M,
      R t x = rateRest t x + 2 * inner0S (I := I) g x 4 (Sdot t x) (S x))
    (hRcont : Continuous (R t))
    (hρcont : Continuous (ρ t))
    (hRate : ∀ x ∈ tsupport (χ : M → ℝ),
      rateRest t x ≤ C_rest * ρ t x +
        δ * C_A * normSq0S (I := I) g x 5 (metricNabla0S (I := I) g S x))
    (hS : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 4 (S x) ≤ ρ t x)
    (hU : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 5 (U x) ≤ C_U * ρ t x)
    (hF : ∀ x ∈ tsupport (χ : M → ℝ), normSq0S (I := I) g x 4 (F x) ≤ C_rem * ρ t x)
    (hderiv : HasDerivAt energy
      (∫ x, χ x ^ 2 * R t x ∂riemannianVolumeMeasure (I := I) (M := M) g) t) :
    deriv energy t ≤
      (C_rest + C_rem + 1 + (ε⁻¹ + 2) * C_U) *
        (∫ x, χ x ^ 2 * ρ t x ∂riemannianVolumeMeasure (I := I) (M := M) g) +
      (δ * C_A + 2 * η + ε - 2) *
        (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5
          (metricNabla0S (I := I) g S x) ∂riemannianVolumeMeasure (I := I) (M := M) g) +
      (2 * η⁻¹ + 2) *
        (∫ x, normSq0S (I := I) g x 5 (cutoffGradientTerm (I := I) (M := M) χ S x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let A := metricNabla0S (I := I) g S
  let B := fun x => cutoffGradientTerm (I := I) (M := M) χ S x
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 2 * f x) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ.contMDiff.continuous.pow 2).mul hf)
    apply HasCompactSupport.mono hχ
    intro x hx hzero
    exact hx (by simp [hzero])
  have hiR := hi (hRcont)
  have hiE := hi (hρcont)
  have hiL := hi ((contMDiff_inner0S (I := I) (M := M) g
    (roughLap0SField (I := I) g S) S).continuous)
  have hiV := hi ((contMDiff_inner0S (I := I) (M := M) g
    (covDiv0SField (I := I) g U) S).continuous)
  have hiD := hi (normSq0S_cont (I := I) (M := M) g A)
  have hpoint (x : M) : χ x ^ 2 * R t x ≤
      2 * (χ x ^ 2 * inner0S (I := I) g x 4
        (roughLap0SField (I := I) g S x) (S x)) +
      2 * (χ x ^ 2 * inner0S (I := I) g x 4
        (covDiv0SField (I := I) g U x) (S x)) +
      (C_rest + C_rem + 1) * (χ x ^ 2 * ρ t x) +
      (δ * C_A) * (χ x ^ 2 * normSq0S (I := I) g x 5 (A x)) := by
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hr := hRate x hx
      have hm := hF x hx
      have hpair := _root_.DifferentialGeometry.Tensor0SBundle.two_inner0S_le
        (I := I) g x 4 (F x) (S x)
      have hs := hS x hx
      have heq : R t x = rateRest t x +
          2 * inner0S (I := I) g x 4 (roughLap0SField (I := I) g S x) (S x) +
          2 * inner0S (I := I) g x 4 (covDiv0SField (I := I) g U x) (S x) +
          2 * inner0S (I := I) g x 4 (F x) (S x) := by
        rw [hR x, hSdot x, inner0S_add_left, inner0S_add_left]
        ring
      have hloc : R t x ≤
          2 * inner0S (I := I) g x 4 (roughLap0SField (I := I) g S x) (S x) +
          2 * inner0S (I := I) g x 4 (covDiv0SField (I := I) g U x) (S x) +
          (C_rest + C_rem + 1) * ρ t x +
          δ * C_A * normSq0S (I := I) g x 5 (A x) := by
        rw [heq]
        linarith only [hr, hm, hpair, hs]
      have hmul := mul_le_mul_of_nonneg_left hloc (sq_nonneg (χ x))
      nlinarith only [hmul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have himono := integral_mono hiR
    ((((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1))).add
      (hiD.const_mul (δ * C_A))) hpoint
  have heq₃ := integral_add
    (((hiL.const_mul 2).add (hiV.const_mul 2)).add (hiE.const_mul (C_rest + C_rem + 1)))
    (hiD.const_mul (δ * C_A))
  have heq₂ := integral_add ((hiL.const_mul 2).add (hiV.const_mul 2))
    (hiE.const_mul (C_rest + C_rem + 1))
  have heq₁ := integral_add (hiL.const_mul 2) (hiV.const_mul 2)
  simp only [Pi.add_apply] at himono heq₃ heq₂ heq₁
  rw [heq₃, heq₂, heq₁, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at himono
  have hprin := integral_sq_weighted_roughLap0SField_le_of_hasCompactSupport
    (I := I) (M := M) g χ hχ S hη
  have hflux := integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport (I := I) (M := M)
    g χ hχ S U hρcont hε (hU := hU)
  have hder := hderiv.deriv
  rw [hder]
  change (∫ x, χ x ^ 2 * R t x ∂μ) ≤ _
  change (∫ x, χ x ^ 2 * inner0S (I := I) g x 4
      (roughLap0SField (I := I) g S x) (S x) ∂μ) ≤
    (η - 1) * (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5 (A x) ∂μ) +
    η⁻¹ * (∫ x, normSq0S (I := I) g x 5 (B x) ∂μ) at hprin
  change 2 * (∫ x, χ x ^ 2 * inner0S (I := I) g x 4
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
    ε * (∫ x, χ x ^ 2 * normSq0S (I := I) g x 5 (A x) ∂μ) +
    (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * ρ t x ∂μ) +
    2 * (∫ x, normSq0S (I := I) g x 5 (B x) ∂μ) at hflux
  nlinarith only [himono, hprin, hflux]

end DifferentialGeometry.Analysis.Parabolic
