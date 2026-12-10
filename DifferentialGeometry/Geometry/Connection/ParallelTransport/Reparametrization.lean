module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem covDerivAlong_smul_reparam_geodesic_velocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {φ f : ℝ → ℝ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ (φ t))
    (hgeo : Geodesic.Equation.HasGeodesicEquationAt g γ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hf : DifferentiableAt ℝ f t) :
    Derivative.CovariantDerivativeAlong.covDerivAlong g (fun s => γ (φ s))
        (fun s => f s • mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) t =
      deriv f t • mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (1 : ℝ) := by
  have hV := Derivative.differentiableAt_chartRepAt_curveVelocity hγ
  have hVφ : DifferentiableAt ℝ
      (Derivative.CovariantDerivativeAlong.chartRepAt (I := I) (fun s => γ (φ s))
        (fun s => mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) t) t :=
    hV.comp t hφ
  rw [Derivative.covDerivAlong_smulFun g _ f _ t hf hVφ,
    Derivative.covDerivAlong_comp g γ _ φ t (hγ.mdifferentiableAt (by norm_num)) hV hφ,
    Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ (φ t) hγ hgeo,
    smul_zero, smul_zero, add_zero]

end DifferentialGeometry.Geometry.Connection.ParallelTransport
