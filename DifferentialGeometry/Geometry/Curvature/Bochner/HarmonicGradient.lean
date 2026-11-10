module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Rigidity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem covariantDerivative_gradient_eq_zero_of_harmonic_of_isLocalMax
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hharm : ∀ x : M, laplacian (I := I) (leviCivitaConnection g) g f x = 0)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    {x : M} (hmax : IsLocalMax (normGradSqFun (I := I) g f) x) :
    (leviCivitaConnection g).toFun (fun y => gradientFun (I := I) g f y) x = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    ext v
    exact @Subsingleton.elim E _ _ _
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    have hzero : ΔG (I := I) g ⟨f, hf⟩ = fun _ : M => 0 := by
      funext y
      rw [← laplacian_levi_eq (I := I) g hf y]
      exact hharm y
    have hnorm : ΔG (I := I) g ⟨normGradSqFun (I := I) g f,
        normGradSqFun_contMDiff (I := I) g hf⟩ x ≤ 0 := by
      have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (normGradSqFun (I := I) g f) :=
        normGradSqFun_contMDiff (I := I) g hf
      have hmc : IsMetricCompatible (I := I) (leviCivitaConnection g) g := by
        exact leviCivitaConnection_isMetricCompatible (I := I) g
      have hmin : IsLocalMin (fun y : M => -normGradSqFun (I := I) g f y) x := hmax.neg
      have hnonneg := laplacian_nonneg_at_spatial_min_of_metricCompatible
        (I := I) (leviCivitaConnection g) g hmc hmin
        (hsmooth.neg.mdifferentiableAt (by simp))
        (Filter.Eventually.of_forall (fun y => (hsmooth.neg.mdifferentiableAt (by simp))))
        ((gradientFun_contMDiffAt (I := I) g hsmooth.neg.contMDiffAt).mdifferentiableAt (by simp))
      have hneg : laplacian (I := I) (leviCivitaConnection g) g
          (fun y => -normGradSqFun (I := I) g f y) x =
          -ΔG (I := I) g ⟨normGradSqFun (I := I) g f, hsmooth⟩ x := by
        have hlevi := laplacian_levi_eq (I := I) g hsmooth.neg x
        rw [LeviCivita_eq_leviCivitaConnection] at hlevi
        rw [hlevi]
        exact Δ_g_neg (I := I) g hsmooth (x := x)
      linarith
    have hlap : 0 ≤ g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g (ΔG (I := I) g ⟨f, hf⟩) x) := by
      rw [hzero, gradFun_const]
      exact le_of_eq (map_zero (g.inner x (gradFun (I := I) g f x))).symm
    simpa only [gradient_eq_gradFun] using
      covariantDerivative_gradFun_eq_zero_of_laplacian_normGradSqFun_nonpos
        (I := I) g hf x hnorm (hRic x (gradFun (I := I) g f x)) hlap

end DifferentialGeometry.Geometry.Curvature
