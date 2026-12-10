module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceIdentities
public import DifferentialGeometry.Geometry.Operator.Scalar.DivergenceGradient

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M]

omit [ConnectedSpace M] in
theorem normalizedGradientRicciSoliton_regularized_gradient_divergence
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) (ε : Real) (hε : 0 < ε) (x : M) :
    divergenceG (I := I) g
        (Connection.sectionSmul (I := I)
          (fun y : M =>
            (normGradSqFun (I := I) g f y + ε)⁻¹)
          (by
            have hU : ContMDiff I 𝓘(Real, Real) ∞
                (normGradSqFun (I := I) g (f : M → Real)) :=
              normGradSqFun_contMDiff (I := I) g f.contMDiff
            have hden : ContMDiff I 𝓘(Real, Real) ∞
                (fun y : M => normGradSqFun (I := I) g f y + ε) :=
              hU.add contMDiff_const
            apply hden.inv₀
            intro y
            have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
            have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
              add_pos_of_nonneg_of_pos hnonneg hε
            exact ne_of_gt hpos)
          (gradG (I := I) g f)) x =
      ε * (1 - metricScalarAt (I := I) (M := M) g x) *
        (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 := by
  let U : M → Real := normGradSqFun (I := I) g (f : M → Real)
  let d : M → Real := fun y => U y + ε
  have hU_smooth : ContMDiff I 𝓘(Real, Real) ∞ U := by
    exact normGradSqFun_contMDiff (I := I) g f.contMDiff
  have hd_smooth : ContMDiff I 𝓘(Real, Real) ∞ d := by
    exact hU_smooth.add contMDiff_const
  have hd_ne : ∀ y : M, d y ≠ 0 := by
    intro y
    have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
    have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
      add_pos_of_nonneg_of_pos hnonneg hε
    exact ne_of_gt (by simpa [d, U] using hpos)
  have hphi_smooth : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => (d y)⁻¹) := by
    exact hd_smooth.inv₀ hd_ne
  have hphi : ContDiffAt Real 1 (fun u : Real => (u + ε)⁻¹) (U x) := by
    have hne : U x + ε ≠ 0 := by simpa [d] using hd_ne x
    exact (contDiffAt_id.add contDiffAt_const).inv hne
  have hgen := divergence_comp_normGradSq_smul_gradientFun (I := I) g
    (f := (f : M → Real)) f.contMDiff (fun u : Real => (u + ε)⁻¹) hphi_smooth x hphi
  have hf_eta : (⟨(f : M → Real), f.contMDiff⟩ : C^∞⟮I, M; Real⟯) = f := rfl
  rw [hf_eta] at hgen
  rw [hgen]
  rw [normalizedGradientRicciSoliton_laplacian_potential_of_finrank_eq_two (I := I) h hdim x]
  rw [normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two (I := I) h hdim x
    (gradientFun (I := I) g f x) (gradientFun (I := I) g f x)]
  have hderiv : deriv (fun u : Real => (u + ε)⁻¹) (U x) = -((U x + ε) ^ 2)⁻¹ := by
    change deriv (fun u : Real => (id u + ε)⁻¹) (U x) = -((U x + ε) ^ 2)⁻¹
    rw [deriv_fun_inv'' (differentiableAt_id.add_const ε) (by
      have hne : U x + ε ≠ 0 := by simpa [d] using hd_ne x
      exact hne)]
    simp
    field_simp
  rw [hderiv]
  have hUval : g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) = U x := rfl
  rw [hUval]
  dsimp [d, U]
  field_simp [hd_ne x]
  ring

omit [ConnectedSpace M] in
theorem normalizedGradientRicciSoliton_regularized_gradient_integral_eq_zero
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) (ε : Real) (hε : 0 < ε) :
    ∫ y, ε * (1 - metricScalarAt (I := I) (M := M) g y) *
        (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let U : M → Real := normGradSqFun (I := I) g (f : M → Real)
  let d : M → Real := fun y => U y + ε
  have hU_smooth : ContMDiff I 𝓘(Real, Real) ∞ U := by
    exact normGradSqFun_contMDiff (I := I) g f.contMDiff
  have hd_smooth : ContMDiff I 𝓘(Real, Real) ∞ d := by
    exact hU_smooth.add contMDiff_const
  have hd_ne : ∀ y : M, d y ≠ 0 := by
    intro y
    have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
    have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
      add_pos_of_nonneg_of_pos hnonneg hε
    exact ne_of_gt (by simpa [d, U] using hpos)
  have hphi_smooth : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => (d y)⁻¹) := by
    exact hd_smooth.inv₀ hd_ne
  let X := Connection.sectionSmul (I := I) (fun y : M => (d y)⁻¹)
    hphi_smooth (gradG (I := I) g f)
  have hzero := Analysis.Integration.DivergenceTheorem.Global.integral_divergence_eq_zero_of_compact (I := I) g X
  have hpoint : ∀ y : M,
      divergenceG (I := I) g X y =
        ε * (1 - metricScalarAt (I := I) (M := M) g y) *
          (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2 := by
    intro y
    dsimp [X, d, U]
    exact normalizedGradientRicciSoliton_regularized_gradient_divergence
      (I := I) h hdim ε hε y
  calc
    ∫ y, ε * (1 - metricScalarAt (I := I) (M := M) g y) *
          (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y, divergenceG (I := I) g X y
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => (hpoint y).symm)
    _ = 0 := hzero

end DifferentialGeometry.Geometry
