module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Rellich

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle MeasureTheory
open Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_conformal_vector_field_mul_exp_eq_zero_of_liouville
    (hn : Module.finrank Real E = 2) (g : SmoothRiemannianMetric I M)
    (u K : C^∞⟮I, M; Real⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : Geometry.IsConformalVectorField g X) {k : Real}
    (hK : ∀ x, ΔG g u x + K x * Real.exp (2 * u x) = k)
    (hdiv : ∀ x, ΔG g ⟨Integration.DivergenceTheorem.Local.Formula.divergenceG g X, Integration.DivergenceTheorem.Local.divergence_g_contMDiff g X⟩ x =
      -(2 * k) * Integration.DivergenceTheorem.Local.Formula.divergenceG g X x) :
    (∫ x, tangentSectionAction X K x * Real.exp (2 * u x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let d : C^∞⟮I, M; Real⟯ := ⟨Integration.DivergenceTheorem.Local.Formula.divergenceG g X, Integration.DivergenceTheorem.Local.divergence_g_contMDiff g X⟩
  let a := tangentSectionAction X u
  let L := ΔG g u
  let e : M → Real := fun x => Real.exp (2 * u x)
  let j : M → Real := fun x => tangentSectionAction X K x * e x
  have he : ContMDiff I 𝓘(Real) ∞ e :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul u.contMDiff)
  have ha : Continuous a := (tangentSectionAction_contMDiff X u.contMDiff).continuous
  have hL : Continuous L := (Δ_g_contMDiff g u).continuous
  have hj : Continuous j := (tangentSectionAction_contMDiff X K.contMDiff).continuous.mul he.continuous
  have hi {f : M → Real} (hf : Continuous f) : Integrable f μ :=
    Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hf
      (HasCompactSupport.of_compactSpace f)
  have heX (x : M) : tangentSectionAction X e x = 2 * e x * a x := by
    have hu := (u.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt I 𝓘(Real) (u : M → Real) x).hasMFDerivAt
    have htwo : HasMFDerivAt I 𝓘(Real) (fun y : M => 2 * u y) x
        ((2 : Real) • mfderiv I 𝓘(Real) u x) := hu.const_smul 2
    have hx := ((Real.hasDerivAt_exp (2 * u x)).hasFDerivAt.hasMFDerivAt.comp x htwo).mfderiv
    have happly := congrArg (fun F : TangentSpace I x →L[Real] Real => F (X x)) hx
    change tangentSectionAction X e x =
      (2 * tangentSectionAction X u x) * Real.exp (2 * u x) at happly
    have hmul (b c : Real) : (2 * b) * c = 2 * c * b := by ring
    exact happly.trans (hmul (a x) (e x))
  have hk (x : M) : K x * e x = k - L x := by
    exact eq_sub_of_add_eq' (hK x)
  have hleft_alg (b c q r : Real) :
      b + c * (2 * q * r) = b + 2 * (c * q) * r := by ring
  have hleft_sub (b c q r : Real) :
      b + 2 * (c - q) * r = b + 2 * c * r - 2 * (q * r) := by ring
  have hprod := Integration.DivergenceTheorem.Global.integral_tangentSectionAction_mul_add_eq_neg g K.contMDiff he X
    (HasCompactSupport.of_compactSpace X)
  have hleft : (∫ x, tangentSectionAction X K x * e x +
        K x * tangentSectionAction X e x ∂μ) =
      (∫ x, j x ∂μ) + 2 * k * (∫ x, a x ∂μ) - 2 * ∫ x, L x * a x ∂μ := by
    calc
      _ = ∫ x, (j x + 2 * k * a x) - 2 * (L x * a x) ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        change tangentSectionAction X K x * e x + K x * tangentSectionAction X e x = _
        rw [heX]
        calc
          _ = j x + 2 * (K x * e x) * a x :=
            hleft_alg (j x) (K x) (e x) (a x)
          _ = j x + 2 * (k - L x) * a x := by rw [hk x]
          _ = j x + 2 * k * a x - 2 * (L x * a x) :=
            hleft_sub (j x) k (L x) (a x)
      _ = _ := by
        have h₁ := integral_sub ((hi hj).add ((hi ha).const_mul (2 * k)))
          ((hi (hL.mul ha)).const_mul 2)
        have h₂ := integral_add (hi hj) ((hi ha).const_mul (2 * k))
        have h₁' : (∫ x, (j x + 2 * k * a x) - 2 * (L x * a x) ∂μ) =
            (∫ x, (j x + 2 * k * a x) ∂μ) - ∫ x, 2 * (L x * a x) ∂μ := by
          simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using h₁
        rw [h₁', h₂, integral_const_mul, integral_const_mul]
  have hright : (∫ x, K x * e x * Integration.DivergenceTheorem.Local.Formula.divergenceG g X x ∂μ) =
      k * (∫ x, d x ∂μ) - ∫ x, L x * d x ∂μ := by
    calc
      _ = ∫ x, k * d x - L x * d x ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        change (K x * e x) * d x = k * d x - L x * d x
        rw [hk x, sub_mul]
      _ = _ := by
        have h₁ := integral_sub ((hi d.contMDiff.continuous).const_mul k)
          (hi (hL.mul d.contMDiff.continuous))
        have h₁' : (∫ x, k * d x - L x * d x ∂μ) =
            (∫ x, k * d x ∂μ) - ∫ x, L x * d x ∂μ := by
          simpa only [Pi.sub_apply, Pi.mul_apply] using h₁
        rw [h₁', integral_const_mul]
  change (∫ x, tangentSectionAction X K x * e x +
    K x * tangentSectionAction X e x ∂μ) = -∫ x, K x * e x * Integration.DivergenceTheorem.Local.Formula.divergenceG g X x ∂μ at hprod
  rw [hleft, hright] at hprod
  have hd : (∫ x, d x ∂μ) = 0 :=
    Integration.DivergenceTheorem.Global.integral_divergence_eq_zero_of_hasCompactSupport g X (HasCompactSupport.of_compactSpace X)
  have hLa : (∫ x, L x * a x ∂μ) = 0 :=
    Integration.DivergenceTheorem.integral_laplacian_mul_tangentSectionAction_eq_zero_of_conformal_of_finrank_eq_two hn g u X hX
  have haint : (∫ x, a x ∂μ) = -∫ x, u x * d x ∂μ :=
    Integration.DivergenceTheorem.Global.integral_tangentSectionAction_eq_neg_integral_smul_divergence g u.contMDiff X
      (HasCompactSupport.of_compactSpace X)
  have hgreen := Integration.DivergenceTheorem.Green.green_second_integral_smul_laplacian_sub_eq_zero g u.contMDiff d.contMDiff
  change (∫ x, u x * ΔG g d x - d x * L x ∂μ) = 0 at hgreen
  have hgreen_eq : (∫ x, u x * ΔG g d x - d x * L x ∂μ) =
      -(2 * k) * (∫ x, u x * d x ∂μ) - ∫ x, L x * d x ∂μ := by
    calc
      _ = ∫ x, -(2 * k) * (u x * d x) - L x * d x ∂μ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        change u x * ΔG g d x - d x * L x = _
        have hx : ΔG g d x = -(2 * k) * d x := hdiv x
        have hmul (b c q r : Real) : b * (c * q) - q * r = c * (b * q) - r * q := by
          ring
        rw [hx]
        exact hmul (u x) (-(2 * k)) (d x) (L x)
      _ = _ := by
        have h₁ := integral_sub
          ((hi (u.contMDiff.continuous.mul d.contMDiff.continuous)).const_mul (-(2 * k)))
          (hi (hL.mul d.contMDiff.continuous))
        have h₁' : (∫ x, (-(2 * k)) * (u x * d x) - L x * d x ∂μ) =
            (∫ x, (-(2 * k)) * (u x * d x) ∂μ) - ∫ x, L x * d x ∂μ := by
          simpa only [Pi.sub_apply, Pi.mul_apply] using h₁
        rw [h₁', integral_const_mul]
  rw [hgreen_eq] at hgreen
  rw [hd, hLa, haint] at hprod
  change (∫ x, j x ∂μ) = 0
  linarith only [hprod, hgreen]

end DifferentialGeometry.Analysis.Elliptic
