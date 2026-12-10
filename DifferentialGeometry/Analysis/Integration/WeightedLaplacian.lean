module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Operator.WeightedLaplacian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Integration

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] in
private theorem tangentSectionAction_exp_neg
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; Real⟯) (x : M) :
    DirectionalDerivative.tangentSectionAction (I := I) X (fun y : M => Real.exp (-f y)) x =
      -Real.exp (-f x) * DirectionalDerivative.tangentSectionAction (I := I) X f x := by
  have hmf := DivergenceTheorem.Green.mfderiv_exp_neg_toLinearMap (I := I) (f := (f : M → Real))
    (f.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt I (modelWithCornersSelf Real Real) (f : M → Real) x)
  unfold DirectionalDerivative.tangentSectionAction
  have happly := congrArg
    (fun L : TangentSpace I x →ₗ[Real] Real => L (X x)) hmf
  change
    (show Real from mfderiv I (modelWithCornersSelf Real Real)
      (fun y : M => Real.exp (-f y)) x (X x)) =
      -Real.exp (-f x) *
        (show Real from mfderiv I (modelWithCornersSelf Real Real) f x (X x)) at happly
  exact happly

theorem integral_mul_weightedLaplacian_eq_neg_integral_inner_grad
    (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; Real⟯)
    (hv : HasCompactSupport v) :
    ∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
          Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let e : M → Real := fun x => Real.exp (-f x)
  have he : ContMDiff I (modelWithCornersSelf Real Real) ∞ e := by
    exact Real.contDiff_exp.contMDiff.comp f.contMDiff.neg
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g v
  have hV : HasCompactSupport V := hasCompactSupport_grad_g (I := I) g v hv
  let q : M → Real := fun x => e x * u x
  have hq : ContMDiff I (modelWithCornersSelf Real Real) ∞ q := he.mul u.contMDiff
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) q hq V
  have hX : HasCompactSupport X := by
    have hsupp : Function.support (X : ∀ x, TangentSpace I x) ⊆
        Function.support (V : ∀ x, TangentSpace I x) := by
      intro x hx
      by_contra hVx
      have hVzero : V x = 0 := Function.notMem_support.mp hVx
      have hXzero : (X : ∀ x, TangentSpace I x) x = (0 : TangentSpace I x) := by
        change q x • V x = (0 : TangentSpace I x)
        rw [hVzero]
        exact smul_zero _
      exact hx hXzero
    refine HasCompactSupport.of_support_subset_isCompact (hV : IsCompact (tsupport V)) ?_
    exact hsupp.trans (subset_tsupport _)
  have hdiv (x : M) :
      DivergenceTheorem.Local.Formula.divergenceG (I := I) g X x =
        Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) := by
    rw [show X = Geometry.Connection.sectionSmul (I := I) q hq V by rfl,
      DivergenceTheorem.Global.divergence_g_smoothSmul (I := I) g q hq V x]
    dsimp only [q]
    change e x * u x * DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x +
        DirectionalDerivative.tangentSectionAction (I := I) V (e * (u : M → Real)) x = _
    rw [
      DivergenceTheorem.Global.tangentSectionAction_mul (I := I) V he u.contMDiff x,
      tangentSectionAction_exp_neg (I := I) V f x,
      tangentSectionAction_eq_inner_grad_g (I := I) g f V x,
      tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
    simp only [V, grad_g_apply, weightedLaplacian_apply]
    dsimp only [q, e]
    rw [← Δ_g_def (I := I) g v x]
    rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g f x),
      g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g u x)]
    ring
  have hzero := DivergenceTheorem.Global.integral_divergence_eq_zero_of_hasCompactSupport (I := I) g X hX
  have hzero' :
      ∫ x, Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    rw [← hzero]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hdiv x).symm
  have hdivV : HasCompactSupport (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V) :=
    DivergenceTheorem.Global.hasCompactSupport_divergence_g (I := I) g hV
  have hactF : HasCompactSupport (DirectionalDerivative.tangentSectionAction (I := I) V f) :=
    DivergenceTheorem.Global.hasCompactSupport_tangentSectionAction (I := I) hV f
  have hactU : HasCompactSupport (DirectionalDerivative.tangentSectionAction (I := I) V u) :=
    DivergenceTheorem.Global.hasCompactSupport_tangentSectionAction (I := I) hV u
  have hw : HasCompactSupport (fun x : M =>
      u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x - DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x) :=
    ((hdivV.sub hactF).mul_left).mul_right
  have hi : HasCompactSupport (fun x : M =>
      DirectionalDerivative.tangentSectionAction (I := I) V u x * e x) := hactU.mul_right
  have hwcont : Continuous (fun x : M =>
      u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x - DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x) :=
    (u.contMDiff.continuous.mul
      ((DivergenceTheorem.Local.divergence_g_contMDiff (I := I) g V).continuous.sub
        (tangentSectionAction_contMDiff (I := I) V f.contMDiff).continuous)).mul he.continuous
  have hicont : Continuous (fun x : M =>
      DirectionalDerivative.tangentSectionAction (I := I) V u x * e x) :=
    (tangentSectionAction_contMDiff (I := I) V u.contMDiff).continuous.mul he.continuous
  have hwint : Integrable (fun x : M =>
      u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x - DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hwcont hw
  have hiint : Integrable (fun x : M => DirectionalDerivative.tangentSectionAction (I := I) V u x * e x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hicont hi
  have hsplit :
      ∫ x, Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hwEq (x : M) :
        u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x) =
          u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x -
            DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x := by
      rw [weightedLaplacian_apply,
        tangentSectionAction_eq_inner_grad_g (I := I) g f V x]
      simp only [V, grad_g_apply, e]
      rw [← Δ_g_def (I := I) g v x]
      rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g f x)]
    have hiEq (x : M) :
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
            Real.exp (-f x) =
          DirectionalDerivative.tangentSectionAction (I := I) V u x * e x := by
      rw [tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
      simp only [V, grad_g_apply, e]
      rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g u x)]
    calc
      _ = ∫ x,
          (u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x - DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x +
            DirectionalDerivative.tangentSectionAction (I := I) V u x * e x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro x
            change Real.exp (-f x) *
                (u x * weightedLaplacian (I := I) g f v x +
                  g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) = _
            calc
              _ = u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x) +
                  g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
                    Real.exp (-f x) := by ring
              _ = _ := by rw [hwEq x, hiEq x]
      _ = (∫ x, u x * (DivergenceTheorem.Local.Formula.divergenceG (I := I) g V x -
              DirectionalDerivative.tangentSectionAction (I := I) V f x) * e x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          ∫ x, DirectionalDerivative.tangentSectionAction (I := I) V u x * e x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
        integral_add hwint hiint
      _ = _ := by
        congr 1
        · apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hwEq x).symm
        · apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hiEq x).symm
  rw [hsplit] at hzero'
  linarith

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_mul_weightedLaplacian_add_inner_grad_eq_zero_of_compact
    [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; Real⟯) :
    ∫ x, (u x * weightedLaplacian (I := I) g f v x +
          g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g v
  have heq : (fun x : M =>
      g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) =
      DirectionalDerivative.tangentSectionAction (I := I) V u := by
    funext x
    rw [tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
    simp only [V, grad_g_apply]
    exact g.symm x _ _
  have hinner : Continuous (fun x : M =>
      g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) := by
    have hact := tangentSectionAction_contMDiff (I := I) V u.contMDiff
    rw [heq]
    exact hact.continuous
  have hpint : Integrable (fun x : M =>
      u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := I) g
      ((u.contMDiff.continuous.mul
        (weightedLaplacian_contMDiff (I := I) g f v).continuous).mul
        (Real.continuous_exp.comp f.contMDiff.continuous.neg))
      (HasCompactSupport.of_compactSpace _)
  have hqint : Integrable (fun x : M =>
      g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) * Real.exp (-f x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := I) g
      (hinner.mul (Real.continuous_exp.comp f.contMDiff.continuous.neg))
      (HasCompactSupport.of_compactSpace _)
  have hsplit :
      ∫ x, (u x * weightedLaplacian (I := I) g f v x +
          g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [← integral_add hpint hqint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [hsplit, integral_mul_weightedLaplacian_eq_neg_integral_inner_grad (I := I) g f u v
    (HasCompactSupport.of_compactSpace v)]
  ring

end DifferentialGeometry.Analysis.Integration
