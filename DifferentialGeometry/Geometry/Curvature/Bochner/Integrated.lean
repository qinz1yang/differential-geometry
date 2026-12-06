module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem contMDiff_ricciTensor_grad_grad
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b
        (gradFun (I := I) g f b) (gradFun (I := I) g f b)) := by
  classical
  have hRic := ricciTensor_contMDiff (I := I) g
  have hG := gradFun_contMDiff_total (I := I) g hf
  have happ :
      ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun m : M => (⟨m,
            ricciTensor (I := I) g m
              (gradFun (I := I) g f m) (gradFun (I := I) g f m)⟩ :
              TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := id) hRic hG hG
  intro m
  have hpm := happ m
  rw [Bundle.contMDiffAt_totalSpace_iff] at hpm
  exact hpm.2

theorem continuous_ricciTensor_grad_grad
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun b : M => ricciTensor (I := I) g b
      (gradFun (I := I) g f b) (gradFun (I := I) g f b)) :=
  (contMDiff_ricciTensor_grad_grad (I := I) g hf).continuous

theorem continuous_chartHessFrobeniusSq
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun b : M => chartHessFrobeniusSq (I := I) g f b) := by
  classical
  set Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨_, hf⟩ with hGf_def
  have hΔf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ΔG (I := I) g ⟨_, hf⟩) :=
    Δ_g_contMDiff (I := I) g ⟨_, hf⟩
  set GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨_, hΔf⟩ with hGΔf_def
  have h1 : Continuous
      (ΔG (I := I) g ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩) :=
    (Δ_g_contMDiff (I := I) g
      ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩).continuous
  have h2 : Continuous (fun b : M => ricciTensor (I := I) g b
      (gradFun (I := I) g f b) (gradFun (I := I) g f b)) :=
    continuous_ricciTensor_grad_grad (I := I) g hf
  have h3 : Continuous (fun b : M => g.inner b
      ((Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b)
      ((GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections (I := I) g Gf GΔf
  have h_bochner_isolate : ∀ x : M,
      chartHessFrobeniusSq (I := I) g f x =
        ((ΔG (I := I) g ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩ x) -
          2 * ricciTensor (I := I) g x
            (gradFun (I := I) g f x) (gradFun (I := I) g f x) -
          2 * g.inner x
            ((Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) / 2 := by
    intro x
    have hB := bochner_pointwise_concrete_metric (I := I) g hf x
    have hGf_x : (Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
        gradFun (I := I) g f x := by
      rw [hGf_def]; rfl
    have hGΔf_x : (GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
        gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x := by
      rw [hGΔf_def]; rfl
    rw [hGf_x, hGΔf_x]
    linarith [hB]
  have hRHS_cont : Continuous (fun x : M =>
      ((ΔG (I := I) g ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩ x) -
        2 * ricciTensor (I := I) g x
          (gradFun (I := I) g f x) (gradFun (I := I) g f x) -
        2 * g.inner x
          ((Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) / 2) := by
    exact ((h1.sub (continuous_const.mul h2)).sub
      (continuous_const.mul h3)).div_const 2
  exact hRHS_cont.congr (fun x => (h_bochner_isolate x).symm)

private theorem integral_hessian_sq_eq_laplacian_sq_sub_ricci_grad_of_neZero
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    (∫ x, chartHessFrobeniusSq (I := I) g f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, (ΔG (I := I) g ⟨f, hf⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, ricciTensor (I := I) g x
        (gradFun (I := I) g f x) (gradFun (I := I) g f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let Hess : M → ℝ := fun x => chartHessFrobeniusSq (I := I) g f x
  let Lap : M → ℝ := fun x => ΔG (I := I) g ⟨f, hf⟩ x
  let Ric : M → ℝ := fun x => ricciTensor (I := I) g x
    (gradFun (I := I) g f x) (gradFun (I := I) g f x)
  let Cross : M → ℝ := fun x => g.inner x
    (gradFun (I := I) g f x)
    (gradFun (I := I) g (ΔG (I := I) g ⟨f, hf⟩) x)
  let LapSq : M → ℝ := fun x => (Lap x) ^ 2
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (normGradSqFun (I := I) g f) :=
    normGradSqFun_contMDiff (I := I) g hf
  have hΔf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ΔG (I := I) g ⟨f, hf⟩) :=
    Δ_g_contMDiff (I := I) g ⟨_, hf⟩
  let lapMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨ΔG (I := I) g ⟨f, hf⟩, hΔf⟩
  have hHess_cont : Continuous Hess :=
    continuous_chartHessFrobeniusSq (I := I) g hf
  have hRic_cont : Continuous Ric :=
    continuous_ricciTensor_grad_grad (I := I) g hf
  have hCross_cont : Continuous Cross := by
    let Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      gradG (I := I) g ⟨f, hf⟩
    let GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      gradG (I := I) g lapMap
    have h := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g Gf GΔf
    exact h
  have hLapSq_cont : Continuous LapSq := hΔf.continuous.pow 2
  have hNormLap_cont : Continuous
      (ΔG (I := I) g ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨_, normGradSqFun_contMDiff (I := I) g hf⟩).continuous
  have integrable_of_cont : ∀ {q : M → ℝ}, Continuous q → Integrable q μ := by
    intro q hq
    exact hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHess_int : Integrable Hess μ := integrable_of_cont hHess_cont
  have hRic_int : Integrable Ric μ := integrable_of_cont hRic_cont
  have hCross_int : Integrable Cross μ := integrable_of_cont hCross_cont
  have hLapSq_int : Integrable LapSq μ := integrable_of_cont hLapSq_cont
  have hzero :
      ∫ x, ΔG (I := I) g ⟨_, hsmooth⟩ x ∂μ = 0 := by
    exact integral_divergence_eq_zero_of_compact (I := I) g
      (gradG (I := I) g ⟨_, hsmooth⟩)
  have hbochner :
      ∫ x, ΔG (I := I) g ⟨_, hsmooth⟩ x ∂μ =
        ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hB := bochner_pointwise_concrete_metric (I := I) g hf x
    change ΔG (I := I) g ⟨_, hsmooth⟩ x =
      2 * Hess x + 2 * Ric x + 2 * Cross x
    dsimp only [Hess, Ric, Cross, Lap]
    linarith [hB]
  have hmain :
      0 = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
        2 * (∫ x, Cross x ∂μ) := by
    calc
      0 = ∫ x, ΔG (I := I) g ⟨_, hsmooth⟩ x ∂μ := hzero.symm
      _ = ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ := hbochner
      _ = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
          2 * (∫ x, Cross x ∂μ) := by
        calc
          ∫ x, (2 * Hess x + 2 * Ric x + 2 * Cross x) ∂μ =
              (∫ x, 2 * Hess x + 2 * Ric x ∂μ) +
                ∫ x, 2 * Cross x ∂μ := by
            simpa only [Pi.add_apply] using
              (integral_add
                ((hHess_int.const_mul 2).add (hRic_int.const_mul 2))
                (hCross_int.const_mul 2))
          _ = ((∫ x, 2 * Hess x ∂μ) + ∫ x, 2 * Ric x ∂μ) +
                ∫ x, 2 * Cross x ∂μ := by
            rw [integral_add (hHess_int.const_mul 2) (hRic_int.const_mul 2)]
          _ = 2 * (∫ x, Hess x ∂μ) + 2 * (∫ x, Ric x ∂μ) +
                2 * (∫ x, Cross x ∂μ) := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hcross : ∫ x, Cross x ∂μ = -∫ x, LapSq x ∂μ := by
    calc
      ∫ x, Cross x ∂μ =
          ∫ x, g.inner x
            ((gradG (I := I) g lapMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨f, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            change g.inner x (gradFun (I := I) g f x)
                (gradFun (I := I) g (ΔG (I := I) g ⟨f, hf⟩) x) =
              g.inner x
                ((gradG (I := I) g lapMap :
                  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
                ((gradG (I := I) g ⟨f, hf⟩ :
                  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            simp only [grad_g_apply]
            exact g.symm x _ _
      _ = -∫ x, Lap x * Lap x ∂μ :=
        green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
          (I := I) g hΔf hf (HasCompactSupport.of_compactSpace _)
      _ = -∫ x, LapSq x ∂μ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [LapSq]
        ring
  have hbalance : ∫ x, Hess x ∂μ = (∫ x, LapSq x ∂μ) - ∫ x, Ric x ∂μ := by
    rw [hcross] at hmain
    linarith
  rw [show riemannianVolumeMeasure (I := I) (M := M) g = μ from rfl]
  change (∫ x, Hess x ∂μ) = (∫ x, LapSq x ∂μ) - ∫ x, Ric x ∂μ
  exact hbalance

theorem integral_hessian_sq_eq_laplacian_sq_sub_ricci_grad
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    (∫ x, chartHessFrobeniusSq (I := I) g f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, (ΔG (I := I) g ⟨f, hf⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, ricciTensor (I := I) g x
        (gradFun (I := I) g f x) (gradFun (I := I) g f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  by_cases hd : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
    have hgrad : ∀ x : M, gradFun (I := I) g f x = 0 := by
      intro x
      let : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
      apply gradFun_eq_zero_of_mfderiv_eq_zero
      ext v
      rw [show v = 0 from Subsingleton.elim v 0]
      simp
    have hΔ : (fun x : M => ΔG (I := I) g fMap x) = fun _ : M => 0 := by
      funext x
      rw [Δ_g_def]
      have hgradG : (gradG (I := I) g fMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = 0 := by
        ext y
        rw [grad_g_apply]
        exact hgrad y
      rw [hgradG]
      exact divergence_g_zero (I := I) g x
    have hHess : (fun x : M => chartHessFrobeniusSq (I := I) g f x) =
        fun _ : M => 0 := by
      funext x
      rw [chartHessFrobeniusSq_def]
      simp [hd]
    have hRic : (fun x : M => ricciTensor (I := I) g x
        (gradFun (I := I) g f x) (gradFun (I := I) g f x)) = fun _ : M => 0 := by
      funext x
      rw [hgrad x]
      simp
    rw [hHess]
    change (∫ x, (0 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, (ΔG (I := I) g fMap x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, ricciTensor (I := I) g x
        (gradFun (I := I) g f x) (gradFun (I := I) g f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)
    have hΔsq : (fun x : M => (ΔG (I := I) g fMap x) ^ 2) = fun _ : M => 0 := by
      funext x
      rw [show ΔG (I := I) g fMap x = 0 from congrFun hΔ x]
      ring
    rw [hΔsq, hRic]
    simp
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    exact integral_hessian_sq_eq_laplacian_sq_sub_ricci_grad_of_neZero (I := I) g hf


end Laplacian
end Analysis
end DifferentialGeometry
