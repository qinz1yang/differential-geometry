import DifferentialGeometry.Analysis.Elliptic.Lichnerowicz
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Curvature.Bochner.Integrated

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem scalar_hess_graph
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f),
      ∫ x, chartHessFrobeniusSq (I := I) g f x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (∫ x, (ΔG (I := I) g ⟨_, hf⟩ x) ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        C * ∫ x, normGradSqFun (I := I) g f x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  obtain ⟨C, hC, hRic⟩ := exists_ricci_bound (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro f hf
  let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Hess : M → ℝ := fun x => chartHessFrobeniusSq (I := I) g f x
  let Ric : M → ℝ := fun x => ricciTensor (I := I) g x
    (gradFun (I := I) g f x) (gradFun (I := I) g f x)
  let Grad : M → ℝ := normGradSqFun (I := I) g f
  let LapSq : M → ℝ := fun x => (ΔG (I := I) g fMap x) ^ 2
  let Cross : M → ℝ := fun x => g.inner x
    (gradFun (I := I) g f x)
    (gradFun (I := I) g (ΔG (I := I) g fMap) x)
  have hΔf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ΔG (I := I) g fMap) :=
    Δ_g_contMDiff (I := I) g fMap
  let lapMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨ΔG (I := I) g fMap, hΔf⟩
  have hHess_cont : Continuous Hess := by
    exact chartHessFrobeniusSq_continuous (I := I) g hf
  have hGrad_cont : Continuous Grad := by
    exact normGradSqFun_continuous (I := I) g hf
  have hCross_cont : Continuous Cross := by
    let Gf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g fMap
    let GΔf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g lapMap
    have h := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g Gf GΔf
    change Continuous (fun x => g.inner x (Gf x) (GΔf x))
    exact h
  have hRic_cont : Continuous Ric := by
    have hnormLap : Continuous
        (ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩) :=
      (Δ_g_contMDiff (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩).continuous
    have heq : Ric = fun x =>
        (ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x -
          2 * Hess x - 2 * Cross x) / 2 := by
      funext x
      have hB := bochner_pointwise_concrete_metric (I := I) g hf x
      dsimp only [Ric, Hess, Cross]
      linarith
    rw [heq]
    exact ((hnormLap.sub (continuous_const.mul hHess_cont)).sub
      (continuous_const.mul hCross_cont)).div_const 2
  have integrable_of_cont : ∀ {q : M → ℝ}, Continuous q → Integrable q μ := by
    intro q hq
    exact hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRic_int : Integrable Ric μ := integrable_of_cont hRic_cont
  have hGrad_int : Integrable Grad μ := integrable_of_cont hGrad_cont
  have hbalance :
      ∫ x, Hess x ∂μ =
        (∫ x, LapSq x ∂μ) - ∫ x, Ric x ∂μ := by
    simpa only [Hess, LapSq, Ric, fMap, μ] using
      integral_hessian_sq_eq_laplacian_sq_sub_ricci_grad (I := I) g hf
  have hRic_lower : ∀ x : M, -C * Grad x ≤ Ric x := by
    intro x
    have hx := hRic x (gradFun (I := I) g f x)
    have hx' := (abs_le.mp hx).1
    calc
      -C * Grad x = -(C * normGradSqFun (I := I) g f x) := by
        simp only [Grad]
        ring
      _ ≤ Ric x := by
        simpa only [Ric, normGradSqFun_def] using hx'
  have hRic_int_lower :
      -C * (∫ x, Grad x ∂μ) ≤ ∫ x, Ric x ∂μ := by
    have hmono :
        (∫ x, -C * Grad x ∂μ) ≤ ∫ x, Ric x ∂μ :=
      integral_mono_ae (hGrad_int.const_mul (-C)) hRic_int
        (Filter.Eventually.of_forall hRic_lower)
    rwa [integral_const_mul] at hmono
  rw [show riemannianVolumeMeasure (I := I) (M := M) g = μ from rfl]
  change (∫ x, Hess x ∂μ) ≤
    (∫ x, LapSq x ∂μ) + C * ∫ x, Grad x ∂μ
  rw [hbalance]
  linarith

end Laplacian
end Analysis
end DifferentialGeometry

end
