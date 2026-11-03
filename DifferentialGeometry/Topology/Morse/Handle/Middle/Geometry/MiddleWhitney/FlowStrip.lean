module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Analysis.ODE.Flow.Transverse

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

theorem exists_flowStrip (X : LevelField I f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)]) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ∧
      (∀ (t : ℝ) (v : Fin 2 → ℝ),
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ![t, 0] v =
          v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) + v 1 • X.Y (γ t)) ∧
      ∃ η > 0, isInjImmersionOn I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)))
        {p | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
  let Φ : Flow ℝ M := {
    toFun := X.flow
    cont' := by
      exact (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
        X.Y X.smooth X.compact).continuous
    map_add' := by
      intro s t x
      have h := DifferentialGeometry.Analysis.ODE.curveAt_add X.Y
        (X.smooth.of_le (by norm_num))
        (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
          X.Y X.smooth X.compact) x t s
      simpa [LevelField.flow, add_comm] using h
    map_zero' := by
      intro x
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero X.Y
        (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
          X.Y X.smooth X.compact) x }
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
      X.Y X.smooth X.compact
  have hder : ∀ (x : M) (t : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X.Y (Φ t x))) := fun x t =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X.Y
      (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
        X.Y X.smooth X.compact) x t
  simpa only [Φ] using
    exists_isInjImmersionOn_flow_of_transverse Φ hΦ hder hγ ht hinj hind

theorem exists_flowStrip_zero_iff (X : LevelField I f) {γ : ℝ → M} (hγ : Continuous γ)
    {t₀ t₁ : ℝ} {s : ℕ} {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hG0 : ∀ t ∈ Icc t₀ t₁, G (γ t) = 0)
    (htr : ∀ t ∈ Icc t₀ t₁,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X.Y (γ t)) ≠ 0) :
    ∃ η > 0, ∀ t ∈ Icc t₀ t₁, ∀ s' ∈ Ioo (-η) η,
      X.flow s' (γ t) ∈ O ∧ (G (X.flow s' (γ t)) = 0 ↔ s' = 0) := by
  let Φ : Flow ℝ M := {
    toFun := X.flow
    cont' := by
      exact (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
        X.Y X.smooth X.compact).continuous
    map_add' := by
      intro s t x
      have h := DifferentialGeometry.Analysis.ODE.curveAt_add X.Y
        (X.smooth.of_le (by norm_num))
        (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
          X.Y X.smooth X.compact) x t s
      simpa [LevelField.flow, add_comm] using h
    map_zero' := by
      intro x
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero X.Y
        (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
          X.Y X.smooth X.compact) x }
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
      X.Y X.smooth X.compact
  have hder : ∀ (x : M) (t : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X.Y (Φ t x))) := fun x t =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X.Y
      (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
        X.Y X.smooth X.compact) x t
  obtain ⟨η, hη, h⟩ :=
    exists_forall_flow_eq_zero_iff Φ hΦ X.smooth hder hO hγ hγO hG hG0 htr
  exact ⟨η, hη, fun t ht r hr => h t ht r (abs_lt.mpr hr)⟩

theorem exists_reparamFlowStrip (X : LevelField I f) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)])
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {σ τ : (Fin 2 → ℝ) → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ Ω) (hτ : ContDiffOn ℝ ∞ τ Ω)
    (hστ : InjOn (fun y => ![σ y, τ y]) Ω)
    (hστd : ∀ y ∈ Ω, Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ => ![σ y', τ y']) y)) :
    ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => X.flow (τ y) (γ (σ y))) Ω ∧
      (∀ y ∈ Ω, τ y = 0 → ∀ v : Fin 2 → ℝ,
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γ (σ y'))) y v =
          fderiv ℝ σ y v • (mfderiv 𝓘(ℝ, ℝ) I γ (σ y) 1 : TangentSpace I (γ (σ y))) +
            fderiv ℝ τ y v • X.Y (γ (σ y))) ∧
      ∃ η > 0, isInjImmersionOn I (fun y => X.flow (τ y) (γ (σ y)))
        (Ω ∩ {y | σ y ∈ Ioo (t₀ - η) (t₁ + η) ∧ τ y ∈ Ioo (-η) η}) := by
  obtain ⟨hFs, hdF, η, hη, hFimm, hFinj⟩ := exists_flowStrip X hγ ht hinj hind
  set F : (Fin 2 → ℝ) → M := fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)) with hFdef
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![σ y, τ y] with hgdef
  have hfun : (fun y' => X.flow (τ y') (γ (σ y'))) = F ∘ g := by
    funext y'
    simp [hFdef, hgdef]
  have hg : ContDiffOn ℝ ∞ g Ω := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa [hgdef] using hσ
    · simpa [hgdef] using hτ
  have hgd : ∀ y ∈ Ω, DifferentiableAt ℝ g y := fun y hy =>
    (hg.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hσd : ∀ y ∈ Ω, DifferentiableAt ℝ σ y := fun y hy =>
    (hσ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hτd : ∀ y ∈ Ω, DifferentiableAt ℝ τ y := fun y hy =>
    (hτ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hmg : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) g y = fderiv ℝ g y := fun y _ =>
    mfderiv_eq_fderiv
  have hcomp : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (F ∘ g) y =
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y)).comp (fderiv ℝ g y) := by
    intro y hy
    rw [mfderiv_comp y ((hFs (g y)).mdifferentiableAt (by simp))
      (hgd y hy).mdifferentiableAt, hmg y hy]
    rfl
  refine ⟨?_, ?_, η, hη, ?_, ?_⟩
  · rw [hfun]
    exact hFs.comp_contMDiffOn hg.contMDiffOn
  · intro y hy hτ0 v
    rw [hfun, hcomp y hy]
    have hgy : g y = ![σ y, 0] := by simp [hgdef, hτ0]
    have hgv0 : fderiv ℝ g y v 0 = fderiv ℝ σ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 0
      have he : (fun x => g x 0) = σ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    have hgv1 : fderiv ℝ g y v 1 = fderiv ℝ τ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 1
      have he : (fun x => g x 1) = τ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y) (fderiv ℝ g y v) = _
    rw [hgy, hdF, hgv0, hgv1]
  · intro y hy
    rw [hfun, hcomp y hy.1]
    have hmem : g y ∈ {p : Fin 2 → ℝ | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
      refine ⟨?_, ?_⟩
      · simpa [hgdef] using hy.2.1
      · simpa [hgdef] using hy.2.2
    exact (hFimm (g y) hmem).comp (hστd y hy.1)
  · rw [hfun]
    refine hFinj.comp (hστ.mono inter_subset_left) ?_
    intro y hy
    refine ⟨?_, ?_⟩
    · simpa [hgdef] using hy.2.1
    · simpa [hgdef] using hy.2.2

end DifferentialGeometry.Topology
end
