module

public import DifferentialGeometry.Topology.Manifold.RatioCompatibleDefiner
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

section CompFst

variable {E H X E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {J : ModelWithCorners ℝ E' H'}

theorem fderiv_ne_zero_iff_of_surjective_comp_fst {k : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) × X → M} {G : M → ℝ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x₀ : EuclideanSpace ℝ (Fin k) × X}
    (hφ : MDifferentiableAt ((𝓡 k).prod I) J φ x₀)
    (hφs : Surjective (mfderiv ((𝓡 k).prod I) J φ x₀))
    (hG : MDifferentiableAt J 𝓘(ℝ, ℝ) G (φ x₀))
    (hcomp : ∀ x, G (φ x) = h x.1) :
    mfderiv J 𝓘(ℝ, ℝ) G (φ x₀) ≠ 0 ↔ fderiv ℝ h x₀.1 ≠ 0 := by
  have hmk : MDifferentiableAt (𝓡 k) ((𝓡 k).prod I) (fun t => (t, x₀.2)) x₀.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 := by
    have h1 : MDifferentiableAt (𝓡 k) 𝓘(ℝ, ℝ) (G ∘ φ ∘ fun t => (t, x₀.2)) x₀.1 :=
      hG.comp x₀.1 (hφ.comp x₀.1 hmk)
    have h2 : (G ∘ φ ∘ fun t => (t, x₀.2)) = h := funext fun t => hcomp (t, x₀.2)
    rwa [h2] at h1
  have e1 : mfderiv ((𝓡 k).prod I) 𝓘(ℝ, ℝ) (G ∘ φ) x₀ =
      (mfderiv J 𝓘(ℝ, ℝ) G (φ x₀)).comp
        (mfderiv ((𝓡 k).prod I) J φ x₀) :=
    mfderiv_comp x₀ hG hφ
  have e2 : mfderiv ((𝓡 k).prod I) 𝓘(ℝ, ℝ) (h ∘ Prod.fst) x₀ =
      (mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1).comp
        (mfderiv ((𝓡 k).prod I) (𝓡 k) Prod.fst x₀) :=
    mfderiv_comp x₀ hd mdifferentiableAt_fst
  have e3 : G ∘ φ = h ∘ Prod.fst := funext hcomp
  have hcomp_deriv : (mfderiv J 𝓘(ℝ, ℝ) G (φ x₀)).comp
        (mfderiv ((𝓡 k).prod I) J φ x₀) =
      (mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1).comp
        (mfderiv ((𝓡 k).prod I) (𝓡 k) Prod.fst x₀) := by
    rw [← e1, e3, e2]
  have hslice : MDifferentiableAt (𝓡 k) J (φ ∘ fun t => (t, x₀.2)) x₀.1 :=
    hφ.comp x₀.1 hmk
  have hd_eq : mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 =
      (mfderiv J 𝓘(ℝ, ℝ) G (φ x₀)).comp
        ((mfderiv ((𝓡 k).prod I) J φ x₀).comp
          (mfderiv (𝓡 k) ((𝓡 k).prod I) (fun t => (t, x₀.2)) x₀.1)) := by
    have hslice_eq : (G ∘ φ ∘ fun t => (t, x₀.2)) = h :=
      funext fun t => hcomp (t, x₀.2)
    rw [← hslice_eq, mfderiv_comp x₀.1 hG hslice, mfderiv_comp x₀.1 hφ hmk]
    simp only [Function.comp_apply]
  constructor
  · intro hG0 h0
    apply hG0
    have hz : mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 = 0 := by
      rw [mfderiv_eq_fderiv]
      exact h0
    have hc : (mfderiv J 𝓘(ℝ, ℝ) G (φ x₀)).comp
        (mfderiv ((𝓡 k).prod I) J φ x₀) = 0 := by
      rw [hcomp_deriv, hz]
      exact ContinuousLinearMap.zero_comp _
    ext w
    obtain ⟨v, rfl⟩ := hφs w
    exact congrArg (fun L => L v) hc
  · intro h0 hG0
    have hz : mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 = 0 := by
      rw [hd_eq, hG0]
      exact ContinuousLinearMap.zero_comp _
    rw [mfderiv_eq_fderiv] at hz
    exact h0 hz

end CompFst

section MulOnManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_mul_ne_zero_of_eventually_eq_mul
    {F r a : M → ℝ} {y : M}
    (hev : F =ᶠ[𝓝 y] fun z => r z * a z)
    (hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r y)
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a y)
    (h0 : r y = 0) (ha0 : a y ≠ 0)
    (hreg : mfderiv I 𝓘(ℝ, ℝ) r y ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) F y ≠ 0 := by
  rw [hev.mfderiv_eq, DifferentialGeometry.Topology.Manifold.mfderiv_mul_of_eq_zero hr ha h0]
  exact smul_ne_zero ha0 hreg

end MulOnManifold

end DifferentialGeometry.Analysis
