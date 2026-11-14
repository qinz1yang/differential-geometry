module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Analysis.Calculus.DyadicVelocity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem eseg_path (H : FiniteVolumeHyperbolicModel.{u}) (E : ℝ × H.Carrier → H.Carrier)
    (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ E) (p : H.Carrier) {η : ℝ}
    (hspd : ∀ μ ∈ Icc (0 : ℝ) 1,
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E (r, p)) μ
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
      H.metric.inner (E (μ, p)) v v ≤ η ^ 2)
    {μ₁ μ₂ : ℝ} (h₁ : μ₁ ∈ Icc (0 : ℝ) 1) (h₂ : μ₂ ∈ Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → H.Carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc 0 1) ∧ γ 0 = E (μ₁, p) ∧ γ 1 = E (μ₂, p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s = E (μ₁ + s * (μ₂ - μ₁), p)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, H.metric.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1) ≤ η ^ 2 := by
  set u : ℝ → H.Carrier := fun μ => E (μ, p) with hudef
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ u :=
    hE.comp (contMDiff_id.prodMk contMDiff_const)
  set φ : ℝ → ℝ := fun s => μ₁ + s * (μ₂ - μ₁) with hφdef
  have hφ : ∀ s, HasDerivAt φ (μ₂ - μ₁) s := fun s => by
    have := ((hasDerivAt_id s).mul_const (μ₂ - μ₁)).const_add μ₁
    simpa only [id, one_mul] using this
  have hφs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ := by
    rw [contMDiff_iff_contDiff]; fun_prop
  refine ⟨fun s => u (φ s), ?_, by simp [φ, u], by simp [φ, u], fun s _ => rfl, ?_⟩
  · exact ((hu.comp hφs).contMDiffOn).of_le (by exact_mod_cast le_top)
  · intro s hs
    have hmem : φ s ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hs0, hs1⟩ := hs
      constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have h := mfderiv_curve_comp_scalar (hu.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) u (φ s)) (hφ s)
    have h1 := hspd (φ s) hmem
    simp only at h1
    have hc : (μ₂ - μ₁) ^ 2 ≤ 1 := by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    change H.metric.inner (u (φ s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => u (φ r)) s (timeVector s))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => u (φ r)) s (timeVector s)) ≤ _
    rw [h]
    change H.metric.inner _ ((μ₂ - μ₁) • _) ((μ₂ - μ₁) • _) ≤ _
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hn := metric_inner_self_nonneg H.metric (u (φ s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s)))
    calc (μ₂ - μ₁) * ((μ₂ - μ₁) * H.metric.inner (u (φ s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s))))
        = (μ₂ - μ₁) ^ 2 * H.metric.inner (u (φ s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s))) := by ring
      _ ≤ 1 * H.metric.inner (u (φ s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) u (φ s) (timeVector (φ s))) := mul_le_mul_of_nonneg_right hc hn
      _ ≤ η ^ 2 := by rw [one_mul]; exact h1

theorem E_mem_ball (H : FiniteVolumeHyperbolicModel.{u}) (E : ℝ × H.Carrier → H.Carrier) {ρ' : ℝ}
    (hbij : ∀ μ, Function.Bijective (fun p => E (μ, p)))
    (hsupp : ∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint ρ' → E (μ, p) = p) (μ : ℝ) {p : H.Carrier}
    (hp : p ∈ riemannianBallOf H.metric H.basepoint ρ') :
    E (μ, p) ∈ riemannianBallOf H.metric H.basepoint ρ' := by
  by_contra hy
  have h1 : E (μ, E (μ, p)) = E (μ, p) := hsupp μ _ hy
  have h2 : E (μ, p) = p := (hbij μ).1 h1
  exact hy (by rw [h2]; exact hp)

theorem eseg_path_ball (H : FiniteVolumeHyperbolicModel.{u}) (E : ℝ × H.Carrier → H.Carrier)
    (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ E) {ρ' : ℝ}
    (hbij : ∀ μ, Function.Bijective (fun p => E (μ, p)))
    (hsupp : ∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint ρ' → E (μ, p) = p) {p : H.Carrier}
    (hp : p ∈ riemannianBallOf H.metric H.basepoint ρ') {η : ℝ}
    (hspd : ∀ μ ∈ Icc (0 : ℝ) 1,
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E (r, p)) μ
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
      H.metric.inner (E (μ, p)) v v ≤ η ^ 2)
    {μ₁ μ₂ : ℝ} (h₁ : μ₁ ∈ Icc (0 : ℝ) 1) (h₂ : μ₂ ∈ Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → H.Carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc 0 1) ∧ γ 0 = E (μ₁, p) ∧ γ 1 = E (μ₂, p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ riemannianBallOf H.metric H.basepoint ρ') ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, H.metric.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1) ≤ η ^ 2 := by
  obtain ⟨γ, hγ, h0, h1, hform, hspeed⟩ := eseg_path H E hE p hspd h₁ h₂
  exact ⟨γ, hγ, h0, h1, fun s hs => (hform s hs) ▸ E_mem_ball H E hbij hsupp _ hp, hspeed⟩

end DifferentialGeometry.RicciFlow.LongTime
