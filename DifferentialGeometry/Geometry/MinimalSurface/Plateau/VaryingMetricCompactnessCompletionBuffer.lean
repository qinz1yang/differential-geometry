module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomain
public import Mathlib.Order.CompletePartialOrder

public section

set_option autoImplicit false

open Set Filter Bundle Manifold TopologicalSpace DifferentialGeometry.Geometry.Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_completion_buffer [T3Space M] [SecondCountableTopology M]
    (hdim : Module.finrank ℝ E = 3) (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {B C : Set M} (hC : IsCompact C) (hCB : C ⊆ interior B) :
    ∃ (W : Opens M) (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) (O : Set M),
      IsOpen O ∧ C ⊆ O ∧ O ⊆ (W : Set M) ∧ closure (W : Set M) ⊆ interior B ∧
      IsCompact (closure (W : Set M)) ∧ HomogeneouslyRegularMetric Ghat ∧
      (∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x),
        (G.restrictOpen W).inner x v v ≤ Ghat.inner x v v) ∧
      ∀ x : W, (x : M) ∈ O → ∀ᶠ y in 𝓝 x, Ghat.inner y = (G.restrictOpen W).inner y := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨V, hVo, hCV, hVB, hVc⟩ :=
    exists_open_between_and_isCompact_closure hC isOpen_interior hCB
  obtain ⟨O, hOo, hCO, hOV, _⟩ := exists_open_between_and_isCompact_closure hC hVo hCV
  have hdisj : Disjoint Vᶜ (closure O) :=
    disjoint_compl_left_iff_subset.mpr hOV
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) hVo.isClosed_compl isClosed_closure hdisj
  set δ : M → ℝ := fun x => f x with hδdef
  have hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := f.contMDiff
  let W : Opens M := ⟨{x | 0 < δ x}, isOpen_lt continuous_const hδ.continuous⟩
  have hW : ∀ x : M, x ∈ W ↔ 0 < δ x := fun x => Iff.rfl
  have hWV : (W : Set M) ⊆ V := by
    intro x hx
    by_contra hxV
    have h0 : δ x = 0 := hf0 hxV
    have hpos : 0 < δ x := hx
    linarith
  have hO1 : ∀ x ∈ O, δ x = 1 := fun x hx => hf1 (subset_closure hx)
  have hOW : O ⊆ (W : Set M) := by
    intro x hx
    change 0 < δ x
    rw [hO1 x hx]
    exact one_pos
  have hWcl : closure (W : Set M) ⊆ closure V := closure_mono hWV
  refine ⟨W, canonicalPositiveDomainMetric G hδ W hW, O, hOo, hCO, hOW, hWcl.trans hVB,
    hVc.of_isClosed_subset isClosed_closure hWcl, ?_, ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Metric.Conformal.homogeneouslyRegularMetric_positive_domain
      G hδ W hW (hVc.of_isClosed_subset isClosed_closure hWcl) _
      (canonicalPositiveDomainMetric_inner G hδ W hW) hdim
  · intro x v
    rw [canonicalPositiveDomainMetric_inner]
    have hpos : 0 < δ (x : M) := x.property
    have hle : δ (x : M) ≤ 1 := (hf01 x).2
    have hinv : 1 ≤ (δ (x : M))⁻¹ := one_le_inv₀ hpos |>.mpr hle
    have hsq : 1 ≤ (δ (x : M))⁻¹ ^ 2 := one_le_pow₀ hinv
    have hnn : 0 ≤ (G.restrictOpen W).inner x v v := metric_inner_self_nonneg _ _ _
    nlinarith
  · intro x hx
    exact canonicalPositiveDomainMetric_inner_eventuallyEq G hδ W hW ⟨O, hOo⟩ hO1 x hx

end DifferentialGeometry.Geometry
