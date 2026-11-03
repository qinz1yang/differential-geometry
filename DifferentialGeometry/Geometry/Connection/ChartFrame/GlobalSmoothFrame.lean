module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.BumpFunction
public import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame

@[expose] public section

noncomputable section

open Bundle Manifold Set IsManifold Filter

open scoped Manifold Topology Bundle ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exists_contMDiff_section_eq_chartFrameNorm_on_nhds
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M} (hK : IsCompact K)
    (hKsub : K ⊆ (chartAt H α).source) :
    ∃ V₁ V₂ : Set M, IsOpen V₁ ∧ IsOpen V₂ ∧ K ⊆ V₁ ∧
      closure V₁ ⊆ V₂ ∧ closure V₂ ⊆ (chartAt H α).source ∧
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ Set.range ψ ⊆ Set.Icc 0 1 ∧
        (∀ x ∈ closure V₁, ψ x = 1) ∧ (∀ x, x ∉ V₂ → ψ x = 0) ∧
        ∀ i, ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
          (∀ x ∈ V₁, X.toFun x = chartFrameNorm (I := I) g α i x) ∧
          tsupport X.toFun ⊆ V₂ := by
  classical
  have hloc : LocallyCompactSpace M := by
    have : LocallyCompactSpace H := I.locallyCompactSpace
    exact ChartedSpace.locallyCompactSpace H M
  have hreg : RegularSpace M := by
    have : WeaklyLocallyCompactSpace M := inferInstance
    have : R1Space M := T2Space.r1Space
    infer_instance
  obtain ⟨V₁, hV₁_open, hKV₁, hclos_V₁_source, hclos_V₁_compact⟩ :=
    exists_open_between_and_isCompact_closure hK (chartAt H α).open_source hKsub
  obtain ⟨V₂, hV₂_open, hclos_V₁_V₂, hclos_V₂_source, _⟩ :=
    exists_open_between_and_isCompact_closure hclos_V₁_compact
      (chartAt H α).open_source hclos_V₁_source
  obtain ⟨W, hW_open, hclos_V₁_W, hclos_W_V₂, _⟩ :=
    exists_open_between_and_isCompact_closure hclos_V₁_compact hV₂_open hclos_V₁_V₂
  set s : Set M := Wᶜ
  set t : Set M := closure V₁
  have hs_closed : IsClosed s := isClosed_compl_iff.mpr hW_open
  have ht_closed : IsClosed t := isClosed_closure
  have hdisjoint : Disjoint s t :=
    Set.disjoint_left.mpr (fun x hx_s hx_t => hx_s (hclos_V₁_W hx_t))
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_s, hψ_t⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed (I := I) (M := M) (n := (⊤ : ℕ∞))
      hs_closed ht_closed hdisjoint
  have hψ_t' : ∀ x ∈ closure V₁, ψ x = 1 := fun x hx => (hψ_t x).mp hx
  have hψ_zero_W : ∀ x, x ∉ W → ψ x = 0 := by
    intro x hx
    exact (hψ_s x).mp hx
  have hψ_zero : ∀ x, x ∉ V₂ → ψ x = 0 := by
    intro x hxV₂
    apply hψ_zero_W
    intro hxW
    exact hxV₂ (hclos_W_V₂ (subset_closure hxW))
  have hψ_support : Function.support ψ ⊆ W := by
    intro x hx
    by_contra hxW
    exact hx (hψ_zero_W x hxW)
  have hψ_tsupport : tsupport ψ ⊆ V₂ :=
    (closure_mono hψ_support).trans hclos_W_V₂
  have hψ_tsupport_source : tsupport ψ ⊆ (chartAt H α).source :=
    hψ_tsupport.trans (subset_closure.trans hclos_V₂_source)
  have hψ_smoothOn : ContMDiffOn I 𝓘(ℝ) ∞ ψ (chartAt H α).source :=
    hψ_smooth.contMDiffOn
  refine ⟨V₁, V₂, hV₁_open, hV₂_open, hKV₁, hclos_V₁_V₂, hclos_V₂_source, ψ,
    hψ_smooth, hψ_range, hψ_t', hψ_zero, ?_⟩
  intro i
  have hs_smoothOn : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun x : M => chartFrameNorm (I := I) g α i x))
      (chartAt H α).source := by
    rw [show (chartAt H α).source = (trivializationAt E (TangentSpace I) α).baseSet from rfl]
    exact chartFrameNorm_contMDiffOn (I := I) g α i
  refine ⟨⟨fun x : M => ψ x • chartFrameNorm (I := I) g α i x, ?_⟩, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (𝕜 := ℝ) (n := ∞)
      (V := TangentSpace I) hψ_smoothOn (chartAt H α).open_source hψ_tsupport_source hs_smoothOn
  · intro x hx
    have hψx : ψ x = 1 := hψ_t' x (subset_closure hx)
    simp only [hψx, one_smul]
  · have hsupp_subset :
        tsupport (fun y : M => ψ y • chartFrameNorm (I := I) g α i y) ⊆ tsupport ψ := by
      refine closure_minimal ?_ (isClosed_tsupport ψ)
      intro y hy
      by_contra hψy
      have hψy0 : ψ y = 0 := by
        by_contra hne
        exact hψy (subset_tsupport ψ hne)
      exact hy (by
        change ψ y • chartFrameNorm (I := I) g α i y = 0
        rw [hψy0, zero_smul])
    exact fun x hx => hψ_tsupport (hsupp_subset hx)

end Connection
end Geometry
end DifferentialGeometry
