module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelSlice
public import DifferentialGeometry.Topology.Embedding.Lift

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold.RegularLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {d : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (d + 1)) P]

theorem nonempty_diffeomorph_regular_sublevel_of_lift
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    {Ψ : M → G} (hΨ : ContMDiff I 𝓘(ℝ, G) ∞ Ψ) {B : M → ℝ} (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hreg : ∀ x, Ψ x = 0 → 0 ≤ B x → Surjective (mfderiv I 𝓘(ℝ, G) Ψ x))
    (hregb : ∀ x, Ψ x = 0 → B x = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (Ψ y, B y)) x))
    {b : P → Z} (hb : IsSmoothEmbedding (𝓡∂ (d + 1)) J ∞ b)
    {π : M → Z} (hπ : ContMDiff I J ∞ π) {σ : P → M} (hσ : ContMDiff (𝓡∂ (d + 1)) I ∞ σ)
    (hσS : ∀ c, Ψ (σ c) = 0 ∧ 0 ≤ B (σ c)) (hπσ : ∀ c, π (σ c) = b c)
    (hSσ : ∀ x, Ψ x = 0 → 0 ≤ B x → ∃ c, σ c = x) :
    letI := regularSublevelChartedSpace hdim hΨ hB hreg hregb
    Nonempty (P ≃ₘ⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ {x : M // Ψ x = 0 ∧ 0 ≤ B x}) := by
  let _ := regularSublevelChartedSpace hdim hΨ hB hreg hregb
  let φ : P → {x : M // Ψ x = 0 ∧ 0 ≤ B x} := fun c => ⟨σ c, hσS c⟩
  have hφ : ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) ∞ φ :=
    (regularSublevel_contMDiff_iff hdim hΨ hB hreg hregb).mpr hσ
  let g : {x : M // Ψ x = 0 ∧ 0 ≤ B x} → Z := fun y => π y
  have hg : ContMDiff (𝓡∂ (d + 1)) J ∞ g :=
    hπ.comp (regularSublevel_contMDiff_val hdim hΨ hB hreg hregb)
  have hgb : range g ⊆ range b := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨c, hc⟩ := hSσ y y.2.1 y.2.2
    exact ⟨c, by rw [← hπσ, hc]⟩
  have hbψ : ∀ y, b (hb.lift g hgb y) = π y := hb.comp_lift hgb
  have hleft : ∀ c, hb.lift g hgb (φ c) = c := fun c =>
    hb.isEmbedding.injective (by rw [hbψ]; exact hπσ c)
  have hright : ∀ y, φ (hb.lift g hgb y) = y := by
    intro y
    obtain ⟨c, hc⟩ := hSσ y y.2.1 y.2.2
    have hy : hb.lift g hgb y = c :=
      hb.isEmbedding.injective (by rw [hbψ, ← hπσ, hc])
    apply Subtype.ext
    change σ (hb.lift g hgb y) = (y : M)
    rw [hy, hc]
  exact ⟨{ toFun := φ
           invFun := hb.lift g hgb
           left_inv := hleft
           right_inv := hright
           contMDiff_toFun := hφ
           contMDiff_invFun := hb.contMDiff_lift hg hgb }⟩

end DifferentialGeometry.Manifold.RegularLevel
