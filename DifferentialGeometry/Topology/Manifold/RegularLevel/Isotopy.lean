module

public import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.BufferedFibreStability

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.RegularLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem exists_isotopy_image_regularSublevel_Icc {r : ℕ} (hr : 2 ≤ r)
    {Y : Type*} (j : M → Y) {f : Y → E'} {F : ℝ × M → E'}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') r F (Icc 0 1 ×ˢ univ))
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hF1 : ∀ x, F (1, x) = f (j x))
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → 0 ≤ β (F (t, x)) →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (t, y))) x))
    (htransb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → β (F (t, x)) = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (t, y)), β (F (t, y)))) x))
    {Q : Set M} (hQ : IsCompact Q)
    (hencl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → 0 ≤ β (F (t, x)) → x ∈ Q)
    {N : Set M} (hN : IsOpen N)
    (hNsub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → 0 ≤ β (F (t, x)) → x ∈ N)
    (henc : ∀ y, φ (f y) = 0 → 0 ≤ β (f y) → y ∈ range j) :
    ∃ (K : Set M) (Φ : M ≃ₘ^((r - 1 : ℕ) : WithTop ℕ∞)⟮I, I⟯ M), IsCompact K ∧ K ⊆ N ∧
      (∀ x ∉ K, Φ x = x) ∧
      (fun x => j (Φ x)) '' {x | φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))} =
        {y | φ (f y) = 0 ∧ 0 ≤ β (f y)} ∧
      (fun x => j (Φ x)) '' {x | φ (F (0, x)) = 0 ∧ β (F (0, x)) = 0} =
        {y | φ (f y) = 0 ∧ β (f y) = 0} := by
  obtain ⟨K, Φ, hK, hKN, -, -, hid, -, -, himg, hbimg⟩ :=
    DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.exists_isotopy_fibre hr hF hφ hβ
      (X := {y | φ y = 0 ∧ 0 ≤ β y}) (Xb := {y | φ y = 0 ∧ β y = 0}) rfl rfl
      (fun t ht x hx => htrans t ht x hx.1 hx.2) (fun t ht x hx => htransb t ht x hx.1 hx.2) hQ
      (fun t ht x hx => hencl t ht x hx.1 hx.2) hN (fun t ht x hx => hNsub t ht x hx.1 hx.2)
  refine ⟨K, Φ 1, hK, hKN, fun x hx => hid 1 x hx, ?_, ?_⟩
  · rw [← image_image j (Φ 1)]
    change j '' (Φ 1 '' {x | F (0, x) ∈ {y | φ y = 0 ∧ 0 ≤ β y}}) = _
    rw [himg]
    have hpre : {x | F (1, x) ∈ {y | φ y = 0 ∧ 0 ≤ β y}} =
        j ⁻¹' {y | φ (f y) = 0 ∧ 0 ≤ β (f y)} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, hF1]
    rw [hpre, image_preimage_eq_inter_range, inter_eq_left]
    exact fun y hy => henc y hy.1 hy.2
  · rw [← image_image j (Φ 1)]
    change j '' (Φ 1 '' {x | F (0, x) ∈ {y | φ y = 0 ∧ β y = 0}}) = _
    rw [hbimg]
    have hpre : {x | F (1, x) ∈ {y | φ y = 0 ∧ β y = 0}} =
        j ⁻¹' {y | φ (f y) = 0 ∧ β (f y) = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, hF1]
    rw [hpre, image_preimage_eq_inter_range, inter_eq_left]
    exact fun y hy => henc y hy.1 hy.2.ge

end DifferentialGeometry.Topology.Manifold.RegularLevel
