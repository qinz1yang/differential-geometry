import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import DifferentialGeometry.Topology.Manifold.FiniteOrderFlow.RegularSublevelIsotopy
import DifferentialGeometry.Topology.Manifold.Isotopy.FibreStability

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem exists_isotopy_fibre_ENat {n : ℕ∞} (hn : 1 ≤ n) {m : WithTop ℕ∞}
    (hmn : (n : WithTop ℕ∞) + 1 ≤ m)
    {F : ℝ × M → E'} (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') m F (Icc 0 1 ×ˢ univ))
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    {X Xb : Set E'} (hX : X = {y | φ y = 0 ∧ 0 ≤ β y}) (hXb : Xb = {y | φ y = 0 ∧ β y = 0})
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (t, y))) x))
    (htransb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ Xb →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (t, y)), β (F (t, y)))) x))
    {Q : Set M} (hQ : IsCompact Q) (hencl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X → x ∈ Q)
    {N : Set M} (hN : IsOpen N) (hNsub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X → x ∈ N) :
    ∃ (K : Set M) (Φ : ℝ → M ≃ₘ^n⟮I, I⟯ M),
      IsCompact K ∧ K ⊆ N ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => Φ q.1 q.2) ∧
      Φ 0 = Diffeomorph.refl I M n ∧
      (∀ t x, x ∉ K → Φ t x = x) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ X} = {x | F (Real.smoothTransition t, x) ∈ X}) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ Xb} = {x | F (Real.smoothTransition t, x) ∈ Xb}) ∧
      Φ 1 '' {x | F (0, x) ∈ X} = {x | F (1, x) ∈ X} ∧
      Φ 1 '' {x | F (0, x) ∈ Xb} = {x | F (1, x) ∈ Xb} := by
  exact DifferentialGeometry.Topology.Manifold.exists_isotopy_fibre_of_transverse
    hn hmn hF hφ hβ hX hXb htrans htransb hQ hencl hN hNsub

theorem exists_isotopy_fibre {r : ℕ} (hr : 2 ≤ r)
    {F : ℝ × M → E'} (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') r F (Icc 0 1 ×ˢ univ))
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    {X Xb : Set E'} (hX : X = {y | φ y = 0 ∧ 0 ≤ β y}) (hXb : Xb = {y | φ y = 0 ∧ β y = 0})
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (t, y))) x))
    (htransb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ Xb →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (t, y)), β (F (t, y)))) x))
    {Q : Set M} (hQ : IsCompact Q) (hencl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X → x ∈ Q)
    {N : Set M} (hN : IsOpen N) (hNsub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X → x ∈ N) :
    ∃ (K : Set M) (Φ : ℝ → M ≃ₘ^((r - 1 : ℕ) : WithTop ℕ∞)⟮I, I⟯ M),
      IsCompact K ∧ K ⊆ N ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ((r - 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × M => Φ q.1 q.2) ∧
      Φ 0 = Diffeomorph.refl I M ((r - 1 : ℕ) : WithTop ℕ∞) ∧
      (∀ t x, x ∉ K → Φ t x = x) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ X} = {x | F (Real.smoothTransition t, x) ∈ X}) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ Xb} = {x | F (Real.smoothTransition t, x) ∈ Xb}) ∧
      Φ 1 '' {x | F (0, x) ∈ X} = {x | F (1, x) ∈ X} ∧
      Φ 1 '' {x | F (0, x) ∈ Xb} = {x | F (1, x) ∈ Xb} := by
  have hcast : (((r - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 = (r : WithTop ℕ∞) := by
    have h : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    exact_mod_cast congrArg (fun k : ℕ => (k : WithTop ℕ∞)) h
  exact exists_isotopy_fibre_ENat (n := ((r - 1 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega : 1 ≤ r - 1))
    hcast.le hF hφ hβ hX hXb htrans htransb hQ hencl hN hNsub

theorem exists_smooth_isotopy_fibre
    {F : ℝ × M → E'} (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') ∞ F (Icc 0 1 ×ˢ univ))
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    {X Xb : Set E'} (hX : X = {y | φ y = 0 ∧ 0 ≤ β y}) (hXb : Xb = {y | φ y = 0 ∧ β y = 0})
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (t, y))) x))
    (htransb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ Xb →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (t, y)), β (F (t, y)))) x))
    {Q : Set M} (hQ : IsCompact Q) (hencl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) ∈ X → x ∈ Q) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∃ K : Set M, IsCompact K ∧ ∀ t x, x ∉ K → Φ t x = x) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ X} = {x | F (Real.smoothTransition t, x) ∈ X}) ∧
      (∀ t, Φ t '' {x | F (0, x) ∈ Xb} = {x | F (Real.smoothTransition t, x) ∈ Xb}) ∧
      Φ 1 '' {x | F (0, x) ∈ X} = {x | F (1, x) ∈ X} ∧
      Φ 1 '' {x | F (0, x) ∈ Xb} = {x | F (1, x) ∈ Xb} := by
  obtain ⟨K, Φ, hK, -, hΦ, h0, hoff, himg, himgb, h1, h1b⟩ :=
    exists_isotopy_fibre_ENat (n := ⊤) le_top (by simp) hF hφ hβ hX hXb htrans htransb hQ hencl
      isOpen_univ (fun _ _ _ _ => mem_univ _)
  exact ⟨Φ, hΦ, h0, ⟨K, hK, hoff⟩, himg, himgb, h1, h1b⟩

end DifferentialGeometry.Analysis.ODE
