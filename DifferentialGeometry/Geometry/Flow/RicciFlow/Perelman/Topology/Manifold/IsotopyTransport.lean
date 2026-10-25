import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

set_option autoImplicit false

noncomputable section

open Set

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem exists_partialDiffeomorph_inverse_of_openEmbedding
    {E H D M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace D] [ChartedSpace H D]
    [TopologicalSpace M] [ChartedSpace H M]
    (e : D → M) (he : Topology.IsOpenEmbedding e)
    (hld : IsLocalDiffeomorph I I ∞ e) (hD : Nonempty D) :
    ∃ ψ : PartialDiffeomorph I I M D ∞,
      ψ.source = range e ∧ ψ.target = (univ : Set D) ∧ ∀ x, ψ (e x) = x := by
  obtain ⟨Φ, hΦs, hΦt, hΦf⟩ :=
    IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (f := e) (U := (univ : Set D)) (fun x => hld x) isOpen_univ
      ⟨Classical.choice hD, mem_univ _⟩ (fun x _ y _ h => he.injective h)
  refine ⟨Φ.symm, ?_, ?_, ?_⟩
  · change Φ.toPartialEquiv.target = range e
    rw [hΦt]
    simp [Set.range]
  · change Φ.toPartialEquiv.source = (univ : Set D)
    exact hΦs
  · intro x
    have hxsrc : x ∈ Φ.source := by
      rw [hΦs]
      exact mem_univ x
    have hxval : Φ x = e x := by
      rw [← hΦf]
    rw [← hxval]
    exact Φ.left_inv' hxsrc

theorem contMDiffOn_transport_of_ambient_isotopy
    {E H D M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace D] [ChartedSpace H D]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H N]
    (e_s : D → M) (e_t : D → N) (he_s : Topology.IsOpenEmbedding e_s)
    (hld_s : IsLocalDiffeomorph I I ∞ e_s) (hld_t : IsLocalDiffeomorph I I ∞ e_t)
    (Phi : ℝ → ℝ → D → D)
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun q : (ℝ × ℝ) × D => Phi q.1.1 q.1.2 q.2))
    (w₀ : N) (s t : ℝ) :
    ContMDiffOn I I ∞
      (Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀)) (range e_s) := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨ψ, hψs, -, hψ⟩ :=
      exists_partialDiffeomorph_inverse_of_openEmbedding e_s he_s hld_s hD
    have hslice : ContMDiff I I ∞ (Phi s t) :=
      hsm.comp (f := fun y : D => ((s, t), y))
        (contMDiff_const.prodMk contMDiff_id)
    have hcomp : ContMDiffOn I I ∞ (fun p => e_t (Phi s t (ψ p))) ψ.source :=
      hld_t.contMDiff.comp_contMDiffOn
        (hslice.comp_contMDiffOn ψ.contMDiffOn_toFun)
    rw [hψs] at hcomp
    refine hcomp.congr ?_
    rintro p ⟨w, rfl⟩
    change Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) (e_s w) =
      e_t (Phi s t (ψ (e_s w)))
    rw [he_s.injective.extend_apply, hψ]
  · have hrange : range e_s = (∅ : Set M) := by
      ext p
      simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact (hD ⟨x⟩).elim
    rw [hrange]
    exact contMDiffOn_empty

theorem injOn_image_transport_of_ambient_isotopy
    {D M N : Type*} [TopologicalSpace D] [TopologicalSpace M] [TopologicalSpace N]
    (e_s : D → M) (e_t : D → N) (he_s : Topology.IsOpenEmbedding e_s)
    (he_t : Topology.IsOpenEmbedding e_t)
    (Phi : ℝ → ℝ → D → D) (C : Set D)
    (hself : ∀ s y, Phi s s y = y)
    (hcoc : ∀ s t u y, Phi t u (Phi s t y) = Phi s u y)
    (hsupp : ∀ s t y, y ∉ C → Phi s t y = y)
    (w₀ : N) (s t : ℝ) :
    InjOn (Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀)) (range e_s) ∧
      Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) '' range e_s =
        range e_t ∧
      (∀ w, Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) (e_s w) =
        e_t (Phi s t w)) ∧
      (∀ w, w ∉ C →
        Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) (e_s w) = e_t w) := by
  have happly : ∀ w,
      Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) (e_s w) =
        e_t (Phi s t w) := fun w => he_s.injective.extend_apply _ _ w
  have hinj : InjOn
      (Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀)) (range e_s) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [happly, happly] at h
    have hphi : Phi s t a = Phi s t b := he_t.injective h
    have hleft : ∀ y, Phi t s (Phi s t y) = y := fun y => by rw [hcoc, hself]
    have hab : a = b := by
      calc
        a = Phi t s (Phi s t a) := (hleft a).symm
        _ = Phi t s (Phi s t b) := congrArg (Phi t s) hphi
        _ = b := hleft b
    rw [hab]
  have himage :
      Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) '' range e_s =
        range e_t := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨w, rfl⟩ := hp
      exact ⟨Phi s t w, (happly w).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨e_s (Phi t s v), ⟨_, rfl⟩, ?_⟩
      rw [happly, hcoc, hself]
  have hoff : ∀ w, w ∉ C →
      Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) (e_s w) = e_t w := by
    intro w hw
    rw [happly, hsupp s t w hw]
  exact ⟨hinj, himage, happly, hoff⟩

theorem exists_transport_of_ambient_isotopy
    {E H D M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace D] [ChartedSpace H D]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H N]
    (e_s : D → M) (e_t : D → N) (he_s : Topology.IsOpenEmbedding e_s)
    (he_t : Topology.IsOpenEmbedding e_t)
    (hld_s : IsLocalDiffeomorph I I ∞ e_s) (hld_t : IsLocalDiffeomorph I I ∞ e_t)
    (Phi : ℝ → ℝ → D → D) (C : Set D)
    (hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun q : (ℝ × ℝ) × D => Phi q.1.1 q.1.2 q.2))
    (hself : ∀ s y, Phi s s y = y)
    (hcoc : ∀ s t u y, Phi t u (Phi s t y) = Phi s u y)
    (hsupp : ∀ s t y, y ∉ C → Phi s t y = y)
    (w₀ : N) (s t : ℝ) :
    ∃ P : M → N,
      P = Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀) ∧
      ContMDiffOn I I ∞ P (range e_s) ∧
      InjOn P (range e_s) ∧
      P '' range e_s = range e_t ∧
      (∀ w, P (e_s w) = e_t (Phi s t w)) ∧
      (∀ w, w ∉ C → P (e_s w) = e_t w) := by
  let P : M → N := Function.extend e_s (fun w => e_t (Phi s t w)) (fun _ => w₀)
  have hcont : ContMDiffOn I I ∞ P (range e_s) :=
    contMDiffOn_transport_of_ambient_isotopy e_s e_t he_s hld_s hld_t Phi hsm w₀ s t
  have halg := injOn_image_transport_of_ambient_isotopy (D := D) (M := M) (N := N)
    e_s e_t he_s he_t Phi C hself hcoc hsupp w₀ s t
  exact ⟨P, rfl, hcont, halg.1, halg.2.1, halg.2.2.1, halg.2.2.2⟩

end DifferentialGeometry.Topology.Manifold
