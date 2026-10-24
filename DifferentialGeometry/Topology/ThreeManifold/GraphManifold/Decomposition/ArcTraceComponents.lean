import DifferentialGeometry.Topology.Manifold.OneManifold.IntervalOrCircle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcTraceManifold
import DifferentialGeometry.Topology.Manifold.OneManifold.EmbeddedComponents
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold.OneManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{u}} (R : CircleRegion W) (i : Fin R.definingCount)

def CircleRegion.traceComponentVal (x : R.traceSet i) :
    componentOpens x → R.Base :=
  fun y => y.1.1

theorem CircleRegion.trace_component_val_isSmoothEmbedding (x : R.traceSet i) :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (R.traceComponentVal i x) :=
  (R.trace_val_isSmoothEmbedding i).comp_of_smoothBoundary
    (IsSmoothEmbedding.of_opens (componentOpens x))

theorem CircleRegion.range_traceComponentVal (x : R.traceSet i) :
    range (R.traceComponentVal i x) = Subtype.val '' connectedComponent x := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

theorem icc_isBoundaryPoint_iff_GARC {t : Icc (0 : ℝ) 1} :
    (𝓡∂ 1).IsBoundaryPoint t ↔ (t = iccEnd false ∨ t = iccEnd true) := by
  have h := congrArg (t ∈ ·) (boundary_Icc (x := (0 : ℝ)) (y := 1))
  simp only [eq_iff_iff] at h
  change (𝓡∂ 1).IsBoundaryPoint t ↔ _ at h
  rw [h]
  have h0 : (⊥ : Icc (0 : ℝ) 1) = iccEnd false := rfl
  have h1 : (⊤ : Icc (0 : ℝ) 1) = iccEnd true := rfl
  simp [h0, h1]

theorem CircleRegion.traceBd_arc_iff_GARC (x : R.traceSet i)
    (e : componentOpens x ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1) {t : Icc (0 : ℝ) 1} :
    R.traceBd i (R.traceComponentVal i x (e.symm t)) ↔
      (t = iccEnd false ∨ t = iccEnd true) := by
  rw [← icc_isBoundaryPoint_iff_GARC]
  change R.traceBd i (e.symm t).1.1 ↔ _
  rw [← GraphManifold.CircleRegion.trace_isBoundaryPoint_iff,
    ← ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  have hb := congrArg (t ∈ ·) (e.symm.preimage_boundary (by simp))
  simp only [eq_iff_iff] at hb
  exact hb

theorem CircleRegion.not_traceBd_loop (x : R.traceSet i)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ componentOpens x) (z : Circle) :
    ¬ R.traceBd i (R.traceComponentVal i x (e z)) := by
  change ¬ R.traceBd i (e z).1.1
  rw [← GraphManifold.CircleRegion.trace_isBoundaryPoint_iff,
    ← ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  intro hz
  have hb := congrArg (z ∈ ·) (e.preimage_boundary (by simp))
  simp only [eq_iff_iff] at hb
  have hz' : z ∈ (𝓡 1).boundary Circle := hb.mp hz
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz'
  exact hz'

theorem CircleRegion.arc_isSmoothEmbedding (x : R.traceSet i)
    (e : componentOpens x ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1) :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (R.traceComponentVal i x ∘ e.symm) :=
  (R.trace_component_val_isSmoothEmbedding i x).comp_diffeomorph e.symm

theorem CircleRegion.loop_isSmoothEmbedding (x : R.traceSet i)
    (e : Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ componentOpens x) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (R.traceComponentVal i x ∘ e) := by
  have hg := R.trace_component_val_isSmoothEmbedding i x
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
    (hg.contMDiff.comp e.contMDiff) fun z => ?_, hg.isEmbedding.comp e.toHomeomorph.isEmbedding⟩
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡 2) (R.traceComponentVal i x) (e z) :=
    (hg.contMDiff (e z)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt (𝓡 1) (𝓡∂ 1) e z :=
    (e.contMDiff z).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hgd hed]
  refine (hg.isImmersion.mfderiv_injective (by simp) (e z)).comp ?_
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) z).injective

theorem CircleRegion.disjoint_component_image {x y : R.traceSet i}
    (h : (ConnectedComponents.mk x : ConnectedComponents (R.traceSet i)) ≠
      ConnectedComponents.mk y) :
    Disjoint (Subtype.val '' connectedComponent x) (Subtype.val '' connectedComponent y) := by
  rw [disjoint_image_iff Subtype.val_injective]
  refine connectedComponent_disjoint fun hc => h ?_
  exact ConnectedComponents.coe_eq_coe.mpr hc

theorem CircleRegion.exists_trace_arcs_loops :
    ∃ (na nl : ℕ) (arc : Fin na → Icc (0 : ℝ) 1 → R.Base) (loop : Fin nl → Circle → R.Base),
      (∀ a, IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (arc a)) ∧
      (∀ a, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (loop a)) ∧
      (Pairwise fun a a' => Disjoint (range (arc a)) (range (arc a'))) ∧
      (Pairwise fun a a' => Disjoint (range (loop a)) (range (loop a'))) ∧
      (∀ a a', Disjoint (range (arc a)) (range (loop a'))) ∧
      (⋃ a, range (arc a)) ∪ (⋃ a, range (loop a)) = R.traceSet i ∧
      (∀ a t, R.traceBd i (arc a t) ↔ (t = iccEnd false ∨ t = iccEnd true)) ∧
      ∀ a z, ¬ R.traceBd i (loop a z) := by
  classical
  obtain ⟨na, nl, _, arc, loop, _, harcEmb, harcRange, hloopEmb, hloopRange,
    hdisjA, hdisjL, hdisjAL, hcover, harcBd, hloopBd, _⟩ :=
    DifferentialGeometry.Topology.Manifold.OneManifold.exists_arcs_loops_of_compact_oneManifold
      (X := R.traceSet i)
  let a : Fin na → Icc (0 : ℝ) 1 → R.Base := fun k t => (arc k t : R.Base)
  let c : Fin nl → Circle → R.Base := fun k z => (loop k z : R.Base)
  have haEmb : ∀ k, IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (a k) := fun k =>
    IsSmoothEmbedding.comp_of_smoothBoundary (R.trace_val_isSmoothEmbedding (i := i))
      (harcEmb k)
  have hcEmb : ∀ k, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c k) := fun k =>
    IsSmoothEmbedding.comp (I := 𝓡 1) (J := 𝓡∂ 1) (J' := 𝓡 2) (n := ∞)
      (R.trace_val_isSmoothEmbedding (i := i)) (hloopEmb k) (by simp)
  have hdisjA' : Pairwise fun k k' => Disjoint (range (a k)) (range (a k')) := by
    intro k k' h
    rw [show range (a k) = Subtype.val '' range (arc k) from Set.range_comp _ _,
      show range (a k') = Subtype.val '' range (arc k') from Set.range_comp _ _]
    exact (disjoint_image_iff Subtype.val_injective).mpr (hdisjA h)
  have hdisjL' : Pairwise fun k k' => Disjoint (range (c k)) (range (c k')) := by
    intro k k' h
    rw [show range (c k) = Subtype.val '' range (loop k) from Set.range_comp _ _,
      show range (c k') = Subtype.val '' range (loop k') from Set.range_comp _ _]
    exact (disjoint_image_iff Subtype.val_injective).mpr (hdisjL h)
  have hdisjAL' : ∀ k k', Disjoint (range (a k)) (range (c k')) := by
    intro k k'
    rw [show range (a k) = Subtype.val '' range (arc k) from Set.range_comp _ _,
      show range (c k') = Subtype.val '' range (loop k') from Set.range_comp _ _]
    exact (disjoint_image_iff Subtype.val_injective).mpr (hdisjAL k k')
  have hcover' : (⋃ k, range (a k)) ∪ (⋃ k, range (c k)) = R.traceSet i := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨k, t, rfl⟩ := mem_iUnion.mp hx
        exact (arc k t).2
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.mp hx
        exact (loop k z).2
    · intro hx
      have hx' : (⟨x, hx⟩ : R.traceSet i) ∈
          (⋃ k, range (arc k)) ∪ (⋃ k, range (loop k)) := by
        rw [hcover]
        trivial
      rcases hx' with hx' | hx'
      · left
        obtain ⟨k, t, ht⟩ := mem_iUnion.mp hx'
        exact mem_iUnion.mpr ⟨k, ⟨t, congrArg Subtype.val ht⟩⟩
      · right
        obtain ⟨k, z, hz⟩ := mem_iUnion.mp hx'
        exact mem_iUnion.mpr ⟨k, ⟨z, congrArg Subtype.val hz⟩⟩
  have harcBd' : ∀ k t, R.traceBd i (a k t) ↔
      (t = iccEnd false ∨ t = iccEnd true) := by
    intro k t
    change R.traceBd i ((arc k t : R.traceSet i) : R.Base) ↔ _
    rw [← GraphManifold.CircleRegion.trace_isBoundaryPoint_iff (x := arc k t)]
    have hb := harcBd k t
    constructor
    · intro h
      rcases hb.mp h with hbot | htop
      · exact Or.inl (hbot.trans (by apply Subtype.ext; simp [iccEnd]))
      · exact Or.inr (htop.trans (by apply Subtype.ext; simp [iccEnd]))
    · rintro (h | h)
      · exact hb.mpr (Or.inl (h.trans (by apply Subtype.ext; simp [iccEnd])))
      · exact hb.mpr (Or.inr (h.trans (by apply Subtype.ext; simp [iccEnd])))
  have hloopBd' : ∀ k z, ¬ R.traceBd i (c k z) := by
    intro k z h
    exact hloopBd k z ((GraphManifold.CircleRegion.trace_isBoundaryPoint_iff (x := loop k z)).mpr h)
  exact ⟨na, nl, a, c, haEmb, hcEmb, hdisjA', hdisjL', hdisjAL', hcover', harcBd', hloopBd'⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
