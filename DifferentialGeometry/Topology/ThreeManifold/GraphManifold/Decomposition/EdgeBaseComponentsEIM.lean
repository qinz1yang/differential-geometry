import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomainBCF
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseAdaptedChartEIM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseAtlasEIM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.Manifold.OneManifold.EmbeddedComponents
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold.OneManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section Embeddings

variable {Base : Type*} [TopologicalSpace Base] [T2Space Base]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base] [IsManifold (𝓡 1) ∞ Base] {C : Set Base}
  [ChartedSpace (EuclideanHalfSpace 1) C] [IsManifold (𝓡∂ 1) ∞ C]

omit [IsManifold (𝓡 1) ∞ Base] in
theorem isSmoothEmbedding_arc
    (hι : Manifold.IsImmersion (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base))
    (U : TopologicalSpace.Opens C) (φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ U) :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (fun t => (((φ t : U) : C) : Base)) := by
  have h1 : Manifold.IsImmersion (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) :=
    Manifold.IsImmersion.of_opens U
  have h2 := Manifold.IsImmersion.comp_of_smoothBoundary h1 hι
  have h3 := Manifold.IsImmersion.precomp_diffeomorph h2 φ
  have hcont : Continuous (fun t => (((φ t : U) : C) : Base)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp φ.continuous)
  have hinj : Injective (fun t => (((φ t : U) : C) : Base)) := fun s t h =>
    φ.injective (Subtype.ext (Subtype.ext h))
  exact ⟨h3, (hcont.isClosedEmbedding hinj).isEmbedding⟩

theorem isSmoothEmbedding_loop
    (hι : Manifold.IsImmersion (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base))
    (U : TopologicalSpace.Opens C) (ψ : Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (fun z => (((ψ z : U) : C) : Base)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : Manifold.IsImmersion (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) :=
    Manifold.IsImmersion.of_opens U
  have hιs : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base) := hι.contMDiff
  have hvs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) := contMDiff_subtype_val
  have hcomp : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z => (((ψ z : U) : C) : Base)) :=
    hιs.comp (hvs.comp ψ.contMDiff)
  have hinj : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 1) (fun z => (((ψ z : U) : C) : Base)) z) := by
    intro z
    have hψd : MDifferentiableAt (𝓡 1) (𝓡∂ 1) ψ z := (ψ.contMDiff z).mdifferentiableAt hn
    have hvd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → C) (ψ z) :=
      (hvs (ψ z)).mdifferentiableAt hn
    have hιd : MDifferentiableAt (𝓡∂ 1) (𝓡 1) (Subtype.val : C → Base) ((ψ z : U) : C) :=
      (hιs _).mdifferentiableAt hn
    have hc : mfderiv (𝓡 1) (𝓡 1) (fun z => (((ψ z : U) : C) : Base)) z =
        (mfderiv (𝓡∂ 1) (𝓡 1) (Subtype.val : C → Base) ((ψ z : U) : C)).comp
          ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → C) (ψ z)).comp
            (mfderiv (𝓡 1) (𝓡∂ 1) ψ z)) := by
      have := mfderiv_comp z hιd (hvd.comp z hψd)
      rw [mfderiv_comp z hvd hψd] at this
      exact this
    have hinv : Injective (mfderiv (𝓡 1) (𝓡∂ 1) ψ z) := by
      obtain ⟨e, he⟩ := ψ.isInvertible_mfderiv (x := z) (by simp)
      rw [← he]
      exact e.injective
    rw [hc]
    exact (hι.mfderiv_injective hn _).comp ((h1.mfderiv_injective hn _).comp hinv)
  have himm := DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv hn hcomp hinj
  have hcont : Continuous (fun z => (((ψ z : U) : C) : Base)) := hcomp.continuous
  have hinj' : Injective (fun z => (((ψ z : U) : C) : Base)) := fun s t h =>
    ψ.injective (Subtype.ext (Subtype.ext h))
  exact ⟨himm, (hcont.isClosedEmbedding hinj').isEmbedding⟩

end Embeddings

section Components

theorem iccEnd_false_eq_bot : iccEnd false = (⊥ : Icc (0 : ℝ) 1) := by
  ext
  simp [iccEnd]

theorem iccEnd_true_eq_top : iccEnd true = (⊤ : Icc (0 : ℝ) 1) := by
  ext
  simp [iccEnd]

theorem iccEnd_injective : Injective iccEnd := by
  intro b b' h
  have h' := congrArg Subtype.val h
  cases b <;> cases b' <;> simp [iccEnd] at h' ⊢

variable {Base : Type*} [TopologicalSpace Base] [T2Space Base]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base] [IsManifold (𝓡 1) ∞ Base] {C : Set Base}
  [ChartedSpace (EuclideanHalfSpace 1) C] [IsManifold (𝓡∂ 1) ∞ C] [CompactSpace C]

omit [IsManifold (𝓡 1) ∞ Base] in
theorem exists_components_generic
    (hι : Manifold.IsImmersion (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base))
    (hbd : ∀ y : C, (𝓡∂ 1).IsBoundaryPoint y ↔ (y : Base) ∈ frontier C) :
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ Component C) (a : Fin m → Icc (0 : ℝ) 1 → Base)
      (c : Fin l → Circle → Base) (ε : (Fin m × Bool) ≃ {x : Base // x ∈ frontier C}),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j)) ∧
      (∀ j, range (c j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (iccEnd b) := by
  classical
  have hCclosed : IsClosed C := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  obtain ⟨m, l, e0, arc, loop, ε0, harcEmb, harcRange, hloopEmb, hloopRange,
    -, -, -, -, -, -, hε0⟩ :=
    DifferentialGeometry.Topology.Manifold.OneManifold.exists_arcs_loops_of_compact_oneManifold
      (X := C)
  have hιemb : Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base) :=
    ⟨hι, Topology.IsEmbedding.subtypeVal⟩
  let a : Fin m → Icc (0 : ℝ) 1 → Base := fun i t => (arc i t : Base)
  let c : Fin l → Circle → Base := fun j z => (loop j z : Base)
  have haEmb : ∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i) := fun i =>
    Manifold.IsSmoothEmbedding.comp_of_smoothBoundary hιemb (harcEmb i)
  have hcEmb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j) := fun j =>
    Manifold.IsSmoothEmbedding.comp (I := 𝓡 1) (J := 𝓡∂ 1) (J' := 𝓡 1) (n := ∞)
      hιemb (hloopEmb j) (by simp)
  let toAC : ConnectedComponents C → Component C := fun κ =>
    ⟨Subtype.val '' connectedComponent
        (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ),
      DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ,
      (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ).2, by
        rw [connectedComponentIn_eq_image
          (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ).2]⟩
  have hbij : Function.Bijective toAC := by
    constructor
    · intro κ κ' h
      have h1 : Subtype.val '' connectedComponent
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ) =
          Subtype.val '' connectedComponent
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ') :=
        congrArg Subtype.val h
      have h2 : connectedComponent
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ) =
          connectedComponent
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ') :=
        Subtype.val_injective.image_injective h1
      have h3 : ConnectedComponents.mk
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ) =
          ConnectedComponents.mk
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C) κ') :=
        ConnectedComponents.coe_eq_coe.mpr h2
      rwa [DifferentialGeometry.Topology.Manifold.OneManifold.mk_componentRep,
        DifferentialGeometry.Topology.Manifold.OneManifold.mk_componentRep] at h3
    · rintro ⟨S, x, hx, hS⟩
      refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      change Subtype.val '' connectedComponent
          (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C)
            (ConnectedComponents.mk ⟨x, hx⟩)) = S
      rw [hS, connectedComponentIn_eq_image hx]
      congr 1
      have h3 : ConnectedComponents.mk
            (DifferentialGeometry.Topology.Manifold.OneManifold.componentRep (X := C)
              (ConnectedComponents.mk ⟨x, hx⟩)) =
          ConnectedComponents.mk ⟨x, hx⟩ :=
        DifferentialGeometry.Topology.Manifold.OneManifold.mk_componentRep _
      exact ConnectedComponents.coe_eq_coe.mp h3
  let e : (Fin m ⊕ Fin l) ≃ Component C :=
    e0.trans (Equiv.ofBijective toAC hbij)
  let eb : {x : C // x ∈ (𝓡∂ 1).boundary C} ≃ {x : Base // x ∈ frontier C} :=
    { toFun := fun x => ⟨x.1.1, (hbd x.1).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, hCclosed.frontier_subset x.2⟩, (hbd _).mpr x.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  let ε : (Fin m × Bool) ≃ {x : Base // x ∈ frontier C} := ε0.trans eb
  have hrangeA : ∀ i, range (a i) = (e (Sum.inl i)).1 := by
    intro i
    rw [show range (a i) = Subtype.val '' range (arc i) from Set.range_comp _ _]
    rw [harcRange i]
    rfl
  have hrangeL : ∀ j, range (c j) = (e (Sum.inr j)).1 := by
    intro j
    rw [show range (c j) = Subtype.val '' range (loop j) from Set.range_comp _ _]
    rw [hloopRange j]
    rfl
  refine ⟨m, l, e, a, c, ε, haEmb, hrangeA, hcEmb, hrangeL, ?_⟩
  intro i b
  have hεb := hε0 i b
  change (eb (ε0 (i, b))).1 = a i (iccEnd b)
  change (ε0 (i, b)).1.1 = a i (iccEnd b)
  rw [hεb]
  cases b <;> rfl

end Components

section Final

variable {Base : Type*} [TopologicalSpace Base] [T2Space Base]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base] [IsManifold (𝓡 1) ∞ Base] {C : Set Base}

theorem finite_interval_circle_components (hC : IsCompact C)
    (hdom : ∀ c ∈ frontier C, ∃ U : TopologicalSpace.Opens Base, c ∈ U ∧ ∃ φ : Base → ℝ,
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
        C ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}) :
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ Component C) (a : Fin m → Icc (0 : ℝ) 1 → Base)
      (c : Fin l → Circle → Base) (ε : (Fin m × Bool) ≃ {x : Base // x ∈ frontier C}),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j)) ∧
      (∀ j, range (c j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (iccEnd b) := by
  have hadapt : ∀ x : C, ∃ ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)),
      ψ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Base ∧ (x : Base) ∈ ψ.source ∧
        ∀ y ∈ ψ.source, (y ∈ C ↔ 0 ≤ ψ y 0) := fun x => exists_adaptedChart hdom x.2
  let _ := chartedSpace hadapt
  have _ : IsManifold (𝓡∂ 1) ∞ C := isManifold hadapt
  have _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  exact exists_components_generic (isImmersion_val hadapt)
    (fun y => isBoundaryPoint_iff_frontier hadapt)

end Final

section Bundle

universe u

variable {W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u}}

theorem EdgeBundle.finite_interval_circle_components (P : EdgeBundle W) :
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ P.EdgeBaseComponent)
      (a : Fin m → Icc (0 : ℝ) 1 → P.Base) (c : Fin l → Circle → P.Base)
      (ε : (Fin m × Bool) ≃ P.EdgeEnd),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j)) ∧
      (∀ j, range (c j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (iccEnd b) :=
  _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.finite_interval_circle_components P.cbase_compact
    P.cbase_domain

end Bundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
