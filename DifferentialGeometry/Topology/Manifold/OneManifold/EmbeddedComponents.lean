module

public import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomain
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.OneManifold

noncomputable def componentRep {X : Type*} [TopologicalSpace X]
    (κ : ConnectedComponents X) : X :=
  Quot.out (show Quotient (connectedComponentSetoid X) from κ)

theorem mk_componentRep {X : Type*} [TopologicalSpace X]
    (κ : ConnectedComponents X) : ConnectedComponents.mk (componentRep κ) = κ := by
  unfold componentRep
  exact Quot.out_eq (show Quotient (connectedComponentSetoid X) from κ)

private theorem isSmoothEmbedding_comp_circle_diffeomorph {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 1) X]
    [IsManifold (𝓡∂ 1) ∞ X] {U : TopologicalSpace.Opens X}
    (hU : Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → X))
    (ψ : Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ U)
    (hInt : ∀ z, (𝓡∂ 1).IsInteriorPoint ((ψ z : U) : X)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 1) ∞ (fun z => ((ψ z : U) : X)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hUdiff : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → X) := contMDiff_subtype_val
  have hcomp : ContMDiff (𝓡 1) (𝓡∂ 1) ∞ (fun z => ((ψ z : U) : X)) :=
    hUdiff.comp ψ.contMDiff
  have hinj : ∀ z, Function.Injective
      (mfderiv (𝓡 1) (𝓡∂ 1) (fun z => ((ψ z : U) : X)) z) := by
    intro z
    have hψd : MDifferentiableAt (𝓡 1) (𝓡∂ 1) ψ z := (ψ.contMDiff z).mdifferentiableAt hn
    have hUd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → X) (ψ z) :=
      (hUdiff (ψ z)).mdifferentiableAt hn
    have hc : mfderiv (𝓡 1) (𝓡∂ 1) (fun z => ((ψ z : U) : X)) z =
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → X) (ψ z)).comp
          (mfderiv (𝓡 1) (𝓡∂ 1) ψ z) :=
      mfderiv_comp z hUd hψd
    have hinv : Function.Injective (mfderiv (𝓡 1) (𝓡∂ 1) ψ z) := by
      obtain ⟨e, he⟩ := ψ.isInvertible_mfderiv (x := z) (by simp)
      rw [← he]
      exact e.injective
    rw [hc]
    exact (hU.isImmersion.mfderiv_injective hn (ψ z)).comp hinv
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    hn hcomp (hU.isEmbedding.comp ψ.toHomeomorph.isEmbedding) hinj hInt

theorem exists_arcs_loops_of_compact_oneManifold {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
    [IsManifold (𝓡∂ 1) ∞ X] [CompactSpace X] [T2Space X] :
    ∃ (na nl : ℕ) (e : (Fin na ⊕ Fin nl) ≃ ConnectedComponents X)
      (arc : Fin na → Icc (0 : ℝ) 1 → X) (loop : Fin nl → Circle → X)
      (ε : (Fin na × Bool) ≃ {x : X // x ∈ (𝓡∂ 1).boundary X}),
      (∀ a, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 1) ∞ (arc a)) ∧
      (∀ a, range (arc a) = connectedComponent (componentRep (e (Sum.inl a)))) ∧
      (∀ a, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 1) ∞ (loop a)) ∧
      (∀ a, range (loop a) = connectedComponent (componentRep (e (Sum.inr a)))) ∧
      (Pairwise fun a a' => Disjoint (range (arc a)) (range (arc a'))) ∧
      (Pairwise fun a a' => Disjoint (range (loop a)) (range (loop a'))) ∧
      (∀ a a', Disjoint (range (arc a)) (range (loop a'))) ∧
      ((⋃ a, range (arc a)) ∪ (⋃ a, range (loop a)) = univ) ∧
      (∀ a t, (𝓡∂ 1).IsBoundaryPoint (arc a t) ↔ (t = ⊥ ∨ t = ⊤)) ∧
      (∀ a z, ¬ (𝓡∂ 1).IsBoundaryPoint (loop a z)) ∧
      ∀ a b, (ε (a, b)).1 = arc a (if b then ⊤ else ⊥) := by
  classical
  obtain ⟨hfin, hclass⟩ := finite_connectedComponents_and_Icc_or_circle (M := X)
  let _ : Finite (ConnectedComponents X) := hfin
  let U : ConnectedComponents X → TopologicalSpace.Opens X := fun κ => componentOpens (componentRep κ)
  let IsArc : ConnectedComponents X → Prop := fun κ =>
    Nonempty (U κ ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1)
  let Ka := {κ : ConnectedComponents X // IsArc κ}
  let Kl := {κ : ConnectedComponents X // ¬ IsArc κ}
  let eA : Fin (Nat.card Ka) ≃ Ka := (Finite.equivFin Ka).symm
  let eL : Fin (Nat.card Kl) ≃ Kl := (Finite.equivFin Kl).symm
  let φ : (a : Ka) → Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ U a.1 := fun a =>
    (Classical.choice a.2).symm
  have hcirc : ∀ a : Kl, Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ U a.1) := fun a =>
    (hclass (componentRep a.1)).resolve_left a.2
  let ψ : (a : Kl) → Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ U a.1 := fun a => Classical.choice (hcirc a)
  let e : (Fin (Nat.card Ka) ⊕ Fin (Nat.card Kl)) ≃ ConnectedComponents X :=
    (Equiv.sumCongr eA eL).trans (Equiv.sumCompl IsArc)
  let arc : Fin (Nat.card Ka) → Icc (0 : ℝ) 1 → X := fun a t =>
    ((φ (eA a) t : U (eA a).1) : X)
  let loop : Fin (Nat.card Kl) → Circle → X := fun a z =>
    ((ψ (eL a) z : U (eL a).1) : X)
  have hUemb : ∀ κ : ConnectedComponents X,
      Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U κ → X) := fun κ =>
    Manifold.IsSmoothEmbedding.of_opens (U κ)
  have harcEmb : ∀ a, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 1) ∞ (arc a) := fun a =>
    (hUemb (eA a).1).comp_diffeomorph (φ (eA a))
  have hloopEmb : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 1) ∞ (loop a) := fun a =>
    isSmoothEmbedding_comp_circle_diffeomorph (hUemb (eL a).1) (ψ (eL a))
      (fun z => ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint (loop a z)).mpr
        (by
          intro h
          have hb : (𝓡∂ 1).boundary (U (eL a).1) = ∅ :=
            DifferentialGeometry.Topology.boundary_eq_empty_of_circle (ψ (eL a))
          have hz : (ψ (eL a) z) ∈ (𝓡∂ 1).boundary (U (eL a).1) :=
            (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
              (I := 𝓡∂ 1) (u := U (eL a).1) (x := ψ (eL a) z)).mpr h
          rw [hb] at hz
          exact hz))
  have heA : ∀ a, e (Sum.inl a) = (eA a).1 := fun a => rfl
  have heL : ∀ a, e (Sum.inr a) = (eL a).1 := fun a => rfl
  have hrangeA : ∀ a, range (arc a) = connectedComponent (componentRep (e (Sum.inl a))) := by
    intro a
    rw [heA a]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (φ (eA a) t).2
    · intro hy
      have hyU : x ∈ (U (eA a).1 : Set X) := hy
      exact ⟨(φ (eA a)).symm ⟨x, hyU⟩,
        congrArg Subtype.val (Diffeomorph.apply_symm_apply (φ (eA a)) ⟨x, hyU⟩)⟩
  have hrangeL : ∀ a, range (loop a) = connectedComponent (componentRep (e (Sum.inr a))) := by
    intro a
    rw [heL a]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (ψ (eL a) z).2
    · intro hy
      have hyU : x ∈ (U (eL a).1 : Set X) := hy
      exact ⟨(ψ (eL a)).symm ⟨x, hyU⟩,
        congrArg Subtype.val (Diffeomorph.apply_symm_apply (ψ (eL a)) ⟨x, hyU⟩)⟩
  have hdisjA : Pairwise fun a a' => Disjoint (range (arc a)) (range (arc a')) := by
    intro a a' h
    rw [hrangeA a, hrangeA a']
    refine connectedComponent_disjoint ?_
    intro hc
    have hκ : e (Sum.inl a) = e (Sum.inl a') := by
      have hq : ConnectedComponents.mk (componentRep (e (Sum.inl a))) =
          ConnectedComponents.mk (componentRep (e (Sum.inl a'))) := Quot.sound hc
      rwa [mk_componentRep, mk_componentRep] at hq
    exact h (Sum.inl_injective (e.injective hκ))
  have hdisjL : Pairwise fun a a' => Disjoint (range (loop a)) (range (loop a')) := by
    intro a a' h
    rw [hrangeL a, hrangeL a']
    refine connectedComponent_disjoint ?_
    intro hc
    have hκ : e (Sum.inr a) = e (Sum.inr a') := by
      have hq : ConnectedComponents.mk (componentRep (e (Sum.inr a))) =
          ConnectedComponents.mk (componentRep (e (Sum.inr a'))) := Quot.sound hc
      rwa [mk_componentRep, mk_componentRep] at hq
    exact h (Sum.inr_injective (e.injective hκ))
  have hdisjAL : ∀ a a', Disjoint (range (arc a)) (range (loop a')) := by
    intro a a'
    rw [hrangeA a, hrangeL a']
    refine connectedComponent_disjoint ?_
    intro hc
    have hκ : e (Sum.inl a) = e (Sum.inr a') := by
      have hq : ConnectedComponents.mk (componentRep (e (Sum.inl a))) =
          ConnectedComponents.mk (componentRep (e (Sum.inr a'))) := Quot.sound hc
      rwa [mk_componentRep, mk_componentRep] at hq
    exact Sum.inl_ne_inr (e.injective hκ)
  have hcover : (⋃ a, range (arc a)) ∪ (⋃ a, range (loop a)) = univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      let κ : ConnectedComponents X := ConnectedComponents.mk x
      have hxκ : x ∈ connectedComponent κ.out := by
        rw [← ConnectedComponents.coe_eq_coe' (x := x) (y := κ.out)]
        exact (Quot.out_eq κ).symm
      by_cases harc : IsArc κ
      · left
        refine mem_iUnion.mpr ⟨eA.symm ⟨κ, harc⟩, ?_⟩
        rw [hrangeA]
        rw [heA, Equiv.apply_symm_apply]
        exact hxκ
      · right
        refine mem_iUnion.mpr ⟨eL.symm ⟨κ, harc⟩, ?_⟩
        rw [hrangeL]
        rw [heL, Equiv.apply_symm_apply]
        exact hxκ
  have harcBd : ∀ a t, (𝓡∂ 1).IsBoundaryPoint (arc a t) ↔ (t = ⊥ ∨ t = ⊤) := by
    intro a t
    exact (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
      (I := 𝓡∂ 1) (u := U (eA a).1) (x := φ (eA a) t)).symm.trans
      ((DifferentialGeometry.Topology.mem_boundary_iff_of_Icc (φ (eA a))).trans
        (by simp))
  have hloopBd : ∀ a z, ¬ (𝓡∂ 1).IsBoundaryPoint (loop a z) := by
    intro a z h
    have hb : (𝓡∂ 1).boundary (U (eL a).1) = ∅ :=
      DifferentialGeometry.Topology.boundary_eq_empty_of_circle (ψ (eL a))
    have hz : (ψ (eL a) z) ∈ (𝓡∂ 1).boundary (U (eL a).1) :=
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
        (I := 𝓡∂ 1) (u := U (eL a).1) (x := ψ (eL a) z)).mpr h
    rw [hb] at hz
    exact hz
  let εfun : Fin (Nat.card Ka) × Bool →
      {x : X // x ∈ (𝓡∂ 1).boundary X} := fun p =>
    ⟨arc p.1 (if p.2 then ⊤ else ⊥),
      (harcBd p.1 _).mpr (by cases p.2 <;> simp)⟩
  have hεinj : Injective εfun := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hx : arc a (if b then ⊤ else ⊥) =
        arc a' (if b' then ⊤ else ⊥) := congrArg Subtype.val h
    have ha : a = a' := by
      by_contra hne
      have hdis := hdisjA hne
      exact Set.disjoint_left.mp hdis (mem_range_self _) (by rw [hx]; exact mem_range_self _)
    subst ha
    have hb : (if b then ⊤ else ⊥) = (if b' then ⊤ else ⊥) :=
      (harcEmb a).isEmbedding.injective hx
    exact Prod.ext rfl (by cases b <;> cases b' <;> simp_all)
  have hεsurj : Surjective εfun := by
    rintro ⟨x, hx⟩
    have hxcover : x ∈ (⋃ a, range (arc a)) ∪ (⋃ a, range (loop a)) := by
      rw [hcover]
      trivial
    rcases hxcover with hxarc | hxloop
    · obtain ⟨a, t, rfl⟩ := mem_iUnion.mp hxarc
      rcases (harcBd a t).mp hx with rfl | rfl
      · exact ⟨(a, false), Subtype.ext (by simp [εfun])⟩
      · exact ⟨(a, true), Subtype.ext (by simp [εfun])⟩
    · obtain ⟨a, z, rfl⟩ := mem_iUnion.mp hxloop
      exact (hloopBd a z hx).elim
  let ε : (Fin (Nat.card Ka) × Bool) ≃
      {x : X // x ∈ (𝓡∂ 1).boundary X} := Equiv.ofBijective εfun ⟨hεinj, hεsurj⟩
  refine ⟨Nat.card Ka, Nat.card Kl, e, arc, loop, ε, harcEmb, hrangeA, hloopEmb,
    hrangeL, hdisjA, hdisjL, hdisjAL, hcover, harcBd, hloopBd, ?_⟩
  intro a b
  rfl

end DifferentialGeometry.Topology.Manifold.OneManifold
