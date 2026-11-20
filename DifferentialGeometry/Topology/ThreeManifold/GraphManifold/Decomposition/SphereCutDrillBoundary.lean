module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreExcisionWithBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutDrillWidth
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridges
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Transport

variable {C K : CompactCarrier.{u}} (ι : K.Carrier → C.Carrier)
  (O : PartialDiffeomorph C.model K.model C.Carrier K.Carrier ∞)

theorem transportCollar_source
    (c : PartialDiffeomorph halfCollarModel C.model (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hc : c.source = halfCollarSource) (ha : c.target ⊆ O.source) :
    (c.trans O).source = halfCollarSource := by
  ext p
  change (p ∈ c.source ∧ c p ∈ O.source) ↔ p ∈ halfCollarSource
  constructor
  · intro hp
    exact hc ▸ hp.1
  · intro hp
    have hs : p ∈ c.source := hc.symm ▸ hp
    exact ⟨hs, ha (c.map_source hs)⟩

theorem transportCollar_apply (hO : ∀ x, x ∈ O.source → ι (O x) = x)
    (c : PartialDiffeomorph halfCollarModel C.model (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hc : c.source = halfCollarSource) (ha : c.target ⊆ O.source)
    (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
    ι ((c.trans O) p) = c p :=
  hO (c p) (ha (c.map_source (hc.symm ▸ hp)))

theorem transportCollar_target (hO : ∀ x, x ∈ O.source → ι (O x) = x)
    (c : PartialDiffeomorph halfCollarModel C.model (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    {x : K.Carrier} (hx : x ∈ (c.trans O).target) : ι x ∈ c.target := by
  have hx' : x ∈ O.target ∧ O.symm x ∈ c.target := hx
  have hxs : O.symm x ∈ O.source := O.map_target hx'.1
  have he : O (O.symm x) = x := O.right_inv hx'.1
  rw [← he, hO _ hxs]
  exact hx'.2

end Transport

theorem isBoundaryPoint_of_image_boundary {C K : CompactCarrier.{u}} {ι : K.Carrier → C.Carrier}
    (hι : Injective ι) {S : Set C.Carrier}
    (hb : ι '' K.model.boundary K.Carrier = C.model.boundary C.Carrier ∪ S) {y : K.Carrier}
    (hy : C.model.IsBoundaryPoint (ι y)) : K.model.IsBoundaryPoint y := by
  have h : ι y ∈ ι '' K.model.boundary K.Carrier := by
    rw [hb]
    exact Or.inl hy
  obtain ⟨y', hy', he⟩ := h
  exact hι he ▸ hy'

def appendBoundaryTori {K : CompactCarrier.{u}} {n : ℕ}
    (c : Fin n → PartialDiffeomorph halfCollarModel K.model
      (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
    (hcs : ∀ j, (c j).source = halfCollarSource)
    (hcb : ∀ j t, K.model.IsBoundaryPoint (c j (t, halfZero)))
    (hcd : Pairwise fun i j => Disjoint (c i).target (c j).target)
    (Γ : PartialDiffeomorph halfCollarModel K.model (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
    (hΓs : Γ.source = halfCollarSource) (hΓb : ∀ t, K.model.IsBoundaryPoint (Γ (t, halfZero)))
    (hΓd : ∀ j, Disjoint (c j).target Γ.target) : BoundaryTori K (n + 1) where
  collar := Fin.lastCases Γ c
  source_eq j := by
    induction j using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hΓs
    | cast j => rw [Fin.lastCases_castSucc]; exact hcs j
  boundary_zero j t := by
    induction j using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hΓb t
    | cast j => rw [Fin.lastCases_castSucc]; exact hcb j t
  disjoint i j hij := by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (hΓd j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hΓd i
      | cast j =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hcd (fun h => hij (congrArg Fin.castSucc h))

theorem appendBoundaryTori_image {K : CompactCarrier.{u}} {n : ℕ}
    (c : Fin n → PartialDiffeomorph halfCollarModel K.model
      (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
    (hcs : ∀ j, (c j).source = halfCollarSource)
    (hcb : ∀ j t, K.model.IsBoundaryPoint (c j (t, halfZero)))
    (hcd : Pairwise fun i j => Disjoint (c i).target (c j).target)
    (Γ : PartialDiffeomorph halfCollarModel K.model (Torus × EuclideanHalfSpace 1) K.Carrier ∞)
    (hΓs : Γ.source = halfCollarSource) (hΓb : ∀ t, K.model.IsBoundaryPoint (Γ (t, halfZero)))
    (hΓd : ∀ j, Disjoint (c j).target Γ.target) :
    (appendBoundaryTori c hcs hcb hcd Γ hΓs hΓb hΓd).image =
      (⋃ j, range fun t : Torus => c j (t, halfZero)) ∪
        range fun t : Torus => Γ (t, halfZero) := by
  have hl : (appendBoundaryTori c hcs hcb hcd Γ hΓs hΓb hΓd).collar (Fin.last n) = Γ := by
    simp only [appendBoundaryTori, Fin.lastCases_last]
  have hcc : ∀ j, (appendBoundaryTori c hcs hcb hcd Γ hΓs hΓb hΓd).collar (Fin.castSucc j) =
      c j := fun j => by simp only [appendBoundaryTori, Fin.lastCases_castSucc]
  ext x
  simp only [BoundaryTori.image, BoundaryTori.torusMap, mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, t, ht⟩
    induction j using Fin.lastCases with
    | last =>
      rw [hl] at ht
      exact Or.inr ⟨t, ht⟩
    | cast j =>
      rw [hcc] at ht
      exact Or.inl ⟨j, t, ht⟩
  · rintro (⟨j, t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨Fin.castSucc j, t, by rw [hcc]; exact ht⟩
    · exact ⟨Fin.last n, t, by rw [hl]; exact ht⟩

theorem boundary_eq_of_embedding_relative {C K : CompactCarrier.{u}} {ι : K.Carrier → C.Carrier}
    (hι : Injective ι) {m n : ℕ} (BC : Fin m → Set C.Carrier) (BK : Fin m → Set K.Carrier)
    (hblock : ∀ j x, x ∈ BK j ↔ ι x ∈ BC j) (cC : Fin n → Torus → C.Carrier)
    (cK : Fin n → Torus → K.Carrier) (hc : ∀ j t, ι (cK j t) = cC j t)
    (newC : Torus → C.Carrier) (newK : Torus → K.Carrier) (hnew : ∀ t, ι (newK t) = newC t)
    (hbC : C.model.boundary C.Carrier = (⋃ j, BC j) ∪ ⋃ j, range (cC j))
    (hbK : ι '' K.model.boundary K.Carrier = C.model.boundary C.Carrier ∪ range newC) :
    K.model.boundary K.Carrier = (⋃ j, BK j) ∪ ((⋃ j, range (cK j)) ∪ range newK) := by
  rw [hbC] at hbK
  ext x
  constructor
  · intro hx
    have hi : ι x ∈ ι '' K.model.boundary K.Carrier := mem_image_of_mem ι hx
    rw [hbK] at hi
    rcases hi with (hi | hi) | ⟨t, ht⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact Or.inl (mem_iUnion.mpr ⟨j, (hblock j x).mpr hj⟩)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.mp hi
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, t, hι ((hc j t).trans ht)⟩))
    · exact Or.inr (Or.inr ⟨t, hι ((hnew t).trans ht)⟩)
  · intro hx
    have hi : ι x ∈ ι '' K.model.boundary K.Carrier := by
      rw [hbK]
      rcases hx with hx | (hx | ⟨t, rfl⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, (hblock j x).mp hj⟩))
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, t, (hc j t).symm⟩))
      · exact Or.inr ⟨t, (hnew t).symm⟩
    obtain ⟨y, hy, he⟩ := hi
    exact hι he ▸ hy

theorem exists_drilledCarrier_boundaryTori (C : CompactCarrier.{u}) {n : ℕ}
    (E : BoundaryTori C n) (hE : C.model.boundary C.Carrier = E.image)
    (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) C.model (PlaneLift.{u} × Circle) C.Carrier ∞)
    (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
    (hI : φ.target ⊆ C.interior) :
    ∃ (K : CompactCarrier.{u}) (ι : K.Carrier → C.Carrier) (EK : BoundaryTori K (n + 1))
      (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      IsSmoothEmbedding K.model C.model ∞ ι ∧
      range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
      K.model.boundary K.Carrier = EK.image ∧
      (∀ j p, p ∈ halfCollarSource →
        ι (EK.collar (Fin.castSucc j) p) = shrinkHalfCollar hδ (E.collar j) p) ∧
      ∀ p, p ∈ halfCollarSource →
        ι (EK.collar (Fin.last n) p) = φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2) := by
  obtain ⟨K, ι, Γ, O, -, hι, hrange, -, -, hΓs, hΓb, hΓ, hbK, -, hOs, hO, -⟩ :=
    DifferentialGeometry.Topology.exists_compact_manifold_with_boundary_compl_image_tube_of_boundary C φ h3
  let T := φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2}
  have hTI : T ⊆ C.interior := by
    rintro x ⟨p, hp, rfl⟩
    exact hI (φ.map_source (h3 (by
      change ‖p.1.down‖ ≤ 2 at hp
      change ‖p.1.down‖ ≤ 3
      linarith)))
  obtain ⟨δ, hδ, hδ1, hav⟩ := exists_shrinkHalfCollars_avoiding_compact E.collar E.source_eq
    E.boundary_zero (isCompact_image_closedRadius φ h3) hTI
  let s : Fin n → PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ := fun j => shrinkHalfCollar hδ (E.collar j)
  have hss (j : Fin n) : (s j).source = halfCollarSource :=
    shrinkHalfCollar_source hδ hδ1 (E.source_eq j)
  have hsT (j : Fin n) : (s j).target ⊆ Tᶜ :=
    shrinkHalfCollar_target_subset_compl hδ hδ1 (E.source_eq j) (hav j)
  have hsO (j : Fin n) : (s j).target ⊆ O.source := by
    rw [hOs]
    intro x hx hx1
    apply hsT j hx
    obtain ⟨p, hp, rfl⟩ := hx1
    refine ⟨p, ?_, rfl⟩
    change ‖p.1.down‖ ≤ 1 at hp
    change ‖p.1.down‖ ≤ 2
    linarith
  let c : Fin n → PartialDiffeomorph halfCollarModel K.model
      (Torus × EuclideanHalfSpace 1) K.Carrier ∞ := fun j => (s j).trans O
  have hcs (j : Fin n) : (c j).source = halfCollarSource :=
    transportCollar_source O (s j) (hss j) (hsO j)
  have hcapply (j : Fin n) (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
      ι (c j p) = s j p :=
    transportCollar_apply ι O hO (s j) (hss j) (hsO j) p hp
  have hszero (j : Fin n) (t : Torus) : s j (t, halfZero) = E.collar j (t, halfZero) := by
    change shrinkHalfCollar hδ (E.collar j) (t, halfZero) = _
    rw [shrinkHalfCollar_apply, halfSpaceScale_halfZero]
  have hczero (j : Fin n) (t : Torus) : ι (c j (t, halfZero)) = E.torusMap j t :=
    (hcapply j (t, halfZero) (zero_mem_halfCollarSource t)).trans (hszero j t)
  have hcb (j : Fin n) (t : Torus) : K.model.IsBoundaryPoint (c j (t, halfZero)) := by
    apply isBoundaryPoint_of_image_boundary hι.isEmbedding.injective hbK
    rw [hczero]
    exact E.boundary_zero j t
  have hcd : Pairwise fun i j => Disjoint (c i).target (c j).target := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi := shrinkHalfCollar_target_subset hδ (E.collar i)
      (transportCollar_target ι O hO (s i) hxi)
    have hj := shrinkHalfCollar_target_subset hδ (E.collar j)
      (transportCollar_target ι O hO (s j) hxj)
    exact Set.disjoint_left.mp (E.disjoint hij) hi hj
  have hΓT (x : K.Carrier) (hx : x ∈ Γ.target) : ι x ∈ T := by
    have hp : Γ.symm x ∈ halfCollarSource := hΓs ▸ Γ.map_target hx
    have hxp : Γ (Γ.symm x) = x := Γ.toPartialEquiv.right_inv hx
    have he := hΓ (Γ.symm x) hp
    rw [hxp] at he
    rw [he]
    refine ⟨_, ?_, rfl⟩
    have hn := (Γ.symm x).2.property
    change (Γ.symm x).2.val 0 < 1 at hp
    change ‖(1 + (Γ.symm x).2.val 0 / 2) • ((Γ.symm x).1.1 : ℂ)‖ ≤ 2
    rw [norm_smul, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
    linarith
  have hΓd (j : Fin n) : Disjoint (c j).target Γ.target := by
    rw [Set.disjoint_left]
    intro x hxj hxΓ
    exact hsT j (transportCollar_target ι O hO (s j) hxj) (hΓT x hxΓ)
  let EK := appendBoundaryTori c hcs hcb hcd Γ hΓs hΓb hΓd
  have hl : EK.collar (Fin.last n) = Γ := by
    simp only [EK, appendBoundaryTori, Fin.lastCases_last]
  have hcc (j : Fin n) : EK.collar (Fin.castSucc j) = c j := by
    simp only [EK, appendBoundaryTori, Fin.lastCases_castSucc]
  have hnew (t : Torus) : ι (Γ (t, halfZero)) = φ (ULift.up (t.1 : ℂ), t.2) := by
    have he := hΓ (t, halfZero) (zero_mem_halfCollarSource t)
    change ι (Γ (t, halfZero)) = φ (ULift.up ((1 + 0 / 2) • (t.1 : ℂ)), t.2) at he
    simpa using he
  have hbC : C.model.boundary C.Carrier =
      (⋃ j : Fin 0, (∅ : Set C.Carrier)) ∪ ⋃ j, range (E.torusMap j) := by
    rw [hE, iUnion_of_empty, empty_union]
    rfl
  have hbound := boundary_eq_of_embedding_relative hι.isEmbedding.injective
    (fun _ : Fin 0 => (∅ : Set C.Carrier)) (fun _ : Fin 0 => (∅ : Set K.Carrier))
    (fun j => j.elim0) E.torusMap (fun j t => c j (t, halfZero)) hczero
    (fun t : Torus => φ (ULift.up (t.1 : ℂ), t.2)) (fun t => Γ (t, halfZero)) hnew hbC hbK
  refine ⟨K, ι, EK, δ, hδ, hδ1, hι, hrange, ?_, fun j p hp => ?_, fun p hp => ?_⟩
  · rw [hbound, iUnion_of_empty, empty_union, appendBoundaryTori_image]
  · rw [hcc]
    exact hcapply j p hp
  · rw [hl]
    exact hΓ p hp

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
