module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HalfSpaceLiftPoint
public import DifferentialGeometry.Topology.Manifold.Collar.CarrierInteriorPush
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeProof
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.Manifold.Collar.InwardHomotopy
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

structure RegularCutData (W : CompactCarrier.{u}) {n : ℕ} (E : Geometrization.GraphPresentation.BoundaryTori W n) where
  count : ℕ
  count_pos : 0 < count
  piece : Fin count → PieceFold W
  covers : ⋃ j, range (piece j).map = univ
  seamCount : ℕ
  seam : Fin seamCount → TorusSeam W
  seam_disjoint : Pairwise fun c d => Disjoint (seam c).collar.target (seam d).collar.target
  side : Fin seamCount → Bool → Fin count
  lift : (c : Fin seamCount) → (b : Bool) →
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
      (piece (side c b)).Piece ∞
  lift_source : ∀ c b, (lift c b).source = halfCollarSource
  lift_eq : ∀ c b t s (hs : 0 ≤ s), s < 1 →
    (piece (side c b)).map (lift c b (t, halfSpacePoint s hs)) =
      (seam c).collar (t, if b then -s else s)
  externalOwner : Fin n → Fin count
  externalLift : (i : Fin n) →
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
      (piece (externalOwner i)).Piece ∞
  externalLift_source : ∀ i, (externalLift i).source = halfCollarSource
  externalLift_eq : ∀ i p, p ∈ halfCollarSource →
    (piece (externalOwner i)).map (externalLift i p) = E.collar i p
  boundary_exhausted : ∀ j, (𝓡∂ 3).boundary (piece j).Piece = {q |
    (∃ c b t, ∃ h : side c b = j, q = h ▸ lift c b (t, halfZero)) ∨
      (∃ i t, ∃ h : externalOwner i = j, q = h ▸ externalLift i (t, halfZero))}
  overlap : ∀ j j' q q', (piece j).map q = (piece j').map q' →
    (⟨j, q⟩ : Σ j, (piece j).Piece) = ⟨j', q'⟩ ∨ ∃ c t, (piece j).map q = (seam c).collar (t, 0)
  external_exhausted : W.model.boundary W.Carrier = E.image
  external_seam_disjoint : ∀ i c, Disjoint (E.collar i).target (seam c).collar.target

namespace RegularCutData

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E)

abbrev Port := Fin D.seamCount × Bool ⊕ Fin n

def owner : D.Port → Fin D.count
  | .inl p => D.side p.1 p.2
  | .inr i => D.externalOwner i

def portLift : (x : D.Port) →
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1)
      (D.piece (D.owner x)).Piece ∞
  | .inl p => D.lift p.1 p.2
  | .inr i => D.externalLift i

theorem portLift_source (x : D.Port) : (D.portLift x).source = halfCollarSource := by
  rcases x with ⟨c, b⟩ | i
  · exact D.lift_source c b
  · exact D.externalLift_source i

abbrev OwnedPort (j : Fin D.count) := {x : D.Port // D.owner x = j}

def torusCount (j : Fin D.count) : ℕ := Fintype.card (D.OwnedPort j)

def portEquiv (j : Fin D.count) : D.OwnedPort j ≃ Fin (D.torusCount j) :=
  Fintype.equivFin _

def ownedLift (j : Fin D.count) (y : D.OwnedPort j) :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) (D.piece j).Piece ∞ :=
  Eq.rec (motive := fun k _ => PartialDiffeomorph halfCollarModel (𝓡∂ 3)
    (Torus × EuclideanHalfSpace 1) (D.piece k).Piece ∞) (D.portLift y.1) y.2

def collar (j : Fin D.count) (l : Fin (D.torusCount j)) :
    PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) (D.piece j).Piece ∞ :=
  D.ownedLift j ((D.portEquiv j).symm l)

theorem collar_portEquiv (j : Fin D.count) (y : D.OwnedPort j) :
    D.collar j (D.portEquiv j y) = D.ownedLift j y := by
  simp only [collar, Equiv.symm_apply_apply]

theorem collar_portEquiv_mk (x : D.Port) :
    D.collar (D.owner x) (D.portEquiv (D.owner x) ⟨x, rfl⟩) = D.portLift x :=
  D.collar_portEquiv _ _

def portSide (x : D.Port) : Σ j, Fin (D.torusCount j) :=
  ⟨D.owner x, D.portEquiv (D.owner x) ⟨x, rfl⟩⟩

theorem portSide_eq (x : D.Port) : D.portSide x =
    (Equiv.sigmaCongrRight D.portEquiv) ((Equiv.sigmaFiberEquiv D.owner).symm x) :=
  rfl

theorem bijective_portSide : Bijective D.portSide :=
  ((Equiv.sigmaFiberEquiv D.owner).symm.trans (Equiv.sigmaCongrRight D.portEquiv)).bijective

theorem collar_portSide (x : D.Port) :
    D.collar (D.portSide x).1 (D.portSide x).2 = D.portLift x :=
  D.collar_portEquiv _ _

theorem collar_source (j : Fin D.count) (l : Fin (D.torusCount j)) :
    (D.collar j l).source = halfCollarSource := by
  obtain ⟨y, rfl⟩ := (D.portEquiv j).surjective l
  rw [D.collar_portEquiv]
  obtain ⟨x, rfl⟩ := y
  exact D.portLift_source x

abbrev Cut := Σ j, (D.piece j).Piece

def cutMap (z : D.Cut) : W.Carrier := (D.piece z.1).map z.2

def portPoint (x : D.Port) (p : Torus × EuclideanHalfSpace 1) : D.Cut :=
  ⟨D.owner x, D.portLift x p⟩

def portTarget (x : D.Port) : Set D.Cut := D.portPoint x '' halfCollarSource

theorem portTarget_eq (x : D.Port) :
    D.portTarget x = Sigma.mk (D.owner x) '' (D.portLift x).target := by
  rw [← (D.portLift x).toPartialEquiv.image_source_eq_target, image_image]
  change D.portPoint x '' halfCollarSource = (fun p => D.portPoint x p) '' (D.portLift x).source
  rw [D.portLift_source]

theorem isOpen_portTarget (x : D.Port) : IsOpen (D.portTarget x) := by
  rw [D.portTarget_eq]
  exact isOpenMap_sigmaMk _ (D.portLift x).open_target

theorem continuousOn_portPoint (x : D.Port) : ContinuousOn (D.portPoint x) halfCollarSource := by
  have h := (D.portLift x).contMDiffOn.continuousOn
  rw [D.portLift_source] at h
  exact continuous_sigmaMk.comp_continuousOn h

theorem cutMap_portPoint_inl (c : Fin D.seamCount) (b : Bool) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    D.cutMap (D.portPoint (.inl (c, b)) p) =
      (D.seam c).collar (p.1, if b then -p.2.val 0 else p.2.val 0) := by
  have h := D.lift_eq c b p.1 (p.2.val 0) p.2.property hp
  rw [← DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ _, DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq p.2 rfl] at h
  exact h

theorem cutMap_portPoint_inr (i : Fin n) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) : D.cutMap (D.portPoint (.inr i) p) = E.collar i p :=
  D.externalLift_eq i p hp

theorem signed_mem_source (c : Fin D.seamCount) (b : Bool) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    (p.1, if b then -p.2.val 0 else p.2.val 0) ∈ (D.seam c).collar.source := by
  rw [(D.seam c).source_eq]
  have h0 : 0 ≤ p.2.val 0 := p.2.property
  have h1 : p.2.val 0 < 1 := hp
  cases b
  · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; linarith,
      by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
  · exact ⟨by simp only [↓reduceIte]; linarith, by simp only [↓reduceIte]; linarith⟩

theorem cutMap_portPoint_inl_mem (c : Fin D.seamCount) (b : Bool)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    D.cutMap (D.portPoint (.inl (c, b)) p) ∈ (D.seam c).collar.target := by
  rw [D.cutMap_portPoint_inl c b hp]
  exact (D.seam c).collar.map_source' (D.signed_mem_source c b hp)

theorem cutMap_portPoint_inr_mem (i : Fin n) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) : D.cutMap (D.portPoint (.inr i) p) ∈ (E.collar i).target := by
  rw [D.cutMap_portPoint_inr i hp]
  exact (E.collar i).map_source' ((E.source_eq i).symm ▸ hp)

theorem portPoint_not_mem_portTarget_flip (c : Fin D.seamCount) {b b' : Bool} (hb : b ≠ b')
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    D.portPoint (.inl (c, b)) p ∉ D.portTarget (.inl (c, b')) := by
  have key : ∀ q ∈ halfCollarSource, 0 < q.2.val 0 →
      D.portPoint (.inl (c, b)) q ∉ D.portTarget (.inl (c, b')) := by
    rintro q hq hq0 ⟨q', hq', h⟩
    have hf := congrArg D.cutMap h
    rw [D.cutMap_portPoint_inl c b' hq', D.cutMap_portPoint_inl c b hq] at hf
    have hs := congrArg Prod.snd ((D.seam c).collar.toPartialEquiv.injOn
      (D.signed_mem_source c b' hq') (D.signed_mem_source c b hq) hf)
    have h0 : 0 ≤ q'.2.val 0 := q'.2.property
    cases b <;> cases b' <;> simp at hb hs <;> linarith
  intro hz
  let γ : ℝ → Torus × EuclideanHalfSpace 1 := fun ε => (p.1, Manifold.collarHalfPoint (p.2.val 0 + ε))
  have hγ : Continuous γ := by
    change Continuous fun ε : ℝ => (p.1, Manifold.collarHalfPoint (p.2.val 0 + ε))
    exact continuous_const.prodMk (Manifold.continuous_halfSpacePosPart.comp (by fun_prop : Continuous fun ε : ℝ => p.2.val 0 + ε))
  have hγ0 : γ 0 = p := by
    refine Prod.ext rfl ?_
    change Manifold.collarHalfPoint (p.2.val 0 + 0) = p.2
    rw [add_zero, clampHalf_of_nonneg p.2.property]
    exact (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ _).symm.trans (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq p.2 rfl)
  have hcont : ContinuousAt (fun ε => D.portPoint (.inl (c, b)) (γ ε)) 0 := by
    change ContinuousAt (D.portPoint (.inl (c, b)) ∘ γ) 0
    refine ContinuousAt.comp ?_ hγ.continuousAt
    rw [hγ0]
    exact (D.continuousOn_portPoint _).continuousAt (isOpen_halfCollarSource.mem_nhds hp)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), D.portPoint (.inl (c, b)) (γ ε) ∈ D.portTarget (.inl (c, b')) ∧
      γ ε ∈ halfCollarSource := by
    refine (hcont.eventually ((D.isOpen_portTarget _).mem_nhds ?_)).and
      (hγ.continuousAt.eventually (isOpen_halfCollarSource.mem_nhds ?_))
    · change D.portPoint (.inl (c, b)) (γ 0) ∈ _
      rw [hγ0]
      exact hz
    · rw [hγ0]
      exact hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hδ2 : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨h1, h2⟩ := hball hδ2
  refine key (γ (δ / 2)) h2 ?_ h1
  change 0 < max (p.2.val 0 + δ / 2) 0
  have h0 : 0 ≤ p.2.val 0 := p.2.property
  exact lt_max_of_lt_left (by linarith)

theorem portTarget_disjoint {x x' : D.Port} (hxx : x ≠ x') :
    Disjoint (D.portTarget x) (D.portTarget x') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hz
  rcases x with ⟨c, b⟩ | i <;> rcases x' with ⟨d, b'⟩ | i'
  · by_cases hcd : c = d
    · subst hcd
      exact D.portPoint_not_mem_portTarget_flip c (fun hb => hxx (by rw [hb])) hp hz
    · obtain ⟨p', hp', h⟩ := hz
      have hm := D.cutMap_portPoint_inl_mem d b' hp'
      rw [h] at hm
      exact (D.seam_disjoint hcd).le_bot ⟨D.cutMap_portPoint_inl_mem c b hp, hm⟩
  · obtain ⟨p', hp', h⟩ := hz
    have hm := D.cutMap_portPoint_inr_mem i' hp'
    rw [h] at hm
    exact (D.external_seam_disjoint i' c).le_bot ⟨hm, D.cutMap_portPoint_inl_mem c b hp⟩
  · obtain ⟨p', hp', h⟩ := hz
    have hm := D.cutMap_portPoint_inl_mem d b' hp'
    rw [h] at hm
    exact (D.external_seam_disjoint i d).le_bot ⟨D.cutMap_portPoint_inr_mem i hp, hm⟩
  · obtain ⟨p', hp', h⟩ := hz
    have hm := D.cutMap_portPoint_inr_mem i' hp'
    rw [h] at hm
    have hii : i ≠ i' := fun hi => hxx (by rw [hi])
    exact (E.disjoint hii).le_bot ⟨D.cutMap_portPoint_inr_mem i hp, hm⟩

theorem mk_mem_portTarget {j : Fin D.count} (y : D.OwnedPort j) {q : (D.piece j).Piece}
    (hq : q ∈ (D.ownedLift j y).target) : (⟨j, q⟩ : D.Cut) ∈ D.portTarget y.1 := by
  obtain ⟨x, rfl⟩ := y
  change q ∈ (D.portLift x).target at hq
  refine ⟨(D.portLift x).symm q, ?_, ?_⟩
  · rw [← D.portLift_source x]
    exact (D.portLift x).map_target' hq
  · change (⟨D.owner x, D.portLift x ((D.portLift x).symm q)⟩ : D.Cut) = ⟨D.owner x, q⟩
    rw [(D.portLift x).apply_symm_apply hq]

theorem collar_disjoint (j : Fin D.count) :
    Pairwise fun l l' => Disjoint (D.collar j l).target (D.collar j l').target := by
  intro l l' hll
  rw [Set.disjoint_left]
  intro q hq hq'
  have hne : ((D.portEquiv j).symm l).1 ≠ ((D.portEquiv j).symm l').1 := fun h =>
    hll ((D.portEquiv j).symm.injective (Subtype.ext h))
  exact (D.portTarget_disjoint hne).le_bot ⟨D.mk_mem_portTarget _ hq, D.mk_mem_portTarget _ hq'⟩

theorem boundary_eq (j : Fin D.count) :
    (𝓡∂ 3).boundary (D.piece j).Piece = ⋃ l, range fun t => D.collar j l (t, halfZero) := by
  rw [D.boundary_exhausted j]
  ext q
  rw [mem_iUnion]
  constructor
  · rintro (⟨c, b, t, h, rfl⟩ | ⟨i, t, h, rfl⟩)
    · subst h
      exact ⟨D.portEquiv (D.side c b) ⟨.inl (c, b), rfl⟩, t, by rw [D.collar_portEquiv]; rfl⟩
    · subst h
      exact ⟨D.portEquiv (D.externalOwner i) ⟨.inr i, rfl⟩, t, by rw [D.collar_portEquiv]; rfl⟩
  · rintro ⟨l, t, rfl⟩
    obtain ⟨y, rfl⟩ := (D.portEquiv j).surjective l
    rw [D.collar_portEquiv]
    obtain ⟨x, rfl⟩ := y
    rcases x with ⟨c, b⟩ | i
    · exact Or.inl ⟨c, b, t, rfl, rfl⟩
    · exact Or.inr ⟨i, t, rfl, rfl⟩

theorem isLocalDiffeomorphAt_externalLift (i : Fin n) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (D.piece (D.externalOwner i)).map
      (D.externalLift i p) := by
  have hps : p ∈ (D.externalLift i).source := (D.externalLift_source i).symm ▸ hp
  refine ⟨(D.externalLift i).symm.trans (E.collar i), ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_source]
    refine ⟨(D.externalLift i).map_source' hps, ?_⟩
    change (D.externalLift i).symm (D.externalLift i p) ∈ (E.collar i).source
    rw [(D.externalLift i).symm_apply_apply hps, E.source_eq]
    exact hp
  · intro y hy
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_source] at hy
    have hy1 : (D.externalLift i).symm y ∈ halfCollarSource := by
      rw [← D.externalLift_source i]
      exact (D.externalLift i).map_target' hy.1
    rw [PartialDiffeomorph.trans_apply, ← D.externalLift_eq i _ hy1,
      (D.externalLift i).apply_symm_apply hy.1]

theorem sumElim_portSide :
    Sum.elim (uncurry fun c b => D.portSide (.inl (c, b))) (fun i => D.portSide (.inr i)) =
      D.portSide := by
  funext x
  rcases x with ⟨c, b⟩ | i <;> rfl

def toCutSystem : EmbeddedCutSystem W .withBoundary where
  count := D.count
  count_pos := D.count_pos
  Piece j := (D.piece j).Piece
  charts j := (inferInstance : ChartedSpace (EuclideanHalfSpace 3) (D.piece j).Piece)
  manifold j := (inferInstance : IsManifold (𝓡∂ 3) ∞ (D.piece j).Piece)
  map j := (D.piece j).map
  smooth j := (D.piece j).smooth
  mfderiv_bijective j := (D.piece j).mfderiv_bijective
  covers := D.covers
  torusCount := D.torusCount
  collar := D.collar
  collar_source := D.collar_source
  collar_disjoint := D.collar_disjoint
  boundary_exhausted := D.boundary_eq
  seamCount := D.seamCount
  side c b := D.portSide (.inl (c, b))
  externalCount := n
  externalSide i := D.portSide (.inr i)
  sides_bijective := by
    rw [D.sumElim_portSide]
    exact D.bijective_portSide
  matching _ := Diffeomorph.refl torusModel Torus ∞
  seam c := (D.seam c).collar
  seam_source c := (D.seam c).source_eq
  seam_neg c t s hs h1 := by
    rw [D.collar_portSide]
    have h := D.lift_eq c true t (-s) (neg_nonneg.2 hs) (by linarith)
    simp only [↓reduceIte, neg_neg] at h
    exact h.symm
  seam_pos c t s hs h1 := by
    rw [D.collar_portSide]
    have h := D.lift_eq c false t s hs h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h.symm
  seam_interior c := (D.seam c).target_interior
  external_local i t := by
    rw [D.collar_portSide]
    exact D.isLocalDiffeomorphAt_externalLift i (zero_mem_halfCollarSource t)
  overlap := D.overlap

theorem toCutSystem_sideTorus (x : D.Port) (t : Torus) :
    D.toCutSystem.sideTorus (D.portSide x) t = D.portPoint x (t, halfZero) :=
  (D.toCutSystem.sideCollar_apply (D.portSide x) (t, halfZero)).trans (by
    change (⟨(D.portSide x).1, D.collar (D.portSide x).1 (D.portSide x).2 (t, halfZero)⟩ :
      D.Cut) = _
    rw [D.collar_portSide]
    rfl)

theorem cutMap_portPoint_seam_zero (c : Fin D.seamCount) (b : Bool) (t : Torus) :
    D.cutMap (D.portPoint (.inl (c, b)) (t, halfZero)) = (D.seam c).collar (t, 0) := by
  rw [D.cutMap_portPoint_inl c b (zero_mem_halfCollarSource t)]
  cases b
  · rfl
  · change (D.seam c).collar (t, -(0 : ℝ)) = _
    rw [neg_zero]

variable {D} in
theorem cutMap_eq_cutMap_iff {z z' : D.Cut} :
    D.cutMap z = D.cutMap z' ↔ z = z' ∨ ∃ c t,
      (z = D.portPoint (.inl (c, true)) (t, halfZero) ∧
        z' = D.portPoint (.inl (c, false)) (t, halfZero)) ∨
      (z = D.portPoint (.inl (c, false)) (t, halfZero) ∧
        z' = D.portPoint (.inl (c, true)) (t, halfZero)) := by
  constructor
  · intro h
    rcases D.toCutSystem.fold_eq_fold (x := z) (y := z') h with h1 | ⟨c, t, h2⟩
    · exact Or.inl h1
    · have hl : D.toCutSystem.leftPt c t = D.portPoint (.inl (c, true)) (t, halfZero) :=
        D.toCutSystem_sideTorus _ t
      have hr : D.toCutSystem.rightPt c t = D.portPoint (.inl (c, false)) (t, halfZero) :=
        D.toCutSystem_sideTorus _ t
      rw [hl, hr] at h2
      exact Or.inr ⟨c, t, h2⟩
  · rintro (rfl | ⟨c, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · rw [D.cutMap_portPoint_seam_zero, D.cutMap_portPoint_seam_zero]
    · rw [D.cutMap_portPoint_seam_zero, D.cutMap_portPoint_seam_zero]

def toTorusPresentation : TorusPresentation W := D.toCutSystem.toTorusPresentation

@[simp]
theorem toTorusPresentation_components_count : D.toTorusPresentation.components.count = D.count :=
  rfl

@[simp]
theorem toTorusPresentation_externalCount : D.toTorusPresentation.externalCount = n :=
  rfl

@[simp]
theorem toTorusPresentation_pairing_count : D.toTorusPresentation.pairing.count = D.seamCount :=
  rfl

theorem toTorusPresentation_seam (c : Fin D.seamCount) :
    D.toTorusPresentation.seam c = (D.seam c).collar :=
  rfl

theorem toTorusPresentation_leftPiece (c : Fin D.seamCount) :
    D.toTorusPresentation.leftPiece c = D.side c true :=
  rfl

theorem toTorusPresentation_rightPiece (c : Fin D.seamCount) :
    D.toTorusPresentation.rightPiece c = D.side c false :=
  rfl

theorem toTorusPresentation_externalPiece (i : Fin n) :
    D.toTorusPresentation.externalPiece i = D.externalOwner i :=
  rfl

theorem toTorusPresentation_matching (c : Fin D.seamCount) :
    D.toTorusPresentation.pairing.matching c = Diffeomorph.refl torusModel Torus ∞ :=
  rfl

theorem toTorusPresentation_external_collar (i : Fin n) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) : D.toTorusPresentation.external.collar i p = E.collar i p := by
  refine (D.toCutSystem.toTorusPresentation_external_collar i p).trans
    ((D.toCutSystem.fold_sideCollar (D.toCutSystem.externalSide i) p).trans ?_)
  change (D.piece (D.portSide (.inr i)).1).map
    (D.collar (D.portSide (.inr i)).1 (D.portSide (.inr i)).2 p) = _
  rw [D.collar_portSide]
  exact D.externalLift_eq i p hp

def pieceDiffeomorph (j : Fin D.count) :
    (D.piece j).Piece ≃ₘ⟮𝓡∂ 3, (D.toTorusPresentation.Component j).model⟯
      (D.toTorusPresentation.Component j).Carrier :=
  D.toCutSystem.pieceDiffeomorph j

theorem pieceDiffeomorph_apply (j : Fin D.count) (q : (D.piece j).Piece) :
    (D.pieceDiffeomorph j q).val = (⟨j, q⟩ : D.toCutSystem.Cut) :=
  D.toCutSystem.pieceDiffeomorph_apply j q

end RegularCutData

theorem exists_torusPresentation_of_regularCutData {W : CompactCarrier.{u}} {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E) :
    ∃ (T : TorusPresentation W) (hc : T.components.count = D.count),
      T.externalCount = n ∧ T.pairing.count = D.seamCount ∧
      (∀ i, Nonempty ((T.Component i).Carrier ≃ₘ⟮(T.Component i).model, 𝓡∂ 3⟯
        (D.piece (Fin.cast hc i)).Piece)) ∧
      (∀ c, ∃ c', T.seam c' = (D.seam c).collar) :=
  ⟨D.toTorusPresentation, rfl, rfl, rfl, fun i => ⟨(D.pieceDiffeomorph i).symm⟩,
    fun c => ⟨c, rfl⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
