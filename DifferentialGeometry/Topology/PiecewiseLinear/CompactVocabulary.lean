/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Geometry.Euclidean.Inversion.Basic
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import DifferentialGeometry.Topology.PiecewiseLinear.CellMapTriangulation
import DifferentialGeometry.Topology.PiecewiseLinear.Frame

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

section Label

inductive BoundedLabel (Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe : Type v) : Type v
  | vertexBall (v : Vx)
  | tetraBall (t : Tt)
  | splitDisk (e : Ed)
  | faceDisk (s : Fc)
  | patch (x : Pa)
  | faceArc (a : Ar)
  | edgeArc (i : Eg)
  | markedPoint (p : Mk)
  | outerFace (o : Ov)
  | outerArc (q : Oe)

variable {Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe : Type v}

def section34BoundedDim : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe → ℕ
  | .vertexBall _ => 3
  | .tetraBall _ => 3
  | .splitDisk _ => 2
  | .faceDisk _ => 2
  | .patch _ => 2
  | .faceArc _ => 1
  | .edgeArc _ => 1
  | .markedPoint _ => 0
  | .outerFace _ => 2
  | .outerArc _ => 1

def section34BoundedCell {M : Type*} (cV : Vx → Set M) (cT : Tt → Set M) (cE : Ed → Set M)
    (cF : Fc → Set M) (cP : Pa → Set M) (cA : Ar → Set M) (cG : Eg → Set M) (cM : Mk → Set M)
    (cO : Ov → Set M) (cQ : Oe → Set M) :
    BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe → Set M
  | .vertexBall v => cV v
  | .tetraBall t => cT t
  | .splitDisk e => cE e
  | .faceDisk s => cF s
  | .patch x => cP x
  | .faceArc a => cA a
  | .edgeArc i => cG i
  | .markedPoint p => cM p
  | .outerFace o => cO o
  | .outerArc q => cQ q

theorem section34BoundedDim_le_three (l : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe) :
    section34BoundedDim l ≤ 3 := by
  cases l <;> simp [section34BoundedDim]

theorem section34BoundedDim_eq_three {l : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe}
    (hl : section34BoundedDim l = 3) : (∃ v, l = .vertexBall v) ∨ ∃ t, l = .tetraBall t := by
  cases l <;> first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, rfl⟩
    | simp [section34BoundedDim] at hl

def section34BoundedEncode : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe →
    Option Vx × Option Tt × Option Ed × Option Fc × Option Pa × Option Ar × Option Eg ×
      Option Mk × Option Ov × Option Oe
  | .vertexBall v => (some v, none, none, none, none, none, none, none, none, none)
  | .tetraBall t => (none, some t, none, none, none, none, none, none, none, none)
  | .splitDisk e => (none, none, some e, none, none, none, none, none, none, none)
  | .faceDisk s => (none, none, none, some s, none, none, none, none, none, none)
  | .patch x => (none, none, none, none, some x, none, none, none, none, none)
  | .faceArc a => (none, none, none, none, none, some a, none, none, none, none)
  | .edgeArc i => (none, none, none, none, none, none, some i, none, none, none)
  | .markedPoint p => (none, none, none, none, none, none, none, some p, none, none)
  | .outerFace o => (none, none, none, none, none, none, none, none, some o, none)
  | .outerArc q => (none, none, none, none, none, none, none, none, none, some q)

theorem section34BoundedEncode_injective :
    Function.Injective (section34BoundedEncode (Vx := Vx) (Tt := Tt) (Ed := Ed) (Fc := Fc)
      (Pa := Pa) (Ar := Ar) (Eg := Eg) (Mk := Mk) (Ov := Ov) (Oe := Oe)) := by
  intro l m hlm
  cases l <;> cases m <;>
    simp only [section34BoundedEncode, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      and_true, true_and, and_false] at hlm <;>
    rw [hlm]

instance [Finite Vx] [Finite Tt] [Finite Ed] [Finite Fc] [Finite Pa] [Finite Ar] [Finite Eg]
    [Finite Mk] [Finite Ov] [Finite Oe] :
    Finite (BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe) :=
  Finite.of_injective _ section34BoundedEncode_injective

end Label

section Vocabulary

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

def section34CompactGraphSkeleton (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ t ∈ {t : Finset (EuclideanSpace ℝ (Fin 3)) | t ∈ K.faces ∧ t.card ≤ 2},
    convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))

def section34CompactSimplexRim (t : Finset (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ s ∈ {s : Finset (EuclideanSpace ℝ (Fin 3)) | s ⊂ t},
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))

def section34CompactCarrierSupport (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (t : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ w ∈ (t : Set (EuclideanSpace ℝ (Fin 3))),
    ⋃ s ∈ {s : Finset (EuclideanSpace ℝ (Fin 3)) | s ∈ K.faces ∧ w ∈ s},
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))

theorem section34CompactSimplexRim_subset (t : Finset (EuclideanSpace ℝ (Fin 3))) :
    section34CompactSimplexRim t ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) :=
  iUnion₂_subset fun _ hs => convexHull_mono (Finset.coe_subset.mpr hs.subset)

abbrev CompactSimplexIndex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :=
  {t : Finset (EuclideanSpace ℝ (Fin 3)) // t ∈ K.faces ∧ t.card = k}

abbrev CompactGraphIndex
    (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :=
  {t : Finset (EuclideanSpace ℝ (Fin 3)) //
    t ∈ K'.faces ∧ t.card = k ∧ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Γ}

abbrev CompactVertexIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  CompactGraphIndex K' (section34CompactGraphSkeleton K) 1

abbrev CompactEdgeIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  CompactGraphIndex K' (section34CompactGraphSkeleton K) 2

abbrev CompactPatchIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {p : CompactSimplexIndex K 4 × CompactVertexIndex K K' //
    Incident p.2.1 p.1.1}

abbrev CompactArcIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {p : CompactSimplexIndex K 3 × CompactVertexIndex K K' //
    Incident p.2.1 p.1.1}

abbrev CompactEdgeArcIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {p : CompactSimplexIndex K 4 × CompactEdgeIndex K K' //
    Incident p.2.1 p.1.1}

abbrev CompactMarkIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {p : CompactSimplexIndex K 3 × CompactEdgeIndex K K' //
    Incident p.2.1 p.1.1}

abbrev CompactOuterVertexIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {w : CompactVertexIndex K K' //
    (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space}

abbrev CompactOuterEdgeIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  {e : CompactEdgeIndex K K' //
    convexHull ℝ (e.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space}

abbrev CompactLabelOf
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  BoundedLabel (CompactVertexIndex K K') (CompactSimplexIndex K 4)
    (CompactEdgeIndex K K') (CompactSimplexIndex K 3)
    (CompactPatchIndex K K') (CompactArcIndex K K')
    (CompactEdgeArcIndex K K') (CompactMarkIndex K K')
    (CompactOuterVertexIndex K K') (CompactOuterEdgeIndex K K')

theorem finite_section34CompactSimplexIndex (hK : K.faces.Finite) (k : ℕ) :
    Finite (CompactSimplexIndex K k) :=
  (hK.subset fun _ ht => ht.1).to_subtype

theorem finite_section34CompactGraphIndex (hK' : K'.faces.Finite)
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    Finite (CompactGraphIndex K' Γ k) :=
  (hK'.subset fun _ ht => ht.1).to_subtype

theorem finite_section34CompactLabelOf (hK : K.faces.Finite) (hK' : K'.faces.Finite) :
    Finite (CompactLabelOf K K') := by
  have h3 := finite_section34CompactSimplexIndex hK 3
  have h4 := finite_section34CompactSimplexIndex hK 4
  have hv := finite_section34CompactGraphIndex hK' (section34CompactGraphSkeleton K) 1
  have he := finite_section34CompactGraphIndex hK' (section34CompactGraphSkeleton K) 2
  infer_instance

theorem exists_face_of_section34CompactVertexIndex (w : CompactVertexIndex K K') :
    ∃ t ∈ K.faces, (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp w.2.2.1
  have hvΓ : v ∈ section34CompactGraphSkeleton K :=
    w.2.2.2 (subset_convexHull ℝ _ (by rw [hv]; simp))
  simp only [section34CompactGraphSkeleton, mem_iUnion, mem_ofPred_eq, exists_prop] at hvΓ
  obtain ⟨t, ⟨ht, -⟩, hvt⟩ := hvΓ
  refine ⟨t, ht, ?_⟩
  rw [hv, Finset.coe_singleton, singleton_subset_iff]
  exact hvt

def CompactCutStep :
    CompactLabelOf K K' → CompactLabelOf K K' → Prop
  | .splitDisk e, .vertexBall w => w.1 ⊆ e.1
  | .patch x, .vertexBall w => x.1.2 = w
  | .outerFace o, .vertexBall w => o.1 = w
  | .faceDisk s, .tetraBall t => Incident s.1 t.1
  | .patch x, .tetraBall t => x.1.1 = t
  | .edgeArc i, .splitDisk e => i.1.2 = e
  | .outerArc q, .splitDisk e => q.1 = e
  | .faceArc a, .faceDisk s => a.1.1 = s
  | .faceArc a, .patch x => a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1
  | .edgeArc i, .patch x => i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1
  | .faceArc a, .outerFace o =>
    a.1.2 = o.1 ∧ convexHull ℝ (a.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space
  | .outerArc q, .outerFace o => o.1.1 ⊆ q.1.1
  | .markedPoint p, .faceArc a => p.1.1 = a.1.1 ∧ a.1.2.1 ⊆ p.1.2.1
  | .markedPoint p, .edgeArc i => p.1.2 = i.1.2 ∧ Incident p.1.1.1 i.1.1.1
  | .markedPoint p, .outerArc q =>
    p.1.2 = q.1 ∧ convexHull ℝ (p.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space
  | _, _ => False

def CompactCutLe :
    CompactLabelOf K K' → CompactLabelOf K K' → Prop :=
  Relation.ReflTransGen CompactCutStep

def section34CompactCutNeighborhood
    (src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ w : CompactVertexIndex K K', src (.vertexBall w)

def section34CompactFaceTorus
    (V : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (a : CompactArcIndex K K') (_ : a.1.1 = s), V a.1.2

def section34CompactVertexBallImage
    (c : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : CompactVertexIndex K K') : Set (EuclideanSpace ℝ (Fin 3)) :=
  g '' c (.vertexBall w)

def section34CompactSplitDiskImage
    (c : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (e : CompactEdgeIndex K K') : Set (EuclideanSpace ℝ (Fin 3)) :=
  g '' c (.splitDisk e)

open Classical in
def CompactLinkCondition
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 3), {v} ∈ K.faces →
    ∀ e ∈ (SimplicialComplex.geometricLink K {v}).faces, e.card = 2 →
    ∀ a b : EuclideanSpace ℝ (Fin 3), {a} ∈ (SimplicialComplex.geometricLink K {v}).faces →
      {b} ∈ (SimplicialComplex.geometricLink K {v}).faces →
      b ∈ connectedComponentIn ((SimplicialComplex.geometricLink K {v}).space \
        (convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin 3))) \ (e : Set (EuclideanSpace ℝ (Fin 3)))))
        a

def CompactCutFrame (C : Set (EuclideanSpace ℝ (Fin 3)))
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src srcBd : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  K.space = C ∧
  K.faces.Finite ∧
  K'.faces.Finite ∧
  IsCombinatorialManifoldWithBoundary 3 K ∧
  IsSubdivision K' K ∧
  CompactLinkCondition K ∧
  (∀ l, IsPLCellOn (section34BoundedDim l) (src l) (srcBd l)) ∧
  (∀ l, srcBd l = ⋃ m ∈ section34Face src l \ {l}, src m) ∧
  (∀ l m, src l ∩ src m = ⋃ k ∈ section34Face src l ∩ section34Face src m, src k) ∧
  (∀ l m, src m ⊆ src l → m = l ∨ section34BoundedDim m < section34BoundedDim l) ∧
  (⋃ l, src l) = C ∪ section34CompactCutNeighborhood src ∧
  (∀ a : CompactArcIndex K K',
    src (.faceArc a) = src (.vertexBall a.1.2) ∩ src (.faceDisk a.1.1)) ∧
  (∀ p : CompactMarkIndex K K',
    src (.markedPoint p) = src (.splitDisk p.1.2) ∩ src (.faceDisk p.1.1)) ∧
  (∀ x : CompactPatchIndex K K',
    src (.patch x) = src (.tetraBall x.1.1) ∩ src (.vertexBall x.1.2)) ∧
  (∀ i : CompactEdgeArcIndex K K',
    src (.edgeArc i) = src (.tetraBall i.1.1) ∩ src (.splitDisk i.1.2)) ∧
  (∀ o : CompactOuterVertexIndex K K', src (.outerFace o) =
    closure (srcBd (.vertexBall o.1) \
      (C ∪ ⋃ e : CompactEdgeIndex K K', src (.splitDisk e)))) ∧
  (∀ q : CompactOuterEdgeIndex K K',
    src (.outerArc q) = closure (srcBd (.splitDisk q.1) \ C)) ∧
  (∀ s : CompactSimplexIndex K 3, src (.faceDisk s) =
    closure (convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      section34CompactCutNeighborhood src)) ∧
  (∀ t : CompactSimplexIndex K 4, src (.tetraBall t) =
    closure (convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      section34CompactCutNeighborhood src)) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → src (.faceDisk s) ∩ src (.vertexBall w) = ∅) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 s.1 → src (.faceDisk s) ∩ src (.splitDisk e) = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → src (.tetraBall t) ∩ src (.vertexBall w) = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 t.1 → src (.tetraBall t) ∩ src (.splitDisk e) = ∅) ∧
  (∀ l, ∃ m, section34BoundedDim m = 3 ∧ src l ⊆ src m) ∧
  (∀ w : CompactVertexIndex K K',
    (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ src (.vertexBall w)) ∧
  (∀ (w : CompactVertexIndex K K') (e : CompactEdgeIndex K K'),
    (src (.vertexBall w) ∩ src (.splitDisk e)).Nonempty → w.1 ⊆ e.1) ∧
  (∀ e : CompactEdgeIndex K K', ∃ w w' : CompactVertexIndex K K', w ≠ w' ∧
    (e.1 : Set (EuclideanSpace ℝ (Fin 3))) =
      (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ∪ (w'.1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
    src (.splitDisk e) = src (.vertexBall w) ∩ src (.vertexBall w')) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    Incident s.1 t.1 → src (.faceDisk s) ⊆ src (.tetraBall t)) ∧
  ∀ s : CompactSimplexIndex K 3, ∃ t : CompactSimplexIndex K 4,
    Incident s.1 t.1

def CompactCarrierControl
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ t ∈ K.faces, h '' section34CompactCarrierSupport K t ⊆ interior (H t)) ∧
  (∀ t ∈ K.faces, ∀ y ∈ H t, ∀ z ∈ H t, dist y z < ε) ∧
  ∀ t ∈ K.faces, IsPLCellOn 3 (H t) (frontier (H t))

def section34CompactTetraObstacle
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (t : CompactSimplexIndex K 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ (x : CompactPatchIndex K K') (_ : x.1.1 = t), tgtV x.1.2) ∪
    ⋃ (s : CompactSimplexIndex K 3) (_ : Incident s.1 t.1), fbl s

def CompactExterior
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → ∀ y ∈ h '' (w.1 : Set (EuclideanSpace ℝ (Fin 3))),
      ¬ Bornology.IsBounded
        (connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y)

theorem section34CompactExterior_mono
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fbl fbl' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : ∀ s, fbl s ⊆ fbl' s) (hext : CompactExterior K K' h tgtV fbl') :
    CompactExterior K K' h tgtV fbl := by
  intro t w hw y hy hb
  have hobs : section34CompactTetraObstacle tgtV fbl t ⊆
      section34CompactTetraObstacle tgtV fbl' t :=
    union_subset_union Subset.rfl (iUnion₂_mono fun s _ => hsub s)
  exact hext t w hw y hy
    (hb.subset (connectedComponentIn_mono y (compl_subset_compl.mpr hobs)))

def CompactGraphFrame (V : Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  section34CompactCutNeighborhood src ⊆ V ∧
  IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
    (f₁ '' section34CompactCutNeighborhood src) ∧
  f₁ '' section34CompactCutNeighborhood src ∈ nhdsSet (h '' section34CompactGraphSkeleton K) ∧
  (∀ x ∈ section34CompactCutNeighborhood src, dist (f₁ x) (h x) < ε / 3) ∧
  (∀ w : CompactVertexIndex K K', h '' (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
    interior (section34CompactVertexBallImage src f₁ w)) ∧
  (∀ (e : CompactEdgeIndex K K') (s : CompactSimplexIndex K 3),
    (section34CompactSplitDiskImage src f₁ e ∩
      h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
      Incident e.1 s.1) ∧
  (∀ (w : CompactVertexIndex K K') (s : CompactSimplexIndex K 3),
    (section34CompactVertexBallImage src f₁ w ∩
      h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
      Incident w.1 s.1) ∧
  (∀ s : CompactSimplexIndex K 3, h '' section34CompactSimplexRim s.1 ⊆
    interior (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ∧
  (∀ s : CompactSimplexIndex K 3, ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3)),
    IsTopologicalSolidTorus S₁ ∧ IsTopologicalSolidTorus S₂ ∧
    IsCombinatorialSolidTorus
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∧
    S₁ ⊆ interior (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∧
    section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s ⊆ interior S₂ ∧
    IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) ∧
    IsSpine S₁ (h '' section34CompactSimplexRim s.1)) ∧
  (∀ (w : CompactVertexIndex K K') (t : Finset (EuclideanSpace ℝ (Fin 3))),
    t ∈ K.faces → (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) →
    h '' src (.vertexBall w) ∪ section34CompactVertexBallImage src f₁ w ⊆ interior (H t)) ∧
  CompactExterior K K' h (section34CompactVertexBallImage src f₁)
    (fun s => h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))))

theorem CompactGraphFrame.carriesFundamentalGroupOnto
    {V : Set (EuclideanSpace ℝ (Fin 3))}
    {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    {src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    (s : CompactSimplexIndex K 3) :
    CarriesFundamentalGroupOnto (h '' section34CompactSimplexRim s.1)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  obtain ⟨-, -, -, -, -, -, -, hrim, hnest, -, -⟩ := hgraph
  obtain ⟨S₁, S₂, hS₁, hS₂, hT, h₁T, hT₂, hshell, hspine⟩ := hnest s
  have hsub := (hrim s).trans interior_subset
  exact carriesFundamentalGroupOnto_of_nestedSolidTorus hsub (Homeomorph.refl _)
    (fun _ => Iff.rfl) hS₁ hS₂ hT h₁T hT₂ hshell hspine hsub

end Vocabulary

section CurveCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasPLSurfaceCurveCrossingAt (S A B : Set E) (x : E) : Prop :=
  ∃ (U V : Set E) (φ : E → E) (T P Q : Submodule ℝ E),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn φ U V ∧ φ x = 0 ∧
      Module.finrank ℝ T = 2 ∧ Module.finrank ℝ P = 1 ∧ Module.finrank ℝ Q = 1 ∧
      P ≤ T ∧ Q ≤ T ∧ P ⊓ Q = ⊥ ∧ ∀ᶠ y in 𝓝 x,
        (y ∈ S ↔ φ y ∈ T) ∧ (y ∈ A ↔ φ y ∈ P) ∧ (y ∈ B ↔ φ y ∈ Q)

end CurveCrossing

section FirstHomology

variable {Y : Type} [TopologicalSpace Y]

def CarriesIntegralFirstHomologyOnto (J T : Set Y) : Prop :=
  J ⊆ T ∧ ∀ hJT : J ⊆ T,
    Function.Surjective
      (integralSingularHomologyMap 1 (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)))

theorem carriesIntegralFirstHomologyOnto_self (T : Set Y) :
    CarriesIntegralFirstHomologyOnto T T := by
  refine ⟨Subset.rfl, fun hJT => ?_⟩
  have hid : (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(T, T)) = ContinuousMap.id T :=
    ContinuousMap.ext fun _ => rfl
  rw [hid, integralSingularHomologyMap_id]
  exact fun x => ⟨x, rfl⟩

end FirstHomology

section Invariants

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

def section34CompactTraceComponents
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  (fun y => connectedComponentIn (fblBd s ∩ frontier (⋃ w, tgtV w)) y) ''
    (fblBd s ∩ frontier (⋃ w, tgtV w))

noncomputable def section34CompactTraceCount
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  (section34CompactTraceComponents tgtV fblBd s).ncard

noncomputable def section34CompactCrossingCount
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  (fblBd s ∩ ⋃ e : CompactEdgeIndex K K', tgtEBd e).ncard

noncomputable def section34CompactFaceBallRank
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  section34CompactTraceCount tgtV fblBd s + section34CompactCrossingCount tgtEBd fblBd s

theorem section34CompactFaceBallRank_congr
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3} (hs : fblBd s = fblBd' s) :
    section34CompactFaceBallRank tgtV tgtEBd fblBd s =
      section34CompactFaceBallRank tgtV tgtEBd fblBd' s := by
  simp only [section34CompactFaceBallRank, section34CompactTraceCount,
    section34CompactCrossingCount, section34CompactTraceComponents, hs]

theorem section34CompactFaceBallRank_lt_of_compression
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3}
    (hc : section34CompactTraceCount tgtV fblBd' s + 1 ≤ section34CompactTraceCount tgtV fblBd s)
    (hp : section34CompactCrossingCount tgtEBd fblBd' s ≤
      section34CompactCrossingCount tgtEBd fblBd s) :
    section34CompactFaceBallRank tgtV tgtEBd fblBd' s <
      section34CompactFaceBallRank tgtV tgtEBd fblBd s := by
  simp only [section34CompactFaceBallRank]
  omega

theorem section34CompactFaceBallRank_lt_of_bigonSlide
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3}
    (hc : section34CompactTraceCount tgtV fblBd' s = section34CompactTraceCount tgtV fblBd s)
    (hp : section34CompactCrossingCount tgtEBd fblBd' s + 2 =
      section34CompactCrossingCount tgtEBd fblBd s) :
    section34CompactFaceBallRank tgtV tgtEBd fblBd' s <
      section34CompactFaceBallRank tgtV tgtEBd fblBd s := by
  simp only [section34CompactFaceBallRank]
  omega

def CompactFaceBallInvariants
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsPLCellOn 3 (fbl s) (fblBd s)) ∧
  (∀ s : CompactSimplexIndex K 3,
    h '' section34CompactSimplexRim s.1 ⊆ interior (fbl s)) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → fbl s ∩ tgtV w = ∅) ∧
  (∀ s s', s ≠ s' → fbl s ∩ fbl s' ⊆ interior (⋃ w, tgtV w)) ∧
  (∀ s, ∀ y ∈ fblBd s ∩ frontier (⋃ w, tgtV w),
    HasPLCrossingAt (fblBd s) (frontier (⋃ w, tgtV w)) y) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ∀ y ∈ fblBd s ∩ tgtEBd e,
      HasPLSurfaceCurveCrossingAt (frontier (⋃ w, tgtV w))
        (fblBd s ∩ frontier (⋃ w, tgtV w)) (tgtEBd e) y) ∧
  (∀ s, CarriesIntegralFirstHomologyOnto
    (fblBd s ∩ frontier (section34CompactFaceTorus tgtV s)) (section34CompactFaceTorus tgtV s)) ∧
  (∀ s, (fblBd s ∩ ⋃ e : CompactEdgeIndex K K', tgtEBd e).Finite) ∧
  (∀ s, (section34CompactTraceComponents tgtV fblBd s).Finite) ∧
  (∀ (s : CompactSimplexIndex K 3) (t : CompactSimplexIndex K 4),
    Incident s.1 t.1 → fbl s ⊆ interior (H t.1)) ∧
  CompactExterior K K' h tgtV fbl

def CompactFaceEnvelopes
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (env : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsOpen (env s)) ∧
  (∀ s : CompactSimplexIndex K 3,
    h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ env s) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → env s ∩ tgtV w = ∅) ∧
  (∀ s s', s ≠ s' → env s ∩ env s' ⊆ interior (⋃ w, tgtV w)) ∧
  (∀ (s : CompactSimplexIndex K 3) (t : CompactSimplexIndex K 4),
    Incident s.1 t.1 → env s ⊆ interior (H t.1)) ∧
  (∀ s : CompactSimplexIndex K 3, ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
    IsPLBall 3 A ∧ h '' section34CompactSimplexRim s.1 ⊆ interior A ∧
      env s ∩ A ⊆ interior (section34CompactFaceTorus tgtV s)) ∧
  CompactExterior K K' h tgtV (fun s => closure (env s))

def CompactCompression
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Prop :=
  ∃ (w : CompactVertexIndex K K') (Dj Jd : Set (EuclideanSpace ℝ (Fin 3))),
    IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∧ Jd ⊆ fblBd s ∧ Dj ∩ fblBd s = Jd ∧
      (∀ e : CompactEdgeIndex K K', Disjoint Dj (tgtE e)) ∧
      ∀ s' : CompactSimplexIndex K 3, s' ≠ s → Disjoint (Dj \ Jd) (fbl s')

def CompactBigonSlide
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Prop :=
  ∃ (w : CompactVertexIndex K K') (e : CompactEdgeIndex K K')
    (B B' Bb Dj Jd : Set (EuclideanSpace ℝ (Fin 3))),
    IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ tgtVBd w ∧ Bb ⊆ tgtEBd e ∧
      B ∩ (⋃ e' : CompactEdgeIndex K K', tgtE e') = Bb ∧
      IsPLCellOn 1 B' Bb ∧ B' ⊆ tgtEBd e ∧ B ∩ B' = Bb ∧
      IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∩ frontier (⋃ w, tgtV w) ∧ Jd = B ∪ B' ∧
      ∀ s' : CompactSimplexIndex K 3, Disjoint (Dj \ Jd) (fblBd s')

def CompactTrace
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (r : CompactSimplexIndex K 3 → ℕ)
    (J : CompactSimplexIndex K 3 → ℕ → Set (EuclideanSpace ℝ (Fin 3))),
    (∀ s, 0 < r s) ∧
    (∀ s, ∀ i < r s, IsPLSphere 1 (J s i)) ∧
    (∀ s, ∀ i < r s, ∀ j < r s, i ≠ j → Disjoint (J s i) (J s j)) ∧
    (∀ s, fblBd s ∩ frontier (⋃ w : CompactVertexIndex K K', tgtV w) =
      ⋃ i < r s, J s i) ∧
    (∀ s, fblBd s ∩ frontier (section34CompactFaceTorus tgtV s) = ⋃ i < r s, J s i) ∧
    (∀ s, ∀ i < r s, ∀ e : CompactEdgeIndex K K', Incident e.1 s.1 →
      ∃ p, J s i ∩ tgtEBd e = {p}) ∧
    ∀ s, ∀ i < r s, ∀ hsub : J s i ⊆ section34CompactFaceTorus tgtV s,
      integralSingularHomologyMap 1
        (⟨inclusion hsub, continuous_inclusion hsub⟩ :
          C(J s i, section34CompactFaceTorus tgtV s)) ≠ 0

def CompactFaceDiskFamily
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtD tgtDBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtA tgtABd : CompactArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtP : CompactMarkIndex K K' → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ s, IsPLCellOn 2 (tgtD s) (tgtDBd s)) ∧
  (∀ s, tgtD s ⊆ fblBd s) ∧
  (∀ s, tgtD s ∩ (⋃ w : CompactVertexIndex K K', tgtV w) = tgtDBd s) ∧
  (∀ s, tgtDBd s ⊆ frontier (⋃ w : CompactVertexIndex K K', tgtV w)) ∧
  (∀ s s', s ≠ s' → Disjoint (tgtD s) (tgtD s')) ∧
  (∀ a, IsPLCellOn 1 (tgtA a) (tgtABd a)) ∧
  (∀ a : CompactArcIndex K K', tgtDBd a.1.1 ∩ tgtV a.1.2 = tgtA a) ∧
  (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → tgtD s ∩ tgtV w = ∅) ∧
  (∀ p, IsPLCellOn 0 (tgtP p) ∅) ∧
  (∀ p : CompactMarkIndex K K', tgtDBd p.1.1 ∩ tgtEBd p.1.2 = tgtP p) ∧
  (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 s.1 → tgtDBd s ∩ tgtEBd e = ∅) ∧
  ∀ a : CompactArcIndex K K',
    tgtABd a = tgtA a ∩ ⋃ e : CompactEdgeIndex K K', tgtE e

def CompactResidualPlus
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV tgtVBd : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtE tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtD : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtA : CompactArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtP : CompactMarkIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtR tgtRBd : CompactSimplexIndex K 4 → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtX tgtXBd : CompactPatchIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtI tgtIBd : CompactEdgeArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtO tgtOBd : CompactOuterVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtQ tgtQBd : CompactOuterEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  (∀ t, IsPLCellOn 3 (tgtR t) (tgtRBd t)) ∧
  (∀ x, IsPLCellOn 2 (tgtX x) (tgtXBd x)) ∧
  (∀ i, IsPLCellOn 1 (tgtI i) (tgtIBd i)) ∧
  (∀ o, IsPLCellOn 2 (tgtO o) (tgtOBd o)) ∧
  (∀ q, IsPLCellOn 1 (tgtQ q) (tgtQBd q)) ∧
  (∀ x : CompactPatchIndex K K', tgtR x.1.1 ∩ tgtV x.1.2 = tgtX x) ∧
  (∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → tgtR t ∩ tgtV w = ∅) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    Incident s.1 t.1 → tgtR t ∩ tgtD s = tgtD s) ∧
  (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    ¬ Incident s.1 t.1 → tgtR t ∩ tgtD s = ∅) ∧
  (∀ t t', t ≠ t' → tgtR t ∩ tgtR t' ⊆ ⋃ s, tgtD s) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtR i.1.1 ∩ tgtE i.1.2 = tgtI i) ∧
  (∀ (t : CompactSimplexIndex K 4) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 t.1 → tgtR t ∩ tgtE e = ∅) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtI i ⊆ tgtEBd i.1.2) ∧
  (∀ t : CompactSimplexIndex K 4, tgtRBd t =
    (⋃ (s : CompactSimplexIndex K 3) (_ : Incident s.1 t.1), tgtD s) ∪
      ⋃ (x : CompactPatchIndex K K') (_ : x.1.1 = t), tgtX x) ∧
  (∀ i : CompactEdgeArcIndex K K', tgtIBd i =
    ⋃ (p : CompactMarkIndex K K')
      (_ : p.1.2 = i.1.2 ∧ Incident p.1.1.1 i.1.1.1), tgtP p) ∧
  (∀ x : CompactPatchIndex K K', tgtXBd x =
    (⋃ (a : CompactArcIndex K K')
      (_ : a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1), tgtA a) ∪
    ⋃ (i : CompactEdgeArcIndex K K')
      (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1), tgtI i) ∧
  (∀ (i : CompactEdgeArcIndex K K') (p : CompactMarkIndex K K'),
    p.1.2 = i.1.2 → tgtP p ⊆ tgtI i → tgtP p ⊆ tgtIBd i) ∧
  (∀ t : CompactSimplexIndex K 4, tgtR t ⊆ H t.1) ∧
  (∀ o : CompactOuterVertexIndex K K', tgtO o =
    closure (tgtVBd o.1 \ ((⋃ e, tgtE e) ∪ ⋃ x, tgtX x))) ∧
  (∀ q : CompactOuterEdgeIndex K K', tgtQ q = closure (tgtEBd q.1 \ ⋃ i, tgtI i)) ∧
  (∀ w : CompactVertexIndex K K', tgtVBd w =
    (⋃ (e : CompactEdgeIndex K K') (_ : w.1 ⊆ e.1), tgtE e) ∪
    (⋃ (x : CompactPatchIndex K K') (_ : x.1.2 = w), tgtX x) ∪
    ⋃ (o : CompactOuterVertexIndex K K') (_ : o.1 = w), tgtO o) ∧
  (∀ e : CompactEdgeIndex K K', tgtEBd e =
    (⋃ (i : CompactEdgeArcIndex K K') (_ : i.1.2 = e), tgtI i) ∪
    ⋃ (q : CompactOuterEdgeIndex K K') (_ : q.1 = e), tgtQ q) ∧
  (∀ o : CompactOuterVertexIndex K K', tgtOBd o =
    (⋃ (a : CompactArcIndex K K')
      (_ : a.1.2 = o.1 ∧
        convexHull ℝ (a.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtA a) ∪
    ⋃ (q : CompactOuterEdgeIndex K K') (_ : o.1.1 ⊆ q.1.1), tgtQ q) ∧
  ∀ q : CompactOuterEdgeIndex K K', tgtQBd q =
    ⋃ (p : CompactMarkIndex K K')
      (_ : p.1.2 = q.1 ∧
        convexHull ℝ (p.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtP p

end Invariants

section Model

theorem IsPLCellOn.isPolyhedron {d : ℕ} {S B : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLCellOn d S B) : IsPolyhedron S := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hS
  exact (isPLOn_iff_isPiecewiseAffineOn.mp hu.isPLOn).isPolyhedron_image
    (IsPLBall.isPolyhedron ⟨r, hr⟩)

theorem isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {N P : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsPLHomeomorphOn f N (f '' N))
    (hP : IsPolyhedron P) (hPN : P ⊆ N) : IsPLHomeomorphInto 3 f P := by
  have hpl : IsPiecewiseAffineOn f P := hf.isPiecewiseAffineOn.mono_of_isPolyhedron hP hPN
  have hinj : InjOn f P := hf.bijOn.injOn.mono hPN
  have hfP : IsPLHomeomorphOn f P (f '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hpl hinj.bijOn_image
  have hinv : IsPLOn 3 3 (Function.invFunOn f P) (f '' P) :=
    isPLOn_iff_isPiecewiseAffineOn.mpr hfP.isPiecewiseAffineOn_invFunOn
  exact ⟨isPLOn_iff_isPiecewiseAffineOn.mpr hpl, hinj,
    fun y hy => ⟨Function.invFunOn f P, hinv y hy, hinj.leftInvOn_invFunOn⟩⟩

theorem exists_isPLBall_subset_interior_dist_lt {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsPLBall 3 C) {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ContinuousOn h C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn p C (p '' C) ∧ p '' C ⊆ interior C ∧
        ∀ x ∈ C, dist (h (p x)) (h x) < δ := by
  classical
  obtain ⟨K, hKfin, hKC⟩ := hC.isPolyhedron.exists_simplicialComplex
  subst hKC
  have _ : Finite K.faces := hKfin.to_subtype
  have hKman : IsCombinatorialManifoldWithBoundary 3 K :=
    IsPLBall.isCombinatorialManifoldWithBoundary (n := 2) hC
  obtain ⟨f, -, hfpl, hfinj, hfmap, hfB, -, -, -, hdist⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_inward_dist_lt K hKman hh
      (continuousOn_const (c := δ)) (fun _ _ => hδ)
  have hfr := frontier_space_eq_boundaryComplex_space (n := 2) hKman
  refine ⟨f, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hC.isPolyhedron hfpl
    hfinj.bijOn_image, ?_, hdist⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← self_sdiff_frontier, hfr]
  exact ⟨hfmap hx, hfB x hx⟩

theorem isEmbedding_domRestrict_interior_of_continuousOn_injOn
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hcont : ContinuousOn h C)
    (hinj : InjOn h C) : Topology.IsEmbedding ((interior C).domRestrict h) := by
  have hCemb : Topology.IsEmbedding (C.domRestrict h) := by
    let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
    exact (hcont.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  simpa only [Set.domRestrict_eq, Function.comp_def] using
    hCemb.comp (Topology.IsEmbedding.inclusion (interior_subset : interior C ⊆ C))

end Model

end DifferentialGeometry.Topology.PiecewiseLinear
