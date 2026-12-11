/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Frame
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.Embedding
public import DifferentialGeometry.Topology.PiecewiseLinear.InwardPush

@[expose] public section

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

def boundedDim : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe → ℕ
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

def boundedCell {M : Type*} (cV : Vx → Set M) (cT : Tt → Set M) (cE : Ed → Set M)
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

theorem boundedDim_le_three (l : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe) :
    boundedDim l ≤ 3 := by
  cases l <;> simp [boundedDim]

theorem boundedDim_eq_three {l : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe}
    (hl : boundedDim l = 3) : (∃ v, l = .vertexBall v) ∨ ∃ t, l = .tetraBall t := by
  cases l <;> first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, rfl⟩
    | simp [boundedDim] at hl

def boundedEncode : BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe →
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

theorem boundedEncode_injective :
    Function.Injective (boundedEncode (Vx := Vx) (Tt := Tt) (Ed := Ed) (Fc := Fc)
      (Pa := Pa) (Ar := Ar) (Eg := Eg) (Mk := Mk) (Ov := Ov) (Oe := Oe)) := by
  intro l m hlm
  cases l <;> cases m <;>
    simp only [boundedEncode, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      and_true, true_and, and_false] at hlm <;>
    rw [hlm]

instance [Finite Vx] [Finite Tt] [Finite Ed] [Finite Fc] [Finite Pa] [Finite Ar] [Finite Eg]
    [Finite Mk] [Finite Ov] [Finite Oe] :
    Finite (BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe) :=
  Finite.of_injective _ boundedEncode_injective

end Label
section Vocabulary

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

def compactGraphSkeleton (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ t ∈ {t : Finset (EuclideanSpace ℝ (Fin 3)) | t ∈ K.faces ∧ t.card ≤ 2},
    convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))

def compactSimplexRim (t : Finset (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ s ∈ {s : Finset (EuclideanSpace ℝ (Fin 3)) | s ⊂ t},
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))

def compactCarrierSupport (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (t : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ w ∈ (t : Set (EuclideanSpace ℝ (Fin 3))),
    ⋃ s ∈ {s : Finset (EuclideanSpace ℝ (Fin 3)) | s ∈ K.faces ∧ w ∈ s},
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))

theorem compactSimplexRim_subset (t : Finset (EuclideanSpace ℝ (Fin 3))) :
    compactSimplexRim t ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) :=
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
  CompactGraphIndex K' (compactGraphSkeleton K) 1

abbrev CompactEdgeIndex
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :=
  CompactGraphIndex K' (compactGraphSkeleton K) 2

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

theorem finite_compactSimplexIndex (hK : K.faces.Finite) (k : ℕ) :
    Finite (CompactSimplexIndex K k) :=
  (hK.subset (t := {t | t ∈ K.faces ∧ t.card = k}) fun _ ht => ht.1).to_subtype

theorem finite_compactGraphIndex (hK' : K'.faces.Finite)
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) :
    Finite (CompactGraphIndex K' Γ k) :=
  (hK'.subset (t := {t | t ∈ K'.faces ∧ t.card = k ∧
    convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Γ}) fun _ ht => ht.1).to_subtype

theorem finite_compactLabelOf (hK : K.faces.Finite) (hK' : K'.faces.Finite) :
    Finite (CompactLabelOf K K') := by
  have h3 := finite_compactSimplexIndex hK 3
  have h4 := finite_compactSimplexIndex hK 4
  have hv := finite_compactGraphIndex hK' (compactGraphSkeleton K) 1
  have he := finite_compactGraphIndex hK' (compactGraphSkeleton K) 2
  infer_instance

theorem exists_face_of_compactVertexIndex (w : CompactVertexIndex K K') :
    ∃ t ∈ K.faces, (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp w.2.2.1
  have hvΓ : v ∈ compactGraphSkeleton K :=
    w.2.2.2 (subset_convexHull ℝ _ (by rw [hv]; simp))
  simp only [compactGraphSkeleton, mem_iUnion, mem_ofPred_eq, exists_prop] at hvΓ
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

def compactCutNeighborhood
    (src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ w : CompactVertexIndex K K', src (.vertexBall w)

def compactFaceTorus
    (V : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (a : CompactArcIndex K K') (_ : a.1.1 = s), V a.1.2

def compactVertexBallImage
    (c : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : CompactVertexIndex K K') : Set (EuclideanSpace ℝ (Fin 3)) :=
  g '' c (.vertexBall w)

def compactSplitDiskImage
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

def CompactCarrierControl
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ t ∈ K.faces, h '' compactCarrierSupport K t ⊆ interior (H t)) ∧
  (∀ t ∈ K.faces, ∀ y ∈ H t, ∀ z ∈ H t, dist y z < ε) ∧
  ∀ t ∈ K.faces, IsPLCellOn 3 (H t) (frontier (H t))

def compactTetraObstacle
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
        (connectedComponentIn (compactTetraObstacle tgtV fbl t)ᶜ y)

theorem compactExterior_mono
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fbl fbl' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : ∀ s, fbl s ⊆ fbl' s) (hext : CompactExterior K K' h tgtV fbl') :
    CompactExterior K K' h tgtV fbl := by
  intro t w hw y hy hb
  have hobs : compactTetraObstacle tgtV fbl t ⊆
      compactTetraObstacle tgtV fbl' t :=
    union_subset_union Subset.rfl (iUnion₂_mono fun s _ => hsub s)
  exact hext t w hw y hy
    (hb.subset (connectedComponentIn_mono y (compl_subset_compl.mpr hobs)))

end Vocabulary

section FirstHomology

variable {Y : Type} [TopologicalSpace Y]

theorem carriesIntegralFirstHomologyOnto_self (T : Set Y) :
    CarriesFirstHomologyOnto T T := by
  refine ⟨Subset.rfl, fun hJT => ?_⟩
  have hid : (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(T, T)) = ContinuousMap.id T :=
    ContinuousMap.ext fun _ => rfl
  rw [hid, integralSingularHomologyMap_id]
  exact fun x => ⟨x, rfl⟩

end FirstHomology

section Invariants

variable {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

noncomputable def compactTraceComponents
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
  (fun y => connectedComponentIn (fblBd s ∩ frontier (⋃ w, tgtV w)) y) ''
    (fblBd s ∩ frontier (⋃ w, tgtV w))

noncomputable def compactTraceCount
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  (compactTraceComponents tgtV fblBd s).ncard

noncomputable def compactCrossingCount
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  (fblBd s ∩ ⋃ e : CompactEdgeIndex K K', tgtEBd e).ncard

noncomputable def compactFaceBallRank
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (s : CompactSimplexIndex K 3) : ℕ :=
  compactTraceCount tgtV fblBd s + compactCrossingCount tgtEBd fblBd s

theorem compactFaceBallRank_congr
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3} (hs : fblBd s = fblBd' s) :
    compactFaceBallRank tgtV tgtEBd fblBd s =
      compactFaceBallRank tgtV tgtEBd fblBd' s := by
  simp only [compactFaceBallRank, compactTraceCount,
    compactCrossingCount, compactTraceComponents, hs]

theorem compactFaceBallRank_lt_of_compression
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3}
    (hc : compactTraceCount tgtV fblBd' s + 1 ≤ compactTraceCount tgtV fblBd s)
    (hp : compactCrossingCount tgtEBd fblBd' s ≤
      compactCrossingCount tgtEBd fblBd s) :
    compactFaceBallRank tgtV tgtEBd fblBd' s <
      compactFaceBallRank tgtV tgtEBd fblBd s := by
  simp only [compactFaceBallRank]
  omega

theorem compactFaceBallRank_lt_of_bigonSlide
    {tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {fblBd fblBd' : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {s : CompactSimplexIndex K 3}
    (hc : compactTraceCount tgtV fblBd' s = compactTraceCount tgtV fblBd s)
    (hp : compactCrossingCount tgtEBd fblBd' s + 2 =
      compactCrossingCount tgtEBd fblBd s) :
    compactFaceBallRank tgtV tgtEBd fblBd' s <
      compactFaceBallRank tgtV tgtEBd fblBd s := by
  simp only [compactFaceBallRank]
  omega

end Invariants

section Frames

structure CompactCutFrameData (C : Set (EuclideanSpace ℝ (Fin 3)))
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src srcBd : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  carrierEq : K.space = C
  facesFinite : K.faces.Finite
  targetFacesFinite : K'.faces.Finite
  isCombinatorialManifoldWithBoundary : IsCombinatorialManifoldWithBoundary 3 K
  isSubdivision : IsSubdivision K' K
  linkCondition : CompactLinkCondition K
  isPLCellOn : (∀ l, IsPLCellOn (boundedDim l) (src l) (srcBd l))
  boundaryEq : (∀ l, srcBd l = ⋃ m ∈ faceCellsInCarrier src l \ {l}, src m)
  interEq :
    (∀ l m, src l ∩ src m = ⋃ k ∈ faceCellsInCarrier src l ∩ faceCellsInCarrier src m, src k)
  subsetImpEqOrLt : (∀ l m, src m ⊆ src l → m = l ∨ boundedDim m < boundedDim l)
  iUnionEq : (⋃ l, src l) = C ∪ compactCutNeighborhood src
  faceArcEq : (∀ a : CompactArcIndex K K',
    src (.faceArc a) = src (.vertexBall a.1.2) ∩ src (.faceDisk a.1.1))
  markedPointEq : (∀ p : CompactMarkIndex K K',
    src (.markedPoint p) = src (.splitDisk p.1.2) ∩ src (.faceDisk p.1.1))
  patchEq : (∀ x : CompactPatchIndex K K',
    src (.patch x) = src (.tetraBall x.1.1) ∩ src (.vertexBall x.1.2))
  edgeArcEq : (∀ i : CompactEdgeArcIndex K K',
    src (.edgeArc i) = src (.tetraBall i.1.1) ∩ src (.splitDisk i.1.2))
  outerFaceEq : (∀ o : CompactOuterVertexIndex K K', src (.outerFace o) =
    closure (srcBd (.vertexBall o.1) \
      (C ∪ ⋃ e : CompactEdgeIndex K K', src (.splitDisk e))))
  outerArcEq : (∀ q : CompactOuterEdgeIndex K K',
    src (.outerArc q) = closure (srcBd (.splitDisk q.1) \ C))
  faceDiskEq : (∀ s : CompactSimplexIndex K 3, src (.faceDisk s) =
    closure (convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      compactCutNeighborhood src))
  tetraBallEq : (∀ t : CompactSimplexIndex K 4, src (.tetraBall t) =
    closure (convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 3))) \
      compactCutNeighborhood src))
  faceDiskInterVertexBallEqEmpty : (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → src (.faceDisk s) ∩ src (.vertexBall w) = ∅)
  faceDiskInterSplitDiskEqEmpty : (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 s.1 → src (.faceDisk s) ∩ src (.splitDisk e) = ∅)
  tetraBallInterVertexBallEqEmpty : (∀ (t : CompactSimplexIndex K 4) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 t.1 → src (.tetraBall t) ∩ src (.vertexBall w) = ∅)
  tetraBallInterSplitDiskEqEmpty : (∀ (t : CompactSimplexIndex K 4) (e : CompactEdgeIndex K K'),
    ¬ Incident e.1 t.1 → src (.tetraBall t) ∩ src (.splitDisk e) = ∅)
  existsDimThreeSuperset : (∀ l, ∃ m, boundedDim m = 3 ∧ src l ⊆ src m)
  vertexBallSubset : (∀ w : CompactVertexIndex K K',
    (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ src (.vertexBall w))
  vertexBallInterSplitDiskNonemptyImpSubset :
    (∀ (w : CompactVertexIndex K K') (e : CompactEdgeIndex K K'),
      (src (.vertexBall w) ∩ src (.splitDisk e)).Nonempty → w.1 ⊆ e.1)
  splitDiskEqVertexBallInter :
    (∀ e : CompactEdgeIndex K K', ∃ w w' : CompactVertexIndex K K', w ≠ w' ∧
      (e.1 : Set (EuclideanSpace ℝ (Fin 3))) =
        (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ∪ (w'.1 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      src (.splitDisk e) = src (.vertexBall w) ∩ src (.vertexBall w'))
  faceDiskSubsetTetraBall : (∀ (t : CompactSimplexIndex K 4) (s : CompactSimplexIndex K 3),
    Incident s.1 t.1 → src (.faceDisk s) ⊆ src (.tetraBall t))
  existsIncidentTetraBall : ∀ s : CompactSimplexIndex K 3, ∃ t : CompactSimplexIndex K 4,
    Incident s.1 t.1

structure CompactGraphFrameData (V : Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (src : CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cutNeighborhoodSubset : compactCutNeighborhood src ⊆ V
  isPLHomeomorphOn : IsPLHomeomorphOn f₁ (compactCutNeighborhood src)
    (f₁ '' compactCutNeighborhood src)
  imageMemNhdsSet : f₁ '' compactCutNeighborhood src ∈ nhdsSet (h '' compactGraphSkeleton K)
  distLt : (∀ x ∈ compactCutNeighborhood src, dist (f₁ x) (h x) < ε / 3)
  vertexBallImageSubset :
    (∀ w : CompactVertexIndex K K', h '' (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      interior (compactVertexBallImage src f₁ w))
  splitDiskImageInterFaceNonemptyImpIncident :
    (∀ (e : CompactEdgeIndex K K') (s : CompactSimplexIndex K 3),
      (compactSplitDiskImage src f₁ e ∩
        h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
        Incident e.1 s.1)
  vertexBallImageInterFaceNonemptyImpIncident :
    (∀ (w : CompactVertexIndex K K') (s : CompactSimplexIndex K 3),
      (compactVertexBallImage src f₁ w ∩
        h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
        Incident w.1 s.1)
  rimImageSubsetFaceTorus : (∀ s : CompactSimplexIndex K 3, h '' compactSimplexRim s.1 ⊆
    interior (compactFaceTorus (compactVertexBallImage src f₁) s))
  nestedSolidTorus : (∀ s : CompactSimplexIndex K 3, ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3)),
    IsTopologicalSolidTorus S₁ ∧ IsTopologicalSolidTorus S₂ ∧
    IsCombinatorialSolidTorus
      (compactFaceTorus (compactVertexBallImage src f₁) s) ∧
    S₁ ⊆ interior (compactFaceTorus (compactVertexBallImage src f₁) s) ∧
    compactFaceTorus (compactVertexBallImage src f₁) s ⊆ interior S₂ ∧
    IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) ∧
    IsSpine S₁ (h '' compactSimplexRim s.1))
  vertexBallUnionSubset : (∀ (w : CompactVertexIndex K K') (t : Finset (EuclideanSpace ℝ (Fin 3))),
    t ∈ K.faces → (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) →
    h '' src (.vertexBall w) ∪ compactVertexBallImage src f₁ w ⊆ interior (H t))
  exterior : CompactExterior K K' h (compactVertexBallImage src f₁)
    (fun s => h '' convexHull ℝ (s.1 : Set (EuclideanSpace ℝ (Fin 3))))

structure CompactFaceBallInvariantsData
    (K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtV : CompactVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (tgtEBd : CompactEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
    (fbl fblBd : CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isPLCellOn : (∀ s, IsPLCellOn 3 (fbl s) (fblBd s))
  rimImageSubset : (∀ s : CompactSimplexIndex K 3,
    h '' compactSimplexRim s.1 ⊆ interior (fbl s))
  vertexBallInterEqEmpty : (∀ (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K'),
    ¬ Incident w.1 s.1 → fbl s ∩ tgtV w = ∅)
  overlap : (∀ s s', s ≠ s' → fbl s ∩ fbl s' ⊆ interior (⋃ w, tgtV w))
  traceCrossing : (∀ s, ∀ y ∈ fblBd s ∩ frontier (⋃ w, tgtV w),
    HasPLCrossingAt (fblBd s) (frontier (⋃ w, tgtV w)) y)
  edgeCrossing : (∀ (s : CompactSimplexIndex K 3) (e : CompactEdgeIndex K K'),
    ∀ y ∈ fblBd s ∩ tgtEBd e,
      HasPLCurveCrossingOnAt (frontier (⋃ w, tgtV w))
        (fblBd s ∩ frontier (⋃ w, tgtV w)) (tgtEBd e) y)
  traceCarrying : (∀ s, CarriesFirstHomologyOnto
    (fblBd s ∩ frontier (compactFaceTorus tgtV s)) (compactFaceTorus tgtV s))
  edgeCrossingsFinite : (∀ s, (fblBd s ∩ ⋃ e : CompactEdgeIndex K K', tgtEBd e).Finite)
  traceComponentsFinite : (∀ s, (compactTraceComponents tgtV fblBd s).Finite)
  faceBallSubsetEnvelope : (∀ (s : CompactSimplexIndex K 3) (t : CompactSimplexIndex K 4),
    Incident s.1 t.1 → fbl s ⊆ interior (H t.1))
  exterior : CompactExterior K K' h tgtV fbl

end Frames

end DifferentialGeometry.Topology.PiecewiseLinear
