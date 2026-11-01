import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcAnnulus
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcFaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcTraceComponents
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponentsEIM

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
  {Pr : PreparedGraphManifoldRows W E} {safe : ProducerSafeNeighbourhoods Pr.rows}
  {V : VertexLayer W} {vlink : VertexModelLink Pr.rows V} {O : PortLayer W E V}
  {circ' : CircleRegion W} {S : SeamLayer W V circ'} {F : FaceLayer W E V S O}
  {N : Pr.rows.SharedFace → TopologicalSpace.Opens W.Carrier}

abbrev PFace (F : FaceLayer W E V S O) : Type :=
  {f : Fin F.faceCount // F.faceKind f = .partitioned}

noncomputable instance instFintypePFace : Fintype (PFace F) :=
  Fintype.ofFinite _

def AdaptedEdgeRimWithLocalCorners.traceIdx (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) : Fin A.circ.definingCount :=
  A.defIndex (sf.resLabel f)

def AdaptedEdgeRimWithLocalCorners.fArcN (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) : ℕ :=
  (A.circ.exists_trace_arcs_loops (A.traceIdx sf f)).choose

def AdaptedEdgeRimWithLocalCorners.fLoopN (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) : ℕ :=
  (A.circ.exists_trace_arcs_loops (A.traceIdx sf f)).choose_spec.choose

def AdaptedEdgeRimWithLocalCorners.fArc (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) :
    Fin (A.fArcN sf f) → Icc (0 : ℝ) 1 → A.circ.Base :=
  (A.circ.exists_trace_arcs_loops (A.traceIdx sf f)).choose_spec.choose_spec.choose

def AdaptedEdgeRimWithLocalCorners.fLoop (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) :
    Fin (A.fLoopN sf f) → Circle → A.circ.Base :=
  (A.circ.exists_trace_arcs_loops
    (A.traceIdx sf f)).choose_spec.choose_spec.choose_spec.choose

theorem AdaptedEdgeRimWithLocalCorners.fArc_spec (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) :
    (∀ a, IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (A.fArc sf f a)) ∧
      (∀ a, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (A.fLoop sf f a)) ∧
      (Pairwise fun a a' =>
        Disjoint (range (A.fArc sf f a)) (range (A.fArc sf f a'))) ∧
      (Pairwise fun a a' =>
        Disjoint (range (A.fLoop sf f a)) (range (A.fLoop sf f a'))) ∧
      (∀ a a', Disjoint (range (A.fArc sf f a)) (range (A.fLoop sf f a'))) ∧
      (⋃ a, range (A.fArc sf f a)) ∪ (⋃ a, range (A.fLoop sf f a)) =
        A.circ.traceSet (A.traceIdx sf f) ∧
      (∀ a t, A.circ.traceBd (A.traceIdx sf f) (A.fArc sf f a t) ↔
        (t = iccEnd false ∨ t = iccEnd true)) ∧
      ∀ a z, ¬ A.circ.traceBd (A.traceIdx sf f) (A.fLoop sf f a z) :=
  (A.circ.exists_trace_arcs_loops
    (A.traceIdx sf f)).choose_spec.choose_spec.choose_spec.choose_spec

theorem AdaptedEdgeRimWithLocalCorners.range_fArc_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) (a : Fin (A.fArcN sf f)) :
    range (A.fArc sf f a) ⊆ A.circ.traceSet (A.traceIdx sf f) := by
  rw [← (A.fArc_spec sf f).2.2.2.2.2.1]
  exact fun x hx => Or.inl (mem_iUnion.2 ⟨a, hx⟩)

theorem AdaptedEdgeRimWithLocalCorners.range_fLoop_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F)
    (a : Fin (A.fLoopN sf f)) :
    range (A.fLoop sf f a) ⊆ A.circ.traceSet (A.traceIdx sf f) := by
  rw [← (A.fArc_spec sf f).2.2.2.2.2.1]
  exact fun x hx => Or.inr (mem_iUnion.2 ⟨a, hx⟩)

abbrev AdaptedEdgeRimWithLocalCorners.ArcIdx (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) : Type :=
  Σ f : PFace F, Fin (A.fArcN sf f)

abbrev AdaptedEdgeRimWithLocalCorners.LoopIdx (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) : Type :=
  Σ f : PFace F, Fin (A.fLoopN sf f)

theorem AdaptedEdgeRimWithLocalCorners.arc_range_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) {p q : A.ArcIdx sf} (hpq : p ≠ q) :
    Disjoint (range (A.fArc sf p.1 p.2)) (range (A.fArc sf q.1 q.2)) := by
  obtain ⟨f, a⟩ := p
  obtain ⟨f', a'⟩ := q
  by_cases hff : f = f'
  · subst hff
    have haa : a ≠ a' := fun h => hpq (h ▸ rfl)
    exact (A.fArc_spec sf f).2.2.1 haa
  · exact (A.traceSet_disjoint sf hff).mono (A.range_fArc_subset sf f a)
      (A.range_fArc_subset sf f' a')

theorem AdaptedEdgeRimWithLocalCorners.loop_range_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) {p q : A.LoopIdx sf} (hpq : p ≠ q) :
    Disjoint (range (A.fLoop sf p.1 p.2)) (range (A.fLoop sf q.1 q.2)) := by
  obtain ⟨f, a⟩ := p
  obtain ⟨f', a'⟩ := q
  by_cases hff : f = f'
  · subst hff
    have haa : a ≠ a' := fun h => hpq (h ▸ rfl)
    exact (A.fArc_spec sf f).2.2.2.1 haa
  · exact (A.traceSet_disjoint sf hff).mono (A.range_fLoop_subset sf f a)
      (A.range_fLoop_subset sf f' a')

theorem AdaptedEdgeRimWithLocalCorners.arc_loop_range_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (p : A.ArcIdx sf) (q : A.LoopIdx sf) :
    Disjoint (range (A.fArc sf p.1 p.2)) (range (A.fLoop sf q.1 q.2)) := by
  obtain ⟨f, a⟩ := p
  obtain ⟨f', a'⟩ := q
  by_cases hff : f = f'
  · subst hff
    exact (A.fArc_spec sf f).2.2.2.2.1 a a'
  · exact (A.traceSet_disjoint sf hff).mono (A.range_fArc_subset sf f a)
      (A.range_fLoop_subset sf f' a')

def AdaptedEdgeRimWithLocalCorners.gArc (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    Icc (0 : ℝ) 1 → A.circ.Base :=
  A.fArc sf ((Fintype.equivFin _).symm j).1 ((Fintype.equivFin _).symm j).2

def AdaptedEdgeRimWithLocalCorners.gLoop (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    Circle → A.circ.Base :=
  A.fLoop sf ((Fintype.equivFin _).symm j).1 ((Fintype.equivFin _).symm j).2

def AdaptedEdgeRimWithLocalCorners.gArcOwner (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    PFace F :=
  ((Fintype.equivFin _).symm j).1

def AdaptedEdgeRimWithLocalCorners.gLoopOwner (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    PFace F :=
  ((Fintype.equivFin _).symm j).1

theorem AdaptedEdgeRimWithLocalCorners.gArc_embedding (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 2) ∞ (A.gArc sf j) :=
  (A.fArc_spec sf _).1 _

theorem AdaptedEdgeRimWithLocalCorners.gLoop_embedding (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (A.gLoop sf j) :=
  (A.fArc_spec sf _).2.1 _

theorem AdaptedEdgeRimWithLocalCorners.range_gArc_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    range (A.gArc sf j) ⊆ A.circ.traceSet (A.traceIdx sf (A.gArcOwner sf j)) :=
  A.range_fArc_subset sf _ _

theorem AdaptedEdgeRimWithLocalCorners.range_gLoop_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    range (A.gLoop sf j) ⊆
      A.circ.traceSet (A.traceIdx sf (A.gLoopOwner sf j)) :=
  A.range_fLoop_subset sf _ _

theorem AdaptedEdgeRimWithLocalCorners.gArc_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) :
    Pairwise fun j j' : Fin (Fintype.card (A.ArcIdx sf)) =>
      Disjoint (range (A.gArc sf j)) (range (A.gArc sf j')) := fun _ _ h =>
  A.arc_range_disjoint sf ((Fintype.equivFin _).symm.injective.ne h)

theorem AdaptedEdgeRimWithLocalCorners.gLoop_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) :
    Pairwise fun j j' : Fin (Fintype.card (A.LoopIdx sf)) =>
      Disjoint (range (A.gLoop sf j)) (range (A.gLoop sf j')) := fun _ _ h =>
  A.loop_range_disjoint sf ((Fintype.equivFin _).symm.injective.ne h)

theorem AdaptedEdgeRimWithLocalCorners.gArc_gLoop_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf)))
    (j' : Fin (Fintype.card (A.LoopIdx sf))) :
    Disjoint (range (A.gArc sf j)) (range (A.gLoop sf j')) :=
  A.arc_loop_range_disjoint sf _ _

theorem AdaptedEdgeRimWithLocalCorners.mem_traceSet_cases (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) {c : A.circ.Base}
    (hc : c ∈ A.circ.traceSet (A.traceIdx sf f)) :
    (∃ j, A.gArcOwner sf j = f ∧ c ∈ range (A.gArc sf j)) ∨
      ∃ j, A.gLoopOwner sf j = f ∧ c ∈ range (A.gLoop sf j) := by
  rw [← (A.fArc_spec sf f).2.2.2.2.2.1] at hc
  rcases hc with hc | hc
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hc
    refine Or.inl ⟨Fintype.equivFin _ ⟨f, a⟩, ?_, ?_⟩
    · unfold Decomposition.AdaptedEdgeRimWithLocalCorners.gArcOwner
      rw [Equiv.symm_apply_apply]
    · unfold Decomposition.AdaptedEdgeRimWithLocalCorners.gArc
      rw [Equiv.symm_apply_apply]
      exact ha
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hc
    refine Or.inr ⟨Fintype.equivFin _ ⟨f, a⟩, ?_, ?_⟩
    · unfold Decomposition.AdaptedEdgeRimWithLocalCorners.gLoopOwner
      rw [Equiv.symm_apply_apply]
    · unfold Decomposition.AdaptedEdgeRimWithLocalCorners.gLoop
      rw [Equiv.symm_apply_apply]
      exact ha

theorem AdaptedEdgeRimWithLocalCorners.traceBd_gArc_iff (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf)))
    {t : Icc (0 : ℝ) 1} :
    A.circ.traceBd (A.traceIdx sf (A.gArcOwner sf j)) (A.gArc sf j t) ↔
      (t = iccEnd false ∨ t = iccEnd true) :=
  (A.fArc_spec sf _).2.2.2.2.2.2.1 _ t

theorem AdaptedEdgeRimWithLocalCorners.not_traceBd_gLoop (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf)))
    (z : Circle) :
    ¬ A.circ.traceBd (A.traceIdx sf (A.gLoopOwner sf j)) (A.gLoop sf j z) :=
  (A.fArc_spec sf _).2.2.2.2.2.2.2 _ z

theorem AdaptedEdgeRimWithLocalCorners.exists_arcEnd (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (j : Fin (Fintype.card (A.ArcIdx sf))) (e : Bool) :
    ∃ hb : Fin A.edges.handleCount × Bool,
      A.gArc sf j (iccEnd e) = A.cornerPt hb.1 hb.2 ∧
        HE.handleFace hb.1 hb.2 = (A.gArcOwner sf j).1 :=
  A.exists_handle_of_traceBd sf HE (A.gArcOwner sf j)
    (A.range_gArc_subset sf j ⟨_, rfl⟩)
    ((A.traceBd_gArc_iff sf j).2 (by cases e <;> simp))

def AdaptedEdgeRimWithLocalCorners.arcEnd (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (j : Fin (Fintype.card (A.ArcIdx sf))) (e : Bool) : Fin A.edges.handleCount × Bool :=
  (A.exists_arcEnd sf HE j e).choose

theorem AdaptedEdgeRimWithLocalCorners.gArc_end (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (j : Fin (Fintype.card (A.ArcIdx sf))) (e : Bool) :
    A.gArc sf j (iccEnd e) =
      A.cornerPt (A.arcEnd sf HE j e).1 (A.arcEnd sf HE j e).2 :=
  (A.exists_arcEnd sf HE j e).choose_spec.1

theorem AdaptedEdgeRimWithLocalCorners.arcEnd_face (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (j : Fin (Fintype.card (A.ArcIdx sf))) (e : Bool) :
    HE.handleFace (A.arcEnd sf HE j e).1 (A.arcEnd sf HE j e).2 =
      (A.gArcOwner sf j).1 :=
  (A.exists_arcEnd sf HE j e).choose_spec.2

theorem AdaptedEdgeRimWithLocalCorners.arcEnd_bijective (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F) :
    Bijective fun p : Fin (Fintype.card (A.ArcIdx sf)) × Bool =>
      A.arcEnd sf HE p.1 p.2 := by
  constructor
  · rintro ⟨j, e⟩ ⟨j', e'⟩ h
    change A.arcEnd sf HE j e = A.arcEnd sf HE j' e' at h
    have hp : A.gArc sf j (iccEnd e) = A.gArc sf j' (iccEnd e') := by
      rw [A.gArc_end, A.gArc_end, h]
    have hjj : j = j' := by
      by_contra hne
      exact Set.disjoint_left.1 (A.gArc_disjoint sf hne) ⟨_, rfl⟩ ⟨_, hp.symm⟩
    subst hjj
    have hee := (A.gArc_embedding sf j).isEmbedding.injective hp
    rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_injective hee]
  · rintro ⟨h, b⟩
    have hc := A.cornerPt_mem_traceSet sf HE h b
    rcases A.mem_traceSet_cases sf (HE.pface h b) hc with
      ⟨j, hj, t, ht⟩ | ⟨j, hj, z, hz⟩
    · have hbd := A.traceBd_cornerPt (sf.resLabel (HE.pface h b)) h b
      rw [← ht] at hbd
      have hbd' : A.circ.traceBd (A.traceIdx sf (A.gArcOwner sf j))
          (A.gArc sf j t) := by
        rw [hj]
        exact hbd
      obtain ⟨e, rfl⟩ : ∃ e, t = iccEnd e := by
        rcases (A.traceBd_gArc_iff sf j).1 hbd' with h0 | h1
        · exact ⟨false, h0⟩
        · exact ⟨true, h1⟩
      refine ⟨(j, e), ?_⟩
      apply A.cornerPt_injective
      change A.cornerPt (A.arcEnd sf HE j e).1 (A.arcEnd sf HE j e).2 =
        A.cornerPt h b
      rw [← A.gArc_end, ht]
    · exfalso
      have hbd := A.traceBd_cornerPt (sf.resLabel (HE.pface h b)) h b
      rw [← hz] at hbd
      refine A.not_traceBd_gLoop sf j z ?_
      rw [hj]
      exact hbd

def AdaptedEdgeRimWithLocalCorners.arcEndEquiv (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F) :
    Fin (Fintype.card (A.ArcIdx sf)) × Bool ≃ Fin A.edges.handleCount × Bool :=
  Equiv.ofBijective _ (A.arcEnd_bijective sf HE)

def AdaptedEdgeRimWithLocalCorners.handleArc (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (h : Fin A.edges.handleCount) (b : Bool) : Fin (Fintype.card (A.ArcIdx sf)) :=
  ((A.arcEndEquiv sf HE).symm (h, b)).1

theorem AdaptedEdgeRimWithLocalCorners.arcEnd_handleArc (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.arcEnd sf HE (A.handleArc sf HE h b)
      ((A.arcEndEquiv sf HE).symm (h, b)).2 = (h, b) :=
  (A.arcEndEquiv sf HE).apply_symm_apply (h, b)

theorem AdaptedEdgeRimWithLocalCorners.cornerPt_eq_gArc (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.cornerPt h b = A.gArc sf (A.handleArc sf HE h b)
      (iccEnd ((A.arcEndEquiv sf HE).symm (h, b)).2) := by
  rw [A.gArc_end, A.arcEnd_handleArc]

def AdaptedEdgeRimWithLocalCorners.gArcFace (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    Set W.Carrier :=
  Subtype.val '' (A.circ.proj ⁻¹' range (A.gArc sf j))

def AdaptedEdgeRimWithLocalCorners.gLoopFace (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    Set W.Carrier :=
  Subtype.val '' (A.circ.proj ⁻¹' range (A.gLoop sf j))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion.disjoint_tube (R : CircleRegion W) {K K' : Set R.Base}
    (h : Disjoint K K') :
    Disjoint (Subtype.val '' (R.proj ⁻¹' K)) (Subtype.val '' (R.proj ⁻¹' K')) :=
  (disjoint_image_iff Subtype.val_injective).2 (h.preimage _)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion.fibre_subset_tube (R : CircleRegion W) {K : Set R.Base} {c : R.Base}
    (hc : c ∈ K) : R.fibre c ⊆ Subtype.val '' (R.proj ⁻¹' K) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  rw [mem_preimage, show R.proj y = c from hy]
  exact hc

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion.tube_subset_region (R : CircleRegion W) {K : Set R.Base}
    (hK : K ⊆ R.cornerBase) : Subtype.val '' (R.proj ⁻¹' K) ⊆ R.region :=
  image_mono (preimage_mono hK)

theorem AdaptedEdgeRimWithLocalCorners.gArcFace_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.ArcIdx sf))) :
    A.gArcFace sf j ⊆ F.face (A.gArcOwner sf j).1 ∩ A.circ.region := by
  rw [A.face_inter_region sf]
  exact image_mono (preimage_mono (A.range_gArc_subset sf j))

theorem AdaptedEdgeRimWithLocalCorners.gLoopFace_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (j : Fin (Fintype.card (A.LoopIdx sf))) :
    A.gLoopFace sf j ⊆ F.face (A.gLoopOwner sf j).1 ∩ A.circ.region := by
  rw [A.face_inter_region sf]
  exact image_mono (preimage_mono (A.range_gLoop_subset sf j))

theorem AdaptedEdgeRimWithLocalCorners.face_inter_region_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (f : PFace F) :
    F.face f.1 ∩ A.circ.region ⊆
      (⋃ (j : Fin (Fintype.card (A.ArcIdx sf))) (_ : (A.gArcOwner sf j).1 = f.1),
          A.gArcFace sf j) ∪
        ⋃ (j : Fin (Fintype.card (A.LoopIdx sf))) (_ : (A.gLoopOwner sf j).1 = f.1),
          A.gLoopFace sf j := by
  rw [A.face_inter_region sf]
  rintro _ ⟨y, hy, rfl⟩
  rcases A.mem_traceSet_cases sf f hy with ⟨j, hj, hjy⟩ | ⟨j, hj, hjy⟩
  · exact Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨congrArg Subtype.val hj, y, hjy, rfl⟩⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨congrArg Subtype.val hj, y, hjy, rfl⟩⟩)

theorem AdaptedEdgeRimWithLocalCorners.endDisk_inter_gArcFace (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (h : Fin A.edges.handleCount) (b : Bool)
    (j : Fin (Fintype.card (A.ArcIdx sf))) :
    (A.edges.handle h).endDisk b ∩ A.gArcFace sf j ⊆
      A.circ.fibre (A.cornerPt h b) := by
  rintro x ⟨hxd, hxa⟩
  rw [← A.endDisk_inter_region]
  exact ⟨hxd, (A.gArcFace_subset sf j hxa).2⟩

theorem AdaptedEdgeRimWithLocalCorners.endDisk_inter_gLoopFace (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (h : Fin A.edges.handleCount) (b : Bool)
    (j : Fin (Fintype.card (A.LoopIdx sf))) :
    (A.edges.handle h).endDisk b ∩ A.gLoopFace sf j ⊆
      A.circ.fibre (A.cornerPt h b) := by
  rintro x ⟨hxd, hxa⟩
  rw [← A.endDisk_inter_region]
  exact ⟨hxd, (A.gLoopFace_subset sf j hxa).2⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion.mem_of_fibre_tube (R : CircleRegion W) {K : Set R.Base} {c : R.Base}
    {x : W.Carrier} (hxf : x ∈ R.fibre c) (hxK : x ∈ Subtype.val '' (R.proj ⁻¹' K)) :
    c ∈ K := by
  obtain ⟨y, hy, rfl⟩ := hxf
  obtain ⟨y', hy', hyy⟩ := hxK
  have : y' = y := Subtype.ext hyy
  subst this
  rw [← show R.proj y' = c from hy]
  exact hy'

theorem AdaptedEdgeRimWithLocalCorners.endDisk_arcEnd_inter (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (j : Fin (Fintype.card (A.ArcIdx sf))) (e : Bool) :
    (A.edges.handle (A.arcEnd sf HE j e).1).endDisk (A.arcEnd sf HE j e).2 ∩
        A.gArcFace sf j = A.circ.fibre (A.gArc sf j (iccEnd e)) := by
  apply Subset.antisymm
  · rw [A.gArc_end]
    exact A.endDisk_inter_gArcFace sf _ _ j
  · intro x hx
    have hx' := hx
    rw [A.gArc_end, ← A.endDisk_inter_region] at hx'
    exact ⟨hx'.1, A.circ.fibre_subset_tube (K := range (A.gArc sf j)) ⟨_, rfl⟩ hx⟩

theorem exists_arcLayer (Pr : PreparedGraphManifoldRows W E)
    (safe : ProducerSafeNeighbourhoods Pr.rows) (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (V : VertexLayer W) (vlink : VertexModelLink Pr.rows V)
    (O : PortLayer W E V) (S : SeamLayer W V A.circ) (F : FaceLayer W E V S O)
    (sf : SeamFacesLink Pr.rows V vlink O S F safe.shared)
    (HE : HandleEndLayer W V A.edges F) :
    Nonempty (ArcLayer W A.edges A.circ F HE A.rims) := by
  classical
  choose ann hannC hannI hannR hannP using fun j : Fin (Fintype.card (A.ArcIdx sf)) =>
    A.circ.exists_annulus (A.gArc sf j) (A.gArc_embedding sf j).contMDiff.continuous
      (A.gArc_embedding sf j).isEmbedding.injective
  refine ⟨{
    arcFaceCount := Fintype.card (A.ArcIdx sf)
    arcFace := A.gArcFace sf
    arcOwner := fun j => (A.gArcOwner sf j).1
    arcOwner_kind := fun j => (A.gArcOwner sf j).2
    arcBase := A.gArc sf
    arcBase_embedding := A.gArc_embedding sf
    arcFace_eq := fun j => rfl
    arcDefining := fun j => A.traceIdx sf (A.gArcOwner sf j)
    arcBase_defining := fun j t => (A.range_gArc_subset sf j ⟨t, rfl⟩).2
    arcAnnulus := ann
    arcAnnulus_continuous := hannC
    arcAnnulus_injective := hannI
    arcAnnulus_range := hannR
    arcAnnulus_proj := hannP
    loopFaceCount := Fintype.card (A.LoopIdx sf)
    loopFace := A.gLoopFace sf
    loopOwner := fun j => (A.gLoopOwner sf j).1
    loopOwner_kind := fun j => (A.gLoopOwner sf j).2
    loopBase := A.gLoop sf
    loopBase_embedding := A.gLoop_embedding sf
    loopFace_eq := fun j => rfl
    loopDefining := fun j => A.traceIdx sf (A.gLoopOwner sf j)
    loopBase_defining := fun j z => (A.range_gLoop_subset sf j ⟨z, rfl⟩).2
    loopFace_closed := fun j => ?_
    loopFace_nonempty := fun j => ?_
    arcFace_disjoint := fun j j' hjj => A.circ.disjoint_tube (A.gArc_disjoint sf hjj)
    loopFace_disjoint := fun j j' hjj => A.circ.disjoint_tube (A.gLoop_disjoint sf hjj)
    arc_loop_disjoint := fun j j' => A.circ.disjoint_tube (A.gArc_gLoop_disjoint sf j j')
    face_partition := fun f hf => ?_
    face_region_inter := fun f hf => ?_
    handleArc := A.handleArc sf HE
    handleArc_owner := fun h b => ?_
    handleArc_meets := fun h b j hj => ?_
    endDisk_loop_disjoint := fun h b j => ?_
    endDisk_rim := fun h b => ?_
    arcEnd := A.arcEnd sf HE
    arcEnd_arc := fun j e => ?_
    arcEnd_injective := fun j e e' hee => ?_
    arcEnd_surjective := fun h b => ⟨((A.arcEndEquiv sf HE).symm (h, b)).2,
      A.arcEnd_handleArc sf HE h b⟩
    arcAnnulus_end := fun j e => ?_
    arcBase_end := fun j e => A.gArc_end sf HE j e }⟩
  · change IsClosed (Subtype.val '' (A.circ.proj ⁻¹' range (A.gLoop sf j)))
    rw [A.tube_eq]
    refine (Pr.rows.circle.isCompact_tube ?_).isClosed
    exact (isCompact_range (A.gLoop_embedding sf j).contMDiff.continuous).image
      A.labelled.circleLink.ι_isOpenEmbedding.continuous
  · obtain ⟨x, hx⟩ := A.circ.fibre_nonempty (A.gLoop sf j 1)
    exact ⟨x, A.circ.fibre_subset_tube (K := range (A.gLoop sf j)) ⟨1, rfl⟩ hx⟩
  · apply Subset.antisymm
    · refine union_subset (union_subset ?_ ?_) ?_
      · intro x hx
        obtain ⟨h, hx⟩ := mem_iUnion.1 hx
        obtain ⟨b, hx⟩ := mem_iUnion.1 hx
        obtain ⟨hhb, hx⟩ := mem_iUnion.1 hx
        rw [← hhb]
        exact HE.handleEnd_face h b hx
      · intro x hx
        obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨hj, hx⟩ := mem_iUnion.1 hx
        have := (A.gArcFace_subset sf j hx).1
        rw [hj] at this
        exact this
      · intro x hx
        obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨hj, hx⟩ := mem_iUnion.1 hx
        have := (A.gLoopFace_subset sf j hx).1
        rw [hj] at this
        exact this
    · intro x hx
      by_cases hxr : x ∈ A.circ.region
      · rcases A.face_inter_region_subset sf ⟨f, hf⟩ ⟨hx, hxr⟩ with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · exact Or.inl (Or.inl (A.face_diff_region_subset sf HE ⟨f, hf⟩ ⟨hx, hxr⟩))
  · apply Subset.antisymm
    · exact A.face_inter_region_subset sf ⟨f, hf⟩
    · refine union_subset ?_ ?_
      · intro x hx
        obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨hj, hx⟩ := mem_iUnion.1 hx
        have := A.gArcFace_subset sf j hx
        rw [hj] at this
        exact this
      · intro x hx
        obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨hj, hx⟩ := mem_iUnion.1 hx
        have := A.gLoopFace_subset sf j hx
        rw [hj] at this
        exact this
  · have h1 := A.arcEnd_face sf HE (A.handleArc sf HE h b)
      ((A.arcEndEquiv sf HE).symm (h, b)).2
    rw [A.arcEnd_handleArc] at h1
    exact h1.symm
  · obtain ⟨x, hx⟩ := hj
    have hxf := A.endDisk_inter_gArcFace sf h b j hx
    have hc := A.circ.mem_of_fibre_tube hxf hx.2
    by_contra hne
    refine Set.disjoint_left.1 (A.gArc_disjoint sf hne) ?_ hc
    rw [A.cornerPt_eq_gArc sf HE h b]
    exact ⟨_, rfl⟩
  · refine Set.disjoint_left.2 fun x hxd hxl => ?_
    have hxf := A.endDisk_inter_gLoopFace sf h b j ⟨hxd, hxl⟩
    have hc := A.circ.mem_of_fibre_tube hxf hxl
    refine Set.disjoint_left.1 (A.gArc_gLoop_disjoint sf (A.handleArc sf HE h b) j) ?_ hc
    rw [A.cornerPt_eq_gArc sf HE h b]
    exact ⟨_, rfl⟩
  · rw [A.rim_eq_fibre]
    apply Subset.antisymm
    · intro x hx
      have hx' := hx
      rw [← A.endDisk_inter_region] at hx'
      refine ⟨hx'.1, A.circ.fibre_subset_tube ?_ hx⟩
      rw [A.cornerPt_eq_gArc sf HE h b]
      exact ⟨_, rfl⟩
    · exact A.endDisk_inter_gArcFace sf h b _
  · change ((A.arcEndEquiv sf HE).symm ((A.arcEnd sf HE j e).1,
      (A.arcEnd sf HE j e).2)).1 = j
    have h1 : (A.arcEndEquiv sf HE) (j, e) = A.arcEnd sf HE j e := rfl
    rw [Prod.mk.eta, ← h1, Equiv.symm_apply_apply]
  · have h1 : (A.arcEndEquiv sf HE) (j, e) = (A.arcEndEquiv sf HE) (j, e') := hee
    exact congrArg Prod.snd ((A.arcEndEquiv sf HE).injective h1)
  · rw [A.endDisk_arcEnd_inter sf HE j e]
    apply Subset.antisymm
    · intro x hx
      have hxa : x ∈ range (ann j) := by
        rw [hannR]
        exact A.circ.fibre_subset_tube (K := range (A.gArc sf j)) ⟨_, rfl⟩ hx
      obtain ⟨q, rfl⟩ := hxa
      refine ⟨q, ?_, rfl⟩
      obtain ⟨hq, hpq⟩ := hannP j q
      obtain ⟨y, hy, hyx⟩ := hx
      have hyq : y = ⟨ann j q, hq⟩ := Subtype.ext hyx
      rw [hyq] at hy
      have h2 : A.gArc sf j q.2 = A.gArc sf j (iccEnd e) := hpq.symm.trans hy
      exact (A.gArc_embedding sf j).isEmbedding.injective h2
    · rintro _ ⟨q, hq2, rfl⟩
      obtain ⟨hq, hpq⟩ := hannP j q
      refine ⟨⟨ann j q, hq⟩, ?_, rfl⟩
      change A.circ.proj ⟨ann j q, hq⟩ = A.gArc sf j (iccEnd e)
      rw [hpq, show q.2 = iccEnd e from hq2]

theorem arcFaceCount_eq_handleCount (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F) :
    Fintype.card (A.ArcIdx sf) = A.edges.handleCount := by
  have h := Fintype.card_congr (A.arcEndEquiv sf HE)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
