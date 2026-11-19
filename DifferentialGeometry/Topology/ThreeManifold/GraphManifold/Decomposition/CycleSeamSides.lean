module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpaceApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionBallFace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem not_mem_interior_image_of_mem_face (f : Fin D.faceCount) {x : W.Carrier}
    (hx : x ∈ D.face f) (hxW : x ∈ W.interior) :
    x ∉ interior (D.vertex (D.faceOwner f)).image := fun hxi =>
  (D.vertex (D.faceOwner f)).boundaryImage_inter_interior_subset
    ⟨D.face_subset_boundaryImage f hx, hxi⟩ hxW

theorem sphereSide_ne (c : Fin D.sphereSeamCount) : D.sphereSide c true ≠ D.sphereSide c false := by
  intro heq
  obtain ⟨f, hfo, hfk⟩ := D.sphereSeam_face c true
  obtain ⟨x, hx⟩ := D.face_nonempty f
  have hface := (D.face_sphereSeam f c true hfk).1
  have hx' := hx
  rw [hface] at hx'
  obtain ⟨z, rfl⟩ := hx'
  have hsrc : ∀ p, p ∈ (D.sphereSeam c).collar.source ↔ -1 < p.2 ∧ p.2 < 1 := fun p => by
    rw [(D.sphereSeam c).source_eq]
    simp [sphereSignedCollarSource]
  have hz : (z, (0 : ℝ)) ∈ (D.sphereSeam c).collar.source := (hsrc _).mpr ⟨by norm_num, by norm_num⟩
  have hT : (D.sphereSeam c).collar.target ⊆ (D.vertex (D.sphereSide c true)).image := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ (D.sphereSeam c).collar.source ∧ (D.sphereSeam c).collar p = y :=
      ⟨_, (D.sphereSeam c).collar.map_target hy, (D.sphereSeam c).collar.right_inv hy⟩
    obtain ⟨h1, h2⟩ := (hsrc p).mp hp
    by_cases hs : p.2 ≤ 0
    · exact D.sphereSide_neg c p.1 p.2 hs h1
    · rw [heq]
      exact D.sphereSide_pos c p.1 p.2 (not_le.mp hs).le h2
  have hint : (D.sphereSeam c).collar (z, 0) ∈ interior (D.vertex (D.faceOwner f)).image := by
    rw [hfo]
    exact interior_maximal hT (D.sphereSeam c).collar.open_target
      ((D.sphereSeam c).collar.map_source hz)
  exact D.not_mem_interior_image_of_mem_face f hx
    ((D.sphereSeam c).target_interior ((D.sphereSeam c).collar.map_source hz)) hint

theorem torusSide_ne (c : Fin D.torusSeamCount) (k : Fin D.vertexCount)
    (hk : D.torusSide c true = some k) : D.torusSide c false ≠ some k := by
  intro hk'
  obtain ⟨f, hfo, hfk⟩ := D.torusSeam_face c true k hk
  have hface := (D.face_torusSeam f c true hfk).1
  have hsrc : ∀ p, p ∈ (D.torusSeam c).collar.source ↔ -1 < p.2 ∧ p.2 < 1 := fun p => by
    rw [(D.torusSeam c).source_eq]
    rfl
  let t : Torus := (1, 1)
  have hz : (t, (0 : ℝ)) ∈ (D.torusSeam c).collar.source := (hsrc _).mpr ⟨by norm_num, by norm_num⟩
  have hx : (D.torusSeam c).collar (t, 0) ∈ D.face f := by
    rw [hface]
    exact ⟨t, rfl⟩
  have hT : (D.torusSeam c).collar.target ⊆ (D.vertex k).image := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ (D.torusSeam c).collar.source ∧ (D.torusSeam c).collar p = y :=
      ⟨_, (D.torusSeam c).collar.map_target hy, (D.torusSeam c).collar.right_inv hy⟩
    obtain ⟨h1, h2⟩ := (hsrc p).mp hp
    by_cases hs : p.2 ≤ 0
    · have := D.torusSide_neg c p.1 p.2 h1 hs
      rwa [hk] at this
    · have := D.torusSide_pos c p.1 p.2 (not_le.mp hs).le h2
      rwa [hk'] at this
  have hint : (D.torusSeam c).collar (t, 0) ∈ interior (D.vertex (D.faceOwner f)).image := by
    rw [hfo]
    exact interior_maximal hT (D.torusSeam c).collar.open_target
      ((D.torusSeam c).collar.map_source hz)
  exact D.not_mem_interior_image_of_mem_face f hx
    ((D.torusSeam c).target_interior ((D.torusSeam c).collar.map_source hz)) hint

theorem face_disjoint_of_faceOwner_eq {f f' : Fin D.faceCount} (hne : f ≠ f')
    (hown : D.faceOwner f = D.faceOwner f') : Disjoint (D.face f) (D.face f') := by
  refine D.face_disjoint f f' hne ?_ ?_
  · rintro c b ⟨h1, h2⟩
    have e1 := (D.face_sphereSeam f c b h1).2
    have e2 := (D.face_sphereSeam f' c (!b) h2).2
    have hside : D.sphereSide c b = D.sphereSide c (!b) := by rw [e1, e2, hown]
    cases b
    · exact D.sphereSide_ne c hside.symm
    · exact D.sphereSide_ne c hside
  · rintro c b ⟨h1, h2⟩
    have e1 := (D.face_torusSeam f c b h1).2
    have e2 := (D.face_torusSeam f' c (!b) h2).2
    rw [← hown] at e2
    cases b
    · exact D.torusSide_ne c _ e2 e1
    · exact D.torusSide_ne c _ e1 e2

theorem boundaryImage_subset_face_union (f : Fin D.faceCount) :
    (D.vertex (D.faceOwner f)).boundaryImage ⊆
      D.face f ∪ ⋃ (f' : Fin D.faceCount) (_ : D.faceOwner f' = D.faceOwner f) (_ : f' ≠ f),
        D.face f' := by
  intro x hx
  rw [← D.face_exhausted] at hx
  obtain ⟨f', hx⟩ := mem_iUnion.mp hx
  obtain ⟨hf', hx⟩ := mem_iUnion.mp hx
  by_cases h : f' = f
  · exact Or.inl (h ▸ hx)
  · exact Or.inr (mem_iUnion₂.mpr ⟨f', hf', mem_iUnion.mpr ⟨h, hx⟩⟩)

theorem isClosed_otherFaces (f : Fin D.faceCount) :
    IsClosed (⋃ (f' : Fin D.faceCount) (_ : D.faceOwner f' = D.faceOwner f) (_ : f' ≠ f),
      D.face f') :=
  isClosed_iUnion_of_finite fun f' => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => D.isClosed_face f'

theorem disjoint_otherFaces (f : Fin D.faceCount) :
    Disjoint (D.face f)
      (⋃ (f' : Fin D.faceCount) (_ : D.faceOwner f' = D.faceOwner f) (_ : f' ≠ f), D.face f') :=
  disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun hown =>
    disjoint_iUnion_right.mpr fun hne => D.face_disjoint_of_faceOwner_eq (Ne.symm hne) hown.symm

theorem subset_face_of_isPreconnected (f : Fin D.faceCount) {s : Set W.Carrier}
    (hs : IsPreconnected s) (hsB : s ⊆ (D.vertex (D.faceOwner f)).boundaryImage)
    {z : W.Carrier} (hzs : z ∈ s) (hz : z ∈ D.face f) : s ⊆ D.face f := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hs
  have hempty : s ∩ (D.face f ∩
      ⋃ (f' : Fin D.faceCount) (_ : D.faceOwner f' = D.faceOwner f) (_ : f' ≠ f), D.face f') = ∅ := by
    rw [(D.disjoint_otherFaces f).inter_eq, inter_empty]
  rcases hs _ _ (D.isClosed_face f) (D.isClosed_otherFaces f)
    (hsB.trans (D.boundaryImage_subset_face_union f)) hempty with h | h
  · exact h
  · exact (Set.disjoint_left.mp (D.disjoint_otherFaces f) hz (h hzs)).elim

theorem isConnected_face (f : Fin D.faceCount) : IsConnected (D.face f) := by
  obtain ⟨z, hz⟩ := D.face_nonempty f
  have hpre : IsPreconnected (D.face f) := by
    rcases D.faceModel f with φ | ψ
    · exact isPreconnected_iff_preconnectedSpace.mpr
        (φ.symm.surjective.connectedSpace φ.symm.continuous).toPreconnectedSpace
    · exact isPreconnected_iff_preconnectedSpace.mpr
        (ψ.symm.surjective.connectedSpace ψ.symm.continuous).toPreconnectedSpace
  have hC : connectedComponentIn (D.vertex (D.faceOwner f)).boundaryImage z ⊆ D.face f :=
    D.subset_face_of_isPreconnected f isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (D.face_subset_boundaryImage f hz)) hz
  have hface : D.face f = connectedComponentIn (D.vertex (D.faceOwner f)).boundaryImage z :=
    Subset.antisymm (hpre.subset_connectedComponentIn hz (D.face_subset_boundaryImage f)) hC
  rw [hface]
  exact ⟨⟨z, mem_connectedComponentIn (D.face_subset_boundaryImage f hz)⟩,
    isPreconnected_connectedComponentIn⟩

theorem face_eq_connectedComponentIn (f : Fin D.faceCount) {z : W.Carrier} (hz : z ∈ D.face f) :
    D.face f = connectedComponentIn (D.vertex (D.faceOwner f)).boundaryImage z := by
  apply Subset.antisymm
  · exact (D.isConnected_face f).isPreconnected.subset_connectedComponentIn hz
      (D.face_subset_boundaryImage f)
  · exact D.subset_face_of_isPreconnected f (isPreconnected_connectedComponentIn)
      (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (D.face_subset_boundaryImage f hz)) hz

theorem face_eq_boundaryImage_of_isPreconnected {k : Fin D.vertexCount}
    (hk : IsPreconnected (D.vertex k).boundaryImage) (f : Fin D.faceCount) (hf : D.faceOwner f = k) :
    D.face f = (D.vertex k).boundaryImage := by
  subst hf
  refine Subset.antisymm (D.face_subset_boundaryImage f) ?_
  obtain ⟨z, hz⟩ := D.face_nonempty f
  exact D.subset_face_of_isPreconnected f hk Subset.rfl (D.face_subset_boundaryImage f hz) hz

open Classical in
def badVertexCount : ℕ :=
  (Finset.univ.filter fun k : Fin D.vertexCount =>
    ¬ (D.vertex k).IsBall ∧
      ∃ f, D.faceOwner f = k ∧ D.faceKind f = .partitioned ∧
        ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e).card

theorem partitionedSphereFace_ball_of_badVertexCount_eq_zero (hbad : D.badVertexCount = 0)
    (f : Fin D.faceCount) (hf : D.faceKind f = .partitioned)
    (hS : ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e) :
    (D.vertex (D.faceOwner f)).IsBall := by
  classical
  by_contra hnot
  have hmem : D.faceOwner f ∈ (Finset.univ.filter fun k : Fin D.vertexCount =>
      ¬ (D.vertex k).IsBall ∧
        ∃ f, D.faceOwner f = k ∧ D.faceKind f = .partitioned ∧
          ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            D.faceModel f = .inl e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, f, rfl, hf, hS⟩
  rw [badVertexCount, Finset.card_eq_zero] at hbad
  convert Finset.notMem_empty _ (hbad ▸ hmem)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
