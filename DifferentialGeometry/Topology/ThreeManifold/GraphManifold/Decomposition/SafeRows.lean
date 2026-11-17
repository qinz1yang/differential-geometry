module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeCircleTube
public import DifferentialGeometry.Topology.Separation.NormalClosureSeparation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Faces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FixInterior
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsSafeRows : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem relInt_subset {X : Type*} [TopologicalSpace X] (A S : Set X) : Topology.relInterior A S ⊆ A := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem isClosed_diff_relInt {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (S : Set X) : IsClosed (A \ Topology.relInterior A S) := by
  have heq : A \ Topology.relInterior A S = Subtype.val '' (interior ((Subtype.val : A → X) ⁻¹' S))ᶜ := by
    ext x
    constructor
    · rintro ⟨hxA, hx⟩
      exact ⟨⟨x, hxA⟩, fun h => hx ⟨⟨x, hxA⟩, h, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      exact hy (this ▸ hz)
  rw [heq]
  exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ isOpen_interior.isClosed_compl

namespace Rows

variable (Rw : Rows W E)

theorem region_subset_slimExcisedRegion : Rw.circle.region ⊆ slimExcisedRegion Rw.slim := by
  rw [← Rw.junctions.region_eq]
  exact sdiff_subset

theorem isClosed_region : IsClosed Rw.circle.region := by
  rw [← Rw.junctions.region_eq]
  exact isClosed_diff_relInt (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.isClosed_slimExcisedRegion Rw.slim) _

theorem finite_slimEnd : Finite Rw.slim.End := by
  unfold SlimPieces.End SlimEnd
  infer_instance

theorem finite_sharedFace : Finite Rw.SharedFace := by
  have := Rw.finite_slimEnd
  unfold SharedFace Decomposition.SharedFace
  infer_instance

theorem finite_edgeEnd : Finite Rw.edge.EdgeEnd :=
  Finite.of_equiv _ Rw.edgeModels.endpointEquiv

end Rows

theorem slimModelEnd_disjoint {P : PieceEmbedding W} (m : SlimModel P) {b b' : Bool}
    (h : b ≠ b') : Disjoint (slimModelEnd m b) (slimModelEnd m b') := by
  cases m with
  | sphereInterval e =>
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact h (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_injective (congrArg Prod.snd (e.injective hz')).symm)
  | torusInterval e =>
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact h (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_injective (congrArg Prod.snd (e.injective hz')).symm)
  | overCircle p hp hsub fib hcl => simp [slimModelEnd]

theorem isCompact_slimModelEnd {P : PieceEmbedding W} (m : SlimModel P) (b : Bool) :
    IsCompact (slimModelEnd m b) := by
  cases m with
  | sphereInterval e =>
    exact isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))
  | torusInterval e =>
    exact isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))
  | overCircle p hp hsub fib hcl => simp [slimModelEnd]

namespace SlimPieces

variable {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)

theorem endSet_subset (e : S.End) : S.endSet e ⊆ range (S.piece e.1.1).map :=
  image_subset_range _ _

theorem endSet_disjoint {e e' : S.End} (h : e ≠ e') : Disjoint (S.endSet e) (S.endSet e') := by
  obtain ⟨⟨j, b⟩, hj⟩ := e
  obtain ⟨⟨j', b'⟩, hj'⟩ := e'
  by_cases hjj : j = j'
  · subst hjj
    have hb : b ≠ b' := fun hb => h (by subst hb; rfl)
    exact (Set.disjoint_image_iff (S.piece j).injective).2 (slimModelEnd_disjoint _ hb)
  · exact (S.disjoint hjj).mono (S.endSet_subset _) (S.endSet_subset _)

theorem isCompact_endSet (e : S.End) : IsCompact (S.endSet e) :=
  (isCompact_slimModelEnd _ _).image (S.piece e.1.1).continuous_map

end SlimPieces

namespace Rows

variable (Rw : Rows W E)

theorem neighbourSet_subset : ∀ F : NeighbourFace Rw.zero Rw.cusp,
    neighbourSet F ⊆ Rw.slim.rowSet (Rw.neighbourIndex F)
  | .inl _ => image_subset_range _ _
  | .inr _ => image_subset_range _ _

theorem neighbourSet_disjoint {F F' : NeighbourFace Rw.zero Rw.cusp} (h : F ≠ F') :
    Disjoint (neighbourSet F) (neighbourSet F') := by
  rcases F with ⟨i, A⟩ | ⟨b, A, hA⟩ <;> rcases F' with ⟨i', A'⟩ | ⟨b', A', hA'⟩
  · by_cases hii : i = i'
    · subst hii
      have hAA : A ≠ A' := fun hAA => h (by subst hAA; rfl)
      exact (Set.disjoint_image_iff (Rw.zero.piece i).injective).2
        (Component.disjoint_of_ne hAA)
    · exact (Rw.zero.disjoint hii).mono (image_subset_range _ _) (image_subset_range _ _)
  · exact (Rw.junctions.zero_cusp_disjoint i b').mono (image_subset_range _ _)
      (image_subset_range _ _)
  · exact (Rw.junctions.zero_cusp_disjoint i' b).symm.mono (image_subset_range _ _)
      (image_subset_range _ _)
  · by_cases hbb : b = b'
    · subst hbb
      exact absurd (by subst hA; subst hA'; rfl) h
    · exact (Rw.cusp.disjoint hbb).mono (image_subset_range _ _) (image_subset_range _ _)

theorem sharedSet_eq_neighbourSet (σ : Rw.SharedFace) :
    Rw.sharedSet σ = neighbourSet (Rw.sharedNeighbour σ) :=
  Rw.junctions.shared_eq σ.1 _ (Option.some_get σ.2).symm

theorem sharedSet_disjoint_residualSet (σ : Rw.SharedFace) (F : Rw.slim.ResidualFace) :
    Disjoint (Rw.sharedSet σ) (Rw.slim.residualSet F) := by
  rcases F with ⟨F, hF⟩ | ⟨e, he⟩
  · rw [Rw.sharedSet_eq_neighbourSet σ]
    refine Rw.neighbourSet_disjoint fun hFF => hF σ.1 ?_
    have h1 : Rw.slim.endKind σ.1 = some (Rw.sharedNeighbour σ) := (Option.some_get σ.2).symm
    rw [h1]
    exact congrArg some hFF
  · refine Rw.slim.endSet_disjoint fun hee => ?_
    have h1 := σ.2
    rw [hee, he] at h1
    exact Bool.false_ne_true h1

theorem sharedSet_pairwise_disjoint :
    Pairwise fun σ τ : Rw.SharedFace => Disjoint (Rw.sharedSet σ) (Rw.sharedSet τ) :=
  fun _ _ h => Rw.slim.endSet_disjoint fun h' => h (Subtype.ext h')

theorem isCompact_sharedSet (σ : Rw.SharedFace) : IsCompact (Rw.sharedSet σ) :=
  Rw.slim.isCompact_endSet σ.1

theorem sharedSet_disjoint_slimExcisedRegion (σ : Rw.SharedFace) :
    Disjoint (Rw.sharedSet σ) (slimExcisedRegion Rw.slim) :=
  Set.disjoint_left.2 fun _ hx hx2 => hx2.2 (Rw.junctions.shared_removed σ hx)

theorem sharedSet_disjoint_region (σ : Rw.SharedFace) :
    Disjoint (Rw.sharedSet σ) Rw.circle.region :=
  (Rw.sharedSet_disjoint_slimExcisedRegion σ).mono_right Rw.region_subset_slimExcisedRegion

end Rows

namespace EdgeBundle

variable (P : EdgeBundle W)

theorem isPreconnected_disk (c : P.Base) : IsPreconnected (P.disk c) := by
  obtain ⟨φ, hφ, hrange⟩ := P.fibre_disk c
  rw [disk, ← hrange]
  exact isPreconnected_range_closedBall hφ.isEmbedding.continuous

theorem disk_subset_edgePiece {c : P.Base} (hc : c ∈ P.cbase) : P.disk c ⊆ P.edgePiece := by
  rintro _ ⟨x, ⟨hx, hxl⟩, rfl⟩
  exact ⟨x, ⟨hx ▸ hc, hxl⟩, rfl⟩

theorem rim_subset_disk (c : P.Base) : P.rim c ⊆ P.disk c := by
  rintro _ ⟨x, ⟨hx, hxl⟩, rfl⟩
  exact ⟨x, ⟨hx, hxl.le⟩, rfl⟩

theorem rim_subset_vertical {c : P.Base} (hc : c ∈ P.cbase) : P.rim c ⊆ P.vertical := by
  rintro _ ⟨x, ⟨hx, hxl⟩, rfl⟩
  exact ⟨x, ⟨hx ▸ hc, hxl⟩, rfl⟩

theorem rim_subset_interior (c : P.Base) : P.rim c ⊆ W.interior := by
  rintro _ ⟨x, -, rfl⟩
  exact P.source_interior x.2

theorem mem_cbase_of_edgeEnd (e : P.EdgeEnd) : e.1 ∈ P.cbase :=
  P.frontier_cbase_subset e.2

end EdgeBundle

namespace Rows

variable (Rw : Rows W E)

theorem rim_subset_region {c : Rw.edge.Base} (hc : c ∈ Rw.edge.cbase) :
    Rw.edge.rim c ⊆ Rw.circle.region := by
  intro x hx
  have hv := Rw.edge.rim_subset_vertical hc hx
  rw [← Rw.junctions.edge_region] at hv
  exact hv.2

theorem rim_nonempty {c : Rw.edge.Base} (hc : c ∈ Rw.edge.cbase) :
    (Rw.edge.rim c).Nonempty := by
  rw [Rw.junctions.rim_fibre c hc]
  exact Rw.circle.fibre_nonempty _

theorem sharedSet_disjoint_edgePiece (σ : Rw.SharedFace) :
    Disjoint (Rw.sharedSet σ) Rw.edge.edgePiece := by
  refine Set.disjoint_left.2 ?_
  rintro x hxσ ⟨y, ⟨hyc, hyl⟩, rfl⟩
  set c := Rw.edge.proj y
  have hxd : (y : W.Carrier) ∈ Rw.edge.disk c := ⟨y, ⟨rfl, hyl⟩, rfl⟩
  obtain ⟨r, hr⟩ := Rw.rim_nonempty hyc
  have hr2 : r ∈ slimExcisedRegion Rw.slim :=
    Rw.region_subset_slimExcisedRegion (Rw.rim_subset_region hyc hr)
  have hx2 : (y : W.Carrier) ∉ slimExcisedRegion Rw.slim := fun h =>
    Set.disjoint_left.1 (Rw.sharedSet_disjoint_slimExcisedRegion σ) hxσ h
  obtain ⟨z, hzd, hzf⟩ := inter_frontier_nonempty_of_isPreconnected (Rw.edge.isPreconnected_disk c)
    ⟨r, Rw.edge.rim_subset_disk c hr, hr2⟩ ⟨_, hxd, hx2⟩
  rw [Rw.junctions.frontier_slimExcisedRegion_eq_residualBoundary] at hzf
  obtain ⟨F, hzF⟩ := mem_iUnion.1 hzf
  have hzP : z ∈ Rw.edge.edgePiece ∩ Rw.slim.residualSet F :=
    ⟨Rw.edge.disk_subset_edgePiece hyc hzd, hzF⟩
  rw [Rw.junctions.edge_faces F] at hzP
  obtain ⟨e, hzE⟩ := mem_iUnion.1 hzP
  obtain ⟨heF, hze⟩ := mem_iUnion.1 hzE
  have hce : c = e.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (Rw.edge.disk_disjoint hne) hzd hze
  have hxF : (y : W.Carrier) ∈ Rw.slim.residualSet F := by
    rw [← heF]
    exact Rw.junctions.horizontal_disk e (hce ▸ hxd)
  exact Set.disjoint_left.1 (Rw.sharedSet_disjoint_residualSet σ F) hxσ hxF

theorem closure_collar_subset (i : Fin n) :
    closure (E.collar i).target ⊆ range (Rw.cusp.piece i).map :=
  closure_minimal (Rw.cusp.collar_owned i) (Rw.cusp.piece i).isClosed_range

theorem sharedSet_disjoint_closure_collar (σ : Rw.SharedFace) (i : Fin n) :
    Disjoint (Rw.sharedSet σ) (closure (E.collar i).target) := by
  rw [Rw.sharedSet_eq_neighbourSet σ]
  rcases Rw.sharedNeighbour σ with ⟨j, A⟩ | ⟨b, A, hA⟩
  · exact (Rw.junctions.zero_cusp_disjoint j i).mono (image_subset_range _ _)
      (Rw.closure_collar_subset i)
  · by_cases hbi : b = i
    · subst hbi hA
      have heq : neighbourSet (Z := Rw.zero) (.inr ⟨b, Rw.cusp.internalModelFace b, rfl⟩) =
          range fun t => (Rw.cusp.piece b).map (Rw.cusp.product b (t, iccEnd true)) := by
        change (Rw.cusp.piece b).map '' (Rw.cusp.internalModelFace b).1 = _
        rw [Rw.cusp.internalModelFace_eq b, ← range_comp]
        rfl
      rw [heq]
      exact (Rw.cusp.collar_closure_off b).symm
    · exact (Rw.cusp.disjoint hbi).mono (image_subset_range _ _)
        (Rw.closure_collar_subset i)

theorem cusp_point_cases (b : Fin n) (q : (Rw.cusp.piece b).Piece) :
    (Rw.cusp.piece b).map q ∈ (range fun t => (Rw.cusp.piece b).map (Rw.cusp.product b (t, iccEnd true))) ∨
      W.model.IsBoundaryPoint ((Rw.cusp.piece b).map q) ∨
      (Rw.cusp.piece b).map q ∈ interior (range (Rw.cusp.piece b).map) := by
  by_cases hq : (𝓡∂ 3).IsBoundaryPoint q
  · have hqF : q ∈ (Component.of (S := (𝓡∂ 3).boundary (Rw.cusp.piece b).Piece) hq).1 :=
      mem_connectedComponentIn hq
    rcases Rw.cusp.modelFace_cases b (Component.of hq) with hF | hF
    · rw [hF, Rw.cusp.internalModelFace_eq b] at hqF
      obtain ⟨t, rfl⟩ := hqF
      exact Or.inl ⟨t, rfl⟩
    · rw [hF, Rw.cusp.externalModelFace_eq b] at hqF
      obtain ⟨t, rfl⟩ := hqF
      right; left
      rw [Rw.cusp.external_end b t]
      exact E.boundary_zero b t
  · right; right
    exact (Rw.cusp.piece b).map_mem_interior_range
      (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2 hq)

theorem rim_disjoint_closure_collar {c : Rw.edge.Base} (hc : c ∈ Rw.edge.cbase) (i : Fin n) :
    Disjoint (Rw.edge.rim c) (closure (E.collar i).target) := by
  refine Set.disjoint_left.2 fun x hxr hxc => ?_
  obtain ⟨q, rfl⟩ := Rw.closure_collar_subset i hxc
  rcases Rw.cusp_point_cases i q with h | h | h
  · exact Set.disjoint_left.1 (Rw.cusp.collar_closure_off i) hxc h
  · have hint : W.model.IsInteriorPoint ((Rw.cusp.piece i).map q) :=
      Rw.edge.rim_subset_interior c hxr
    exact ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint) h
  · have hM1 : (Rw.cusp.piece i).map q ∈ zeroCuspComplement Rw.zero Rw.cusp :=
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.slimExcisedRegion_subset_zeroCuspComplement Rw.slim
        (Rw.region_subset_slimExcisedRegion (Rw.rim_subset_region hc hxr))
    exact hM1 (interior_mono (subset_union_right.trans' (subset_iUnion
      (fun b => range (Rw.cusp.piece b).map) i)) h)

theorem rimBase_injOn_cbase : Set.InjOn Rw.junctions.rimBase Rw.edge.cbase := by
  intro c hc c' hc' h
  by_contra hne
  obtain ⟨r, hr⟩ := Rw.rim_nonempty hc
  have hr' : r ∈ Rw.edge.rim c' := by
    rw [Rw.junctions.rim_fibre c' hc', ← h, ← Rw.junctions.rim_fibre c hc]
    exact hr
  exact Set.disjoint_left.1 (Rw.edge.disk_disjoint hne) (Rw.edge.rim_subset_disk c hr)
    (Rw.edge.rim_subset_disk c' hr')

theorem rimBase_injective :
    Injective fun e : Rw.edge.EdgeEnd => Rw.junctions.rimBase e.1 := fun e e' h =>
  Subtype.ext (Rw.rimBase_injOn_cbase (Rw.edge.mem_cbase_of_edgeEnd e)
    (Rw.edge.mem_cbase_of_edgeEnd e') h)

theorem fibre_rimBase_disjoint_closure_collar (e : Rw.edge.EdgeEnd) (i : Fin n) :
    Disjoint (Rw.circle.fibre (Rw.junctions.rimBase e.1)) (closure (E.collar i).target) := by
  rw [← Rw.junctions.rim_fibre e.1 (Rw.edge.mem_cbase_of_edgeEnd e)]
  exact Rw.rim_disjoint_closure_collar (Rw.edge.mem_cbase_of_edgeEnd e) i

end Rows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
