module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ModelsApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormRP3Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecPorts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBase
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.BoundaryTori

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance ballChartsBoundary : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothBoundary : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

theorem actualComponent_eq_range {X : Type*} [TopologicalSpace X] [T2Space X] {B : Set X}
    {ι : Type*} [Finite ι] {S : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (g : ι → S → X) (hg : ∀ i, Continuous (g i))
    (hdisj : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hB : (⋃ i, range (g i)) = B) (C : Component B) : ∃ i, C.1 = range (g i) := by
  obtain ⟨x, hxB, hC⟩ := C.2
  have hxU : x ∈ ⋃ i, range (g i) := hB ▸ hxB
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
  refine ⟨i, ?_⟩
  rw [hC, ← hB]
  exact DifferentialGeometry.Topology.connectedComponentIn_iUnion_of_isCompact_isPreconnected
    (fun j => isCompact_range (hg j)) (fun j => (isConnected_range (hg j)).isPreconnected)
    hdisj hxi

theorem faces_of_family {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T2Space Y] {B : Set X} {ι : Type*} [Finite ι] {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (g : ι → S → X) (hg : ∀ i, Continuous (g i))
    (hgi : ∀ i, Injective (g i)) (hdisj : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hB : (⋃ i, range (g i)) = B) (φ : X → Y) (hφ : Continuous φ) (hφi : Injective φ) :
    Finite (Component B) ∧ ∀ C : Component B, Nonempty (φ '' C.1 ≃ₜ S) := by
  have hex := actualComponent_eq_range g hg hdisj hB
  refine ⟨?_, fun C => ?_⟩
  · refine Finite.of_injective (fun C => (hex C).choose) fun C C' h => Subtype.ext ?_
    rw [(hex C).choose_spec, (hex C').choose_spec]
    exact congrArg (fun i => range (g i)) h
  · obtain ⟨i, hi⟩ := hex C
    have hcont : Continuous (φ ∘ g i) := hφ.comp (hg i)
    have hinj : Injective (φ ∘ g i) := hφi.comp (hgi i)
    have heq : φ '' C.1 = range (φ ∘ g i) := by rw [hi, range_comp]
    exact ⟨(Homeomorph.setCongr heq).trans
      ((hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph).symm⟩

theorem isEmpty_actualComponent_of_boundary_empty {X : Type*} [TopologicalSpace X]
    {B : Set X} (hB : B = ∅) : IsEmpty (Component B) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨x, hx, -⟩ := C.2
  rw [hB] at hx
  exact hx

theorem faces_ball {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (e : P.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
      Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have _ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  have hS : ∀ x : ClosedCell 3, (𝓡∂ 3).IsBoundaryPoint x ↔ ‖x.1‖ = 1 := fun x =>
    Set.ext_iff.mp (DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2) x
  have hbd : ∀ q : P.Piece, q ∈ (𝓡∂ 3).boundary P.Piece ↔ ‖(e q).1‖ = 1 := fun q =>
    ((e.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp)).trans (hS (e q))
  let g : Unit → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P.Piece := fun _ z =>
    e.symm ⟨z.1, le_of_eq (mem_sphere_zero_iff_norm.mp z.2)⟩
  refine faces_of_family g (fun _ => e.symm.continuous.comp (by fun_prop))
    (fun _ z z' h => by
      have h1 := e.symm.injective h
      exact Subtype.ext (congrArg (fun x : ClosedCell 3 => x.1) h1))
    (Subsingleton.pairwise) ?_ P.map P.continuous_map P.injective
  ext q
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨-, z, rfl⟩
    rw [hbd, Diffeomorph.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mp z.2
  · intro hq
    refine ⟨(), ⟨(e q).1, mem_sphere_zero_iff_norm.mpr ((hbd q).mp hq)⟩, ?_⟩
    change e.symm ⟨(e q).1, _⟩ = q
    rw [show (⟨(e q).1, _⟩ : ClosedCell 3) = e q from rfl, Diffeomorph.symm_apply_apply]

theorem faces_puncturedProjectiveThreeSpace {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
    (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier) (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}) :
    Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
      Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have _ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  have hc2 := c.closedBall_subset_source
  have hc1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ c.chart.source :=
    (_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans hc2
  have hsph : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖(z : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    fun z => mem_sphere_zero_iff_norm.mp z.2
  have hmem : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c.chart z ∈ range f := by
    intro z
    rw [hr]
    exact DifferentialGeometry.Topology.Manifold.partialDiffeomorph_not_mem_image_ball hc2 (hsph z).ge
      (by rw [hsph z]; norm_num)
  have hcont : Continuous fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      c.chart (z : EuclideanSpace ℝ (Fin 3)) :=
    c.chart.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val fun z =>
      hc1 (Metric.sphere_subset_closedBall z.2)
  let g : Unit → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P.Piece := fun _ z =>
    hf.isEmbedding.toHomeomorph.symm ⟨c.chart z, hmem z⟩
  have hfg : ∀ z, f (g () z) = c.chart z := fun z =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨c.chart z, hmem z⟩)
  refine faces_of_family g
    (fun _ => hf.isEmbedding.toHomeomorph.symm.continuous.comp (hcont.subtype_mk hmem))
    (fun _ z z' h => ?_) (Subsingleton.pairwise) ?_ P.map P.continuous_map P.injective
  · have h1 : c.chart z = c.chart z' := by rw [← hfg z, ← hfg z', h]
    exact Subtype.ext
      (DifferentialGeometry.Topology.Manifold.partialDiffeomorph_injOn_closedBall hc2
        (by rw [hsph z]; norm_num) (by rw [hsph z']; norm_num) h1)
  · ext q
    simp only [mem_iUnion, mem_range]
    have hbd := Manifold.isBoundaryPoint_iff_mem_image_sphere hf hc1 hr (q := q)
    change _ ↔ (𝓡∂ 3).IsBoundaryPoint q
    rw [hbd]
    constructor
    · rintro ⟨-, z, rfl⟩
      exact ⟨z, z.2, (hfg z).symm⟩
    · rintro ⟨v, hv, hvq⟩
      refine ⟨(), ⟨v, hv⟩, hf.isEmbedding.injective ?_⟩
      rw [hfg]
      exact hvq

theorem faces_sphereInterval {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece) :
    Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
      Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have _ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  let g : Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P.Piece := fun b z =>
    e (ULift.up z, iccEnd b)
  have hend : ∀ b b' : Bool, iccEnd b = iccEnd b' → b = b' := fun b b' h =>
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_injective h
  refine faces_of_family g
    (fun b => e.continuous.comp ((continuous_uliftUp).prodMk continuous_const))
    (fun b z z' h => ULift.up_injective (congrArg Prod.fst (e.injective h)))
    (fun b b' hbb => Set.disjoint_left.2 ?_) ?_ P.map P.continuous_map P.injective
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact hbb (hend _ _ (congrArg Prod.snd (e.injective hz'))).symm
  · ext q
    simp only [mem_iUnion, mem_range]
    obtain ⟨p, rfl⟩ := e.surjective q
    have hbd : e p ∈ (𝓡∂ 3).boundary P.Piece ↔ p.2 = iccZero ∨ p.2 = iccOne :=
      ((e.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).symm.trans
        isBoundaryPoint_sphereIcc_iff
    refine Iff.trans ?_ hbd.symm
    have h0 : iccEnd false = iccZero := Subtype.ext rfl
    have h1 : iccEnd true = iccOne := Subtype.ext rfl
    constructor
    · rintro ⟨b, z, hz⟩
      have hp := e.injective hz
      rw [← hp]
      cases b
      · exact Or.inl h0
      · exact Or.inr h1
    · intro hp
      refine ⟨decide (p.2 = iccOne), p.1.down, congrArg e (Prod.ext rfl ?_)⟩
      rcases hp with hp | hp
      · have hne : p.2 ≠ iccOne := by
          rw [hp]
          intro h
          have := congrArg Subtype.val h
          norm_num [iccZero, iccOne] at this
        rw [decide_eq_false hne, h0, hp]
      · rw [decide_eq_true hp, h1, hp]

theorem faces_torusFaced {W : CompactCarrier.{u}} (v : Vertex W)
    (hv : (∃ P e, v = .zero P (.solidTorus e)) ∨ (∃ P e, v = .zero P (.twistedIBundle e)) ∨
      (∃ P e, v = .slim P (.torusInterval e)) ∨ (∃ P e, v = .cuspCore P e)) :
    Finite (ModelBoundaryFace v.piece) ∧ ∀ m : ModelBoundaryFace v.piece,
      Nonempty (v.piece.map '' m.1 ≃ₜ Circle × Circle) := by
  obtain ⟨X, ⟨R⟩, ⟨ψ⟩⟩ := v.rawPiece_of_torusFaced hv
  have hpre := ψ.isLocalDiffeomorph.preimage_boundary (by simp)
  let g : Fin R.externalCount → Torus → v.piece.Piece := fun i t => ψ (R.external.torusMap i t)
  refine faces_of_family g
    (fun i => ψ.continuous.comp (R.external.torusMap_isEmbedding i).continuous)
    (fun i => ψ.injective.comp (R.external.torusMap_isEmbedding i).injective)
    (fun i j hij => Set.disjoint_left.2 ?_) ?_ v.piece.map v.piece.continuous_map v.piece.injective
  · rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    have h := ψ.injective hs
    exact Set.disjoint_left.mp (R.external.disjoint hij.symm)
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.torusMap_mem_collar_target R.external j s)
      (h ▸ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.torusMap_mem_collar_target R.external i t)
  · ext q
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      have h : R.external.torusMap i t ∈ X.model.boundary X.Carrier := by
        rw [R.external_exhausted]
        exact mem_iUnion.mpr ⟨i, t, rfl⟩
      rw [← hpre] at h
      exact h
    · intro hq
      have hq' : ψ.symm q ∈ X.model.boundary X.Carrier := by
        have : ψ.symm q ∈ ψ ⁻¹' (𝓡∂ 3).boundary v.piece.Piece := by
          rw [mem_preimage, Diffeomorph.apply_symm_apply]
          exact hq
        rwa [hpre] at this
      rw [R.external_exhausted] at hq'
      obtain ⟨i, t, ht⟩ := mem_iUnion.mp hq'
      refine ⟨i, t, ?_⟩
      change ψ (R.external.torusMap i t) = q
      rw [ht, Diffeomorph.apply_symm_apply]

theorem vertex_faces {W : CompactCarrier.{u}} (v : Vertex W) :
    Finite (ModelBoundaryFace v.piece) ∧ ∀ m : ModelBoundaryFace v.piece,
      Nonempty (v.piece.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
        Nonempty (v.piece.map '' m.1 ≃ₜ Circle × Circle) := by
  have hsph : ∀ {P : PieceEmbedding W}, (Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
      Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
        Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
          Nonempty (P.map '' m.1 ≃ₜ Circle × Circle) :=
    fun h => ⟨h.1, fun m => Or.inl (h.2 m)⟩
  have htor : (Finite (ModelBoundaryFace v.piece) ∧ ∀ m : ModelBoundaryFace v.piece,
      Nonempty (v.piece.map '' m.1 ≃ₜ Circle × Circle)) →
      Finite (ModelBoundaryFace v.piece) ∧ ∀ m : ModelBoundaryFace v.piece,
        Nonempty (v.piece.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
          Nonempty (v.piece.map '' m.1 ≃ₜ Circle × Circle) :=
    fun h => ⟨h.1, fun m => Or.inr (h.2 m)⟩
  have hempty : ∀ {P : PieceEmbedding W}, (𝓡∂ 3).boundary P.Piece = ∅ →
      Finite (ModelBoundaryFace P) ∧ ∀ m : ModelBoundaryFace P,
        Nonempty (P.map '' m.1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
          Nonempty (P.map '' m.1 ≃ₜ Circle × Circle) := by
    intro P hP
    have := isEmpty_actualComponent_of_boundary_empty hP
    exact ⟨inferInstance, fun m => isEmptyElim m⟩
  rcases hk : v with ⟨P, m⟩ | C | ⟨P, m⟩ | ⟨P, e⟩
  · rcases m with e | e | e | ⟨c, f, hf, hr⟩
    · exact hsph (faces_ball P e)
    · rw [← hk]
      exact htor (faces_torusFaced v (Or.inl ⟨P, e, hk⟩))
    · rw [← hk]
      exact htor (faces_torusFaced v (Or.inr (Or.inl ⟨P, e, hk⟩)))
    · exact hsph (faces_puncturedProjectiveThreeSpace P c f hf hr)
  · exact hempty C.boundary_empty
  · rcases m with e | e | ⟨p, hp, hsub, fib, hcl⟩
    · exact hsph (faces_sphereInterval P e)
    · rw [← hk]
      exact htor (faces_torusFaced v (Or.inr (Or.inr (Or.inl ⟨P, e, hk⟩))))
    · exact hempty hcl
  · rw [← hk]
    exact htor (faces_torusFaced v (Or.inr (Or.inr (Or.inr ⟨P, e, hk⟩))))

instance finite_modelBoundaryFace {W : CompactCarrier.{u}} (v : Vertex W) :
    Finite (ModelBoundaryFace v.piece) :=
  (vertex_faces v).1

instance finite_catalogue {W : CompactCarrier.{u}} (V : VertexLayer W) :
    Finite (Catalogue V) :=
  inferInstance

theorem catImage_model {W : CompactCarrier.{u}} {V : VertexLayer W} (p : Catalogue V) :
    Nonempty (catImage p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Nonempty (catImage p ≃ₜ Circle × Circle) :=
  (vertex_faces (V.vertex p.1)).2 p.2

open Classical in
def catModel {W : CompactCarrier.{u}} {V : VertexLayer W} (p : Catalogue V) :
    (catImage p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕
      (catImage p ≃ₜ Circle × Circle) :=
  if h : Nonempty (catImage p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) then
    .inl h.some
  else .inr (Classical.choice ((catImage_model p).resolve_left h))

def catEquiv {W : CompactCarrier.{u}} (V : VertexLayer W) :
    Fin (Nat.card (Catalogue V)) ≃ Catalogue V :=
  (Finite.equivFin _).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
