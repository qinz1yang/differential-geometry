module

public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}

private theorem closedCarrierBoundaryless (hc : C.kind = .closed) :
    BoundarylessManifold C.model C.Carrier := by
  cases C
  cases hc
  infer_instance

private theorem firstInterior {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] (p : M × Circle)
    (hp : (I.prod (𝓡 1)).IsInteriorPoint p) : I.IsInteriorPoint p.1 := by
  have h : p ∈ (I.prod (𝓡 1)).interior (M × Circle) := hp
  rw [ModelWithCorners.interior_prod] at h
  exact h.1

private theorem basePointInterior (F : CircleFibration C ⊤)
    [BoundarylessManifold C.model C.Carrier] (b : F.base.Carrier) :
    (SurfaceModel.model F.base.kind).IsInteriorPoint b := by
  let V := F.neighborhood b
  let p : V × Circle := (⟨b, F.mem_neighborhood b⟩, 1)
  let d := F.trivialization b
  have hx : C.model.IsInteriorPoint (d.symm p) := BoundarylessManifold.isInteriorPoint
  have h := ((d.isLocalDiffeomorph (d.symm p)).isInteriorPoint_iff
    (by simp : (∞ : ℕ∞ω) ≠ 0)).mp hx
  rw [Diffeomorph.apply_symm_apply] at h
  have hb := firstInterior (SurfaceModel.model F.base.kind) p h
  exact (SurfaceModel.model F.base.kind).isInteriorPoint_iff_isInteriorPoint_val.mp hb

theorem base_boundary_eq_empty_of_kind_eq_closed (F : CircleFibration C ⊤) (hc : C.kind = .closed) :
    (SurfaceModel.model F.base.kind).boundary F.base.Carrier = ∅ := by
  have := closedCarrierBoundaryless hc
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  exact ((SurfaceModel.model F.base.kind).isInteriorPoint_iff_not_isBoundaryPoint b).mp
    (basePointInterior F b) hb

theorem chart_eq_mk (F : CircleFibration C U) {V : TopologicalSpace.Opens F.base.Carrier}
    (τ : TopologicalSpace.Opens.comap F.projection V ≃ₘ⟮C.model,
      (SurfaceModel.model F.base.kind).prod (𝓡 1)⟯ (V × Circle))
    (hτ : ∀ x, (τ x).1.val = F.projection x.val) (x : U) (hx : F.projection x ∈ V) :
    τ ⟨x, hx⟩ = (⟨F.projection x, hx⟩, (τ ⟨x, hx⟩).2) :=
  Prod.ext (Subtype.ext (hτ _)) rfl

theorem neighborhood_mem_nhds (F : CircleFibration C U) (b : F.base.Carrier) :
    (F.neighborhood b : Set F.base.Carrier) ∈ 𝓝 b :=
  (F.neighborhood b).isOpen.mem_nhds (F.mem_neighborhood b)

theorem projection_trivialization_symm (F : CircleFibration C U)
    (b : F.base.Carrier) (q : F.neighborhood b × Circle) :
    F.projection ((F.trivialization b).symm q).val = q.1.val := by
  rw [← F.projection_trivialization, Diffeomorph.apply_symm_apply]

private def fibreChartLinearEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (((SmoothBoundaryAtlas.firstCoordinateEquiv 1).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ _ _)).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.ofFinrankEq (by simp))).trans
      (SmoothBoundaryAtlas.firstCoordinateEquiv 2))

private theorem fibreChartLinearEquiv_apply_zero
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    fibreChartLinearEquiv p 0 = p.1 0 := by
  change SmoothBoundaryAtlas.firstCoordinateEquiv 2 _ 0 = _
  rw [SmoothBoundaryAtlas.firstCoordinateEquiv_apply_zero]
  conv_rhs => rw [← (SmoothBoundaryAtlas.firstCoordinateEquiv 1).apply_symm_apply p.1]
  rfl

theorem exists_productChart (F : CircleFibration C U) {K : Set F.base.Carrier}
    (A : SmoothBoundaryAtlas (SurfaceModel.model F.base.kind) 2 K) (x : U)
    (hx : F.projection x ∈ K) :
    ∃ Φ : PartialDiffeomorph C.model 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        U (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ∞,
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, F.projection y ∈ (A.ambientChart ⟨_, hx⟩).source ∧
        (Φ y).1 = A.ambientChart ⟨_, hx⟩ (F.projection y) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let b := F.projection x
  let φ := A.ambientChart ⟨b, hx⟩
  let N := F.neighborhood b
  let W := TopologicalSpace.Opens.comap F.projection N
  have hxW : x ∈ W := F.mem_neighborhood b
  let τ := F.trivialization b
  let θ := (τ ⟨x, hxW⟩).2
  let χ := PartialDiffeomorph.extendedChart (I := 𝓡 1) θ
  let ιW := PartialDiffeomorph.subtypeVal (I := C.model) W ⟨⟨x, hxW⟩⟩
  let Ψ := (τ.toPartialDiffeomorph.trans
    (((PartialDiffeomorph.subtypeVal (I := SurfaceModel.model F.base.kind) N
      ⟨⟨b, F.mem_neighborhood b⟩⟩).prod
      (Diffeomorph.refl (𝓡 1) Circle ∞).toPartialDiffeomorph).trans (φ.prod χ)))
  let Φ := ιW.symm.trans Ψ
  have hb : b ∈ φ.source := A.mem_source ⟨b, hx⟩
  have hWt : ιW.target = W := TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target W _
  have hsymm : ∀ y : U, ∀ hy : y ∈ W, ιW.symm y = ⟨y, hy⟩ := by
    intro y hy
    apply Subtype.ext
    exact ιW.toPartialEquiv.right_inv' (by rw [hWt]; exact hy)
  refine ⟨Φ, ?_, ?_⟩
  · have h1 : x ∈ ιW.symm.source := by
      change x ∈ ιW.target
      rw [hWt]
      exact hxW
    have hb' : ((τ ⟨x, hxW⟩).1 : F.base.Carrier) ∈ φ.source := by
      rw [F.projection_trivialization]
      exact hb
    have h2 : (⟨x, hxW⟩ : W) ∈ Ψ.source :=
      ⟨trivial, ⟨trivial, trivial⟩, hb', mem_extChartAt_source θ⟩
    have h3 : ιW.symm x ∈ Ψ.source := by
      rw [hsymm x hxW]
      exact h2
    exact ⟨h1, h3⟩
  · intro y hy
    have hyW : y ∈ W := by
      have h1 : y ∈ ιW.target := hy.1
      rw [hWt] at h1
      exact h1
    have h2 : ιW.symm y ∈ Ψ.source := hy.2
    rw [hsymm y hyW] at h2
    have hπ : ((τ ⟨y, hyW⟩).1 : F.base.Carrier) = F.projection y := F.projection_trivialization b _
    have h3 : ((τ ⟨y, hyW⟩).1 : F.base.Carrier) ∈ φ.source := h2.2.2.1
    rw [hπ] at h3
    refine ⟨h3, ?_⟩
    change φ (((τ (ιW.symm y)).1 : F.base.Carrier)) = φ (F.projection y)
    rw [hsymm y hyW, hπ]

theorem exists_totalChart (F : CircleFibration C U) {K : Set F.base.Carrier}
    (A : SmoothBoundaryAtlas (SurfaceModel.model F.base.kind) 2 K) (x : F.projection ⁻¹' K) :
    ∃ Ψ : PartialDiffeomorph C.model 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U
        (EuclideanSpace ℝ (Fin 3)) ∞,
      x.val ∈ Ψ.source ∧ ∀ y ∈ Ψ.source, y ∈ F.projection ⁻¹' K ↔ 0 ≤ Ψ y 0 := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_productChart F A x.val x.2
  let L := SmoothBoundaryAtlas.affineDiffeomorph fibreChartLinearEquiv 0
  refine ⟨Φ.trans L.toPartialDiffeomorph, ⟨hxΦ, trivial⟩, fun y hy => ?_⟩
  obtain ⟨hsrc, hval⟩ := hΦ y hy.1
  have h0 : (Φ.trans L.toPartialDiffeomorph) y 0 =
      A.ambientChart ⟨_, x.2⟩ (F.projection y) 0 := by
    change (fibreChartLinearEquiv (Φ y) + 0) 0 = _
    rw [add_zero, fibreChartLinearEquiv_apply_zero, hval]
  rw [h0]
  exact A.mem_iff ⟨_, x.2⟩ (F.projection y) hsrc

theorem isCompact_preimage (F : CircleFibration C U) {K : Set F.base.Carrier}
    (hK : IsClosed K) : IsCompact (F.projection ⁻¹' K) := by
  have hloc : ∀ k ∈ K, ∃ L ∈ 𝓝 k, L ⊆ F.neighborhood k ∧ IsCompact L := fun k _ =>
    local_compact_nhds (neighborhood_mem_nhds F k)
  choose! L hLn hLs hLc using hloc
  obtain ⟨t, htK, hcov⟩ := hK.isCompact.elim_nhds_subcover L hLn
  let img : F.base.Carrier → Set U := fun k =>
    (fun q => ((F.trivialization k).symm q).val) ''
      ((Subtype.val ⁻¹' L k : Set (F.neighborhood k)) ×ˢ univ)
  have himg : ∀ k ∈ t, IsCompact (img k) := by
    intro k hk
    have h1 : IsCompact (Subtype.val ⁻¹' L k : Set (F.neighborhood k)) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.mpr (hLs k (htK k hk))]
      exact hLc k (htK k hk)
    exact (h1.prod isCompact_univ).image
      (continuous_subtype_val.comp (F.trivialization k).symm.continuous)
  refine (t.isCompact_biUnion himg).of_isClosed_subset
    (hK.preimage F.projection.continuous) fun y hy => ?_
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp (hcov hy)
  have hyN : F.projection y ∈ F.neighborhood k := hLs k (htK k hk) hyk
  refine mem_iUnion₂.mpr ⟨k, hk, ⟨F.trivialization k ⟨y, hyN⟩, ⟨?_, trivial⟩, ?_⟩⟩
  · change ((F.trivialization k ⟨y, hyN⟩).1 : F.base.Carrier) ∈ L k
    rw [F.projection_trivialization]
    exact hyk
  · change (((F.trivialization k).symm (F.trivialization k ⟨y, hyN⟩)) : U) = y
    rw [Diffeomorph.symm_apply_apply]

private theorem isInteriorPoint_of_chart (F : CircleFibration C U)
    {V : TopologicalSpace.Opens F.base.Carrier}
    (τ : TopologicalSpace.Opens.comap F.projection V ≃ₘ⟮C.model,
      (SurfaceModel.model F.base.kind).prod (𝓡 1)⟯ (V × Circle))
    (hτ : ∀ x, (τ x).1.val = F.projection x.val)
    (x : TopologicalSpace.Opens.comap F.projection V)
    (hx : (SurfaceModel.model F.base.kind).IsInteriorPoint (F.projection x.val)) :
    C.model.IsInteriorPoint x.val := by
  have hfst : (SurfaceModel.model F.base.kind).IsInteriorPoint (τ x).1 := by
    rw [ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val, hτ]
    exact hx
  have h1 : ((SurfaceModel.model F.base.kind).prod (𝓡 1)).IsInteriorPoint (τ x) := by
    have hmem : τ x ∈ ((SurfaceModel.model F.base.kind).prod (𝓡 1)).interior
        (V × Circle) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨hfst, BoundarylessManifold.isInteriorPoint⟩
    exact hmem
  exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.mp
    (((τ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).mpr h1)

theorem isInteriorPoint_of_projection (F : CircleFibration C U) {x : U}
    (hx : (SurfaceModel.model F.base.kind).IsInteriorPoint (F.projection x)) :
    C.model.IsInteriorPoint x :=
  isInteriorPoint_of_chart F (F.trivialization (F.projection x))
    (F.projection_trivialization (F.projection x))
    ⟨x, F.mem_neighborhood (F.projection x)⟩ hx

theorem surjective_mfderiv_projection (F : CircleFibration C U) (x : U) :
    Function.Surjective (mfderiv C.model (SurfaceModel.model F.base.kind) F.projection x) := by
  set N := F.neighborhood (F.projection x)
  set x' : TopologicalSpace.Opens.comap F.projection N := ⟨x, F.mem_neighborhood _⟩
  obtain ⟨τ, hproj⟩ : ∃ τ : TopologicalSpace.Opens.comap F.projection N ≃ₘ⟮C.model,
      (SurfaceModel.model F.base.kind).prod (𝓡 1)⟯ (N × Circle),
      ∀ y, (τ y).1.val = F.projection y.val :=
    ⟨F.trivialization (F.projection x), F.projection_trivialization (F.projection x)⟩
  intro w
  obtain ⟨v, hv⟩ := (τ.mfderivToContinuousLinearEquiv (by simp) x').surjective
    ((w, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  refine ⟨v, ?_⟩
  have hπ : MDifferentiableAt C.model (SurfaceModel.model F.base.kind) F.projection x :=
    F.smooth.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt C.model C.model
      (Subtype.val : TopologicalSpace.Opens.comap F.projection N → U) x' :=
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) x'
  have h1 := mfderiv_comp_apply x' hπ hval v
  rw [mfderiv_subtype_val_apply] at h1
  have hvf : MDifferentiableAt ((SurfaceModel.model F.base.kind).prod (𝓡 1))
      (SurfaceModel.model F.base.kind) (Subtype.val ∘ Prod.fst : N × Circle → F.base.Carrier)
      (τ x') :=
    (((contMDiff_subtype_val (n := ∞)).comp contMDiff_fst).mdifferentiable (by simp)) _
  have hτ : MDifferentiableAt C.model ((SurfaceModel.model F.base.kind).prod (𝓡 1))
      τ x' := (τ.contMDiff.mdifferentiable (by simp)) x'
  have h2 := mfderiv_comp_apply x' hvf hτ v
  have hcomp : (Subtype.val ∘ Prod.fst) ∘ τ =
      (F.projection ∘ Subtype.val : TopologicalSpace.Opens.comap F.projection N →
        F.base.Carrier) := funext fun y => hproj y
  have hv' : mfderiv C.model ((SurfaceModel.model F.base.kind).prod (𝓡 1)) τ x' v =
      ((w, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := hv
  have h3 : mfderiv ((SurfaceModel.model F.base.kind).prod (𝓡 1))
      (SurfaceModel.model F.base.kind) (Subtype.val ∘ Prod.fst : N × Circle → F.base.Carrier)
      (τ x') ((w, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = w := by
    have h4 := mfderiv_comp_apply (τ x')
      (((contMDiff_subtype_val (n := ∞) (I := SurfaceModel.model F.base.kind)
        (U := N)).mdifferentiable (by simp)) (τ x').1)
      (mdifferentiableAt_fst (I := SurfaceModel.model F.base.kind) (I' := 𝓡 1))
      ((w, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    refine h4.trans ?_
    rw [mfderiv_fst, mfderiv_subtype_val_apply]
    rfl
  rw [hcomp, hv', h3] at h2
  rw [← h1]
  exact h2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleFibration
