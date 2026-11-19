module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.LocallyConvex.Separation
public import DifferentialGeometry.Topology.Manifold.InteriorBoundaryImage
public import DifferentialGeometry.Topology.Manifold.BallComplement
public import DifferentialGeometry.Topology.Manifold.Boundary.Interior
public import DifferentialGeometry.Analysis.Normed.EuclideanSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PortCollar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents
public import DifferentialGeometry.Geometry.Collapse.LocalExport.Inhabitants.CircleChart
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology NNReal

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : CompactCarrier.{u}} {F : M → W.Carrier}

theorem symm_writtenInExtChartAt_mem_interior_range (_hdim : Module.finrank ℝ E = 3)
    (hF : ContMDiff I W.model ∞ F) (hbij : ∀ q, Bijective (mfderiv I W.model F q)) {q : M}
    {x : E} (hxT : x ∈ (extChartAt I q).target)
    (hxS : F ((extChartAt I q).symm x) ∈ (extChartAt W.model (F q)).source)
    (hxI : x ∈ interior (range I)) :
    (extChartAt W.model (F q)).symm (writtenInExtChartAt I W.model q F x) ∈
      interior (range F) := by
  have hm : (extChartAt I q).symm x ∈ (chartAt H q).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I q).map_target hxT
  have heq : (extChartAt W.model (F q)).symm (writtenInExtChartAt I W.model q F x) =
      F ((extChartAt I q).symm x) := by
    simp only [writtenInExtChartAt, Function.comp_apply]
    exact (extChartAt W.model (F q)).left_inv hxS
  rw [heq]
  apply DifferentialGeometry.Topology.Manifold.isInteriorPoint_image_of_isInteriorPoint hF hbij
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H q) hm]
  change extChartAt I q ((extChartAt I q).symm x) ∈ interior (extChartAt I q).target
  rw [(extChartAt I q).right_inv hxT, extChartAt_target, interior_inter]
  refine ⟨?_, ?_⟩
  · have hopen : IsOpen (I.symm ⁻¹' (chartAt H q).target) :=
      (chartAt H q).open_target.preimage I.continuous_symm
    rw [hopen.interior_eq]
    rw [extChartAt_target] at hxT
    exact hxT.1
  · exact hxI

omit [IsManifold I ∞ M] in
theorem not_mem_interior_range_of_isBoundaryPoint [CompactSpace M]
    (hF : ContMDiff I W.model ∞ F) (hbij : ∀ q, Bijective (mfderiv I W.model F q))
    (hinj : Injective F) {q : M} (hq : I.IsBoundaryPoint q) (hqW : F q ∈ W.interior) :
    F q ∉ interior (range F) := by
  intro hint
  set φ := extChartAt I q with hφ
  set ψ := extChartAt W.model (F q) with hψ
  set g := writtenInExtChartAt I W.model q F with hg
  obtain ⟨ℓ, hℓ0, hℓ⟩ := DifferentialGeometry.Topology.Manifold.exists_support_of_mem_frontier_range (I := I) hq
  obtain ⟨A, hA⟩ := DifferentialGeometry.Topology.Manifold.exists_continuousLinearEquiv_mfderiv hbij q
  have hd : HasFDerivWithinAt g (A : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) (range I) (φ q) := by
    rw [hA]
    exact DifferentialGeometry.Topology.Manifold.hasFDerivWithinAt_writtenInExtChartAt hF q
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    apply hℓ0
    ext v
    by_contra hv
    exact h ⟨v, by simpa using hv⟩
  set nn : E := (ℓ v)⁻¹ • v with hnn_def
  have hnn : ℓ nn = 1 := by simp [nn, hv]
  set w := A nn with hw
  set ε : ℝ := 1 / (2 * (‖w‖ + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hext := DifferentialGeometry.Topology.Manifold.halfSpace_exterior_estimate
    (Q := range I) (g := g) (fun z hz => hℓ z hz) hd hε
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hext
  have hVq : φ.source ∩ φ ⁻¹' V ∈ 𝓝 q :=
    inter_mem (extChartAt_source_mem_nhds q) ((continuousAt_extChartAt q).preimage_mem_nhds hV)
  have hemb := (hF.continuous.isClosedEmbedding hinj).isEmbedding
  rw [hemb.isInducing.nhds_eq_comap] at hVq
  obtain ⟨G, hG, hGsub⟩ := Filter.mem_comap.mp hVq
  have hK : G ∩ interior (range F) ∩ ψ.source ∈ 𝓝 (F q) :=
    inter_mem (inter_mem hG (isOpen_interior.mem_nhds hint)) (extChartAt_source_mem_nhds (F q))
  have hK' : ψ.symm ⁻¹' (G ∩ interior (range F) ∩ ψ.source) ∈ 𝓝 (ψ (F q)) :=
    extChartAt_preimage_mem_nhds hK
  have htarget : ψ.target ∈ 𝓝 (ψ (F q)) :=
    mem_interior_iff_mem_nhds.mp ((W.model.isInteriorPoint_iff (x := F q)).mp hqW)
  have hpath : Tendsto (fun s : ℝ => ψ (F q) - s • w) (𝓝[>] 0) (𝓝 (ψ (F q))) := by
    have hc : Continuous (fun s : ℝ => ψ (F q) - s • w) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 := hc.tendsto 0
    simp only [zero_smul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hsK, hsT⟩, hs⟩ :=
    ((hpath.eventually (inter_mem hK' htarget)).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs
  obtain ⟨⟨hzG, hzint⟩, -⟩ := hsK
  obtain ⟨m, hm⟩ := interior_subset hzint
  have hmV : m ∈ φ.source ∩ φ ⁻¹' V := hGsub (show F m ∈ G by rw [hm]; exact hzG)
  have hφm : φ m ∈ V ∩ range I :=
    ⟨hmV.2, extChartAt_target_subset_range q (φ.map_source hmV.1)⟩
  have hgm : g (φ m) = ψ (F q) - s • w := by
    have h1 : g (φ m) = ψ (F m) := by
      change ψ (F (φ.symm (φ m))) = ψ (F m)
      rw [φ.left_inv hmV.1]
    rw [h1, hm]
    exact ψ.right_inv hsT
  have hgq : g (φ q) = ψ (F q) :=
    DifferentialGeometry.Topology.Manifold.writtenInExtChartAt_self q
  have hest : -(ε * ‖g (φ m) - g (φ q)‖) ≤ ℓ (A.symm (g (φ m) - g (φ q))) := hVsub hφm
  rw [hgm, hgq] at hest
  have hsub : ψ (F q) - s • w - ψ (F q) = -(s • w) := by abel
  have h1 : ‖ψ (F q) - s • w - ψ (F q)‖ = s * ‖w‖ := by
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have h2 : ℓ (A.symm (ψ (F q) - s • w - ψ (F q))) = -s := by
    rw [hsub]
    simp [w, hnn]
  rw [h1, h2] at hest
  have hw1 : ε * ‖w‖ < 1 := by
    rw [hε_def, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith only [norm_nonneg w]
  have hsle : s ≤ ε * (s * ‖w‖) := by linarith only [hest]
  have hslt : ε * (s * ‖w‖) < s := by
    have h : s * (ε * ‖w‖) < s * 1 := mul_lt_mul_of_pos_left hw1 hs0
    calc ε * (s * ‖w‖) = s * (ε * ‖w‖) := by ring
      _ < s * 1 := h
      _ = s := by ring
  exact absurd hsle (not_le.mpr hslt)

end Manifold

section Pieces

local instance CycleHalfSpace.diskCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance CycleHalfSpace.diskSmooth : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

variable {W : CompactCarrier.{u}}

theorem PieceFold.map_mem_interior_range (P : PieceFold W) {q : P.Piece}
    (hq : (𝓡∂ 3).IsInteriorPoint q) : P.map q ∈ interior (range P.map) :=
  DifferentialGeometry.Topology.Manifold.isInteriorPoint_image_of_isInteriorPoint P.smooth
    P.mfderiv_bijective hq

theorem PieceEmbedding.map_not_mem_interior_range (P : PieceEmbedding W) {q : P.Piece}
    (hq : (𝓡∂ 3).IsBoundaryPoint q) (hqW : P.map q ∈ W.interior) :
    P.map q ∉ interior (range P.map) :=
  not_mem_interior_range_of_isBoundaryPoint P.smooth P.mfderiv_bijective P.injective hq hqW

theorem PieceEmbedding.map_mem_interior_range_iff {P : PieceEmbedding W} {q : P.Piece}
    (hqW : P.map q ∈ W.interior) :
    P.map q ∈ interior (range P.map) ↔ (𝓡∂ 3).IsInteriorPoint q := by
  refine ⟨fun h => ?_, P.map_mem_interior_range⟩
  rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
  exact fun hb => P.map_not_mem_interior_range hb hqW h

theorem PieceFold.exists_entering (P : PieceFold W) {q : P.Piece}
    (hq : (𝓡∂ 3).IsBoundaryPoint q) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model (P.map q) (P.map q)),
        ε * ‖y - extChartAt W.model (P.map q) (P.map q)‖ <
            κ (y - extChartAt W.model (P.map q) (P.map q)) →
          (extChartAt W.model (P.map q)).symm y ∈ interior (range P.map) := by
  refine DifferentialGeometry.Topology.Manifold.exists_entering_of_halfSpace finrank_euclideanSpace_fin P.smooth P.mfderiv_bijective
    (ℓ := EuclideanSpace.proj (0 : Fin 3))
    (DifferentialGeometry.Analysis.EuclideanSpace.proj_ne_zero 0) isOpen_univ
    (mem_univ _) (DifferentialGeometry.Topology.Manifold.extChartAt_coord_eq_zero_of_isBoundaryPoint hq) ?_
  rw [inter_univ, inter_univ, range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem isBoundaryPoint_iccEnd (b : Bool) : (𝓡∂ 1).IsBoundaryPoint (iccEnd b) := by
  cases b
  · rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_false_eq_bot]
    exact Icc_isBoundaryPoint_bot
  · rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_true_eq_top]
    exact Icc_isBoundaryPoint_top

theorem handle_isBoundaryPoint_iff {p : ClosedCell 2 × Icc (0 : ℝ) 1} :
    ((𝓡∂ 2).prod (𝓡∂ 1)).IsBoundaryPoint p ↔
      p.1 ∈ diskRim ∨ p.2 = iccEnd false ∨ p.2 = iccEnd true := by
  have h := Set.ext_iff.mp (ModelWithCorners.boundary_prod (I := 𝓡∂ 2) (J := 𝓡∂ 1)
    (M := ClosedCell 2) (N := Icc (0 : ℝ) 1)) p
  change ((𝓡∂ 2).prod (𝓡∂ 1)).IsBoundaryPoint p ↔ _ at h
  rw [h, boundary_Icc, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_false_eq_bot, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.iccEnd_true_eq_top]
  simp only [Set.prod, mem_union, mem_ofPred_eq, mem_univ, true_and, and_true, mem_insert_iff,
    mem_singleton_iff]
  change (p.2 = ⊥ ∨ p.2 = ⊤) ∨ p.1 ∈ diskRim ↔ _
  tauto

theorem EdgeHandle.map_mem_interior_range (H : EdgeHandle W) {p : ClosedCell 2 × Icc (0 : ℝ) 1}
    (hp : ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint p) : H.map p ∈ _root_.interior (range H.map) :=
  DifferentialGeometry.Topology.Manifold.isInteriorPoint_image_of_isInteriorPoint H.smooth
    H.mfderiv_bijective hp

theorem EdgeHandle.map_not_mem_interior_range (H : EdgeHandle W)
    {p : ClosedCell 2 × Icc (0 : ℝ) 1} (hp : ((𝓡∂ 2).prod (𝓡∂ 1)).IsBoundaryPoint p) :
    H.map p ∉ _root_.interior (range H.map) :=
  not_mem_interior_range_of_isBoundaryPoint H.smooth H.mfderiv_bijective H.injective hp
    (H.interior ⟨p, rfl⟩)

theorem EdgeHandle.map_mem_interior_range_iff (H : EdgeHandle W)
    {p : ClosedCell 2 × Icc (0 : ℝ) 1} :
    H.map p ∈ _root_.interior (range H.map) ↔ ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint p := by
  refine ⟨fun h => ?_, H.map_mem_interior_range⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact fun hb => H.map_not_mem_interior_range hb h

theorem EdgeHandle.exists_entering_vertical (H : EdgeHandle W) {x : ClosedCell 2}
    (hx : x ∈ diskRim) {t : Icc (0 : ℝ) 1} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model (H.map (x, t)) (H.map (x, t))),
        ε * ‖y - extChartAt W.model (H.map (x, t)) (H.map (x, t))‖ <
            κ (y - extChartAt W.model (H.map (x, t)) (H.map (x, t))) →
          (extChartAt W.model (H.map (x, t))).symm y ∈ _root_.interior (range H.map) := by
  set ℓ₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) with hℓ₁
  set ℓ₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _) with hℓ₂
  have hℓ₁0 : ℓ₁ ≠ 0 := by
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
      L (EuclideanSpace.single 0 1, 0)) h
    simp [ℓ₁] at this
  have htint : (𝓡∂ 1).IsInteriorPoint t := Icc_isInteriorPoint_interior ⟨ht0, ht1⟩
  refine DifferentialGeometry.Topology.Manifold.exists_entering_of_halfSpace DifferentialGeometry.Analysis.finrank_euclideanTwo_prod_euclideanOne H.smooth H.mfderiv_bijective
    (ℓ := ℓ₁) hℓ₁0 (O := ℓ₂ ⁻¹' Ioi 0) (isOpen_Ioi.preimage ℓ₂.continuous) ?_ ?_ ?_
  · rw [mem_preimage, extChartAt_prod]
    exact DifferentialGeometry.Topology.Manifold.extChartAt_coord_pos_of_isInteriorPoint htint
  · rw [extChartAt_prod]
    exact DifferentialGeometry.Topology.Manifold.extChartAt_coord_eq_zero_of_isBoundaryPoint hx
  · ext p
    simp only [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace, mem_inter_iff,
      mem_prod, mem_ofPred_eq, mem_preimage, mem_Ioi, ℓ₁, ℓ₂, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.le⟩, h2⟩

theorem EdgeHandle.exists_entering_endDisk (H : EdgeHandle W) {x : ClosedCell 2}
    (hx : x ∉ diskRim) (b : Bool) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model (H.map (x, iccEnd b)) (H.map (x, iccEnd b))),
        ε * ‖y - extChartAt W.model (H.map (x, iccEnd b)) (H.map (x, iccEnd b))‖ <
            κ (y - extChartAt W.model (H.map (x, iccEnd b)) (H.map (x, iccEnd b))) →
          (extChartAt W.model (H.map (x, iccEnd b))).symm y ∈ _root_.interior (range H.map) := by
  set ℓ₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) with hℓ₁
  set ℓ₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _) with hℓ₂
  have hℓ₂0 : ℓ₂ ≠ 0 := by
    intro h
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
      L (0, EuclideanSpace.single 0 1)) h
    simp [ℓ₂] at this
  have hxint : (𝓡∂ 2).IsInteriorPoint x :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  refine DifferentialGeometry.Topology.Manifold.exists_entering_of_halfSpace DifferentialGeometry.Analysis.finrank_euclideanTwo_prod_euclideanOne H.smooth H.mfderiv_bijective
    (ℓ := ℓ₂) hℓ₂0 (O := ℓ₁ ⁻¹' Ioi 0) (isOpen_Ioi.preimage ℓ₁.continuous) ?_ ?_ ?_
  · rw [mem_preimage, extChartAt_prod]
    exact DifferentialGeometry.Topology.Manifold.extChartAt_coord_pos_of_isInteriorPoint hxint
  · rw [extChartAt_prod]
    exact DifferentialGeometry.Topology.Manifold.extChartAt_coord_eq_zero_of_isBoundaryPoint
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.isBoundaryPoint_iccEnd b)
  · ext p
    simp only [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace, mem_inter_iff,
      mem_prod, mem_ofPred_eq, mem_preimage, mem_Ioi, ℓ₁, ℓ₂, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.le, h1⟩, h2⟩

end Pieces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
