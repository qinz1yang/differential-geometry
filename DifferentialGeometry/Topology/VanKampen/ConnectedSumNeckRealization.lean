module

public import Mathlib.Data.Set.Inclusion
public import DifferentialGeometry.Topology.Collar.Rescaling
public import DifferentialGeometry.Topology.Order.IntervalPush
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
public import DifferentialGeometry.Topology.VanKampen.BallChartEmbeddedCellCollar
public import DifferentialGeometry.Topology.Attachment.NeckRealization

@[expose] public section

set_option autoImplicit false

open Set Topology Filter
open scoped ContinuousMap unitInterval Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Collar
open DifferentialGeometry.Topology.Manifold.Attachment

private noncomputable def connectedSumNeckHomeomorphDoubleMappingCylinder
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (ℓ : CellBoundary 3 → K) (r : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeck ℓ r glue ≃ₜ
      DifferentialGeometry.Topology.DoubleMappingCylinder ℓ (fun b => r (glue b)) :=
  Homeomorph.Quot.congrRight (by
    intro a b
    simp [DifferentialGeometry.Topology.adjunctionRel, connectedSumNeckBoundaryInclusion,
      connectedSumNeckAttachingMap,
      DifferentialGeometry.Topology.DoubleMappingCylinder.boundaryInclusion,
      DifferentialGeometry.Topology.DoubleMappingCylinder.attachingMap])

theorem connectedSumNeck_homeomorph_adjunctionSpace_of_collar
    {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (ℓ : CellBoundary 3 → X) (r : CellBoundary 3 → Y)
    (hℓ : Continuous ℓ) (hr : Continuous r)
    (hℓinj : Function.Injective ℓ) (hrinj : Function.Injective r)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (c : CellBoundary 3 × Icc (0 : ℝ) 1 → X) (hc : Topology.IsEmbedding c)
    (hzero : ∀ b : CellBoundary 3, c (b, (0 : Icc (0 : ℝ) 1)) = ℓ b)
    (hopen : IsOpen (c '' {q | (q.2 : ℝ) < 3 / 4})) :
    Nonempty (ConnectedSumNeck ℓ r glue ≃ₜ
      AdjunctionSpace ℓ (fun b => r (glue b))) := by
  have hφr : Continuous (fun b => r (glue b)) := hr.comp glue.continuous
  have hφrinj : Function.Injective (fun b => r (glue b)) := hrinj.comp glue.injective
  obtain ⟨e⟩ :=
    DifferentialGeometry.Topology.double_mapping_cylinder_homeomorph_adjunction_space_of_collar
      ℓ (fun b => r (glue b)) hℓ hφr hℓinj hφrinj c hc hzero hopen
  exact ⟨(connectedSumNeckHomeomorphDoubleMappingCylinder ℓ r glue).trans e⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology

theorem adjunctionSpace_homeomorph_of_piece_homeomorph
    {A B X A' B' X' : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace X']
    (i : A → B) (φ : A → X) (i' : A' → B') (φ' : A' → X')
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (eX : X ≃ₜ X')
    (hB : ∀ a, eB (i a) = i' (eA a)) (hX : ∀ a, eX (φ a) = φ' (eA a)) :
    Nonempty (AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ') := by
  have hB' : ∀ a', eB.symm (i' a') = i (eA.symm a') := by
    intro a'
    have h1 : i' a' = eB (i (eA.symm a')) := by
      have h2 := hB (eA.symm a')
      rw [eA.apply_symm_apply] at h2
      exact h2.symm
    rw [h1, eB.symm_apply_apply]
  have hX' : ∀ a', eX.symm (φ' a') = φ (eA.symm a') := by
    intro a'
    have h1 : φ' a' = eX (φ (eA.symm a')) := by
      have h2 := hX (eA.symm a')
      rw [eA.apply_symm_apply] at h2
      exact h2.symm
    rw [h1, eX.symm_apply_apply]
  let F : B ⊕ X → AdjunctionSpace i' φ' := adjunctionMk i' φ' ∘ Sum.map eB eX
  have hF : ∀ a b, adjunctionRel i φ a b → F a = F b := by
    rintro a b ⟨s, hs | hs⟩
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionCell i' φ' (eB (i s)) = adjunctionLower φ' (eX (φ s))
      rw [hB s, hX s]
      exact adjunction_coherence i' φ' (eA s)
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionLower φ' (eX (φ s)) = adjunctionCell i' φ' (eB (i s))
      rw [hB s, hX s]
      exact (adjunction_coherence i' φ' (eA s)).symm
  let F' : B' ⊕ X' → AdjunctionSpace i φ := adjunctionMk i φ ∘ Sum.map eB.symm eX.symm
  have hF' : ∀ a b, adjunctionRel i' φ' a b → F' a = F' b := by
    rintro a b ⟨s, hs | hs⟩
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionCell i φ (eB.symm (i' s)) = adjunctionLower φ (eX.symm (φ' s))
      rw [hB' s, hX' s]
      exact adjunction_coherence i φ (eA.symm s)
    · rcases hs with ⟨rfl, rfl⟩
      change adjunctionLower φ (eX.symm (φ' s)) = adjunctionCell i φ (eB.symm (i' s))
      rw [hB' s, hX' s]
      exact (adjunction_coherence i φ (eA.symm s)).symm
  let Ψ : AdjunctionSpace i φ → AdjunctionSpace i' φ' := Quot.lift F hF
  let Ψinv : AdjunctionSpace i' φ' → AdjunctionSpace i φ := Quot.lift F' hF'
  have hFcont : Continuous F :=
    (continuous_adjunctionMk i' φ').comp (eB.continuous.sumMap eX.continuous)
  have hF'cont : Continuous F' :=
    (continuous_adjunctionMk i φ).comp (eB.symm.continuous.sumMap eX.symm.continuous)
  have hΨcont : Continuous Ψ := continuous_adjunction_lift i φ hF hFcont
  have hΨinv_cont : Continuous Ψinv := continuous_adjunction_lift i' φ' hF' hF'cont
  have hleft : Function.LeftInverse Ψinv Ψ := by
    intro z
    refine Quot.inductionOn z ?_
    intro u
    rcases u with b | x
    · change Ψinv (adjunctionCell i' φ' (eB b)) = adjunctionCell i φ b
      change adjunctionCell i φ (eB.symm (eB b)) = adjunctionCell i φ b
      rw [eB.symm_apply_apply]
    · change Ψinv (adjunctionLower φ' (eX x)) = adjunctionLower φ x
      change adjunctionLower φ (eX.symm (eX x)) = adjunctionLower φ x
      rw [eX.symm_apply_apply]
  have hright : Function.RightInverse Ψinv Ψ := by
    intro w
    refine Quot.inductionOn w ?_
    intro u
    rcases u with b | x
    · change Ψ (adjunctionCell i φ (eB.symm b)) = adjunctionCell i' φ' b
      change adjunctionCell i' φ' (eB (eB.symm b)) = adjunctionCell i' φ' b
      rw [eB.apply_symm_apply]
    · change Ψ (adjunctionLower φ (eX.symm x)) = adjunctionLower φ' x
      change adjunctionLower φ' (eX (eX.symm x)) = adjunctionLower φ' x
      rw [eX.apply_symm_apply]
  have hHom : AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ' :=
    { toFun := Ψ
      invFun := Ψinv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hΨcont
      continuous_invFun := hΨinv_cont }
  exact ⟨hHom⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Collar
open DifferentialGeometry.Topology.Manifold.Attachment

theorem exists_collar_of_smoothEmbeddedClosedThreeCellWithCollar
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) :
    ∃ col : CellBoundary 3 × Icc (0 : ℝ) 1 → B.complement,
      Topology.IsEmbedding col ∧
        (∀ b : CellBoundary 3, col (b, (0 : Icc (0 : ℝ) 1)) = B.boundaryMap b) ∧
        IsOpen (col '' {q | (q.2 : ℝ) < 3 / 4}) := by
  let col : CellBoundary 3 × Icc (0 : ℝ) 1 → B.complement := fun q =>
    ⟨B.twoSidedCollar.toFun (q.1, (q.2 : ℝ)),
      (B.twoSidedCollar.mem_complement_iff (q.1, (q.2 : ℝ))).mpr q.2.property.1⟩
  have hcol_val : ∀ q : CellBoundary 3 × Icc (0 : ℝ) 1,
      (col q : M) = B.twoSidedCollar.toFun (q.1, (q.2 : ℝ)) := fun q => rfl
  have hbase : Topology.IsEmbedding (Prod.map (id : CellBoundary 3 → CellBoundary 3)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    Topology.IsEmbedding.id.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal.isEmbedding
  have hcompeq : (Subtype.val ∘ col) =
      (B.twoSidedCollar.toFun ∘ Prod.map (id : CellBoundary 3 → CellBoundary 3)
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
    funext q
    exact hcol_val q
  have hcomp : Topology.IsEmbedding (Subtype.val ∘ col) := by
    rw [hcompeq]
    exact B.twoSidedCollar.isOpenEmbedding_toFun.isEmbedding.comp hbase
  have hcont1 : Continuous (fun q : CellBoundary 3 × Icc (0 : ℝ) 1 =>
      B.twoSidedCollar.toFun (q.1, (q.2 : ℝ))) :=
    B.twoSidedCollar.isOpenEmbedding_toFun.continuous.comp (by fun_prop)
  have hcolcont : Continuous col :=
    Continuous.subtype_mk (f := fun q : CellBoundary 3 × Icc (0 : ℝ) 1 =>
        B.twoSidedCollar.toFun (q.1, (q.2 : ℝ))) hcont1
      (fun q => (B.twoSidedCollar.mem_complement_iff (q.1, (q.2 : ℝ))).mpr q.2.property.1)
  have hisEmb : Topology.IsEmbedding col :=
    Topology.IsEmbedding.of_comp (f := col) (g := Subtype.val) hcolcont
      continuous_subtype_val hcomp
  refine ⟨col, hisEmb, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    change B.twoSidedCollar.toFun (b, (0 : ℝ)) = B.toFun (cellBoundaryInclusion 3 b)
    rw [B.twoSidedCollar.zero_eq]
  · have hW : IsOpen (B.twoSidedCollar.toFun ''
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) (3 / 4))) :=
      B.twoSidedCollar.isOpenEmbedding_toFun.isOpenMap _
        (isOpen_univ.prod isOpen_Ioo)
    have hset : col '' {q : CellBoundary 3 × Icc (0 : ℝ) 1 | (q.2 : ℝ) < 3 / 4} =
        Subtype.val ⁻¹' (B.twoSidedCollar.toFun ''
          (Set.univ ×ˢ Set.Ioo (-1 : ℝ) (3 / 4))) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, (q.2 : ℝ)), ⟨Set.mem_univ _, by
          exact ⟨by linarith [q.2.property.1], hq⟩⟩, (hcol_val q).symm⟩
      · rintro ⟨q, hq, hpq⟩
        have hq2 : q.2 ∈ Set.Ioo (-1 : ℝ) (3 / 4) := hq.2
        have hpmem : B.twoSidedCollar.toFun q ∈ embeddedCellComplement B.toFun :=
          hpq ▸ p.2
        have hq0 : (0 : ℝ) ≤ q.2 := (B.twoSidedCollar.mem_complement_iff q).mp hpmem
        refine ⟨(q.1, ⟨q.2, hq0, le_of_lt (lt_of_lt_of_le hq2.2 (by norm_num))⟩), ?_, ?_⟩
        · exact lt_of_lt_of_le hq2.2 (by norm_num)
        · apply Subtype.ext
          rw [hcol_val, hpq]
    rw [hset]
    exact hW.preimage continuous_subtype_val

def EmbeddedCellChartIdentification {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) (c : BallChart 3 (𝓡 3) M) : Prop :=
  ∃ e : B.complement ≃ₜ c.Punctured,
    ∀ b : CellBoundary 3,
      e (B.boundaryMap b) =
        c.boundaryMap (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo b)

def EmbeddedCellAttachingCompatibility {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (B : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo) : Prop :=
  ∃ e : B.complement ≃ₜ d.Punctured,
    ∀ b : CellBoundary 3,
      e (B.boundaryMap (glue b)) =
        d.boundaryMap (a (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo b))

theorem embeddedCellChartIdentification_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (c : BallChart 3 (𝓡 3) M) :
    EmbeddedCellChartIdentification (smoothEmbeddedClosedThreeCellWithCollarOfBallChart c) c :=
  ⟨ballChartCellComplementHomeomorph c, fun _ => Subtype.ext rfl⟩

theorem embeddedCellAttachingCompatibility_smoothEmbeddedClosedThreeCellWithCollarOfBallChart
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo) :
    EmbeddedCellAttachingCompatibility (smoothEmbeddedClosedThreeCellWithCollarOfBallChart d)
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (a.trans CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm))
      d a :=
  ⟨ballChartCellComplementHomeomorph d, fun _ => Subtype.ext rfl⟩

theorem embeddedCellConnectedSum_homeomorph_connectedSumQuotient
    {M N : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
    (a : SphereTwo ≃ₜ SphereTwo)
    (hM : EmbeddedCellChartIdentification BM c)
    (hN : EmbeddedCellAttachingCompatibility BN glue d a) :
    Nonempty (EmbeddedCellConnectedSum BM BN glue ≃ₜ ConnectedSumQuotient c d a) := by
  obtain ⟨eM, heM⟩ := hM
  obtain ⟨eN, heN⟩ := hN
  obtain ⟨collar, hcollar, hcollar_zero, hcollar_open⟩ :=
    exists_collar_of_smoothEmbeddedClosedThreeCellWithCollar BM
  have hopenM : IsOpen (embeddedCellInteriorImage BM.toFun) :=
    isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding BM.toFun
      BM.isSmoothEmbedding_interior
  have hopenN : IsOpen (embeddedCellInteriorImage BN.toFun) :=
    isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding BN.toFun
      BN.isSmoothEmbedding_interior
  have hcompM : CompactSpace BM.complement :=
    isCompact_iff_compactSpace.mp hopenM.isClosed_compl.isCompact
  have hcompN : CompactSpace BN.complement :=
    isCompact_iff_compactSpace.mp hopenN.isClosed_compl.isCompact
  let _ : CompactSpace BM.complement := hcompM
  let _ : CompactSpace BN.complement := hcompN
  have hinjM : Function.Injective BM.boundaryMap := by
    intro b b' h
    exact Set.inclusion_injective (s := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1})
      (t := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1}) (fun _ hx => le_of_eq hx)
      (BM.injective_toFun (congrArg Subtype.val h))
  have hinjN : Function.Injective BN.boundaryMap := by
    intro b b' h
    exact Set.inclusion_injective (s := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1})
      (t := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1}) (fun _ hx => le_of_eq hx)
      (BN.injective_toFun (congrArg Subtype.val h))
  have hφN : Continuous (fun b => BN.boundaryMap (glue b)) :=
    BN.continuous_boundaryMap.comp glue.continuous
  have hφNinj : Function.Injective (fun b => BN.boundaryMap (glue b)) :=
    hinjN.comp glue.injective
  obtain ⟨hneckGeneral⟩ :=
    DifferentialGeometry.Topology.double_mapping_cylinder_homeomorph_adjunction_space_of_collar
      BM.boundaryMap (fun b => BN.boundaryMap (glue b))
      BM.continuous_boundaryMap hφN hinjM hφNinj collar hcollar hcollar_zero hcollar_open
  let hneck : ConnectedSumNeck BM.boundaryMap BN.boundaryMap glue ≃ₜ
      AdjunctionSpace BM.boundaryMap (fun b => BN.boundaryMap (glue b)) :=
    (connectedSumNeckHomeomorphDoubleMappingCylinder BM.boundaryMap BN.boundaryMap glue).trans
      hneckGeneral
  obtain ⟨hpiece⟩ := adjunctionSpace_homeomorph_of_piece_homeomorph
    (A := CellBoundary 3) (B := BM.complement) (X := BN.complement)
    (A' := SphereTwo) (B' := c.Punctured) (X' := d.Punctured)
    BM.boundaryMap (fun b => BN.boundaryMap (glue b))
    c.boundaryMap (fun z => d.boundaryMap (a z))
    CellAttachment.cellBoundaryThreeHomeomorphSphereTwo eM eN heM heN
  exact ⟨hneck.trans (hpiece.trans (Homeomorph.refl _))⟩

theorem exists_embeddedCellConnectedSum_homeomorph_connectedSum
    (M N : ConnectedClosedOrientedManifold.{u} 3)
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M.Carrier)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N.Carrier)
    (hM : EmbeddedCellChartIdentification BM (orientedBallChart M).toBallChart)
    (hN : EmbeddedCellAttachingCompatibility BN
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (boundaryAttachment.1.toHomeomorph.trans
          CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm))
      (orientedBallChart N).toBallChart boundaryAttachment.1.toHomeomorph) :
    Nonempty (EmbeddedCellConnectedSum BM BN
      (CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.trans
        (boundaryAttachment.1.toHomeomorph.trans
          CellAttachment.cellBoundaryThreeHomeomorphSphereTwo.symm)) ≃ₜ
      (connectedSum M N).Carrier) :=
  embeddedCellConnectedSum_homeomorph_connectedSumQuotient BM BN _
    (orientedBallChart M).toBallChart (orientedBallChart N).toBallChart
    boundaryAttachment.1.toHomeomorph hM hN

end DifferentialGeometry.Topology.ThreeManifold
