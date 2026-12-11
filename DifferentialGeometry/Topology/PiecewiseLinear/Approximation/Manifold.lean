/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ApproximationManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.CellDiagramApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceDisks
public import DifferentialGeometry.Topology.PiecewiseLinear.Normalization
public import DifferentialGeometry.Topology.PiecewiseLinear.PLApproximationOfOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSmoothingCompact
public import DifferentialGeometry.Topology.PiecewiseLinear.ResidualBalls
public import DifferentialGeometry.Topology.PiecewiseLinear.SourceFaceOrder

public section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

section

universe u

theorem cellDiagram :
    ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
      [MetricSpace M₂] [SecondCountableTopology M₂]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
      [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)] {U : Set M₁}, IsOpen U →
      ∀ {h : M₁ → M₂}, Topology.IsEmbedding (U.domRestrict h) →
      ∀ η : M₁ → ℝ, ContinuousOn η U → (∀ x ∈ U, 0 < η x) →
      ∃ (Λ : Type u) (dim : Λ → ℕ) (face : Λ → Set Λ)
        (P Q : Λ → Set (EuclideanSpace ℝ (Fin 3)))
        (r : (l : Λ) → (Fin (dim l + 1) → ℝ) → EuclideanSpace ℝ (Fin 3))
        (s : (l : Λ) → (Fin (dim l + 1) → ℝ) → EuclideanSpace ℝ (Fin 3))
        (u : Λ → EuclideanSpace ℝ (Fin 3) → M₁) (v : Λ → EuclideanSpace ℝ (Fin 3) → M₂)
        (sourceCell : Λ → Set M₁) (targetCell : Λ → Set M₂) (carrier : Λ → Set M₂),
        (∀ l, dim l ≤ 3) ∧
        (∀ l, IsPLHomeomorphOn (r l) (Convexity.StdSimplex.coordinateSet ℝ (Fin (dim l + 1)))
          (P l)) ∧
        (∀ l, IsPLHomeomorphOn (s l) (Convexity.StdSimplex.coordinateSet ℝ (Fin (dim l + 1)))
          (Q l)) ∧
        (∀ l, IsPLHomeomorphInto 3 (u l) (P l)) ∧
        (∀ l, IsPLHomeomorphInto 3 (v l) (Q l)) ∧
        (∀ l, sourceCell l = u l '' P l) ∧ (∀ l, targetCell l = v l '' Q l) ∧
        (∀ l m, m ∈ face l → m = l ∨ dim m < dim l) ∧
        (∀ l, u l '' (r l '' stdSimplexBoundary (dim l)) = ⋃ m ∈ face l \ {l}, sourceCell m) ∧
        (∀ l, v l '' (s l '' stdSimplexBoundary (dim l)) = ⋃ m ∈ face l \ {l}, targetCell m) ∧
        (∀ l m, sourceCell l ∩ sourceCell m = ⋃ k ∈ face l ∩ face m, sourceCell k) ∧
        (∀ l m, targetCell l ∩ targetCell m = ⋃ k ∈ face l ∩ face m, targetCell k) ∧
        (∀ x ∈ ⋃ l, sourceCell l, ∃ W ∈ 𝓝 x, {l | (sourceCell l ∩ W).Nonempty}.Finite) ∧
        (∀ y ∈ ⋃ l, targetCell l, ∃ W ∈ 𝓝 y, {l | (targetCell l ∩ W).Nonempty}.Finite) ∧
        (⋃ l, sourceCell l) = U ∧
        (∀ l, h '' sourceCell l ∪ targetCell l ⊆ carrier l) ∧
        ∀ l, ∀ x ∈ sourceCell l, ∀ y ∈ carrier l, ∀ z ∈ carrier l, dist y z < η x := by
  classical
  intro M₁ M₂ _ _ _ _ _ _ _ _ _ U hU h hh η hηc hηpos
  rcases isEmpty_or_nonempty M₁ with hM | hM
  · have hUe : U = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => (hM.false x).elim
    refine ⟨PEmpty.{u + 1}, fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ => ∅, fun _ _ => 0,
      fun _ _ => 0, fun l _ => l.elim, fun l _ => l.elim, fun _ => ∅, fun _ => ∅, fun _ => ∅,
      fun l => l.elim, fun l => l.elim, fun l => l.elim, fun l => l.elim, fun l => l.elim,
      fun l => l.elim, fun l => l.elim, fun l => l.elim, fun l => l.elim, fun l => l.elim,
      fun l => l.elim, fun l => l.elim, ?_, ?_, ?_, fun l => l.elim, fun l => l.elim⟩
    · intro x hx
      simp at hx
    · intro y hy
      simp at hy
    · simp [hUe]
  · obtain ⟨N, 𝒦, 𝒦', src, srcBd, H, cr, f₁, tgtV, tgtVBd, tgtE, tgtEBd, fbl, fblBd, hdata⟩ :=
      normalFamilyStatement hU hh hηc hηpos
    obtain ⟨tgtD, tgtDBd, tgtA, tgtABd, tgtP, hdisk⟩ := exists_faceDisks hdata
    obtain ⟨tgtR, tgtRBd, tgtX, tgtXBd, tgtI, tgtIBd, hres⟩ :=
      exists_residualBalls hdata hdisk
    have hface := sourceFace_iff_cutLe hdata
    set tc : CutLabelOf 𝒦 𝒦' → Set M₂ :=
      labelCarrier tgtV tgtR tgtE tgtD tgtX tgtA tgtI tgtP with htcdef
    set tcBd : CutLabelOf 𝒦 𝒦' → Set M₂ :=
      labelCarrier tgtVBd tgtRBd tgtEBd tgtDBd tgtXBd tgtABd tgtIBd (fun _ => ∅) with htcbddef
    obtain ⟨-, -, -, -, -, -, -, hVcell₀, -, -, -, -, -, -, -, -, -⟩ := id hdata
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVfr, hEtile⟩ := id hres
    have hVtile : ∀ w : VertexIndex 𝒦 𝒦', tgtVBd w ⊆
        (⋃ (e : EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1), tgtE e) ∪
          ⋃ (x : PatchIndex 𝒦 𝒦') (_ : x.1.2 = w), tgtX x := fun w => by
      rw [(hVcell₀ w).boundary_eq_frontier]
      exact hVfr w
    obtain ⟨htbd, htinter⟩ :=
      targetRecognition_of_tiling hdata hdisk hres hVtile hEtile hface tc tcBd
        htcdef htcbddef
    obtain ⟨hcut, hctrl, hgraph, -, -, htgtVdef, -, hVcell, hEcell, -, -, htetraCar, -, -, -,
      -, -⟩ := id hdata
    obtain ⟨hDcell, -, -, -, -, hAcell, -, -, hPcell, -, -, -⟩ := id hdisk
    obtain ⟨hRcell, hXcell, hIcell, -, -, -, -, -, -, -, -, -, -, -, -, hresCar, -, -⟩ := id hres
    obtain ⟨-, -, -, hsc, hsbd, hsinter, hsdim, hsLF, hscover, -, -, -, -, -, -, -, -, hparent,
      -, hsupT, -, -, -, -, -⟩ := hcut
    obtain ⟨-, hHsub, hHlf, hHdiam, -, -⟩ := hctrl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcrF, hsupV, hcrfib, hcrH⟩ := hgraph
    have htcell : ∀ l, IsPLCellOn (dim l) (tc l) (tcBd l) := by
      intro l
      cases l with
      | vertexBall w => exact hVcell w
      | tetraBall t => exact hRcell t
      | splitDisk e => exact hEcell e
      | faceDisk s => exact hDcell s
      | patch x => exact hXcell x
      | faceArc a => exact hAcell a
      | edgeArc i => exact hIcell i
      | markedPoint p => exact hPcell p
    have hne : ∀ l, (src l).Nonempty := fun l => (hsc l).nonempty
    have hcpt : ∀ l, IsCompact (src l) := fun l => (hsc l).isCompact
    have hsubU : ∀ l, src l ⊆ U := fun l => hscover ▸ subset_iUnion src l
    choose Pp rr uu hrr huu hsceq hsbdeq using hsc
    choose Qq ss vv hss hvv htceq htbdeq using htcell
    choose par hpar3 hparsub using hparent
    have hsimplexface : ∀ m : CutLabelOf 𝒦 𝒦', dim m = 3 →
        labelSimplex cr m ∈ 𝒦.complex.faces := by
      intro m hm
      rcases dim_eq_three hm with ⟨w, rfl⟩ | ⟨t, rfl⟩
      · exact hcrF w
      · exact t.2.1
    have hsupport : ∀ m : CutLabelOf 𝒦 𝒦', dim m = 3 →
        src m ⊆ CarrierSupport 𝒦 (labelSimplex cr m) := by
      intro m hm
      rcases dim_eq_three hm with ⟨w, rfl⟩ | ⟨t, rfl⟩
      · exact hsupV w
      · exact hsupT t
    have hcarS : ∀ m : CutLabelOf 𝒦 𝒦', dim m = 3 →
        h '' src m ⊆ H (labelSimplex cr m) := by
      intro m hm
      rcases dim_eq_three hm with ⟨w, rfl⟩ | ⟨t, rfl⟩
      · exact fun y hy => hcrH w (Or.inl hy)
      · exact htetraCar t
    have hcarY : ∀ m : CutLabelOf 𝒦 𝒦', dim m = 3 →
        H (labelSimplex cr m) ⊆ h '' U := fun m hm => hHsub _ (hsimplexface m hm)
    have hsmall : ∀ m : CutLabelOf 𝒦 𝒦', dim m = 3 → ∀ x ∈ src m,
        ∀ y ∈ H (labelSimplex cr m), ∀ z ∈ H (labelSimplex cr m),
        dist y z < η x := fun m hm x hx y hy z hz =>
      hHdiam _ (hsimplexface m hm) x (hsupport m hm hx) y hy z hz
    have htgtsub : ∀ l, tc l ⊆ tc (par l) := by
      intro l y hy
      have hmem : y ∈ ⋃ k ∈ faceCellsInCarrier src l ∩ faceCellsInCarrier src (par l), tc k :=
        mem_iUnion₂.mpr ⟨l, ⟨Subset.rfl, hparsub l⟩, hy⟩
      rw [← htinter l (par l)] at hmem
      exact hmem.2
    have hcarTop : ∀ l, tc (par l) ⊆ H (labelSimplex cr (par l)) := by
      intro l
      rcases dim_eq_three (hpar3 l) with ⟨w, hw⟩ | ⟨t, ht⟩
      · rw [hw, htcdef]
        intro y hy
        refine hcrH w (Or.inr ?_)
        rw [← htgtVdef w]
        exact hy
      · rw [ht, htcdef]
        exact hresCar t
    obtain ⟨hcarrier, hsmallfin⟩ :=
      carrier_subset_and_dist_lt_of_parent src tc (fun m => H (labelSimplex cr m)) par
        h η hparsub htgtsub (fun l => union_subset (hcarS (par l) (hpar3 l)) (hcarTop l))
        (fun l => hsmall (par l) (hpar3 l))
    have hfacefin : ∀ m, (faceCellsInCarrier src m).Finite := fun m =>
      finite_face_of_locallyFinite U src m hne (hcpt m) hsubU hsLF
    have hfib : ∀ m, {l | par l = m}.Finite := fun m =>
      (hfacefin m).subset fun l hl => hl ▸ hparsub l
    have hsimplexfib : ∀ σ : Finset (EuclideanSpace ℝ (Fin N)),
        {m : CutLabelOf 𝒦 𝒦' | dim m = 3 ∧
          labelSimplex cr m = σ}.Finite := by
      intro σ
      have hT : {t : SimplexIndex 𝒦 4 | t.1 = σ}.Finite :=
        Set.Subsingleton.finite fun a ha b hb => Subtype.ext (ha.trans hb.symm)
      refine (((hcrfib σ).image Label.vertexBall).union
        (hT.image Label.tetraBall)).subset ?_
      rintro m ⟨hm3, hmσ⟩
      rcases dim_eq_three hm3 with ⟨w, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨w, hmσ, rfl⟩
      · exact Or.inr ⟨t, hmσ, rfl⟩
    have hparfib : ∀ σ : Finset (EuclideanSpace ℝ (Fin N)),
        {l : CutLabelOf 𝒦 𝒦' | labelSimplex cr (par l) = σ}.Finite := by
      intro σ
      refine ((hsimplexfib σ).biUnion fun m _ => hfib m).subset fun l hl => ?_
      exact mem_iUnion₂.mpr ⟨par l, ⟨hpar3 l, hl⟩, rfl⟩
    have hdown : ∀ m l : ULift.{u} (CutLabelOf 𝒦 𝒦'), m.down = l.down → m = l := by
      rintro ⟨m⟩ ⟨l⟩ hml
      exact congrArg ULift.up hml
    have hfaceU : ∀ l m : ULift.{u} (CutLabelOf 𝒦 𝒦'),
        m ∈ faceCellsInCarrier (fun k : ULift.{u} (CutLabelOf 𝒦 𝒦') => src k.down) l \ {l} ↔
          m.down ∈ faceCellsInCarrier src l.down \ {l.down} :=
      fun l m => ⟨fun hm => ⟨hm.1, fun hd => hm.2 (hdown m l hd)⟩,
        fun hm => ⟨hm.1, fun he => hm.2 (congrArg ULift.down he)⟩⟩
    refine ⟨ULift.{u} (CutLabelOf 𝒦 𝒦'), fun l => dim l.down,
      faceCellsInCarrier (fun l : ULift.{u} (CutLabelOf 𝒦 𝒦') => src l.down),
      fun l => Pp l.down, fun l => Qq l.down, fun l => rr l.down, fun l => ss l.down,
      fun l => uu l.down, fun l => vv l.down, fun l => src l.down, fun l => tc l.down,
      fun l => H (labelSimplex cr (par l.down)), ?_, fun l => hrr l.down,
      fun l => hss l.down, fun l => huu l.down, fun l => hvv l.down, fun l => hsceq l.down,
      fun l => htceq l.down, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l => hcarrier l.down,
      fun l => hsmallfin l.down⟩
    · rintro ⟨l⟩
      cases l <;> simp [dim]
    · intro l m hm
      rcases hsdim l.down m.down hm with hEq | hlt
      · exact Or.inl (hdown m l hEq)
      · exact Or.inr hlt
    · intro l
      refine ((hsbdeq l.down).symm.trans (hsbd l.down)).trans ?_
      exact (biUnion_ulift_down src _ _ (hfaceU l)).symm
    · intro l
      refine ((htbdeq l.down).symm.trans (htbd l.down)).trans ?_
      exact (biUnion_ulift_down tc _ _ (hfaceU l)).symm
    · intro l m
      refine (hsinter l.down m.down).trans ?_
      exact (biUnion_ulift_down src _ _ fun _ => Iff.rfl).symm
    · intro l m
      refine (htinter l.down m.down).trans ?_
      exact (biUnion_ulift_down tc _ _ fun _ => Iff.rfl).symm
    · intro x hx
      obtain ⟨l₀, hl₀⟩ := mem_iUnion.mp hx
      have hxU : x ∈ U := by
        rw [← hscover]
        exact mem_iUnion.mpr ⟨l₀.down, hl₀⟩
      obtain ⟨W, hW, hfin⟩ := hsLF x hxU
      exact ⟨W, hW, finite_ulift_down _ hfin⟩
    · refine exists_nhds_finite_of_subset_carriers (h '' U) _ H
        (fun l => labelSimplex cr (par l.down))
        (fun l => (htgtsub l.down).trans (hcarTop l.down))
        (fun l => hcarY (par l.down) (hpar3 l.down))
        (fun σ => finite_ulift_down _ (hparfib σ)) ?_
      intro y hy
      obtain ⟨V, hV, hfin⟩ := hHlf y hy
      refine ⟨V, hV, hfin.subset ?_⟩
      rintro σ ⟨l, hl, hmem⟩
      exact ⟨hl ▸ hsimplexface (par l.down) (hpar3 l.down), hmem⟩
    · exact (iUnion_ulift_down src).trans hscover

end

section

universe u

theorem pl_approximation_of_open_set_embedding_three : PLApproximationOfOpenSetEmbedding.{u} 3 :=
  pl_approximation_of_open_set_embedding_of_cell_diagram cellDiagram

theorem pl_approximation_of_polyhedral_manifold_three : PLApproximationOfPolyhedralManifold.{u} 3 :=
  pl_approximation_three_of_open_set_embedding pl_approximation_of_open_set_embedding_three

theorem plApproximationManifold_three : PLApproximationManifold.{u} 3 :=
  plApproximationManifold_three_of_open pl_approximation_of_open_set_embedding_three

theorem plApproximation_three : PLApproximation.{u} 3 :=
  plApproximation_of_plApproximationManifold plApproximationManifold_three

theorem plSmoothingCompact_three : PLSmoothingCompact.{u} 3 :=
  plSmoothingCompact_of_plSmoothingModelCompact plSmoothingModelCompact_three

theorem exists_isManifold_three {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M :=
  exists_isManifold_of_plApproximation_of_plSmoothingCompact plApproximation_three
    plSmoothingCompact_three

end

end DifferentialGeometry.Topology.PiecewiseLinear
