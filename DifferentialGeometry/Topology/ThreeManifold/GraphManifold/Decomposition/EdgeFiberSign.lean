module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CuspFaceModel
public import DifferentialGeometry.Topology.Ehresmann.DiskPieceCompactDomain
public import DifferentialGeometry.Topology.Maps.Proper.FibreNeighborhood
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem edge_tube (P : EdgeBundle W) {Ω : Set W.Carrier} (hΩ : IsOpen Ω) {c₀ : P.Base}
    (hfib : ∀ x : P.source, P.proj x = c₀ → P.height x ≤ P.level → (x : W.Carrier) ∈ Ω) :
    ∃ V : Set P.Base, IsOpen V ∧ c₀ ∈ V ∧ ∀ x : P.source, P.proj x ∈ V → P.height x ≤ P.level →
      (x : W.Carrier) ∈ Ω := by
  have : LocallyCompactSpace P.Base :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 1)) P.Base
  let Y := {x : P.source // P.height x ≤ P.level}
  let g : Y → W.Carrier := fun y => (y.1 : W.Carrier)
  let f : Y → P.Base := fun y => P.proj y.1
  have hg : Topology.IsInducing g :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hfc : Continuous f := P.proj.continuous.comp continuous_subtype_val
  have hproper : IsProperMap f := by
    rw [_root_.isProperMap_iff_isCompact_preimage]
    refine ⟨hfc, fun K hK => ?_⟩
    rw [hg.isCompact_iff]
    have h := P.proper K hK
    convert h using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨hy, y.2⟩, rfl⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx2⟩, hx1, rfl⟩
  obtain ⟨U, hU, hc₀U, hUsub⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_fibre_subset_of_isClosedMap
      hproper.isClosedMap (N := g ⁻¹' Ω) (hΩ.preimage hg.continuous)
      (y₀ := c₀) (fun y hy => hfib y.1 hy y.2)
  exact ⟨U, hU, hc₀U, fun x hx hT => hUsub (show (⟨x, hT⟩ : Y) ∈ f ⁻¹' U from hx)⟩

namespace CutRows

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} {R : CutRows A D}

theorem exists_cbase_sign (F : JunctionFaceFacts A D R) (cov : CutCoverFacts A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (hE : ∀ x : R.edge.source, R.edge.height x ≤ R.edge.level →
      (x : W.Carrier) ∈ D.M₂ → (x : W.Carrier) ∈ D.edgeSet)
    (e : R.edge.EdgeEnd) (b : R.edge.Base → ℝ) (N' : Set W.Carrier) (hN' : IsOpen N')
    (hdisk : R.edge.disk e.1 ⊆ N')
    (hNeq : ∀ x ∈ N', ∃ hx : x ∈ R.edge.source,
      R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    ∃ V : Set R.edge.Base, IsOpen V ∧ e.1 ∈ V ∧
      ∀ c ∈ V, (c ∈ R.edge.cbase ↔ 0 ≤ b c) := by
  classical
  have hedge : R.edge.edgePiece = D.edgeSet := D.edgePiece_edgeBundleOfCut R.edgeFacts
  have hmodel : ∀ x ∈ R.slimPieces.residualSet (F.horizontal e), ∃ O : Set W.Carrier,
      IsOpen O ∧ x ∈ O ∧ O ⊆ (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier) ∧
      (∀ y ∈ O, y ∈ D.M₂ ↔ 0 ≤ R.slimPieces.residualFn (F.horizontal e) y) ∧
      ∀ y ∈ O, R.slimPieces.residualFn (F.horizontal e) y = 0 →
        y ∈ R.slimPieces.residualSet (F.horizontal e) :=
    fun x hx => exists_faceModel_of_neighbourSet R cov F hKR (F.horizontal e) hx
  choose! O hOo hxO hOn hOM hOz using hmodel
  let Ω : Set W.Carrier := N' ∩ ⋃ x ∈ R.edge.disk e.1, O x
  have hΩ : IsOpen Ω :=
    hN'.inter (isOpen_biUnion fun x hx => hOo x (F.horizontal_disk e hx))
  have hfib : ∀ x : R.edge.source, R.edge.proj x = e.1 → R.edge.height x ≤ R.edge.level →
      (x : W.Carrier) ∈ Ω := by
    intro x hx1 hx2
    have hd : (x : W.Carrier) ∈ R.edge.disk e.1 := ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨hdisk hd, mem_iUnion₂.2 ⟨x, hd, hxO x (F.horizontal_disk e hd)⟩⟩
  obtain ⟨V, hV, heV, hVsub⟩ := edge_tube R.edge hΩ hfib
  refine ⟨V, hV, heV, fun c hc => ?_⟩
  obtain ⟨φ, -, hφ⟩ := R.edge.fibre_disk c
  obtain ⟨x, hx⟩ : ∃ x : R.edge.source, R.edge.proj x = c ∧ R.edge.height x ≤ R.edge.level := by
    have hmem : φ (closedCellCenter 2) ∈ range φ := ⟨_, rfl⟩
    rw [hφ] at hmem
    obtain ⟨x, hx, -⟩ := hmem
    exact ⟨x, hx⟩
  obtain ⟨hx1, hx2⟩ := hx
  have hxΩ : (x : W.Carrier) ∈ Ω := hVsub x (by rw [hx1]; exact hc) hx2
  obtain ⟨hxN', hxU⟩ := hxΩ
  obtain ⟨x', hx'd, hxO'⟩ := mem_iUnion₂.1 hxU
  have hM : (x : W.Carrier) ∈ D.M₂ ↔ 0 ≤ R.slimPieces.residualFn (F.horizontal e) x :=
    hOM x' (F.horizontal_disk e hx'd) x hxO'
  obtain ⟨hxs, hxeq⟩ := hNeq x hxN'
  have hxx : (⟨(x : W.Carrier), hxs⟩ : R.edge.source) = x := Subtype.ext rfl
  rw [hxx, hx1] at hxeq
  have hedgeiff : c ∈ R.edge.cbase ↔ (x : W.Carrier) ∈ D.edgeSet := by
    rw [← hedge]
    constructor
    · intro hcb
      exact ⟨x, ⟨hx1 ▸ hcb, hx2⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, hzx⟩
      have hzx' : z = x := Subtype.ext hzx
      subst hzx'
      rw [← hx1]
      exact hz1
  rw [hedgeiff]
  constructor
  · intro h
    have h1 := hM.1 (cov.edgeSet_subset_M₂ h)
    rwa [hxeq] at h1
  · intro h0
    exact hE x hx2 (hM.2 (by rw [hxeq]; exact h0))

theorem mfderiv_descended_ne_zero (F : JunctionFaceFacts A D R) (e : R.edge.EdgeEnd)
    (b : R.edge.Base → ℝ) (hbd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) b e.1) (N' : Set W.Carrier)
    (hN' : IsOpen N') (hdisk : R.edge.disk e.1 ⊆ N')
    (hNeq : ∀ x ∈ N', ∃ hx : x ∈ R.edge.source,
      R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 := by
  classical
  obtain ⟨φ, -, hφ⟩ := R.edge.fibre_disk e.1
  obtain ⟨z, hz1, hz2⟩ : ∃ z : R.edge.source, R.edge.proj z = e.1 ∧
      R.edge.height z ≤ R.edge.level := by
    have hmem : φ (closedCellCenter 2) ∈ range φ := ⟨_, rfl⟩
    rw [hφ] at hmem
    obtain ⟨z, hz, -⟩ := hmem
    exact ⟨z, hz⟩
  have hzd : (z : W.Carrier) ∈ R.edge.disk e.1 := ⟨z, ⟨hz1, hz2⟩, rfl⟩
  have hzF := F.horizontal_disk e hzd
  have hFne := R.slimPieces.residualFn_mfderiv_ne_zero (F.horizontal e) hzF
  have hF : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (R.slimPieces.residualFn (F.horizontal e)) (z : W.Carrier) := by
    by_contra hn
    exact hFne (mfderiv_zero_of_not_mdifferentiableAt hn)
  have hbd' : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) b (R.edge.proj z) := by
    rw [hz1]
    exact hbd
  have hproj : MDifferentiableAt W.model (𝓡 1) R.edge.proj z :=
    (R.edge.proj_smooth z).mdifferentiableAt (by simp)
  have hev : (fun w : R.edge.source => R.slimPieces.residualFn (F.horizontal e) w) =ᶠ[𝓝 z]
      b ∘ R.edge.proj := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hN'.mem_nhds (hdisk hzd))] with w hw
    obtain ⟨hws, hweq⟩ := hNeq w hw
    have hww : (⟨(w : W.Carrier), hws⟩ : R.edge.source) = w := Subtype.ext rfl
    rwa [hww] at hweq
  have h := DifferentialGeometry.Geometry.Collapse.EdgeDisk.mfderiv_ne_zero_of_descent
    R.edge.source z hproj hbd' hF hFne hev
  rwa [hz1] at h

theorem exists_hprim_of_descended (F : JunctionFaceFacts A D R) (cov : CutCoverFacts A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (hE : ∀ x : R.edge.source, R.edge.height x ≤ R.edge.level →
      (x : W.Carrier) ∈ D.M₂ → (x : W.Carrier) ∈ D.edgeSet)
    (e : R.edge.EdgeEnd) (b : R.edge.Base → ℝ) (U₀ : TopologicalSpace.Opens R.edge.Base)
    (heU₀ : e.1 ∈ U₀) (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U₀) (N' : Set W.Carrier)
    (hN' : IsOpen N') (hdisk : R.edge.disk e.1 ⊆ N')
    (hNeq : ∀ x ∈ N', ∃ hx : x ∈ R.edge.source,
      R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    ∃ (U : TopologicalSpace.Opens R.edge.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N'' : Set W.Carrier, IsOpen N'' ∧ R.edge.rim e.1 ⊆ N'' ∧ ∀ x ∈ N'',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩) := by
  obtain ⟨V, hV, heV, hVsign⟩ := exists_cbase_sign F cov hKR hE e b N' hN' hdisk hNeq
  refine ⟨⟨V ∩ U₀, hV.inter U₀.isOpen⟩, ⟨heV, heU₀⟩, hb.mono inter_subset_right,
    mfderiv_descended_ne_zero F e b
      ((hb.contMDiffAt (U₀.isOpen.mem_nhds heU₀)).mdifferentiableAt (by simp)) N' hN' hdisk hNeq,
    ?_, N', hN', ?_, hNeq⟩
  · ext c
    constructor
    · rintro ⟨hc, hcV, hcU⟩
      exact ⟨⟨hcV, hcU⟩, (hVsign c hcV).1 hc⟩
    · rintro ⟨⟨hcV, hcU⟩, h0⟩
      exact ⟨(hVsign c hcV).2 h0, hcV, hcU⟩
  · rintro x ⟨z, ⟨hz1, hz2⟩, hzx⟩
    exact hdisk ⟨z, ⟨hz1, hz2.le⟩, hzx⟩

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
