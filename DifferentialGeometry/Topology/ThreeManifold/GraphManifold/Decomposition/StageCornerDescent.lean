module

public import DifferentialGeometry.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCircleDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFrontier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesDatum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace SlimPieces

variable {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)

theorem residualFn_contMDiffOn (F : S.ResidualFace) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (S.residualFn F) (S.residualNear F) := by
  rcases F with ⟨F | F, hF⟩ | e
  · exact (Z.ratio_smooth F.1).contMDiffOn
  · exact C.fn_smooth F.1
  · exact S.endFn_smooth e

theorem residualFn_eq_zero (F : S.ResidualFace) {x : W.Carrier}
    (hx : x ∈ S.residualSet F) : S.residualFn F x = 0 := by
  rcases F with ⟨F | F, hF⟩ | e
  · obtain ⟨p, hp, rfl⟩ := hx
    have hb : (Z.piece F.1).map p ∈ pieceBoundary (Z.piece F.1) :=
      ⟨p, F.2.subset hp, rfl⟩
    have := Z.boundary_eq F.1 ▸ hb
    exact this
  · obtain ⟨b, F', hF'⟩ := F
    subst hF'
    obtain ⟨p, hp, rfl⟩ := hx
    rw [C.internalModelFace_eq b] at hp
    obtain ⟨t, rfl⟩ := hp
    have h2 : (C.piece b).map (C.product b (t, iccEnd true)) ∈ range fun t =>
        (C.piece b).map (C.product b (t, iccEnd true)) := ⟨t, rfl⟩
    rw [C.internal_eq b] at h2
    exact h2.2
  · have h := S.endFn_level e
    have hx' : x ∈ (S.piece e.1.1.1).map '' slimModelEnd (S.model e.1.1.1) e.1.1.2 := hx
    rw [h] at hx'
    exact hx'.2

end SlimPieces

section Descent

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} {R : CutRows A D}

open Classical in
def cornerDescentOfFibreConst (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R)
    (e : R.edge.EdgeEnd) (N : TopologicalSpace.Opens R.circle.Base) (hN : G.rimBase e.1 ∈ N)
    (hsrc : ∀ x : R.circle.domain, R.circle.proj x ∈ N → (x : W.Carrier) ∈ R.edge.source ∧
      (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e))
    (hconstT : ∀ x y : R.circle.domain, R.circle.proj x ∈ N →
      R.circle.proj y = R.circle.proj x → R.cornerT x = R.cornerT y)
    (hconstH : ∀ x y : R.circle.domain, R.circle.proj x ∈ N →
      R.circle.proj y = R.circle.proj x →
      R.slimPieces.residualFn (F.horizontal e) x.1 = R.slimPieces.residualFn (F.horizontal e) y.1)
    (hfib : ∃ p : R.circle.domain, R.circle.proj p = G.rimBase e.1) :
    CornerDescent F G e :=
  let hT := cornerT_descends R N (fun x hx => (hsrc x hx).1) hconstT
  let hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (R.slimPieces.residualFn (F.horizontal e))
      (R.circle.tube (N : Set R.circle.Base)) :=
    (R.slimPieces.residualFn_contMDiffOn (F.horizontal e)).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hsrc x hx).2)
  let hH := exists_descended_of_fibreConst R.circle N
    (R.slimPieces.residualFn (F.horizontal e)) hf hconstH
  { patch := N
    rim_mem := hN
    Tb := Classical.choose hT
    hb := Classical.choose hH
    Tb_smooth := (Classical.choose_spec hT).1
    hb_smooth := (Classical.choose_spec hH).1
    desc := fun x hx => ⟨(Classical.choose_spec hT).2 x hx, (Classical.choose_spec hH).2 x hx⟩
    center := by
      obtain ⟨p, hp⟩ := hfib
      have hpN : R.circle.proj p ∈ N := by
        rw [hp]
        exact hN
      have hpmem : (p : W.Carrier) ∈ R.edge.rim e.1 := by
        rw [G.rim_fibre e.1 (R.edge.frontier_cbase_subset e.2)]
        exact ⟨p, hp, rfl⟩
      obtain ⟨x, ⟨hxproj, hxh⟩, hxp⟩ := hpmem
      have hxs : (p : W.Carrier) ∈ R.edge.source := hxp ▸ x.2
      refine ⟨?_, ?_⟩
      · have h1 := (Classical.choose_spec hT).2 p hpN
        rw [hp] at h1
        rw [← h1]
        have hx' : x = ⟨p, hxs⟩ := Subtype.ext hxp
        simp only [CutRows.cornerT, hxs, ↓reduceDIte]
        rw [← hx']
        exact sub_eq_zero.2 hxh
      · have h1 := (Classical.choose_spec hH).2 p hpN
        rw [hp] at h1
        rw [← h1]
        refine R.slimPieces.residualFn_eq_zero (F.horizontal e) (F.horizontal_disk e ?_)
        exact ⟨x, ⟨hxproj, le_of_eq hxh⟩, hxp⟩ }

end Descent

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

section StageLocalFacesVert

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

namespace CutRows

variable (R : CutRows A D)

theorem rim_subset_interior_M₂ (F : JunctionFaceFacts A D R)
    (hsub : D.edgeSet ⊆ D.M₂) {c' : R.edge.Base} (hc' : c' ∈ R.edge.cbase)
    (hnf : c' ∉ frontier R.edge.cbase) : ∀ x ∈ R.edge.rim c', x ∈ interior D.M₂ := by
  have hedge : R.edge.edgePiece = D.edgeSet := D.edgePiece_edgeBundleOfCut R.edgeFacts
  intro x hx
  have hxE : x ∈ D.edgeSet := by
    rw [← hedge]
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hx
    exact ⟨z, ⟨hz1 ▸ hc', hz2.le⟩, rfl⟩
  by_contra hxi
  have hxfr : x ∈ frontier D.M₂ := ⟨subset_closure (hsub hxE), hxi⟩
  rw [F.frontier_M₂_eq_residualBoundary] at hxfr
  obtain ⟨Fl, hFl⟩ := mem_iUnion.1 hxfr
  have hx2 : x ∈ ⋃ (e : R.edge.EdgeEnd) (_ : F.horizontal e = Fl), R.edge.disk e.1 := by
    rw [← F.edge_faces Fl]
    exact ⟨hxE, hFl⟩
  simp only [mem_iUnion] at hx2
  obtain ⟨e, -, z, ⟨hz1, -⟩, hzx⟩ := hx2
  obtain ⟨z', ⟨hz1', -⟩, hz'x⟩ := hx
  have hzz : z = z' := Subtype.ext (hzx.trans hz'x.symm)
  subst hzz
  exact hnf (hz1.symm.trans hz1' ▸ e.2)

theorem localFaces_vertical (F : JunctionFaceFacts A D R)
    (rimBase : R.edge.Base → R.circle.Base)
    (hrim : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c))
    (hreg : D.edgeSet ∩ D.M₃ = R.edge.vertical) (hsub : D.edgeSet ⊆ D.M₂)
    (hconstT : ∀ x y : R.circle.domain, (x : W.Carrier) ∈ R.edge.source →
      (y : W.Carrier) ∈ R.edge.source → R.circle.proj y = R.circle.proj x →
      R.cornerT x = R.cornerT y)
    {c' : R.edge.Base} (hc' : c' ∈ R.edge.cbase) (hnf : c' ∉ frontier R.edge.cbase) :
    ∃ U : TopologicalSpace.Opens R.circle.Base, rimBase c' ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent))
        (φ : CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent →
          R.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f (rimBase c') = 0 ∧
          {c'' | c'' ∈ U ∧ c'' ∈ R.circle.cbase ∧ φ f c'' = 0} =
            {c'' | c'' ∈ U ∧ c'' ∈ R.circle.cbase ∧
              R.circle.fibre c'' ⊆ circleFaceSet R.slimPieces R.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) (rimBase c') =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) (rimBase c') w) ∧
        R.circle.cbase ∩ U = {c'' | c'' ∈ U ∧ ∀ f ∈ L, φ f c'' ≤ 0} := by
  classical
  have hcl : IsClosedMap R.circle.proj := isClosedMap_circleBundle_proj R.circleFacts
  have hrelint := R.relInt_edgeSet_eq hreg hsub
  have hedge : R.edge.edgePiece = D.edgeSet := D.edgePiece_edgeBundleOfCut R.edgeFacts
  have hint : c' ∈ interior R.edge.cbase := by
    by_contra h
    exact hnf ⟨subset_closure hc', h⟩
  have : LocallyConnectedSpace R.edge.Base :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) R.edge.Base
  obtain ⟨Uc, hUco, hc'Uc, hUcpre, hUcsub⟩ := DifferentialGeometry.Topology.exists_open_preconnected_subset hint
  have hUcC : Uc ⊆ R.edge.cbase := hUcsub
  let K : R.edge.EdgeBaseComponent := Component.of hc'
  have hUcK : Uc ⊆ K.1 := hUcpre.subset_connectedComponentIn hc'Uc hUcC
  have hrimc : R.circle.fibre (rimBase c') = R.edge.rim c' := (hrim c' hc').symm
  have hrimM2 := R.rim_subset_interior_M₂ F hsub hc' hnf
  let O₀ : Set W.Carrier :=
    interior D.M₂ ∩ Subtype.val '' (R.edge.proj ⁻¹' Uc : Set R.edge.source)
  have hO₀ : IsOpen O₀ := isOpen_interior.inter
    (R.edge.source.isOpen.isOpenMap_subtype_val _ (hUco.preimage R.edge.proj.continuous))
  have hfib : R.circle.proj ⁻¹' {rimBase c'} ⊆ (Subtype.val ⁻¹' O₀ : Set R.circle.domain) := by
    intro x hx
    have hxf : (x : W.Carrier) ∈ R.edge.rim c' := by
      rw [← hrimc]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hxf
    refine ⟨hrimM2 _ ⟨z, ⟨hz1, hz2⟩, hzx⟩, z, ?_, hzx⟩
    change R.edge.proj z ∈ Uc
    rw [hz1]
    exact hc'Uc
  obtain ⟨V, hVo, hcV, -, hVsub⟩ := DifferentialGeometry.Topology.Ehresmann.exists_open_tube_subset hcl
    (N := (Subtype.val ⁻¹' O₀ : Set R.circle.domain)) (hO₀.preimage continuous_subtype_val) hfib
    (V := Set.univ) isOpen_univ trivial
  let Vo : TopologicalSpace.Opens R.circle.Base := ⟨V, hVo⟩
  have hO : ∀ x : R.circle.domain, R.circle.proj x ∈ V →
      (x : W.Carrier) ∈ interior D.M₂ ∧
        ∃ hxS : (x : W.Carrier) ∈ R.edge.source, R.edge.proj ⟨x, hxS⟩ ∈ Uc := by
    intro x hx
    obtain ⟨hM, z, hzU, hzx⟩ := hVsub hx
    have hxS : (x : W.Carrier) ∈ R.edge.source := by
      rw [← hzx]
      exact z.2
    refine ⟨hM, hxS, ?_⟩
    have hz : z = ⟨(x : W.Carrier), hxS⟩ := Subtype.ext hzx
    rw [← hz]
    exact hzU
  have hsrc : ∀ x : R.circle.domain, R.circle.proj x ∈ Vo → (x : W.Carrier) ∈ R.edge.source :=
    fun x hx => (hO x hx).2.1
  have hconst : ∀ x y : R.circle.domain, R.circle.proj x ∈ Vo →
      R.circle.proj y = R.circle.proj x → R.cornerT x = R.cornerT y := fun x y hx hxy =>
    hconstT x y (hsrc x hx) (hsrc y (by rw [hxy]; exact hx)) hxy
  obtain ⟨Tb, hTbsm, hTbdesc⟩ := cornerT_descends R Vo hsrc hconst
  have hsign : ∀ x : R.circle.domain, R.circle.proj x ∈ V →
      ((x : W.Carrier) ∈ D.M₃ ↔ 0 ≤ R.cornerT x) := by
    intro x hx
    obtain ⟨hM, hxS, hxU⟩ := hO x hx
    have hT : R.cornerT x = R.edge.height ⟨x, hxS⟩ - R.edge.level := by
      simp only [CutRows.cornerT, hxS, ↓reduceDIte]
    have hπ : R.edge.proj ⟨x, hxS⟩ ∈ R.edge.cbase := hUcC hxU
    have hE : (x : W.Carrier) ∈ D.edgeSet ↔ R.edge.height ⟨x, hxS⟩ ≤ R.edge.level := by
      rw [← hedge]
      constructor
      · rintro ⟨z, ⟨-, hz⟩, hzx⟩
        have : z = ⟨(x : W.Carrier), hxS⟩ := Subtype.ext hzx
        rw [← this]
        exact hz
      · intro h
        exact ⟨⟨x, hxS⟩, ⟨hπ, h⟩, rfl⟩
    have hVt : (x : W.Carrier) ∈ R.edge.vertical ↔ R.edge.height ⟨x, hxS⟩ = R.edge.level := by
      constructor
      · rintro ⟨z, ⟨-, hz⟩, hzx⟩
        have : z = ⟨(x : W.Carrier), hxS⟩ := Subtype.ext hzx
        rw [← this]
        exact hz
      · intro h
        exact ⟨⟨x, hxS⟩, ⟨hπ, h⟩, rfl⟩
    have hM2 : (x : W.Carrier) ∈ D.M₂ := interior_subset hM
    change (x : W.Carrier) ∈ D.M₂ \ Topology.relInterior D.M₂ D.edgeSet ↔ _
    rw [hrelint, hT]
    simp only [Set.mem_sdiff, hE, hVt, not_and, not_not, sub_nonneg]
    constructor
    · intro h
      by_contra hlt
      have hlt' : R.edge.height ⟨x, hxS⟩ < R.edge.level := lt_of_not_ge hlt
      exact hlt'.ne (h.2 hlt'.le)
    · intro h
      exact ⟨hM2, fun hle => le_antisymm hle h⟩
  have hcb : ∀ b : R.circle.Base, b ∈ V → (b ∈ R.circle.cbase ↔ 0 ≤ Tb b) := by
    intro b hb
    rw [CutRows.mem_cbase_iff_fibre_subset (R := R)]
    constructor
    · intro hsubM
      obtain ⟨_, x, hx, rfl⟩ := R.fibre_nonempty b
      have hxb : R.circle.proj x = b := hx
      have hxV : R.circle.proj x ∈ V := by rw [hxb]; exact hb
      have h1 := (hsign x hxV).1 (hsubM ⟨x, hx, rfl⟩)
      rw [hTbdesc x hxV, hxb] at h1
      exact h1
    · intro h0 _ hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxb : R.circle.proj x = b := hx
      have hxV : R.circle.proj x ∈ V := by rw [hxb]; exact hb
      exact (hsign x hxV).2 (by rw [hTbdesc x hxV, hxb]; exact h0)
  have hTc : Tb (rimBase c') = 0 := by
    obtain ⟨_, x, hx, rfl⟩ := R.fibre_nonempty (rimBase c')
    have hxb : R.circle.proj x = rimBase c' := hx
    have hxV : R.circle.proj x ∈ V := by rw [hxb]; exact hcV
    have hxr : (x : W.Carrier) ∈ R.edge.rim c' := by
      rw [← hrimc]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, ⟨-, hz2⟩, hzx⟩ := hxr
    have hxS : (x : W.Carrier) ∈ R.edge.source := hsrc x hxV
    have hz : z = ⟨(x : W.Carrier), hxS⟩ := Subtype.ext hzx
    have hh : R.edge.height ⟨x, hxS⟩ = R.edge.level := by
      rw [← hz]
      exact hz2
    have hT : R.cornerT x = 0 := by
      simp only [CutRows.cornerT, hxS, ↓reduceDIte, hh, sub_self]
    rw [← hxb, ← hTbdesc x hxV, hT]
  have key : ∀ p : R.circle.domain, R.circle.proj p ∈ V → ∀ hpS : (p : W.Carrier) ∈ R.edge.source,
      R.edge.height ⟨p, hpS⟩ = R.edge.level →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) Tb (R.circle.proj p) ≠ 0 := by
    intro p hpV hpS hph h0
    apply R.mfderiv_cornerT_ne_zero p hpS hph
    have hTbd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) Tb (R.circle.proj p) :=
      (hTbsm.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp)
    have hproj : MDifferentiableAt W.model (𝓡 2) R.circle.proj p :=
      (R.circle.proj_smooth p).mdifferentiableAt (by simp)
    have hev : R.cornerT =ᶠ[𝓝 p] Tb ∘ R.circle.proj := by
      filter_upwards [R.circle.proj.continuous.continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hpV)] with z hz
      exact hTbdesc z hz
    rw [hev.mfderiv_eq, mfderiv_comp p hTbd hproj, h0]
    simp
  have hdTb : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) Tb (rimBase c') ≠ 0 := by
    obtain ⟨_, p, hp, rfl⟩ := R.fibre_nonempty (rimBase c')
    have hpb : R.circle.proj p = rimBase c' := hp
    have hpV : R.circle.proj p ∈ V := by rw [hpb]; exact hcV
    have hpr : (p : W.Carrier) ∈ R.edge.rim c' := by
      rw [← hrimc]
      exact ⟨p, hp, rfl⟩
    obtain ⟨z, ⟨-, hz2⟩, hzp⟩ := hpr
    have hpS : (p : W.Carrier) ∈ R.edge.source := hsrc p hpV
    have hz : z = ⟨(p : W.Carrier), hpS⟩ := Subtype.ext hzp
    have hph : R.edge.height ⟨p, hpS⟩ = R.edge.level := by
      rw [← hz]
      exact hz2
    have := key p hpV hpS hph
    rwa [hpb] at this
  have hface : {c'' | c'' ∈ Vo ∧ c'' ∈ R.circle.cbase ∧ (fun b => -Tb b) c'' = 0} =
      {c'' | c'' ∈ Vo ∧ c'' ∈ R.circle.cbase ∧
        R.circle.fibre c'' ⊆ circleFaceSet R.slimPieces R.edge (.vertical K)} := by
    ext b
    simp only [mem_ofPred_eq, neg_eq_zero]
    refine and_congr_right fun hbV => and_congr_right fun _ => ?_
    constructor
    · intro hT0
      rintro _ ⟨x, hx, rfl⟩
      have hxb : R.circle.proj x = b := hx
      have hxV : R.circle.proj x ∈ V := by rw [hxb]; exact hbV
      obtain ⟨-, hxS, hxU⟩ := hO x hxV
      have hT : R.cornerT x = R.edge.height ⟨x, hxS⟩ - R.edge.level := by
        simp only [CutRows.cornerT, hxS, ↓reduceDIte]
      have h0 : R.cornerT x = 0 := by rw [hTbdesc x hxV, hxb]; exact hT0
      have hh : R.edge.height ⟨x, hxS⟩ = R.edge.level := by
        rw [hT] at h0
        exact sub_eq_zero.1 h0
      exact ⟨⟨x, hxS⟩, ⟨hUcK hxU, hh⟩, rfl⟩
    · intro hsubV
      obtain ⟨_, x, hx, rfl⟩ := R.fibre_nonempty b
      have hxb : R.circle.proj x = b := hx
      have hxV : R.circle.proj x ∈ V := by rw [hxb]; exact hbV
      have hxS : (x : W.Carrier) ∈ R.edge.source := hsrc x hxV
      obtain ⟨z, ⟨-, hz2⟩, hzx⟩ := hsubV ⟨x, hx, rfl⟩
      have hz : z = ⟨(x : W.Carrier), hxS⟩ := Subtype.ext hzx
      have hh : R.edge.height ⟨x, hxS⟩ = R.edge.level := by
        rw [← hz]
        exact hz2
      have hT : R.cornerT x = 0 := by
        simp only [CutRows.cornerT, hxS, ↓reduceDIte, hh, sub_self]
      rw [← hxb, ← hTbdesc x hxV, hT]
  have hsign' : R.circle.cbase ∩ Vo = {c'' | c'' ∈ Vo ∧ (fun b => -Tb b) c'' ≤ 0} := by
    ext b
    simp only [mem_inter_iff, mem_ofPred_eq, neg_nonpos]
    constructor
    · rintro ⟨hb, hbV⟩
      exact ⟨hbV, (hcb b hbV).1 hb⟩
    · rintro ⟨hbV, hb⟩
      exact ⟨(hcb b hbV).2 hb, hbV⟩
  refine R.localFaces_one Vo hcV (.vertical K) (fun b => -Tb b) hTbsm.neg
    (by simp [hTc]) ?_ hface hsign'
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (-Tb) (rimBase c') ≠ 0
  rw [mfderiv_neg]
  exact neg_ne_zero.2 hdTb

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end StageLocalFacesVert
