import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageCircleDescentJN74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace SlimPiecesV2

variable {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPiecesV2 W Z C)

theorem residualFn_contMDiffOn_JN74 (F : S.ResidualFace) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (S.residualFn F) (S.residualNear F) := by
  rcases F with ⟨F | F, hF⟩ | e
  · exact (Z.ratio_smooth F.1).contMDiffOn
  · exact C.fn_smooth F.1
  · exact S.endFn_smooth e

theorem residualFn_eq_zero_JN74 (F : S.ResidualFace) {x : W.Carrier}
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

end SlimPiecesV2

section Descent

variable {A : SmoothStageGeometry74 W E} {D : StageCutChoice74 A} {R : StageCutRows74 A D}

open Classical in
def cornerDescent_ofFibreConst_JN74 (F : JunctionFaceFacts74 A D R) (G : JunctionRimFacts74 A D R)
    (e : R.edge.EdgeEnd) (N : TopologicalSpace.Opens R.circle.Base) (hN : G.rimBase e.1 ∈ N)
    (hsrc : ∀ x : R.circle.domain, R.circle.proj x ∈ N → (x : W.Carrier) ∈ R.edge.source ∧
      (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e))
    (hconstT : ∀ x y : R.circle.domain, R.circle.proj x ∈ N →
      R.circle.proj y = R.circle.proj x → R.cornerT x = R.cornerT y)
    (hconstH : ∀ x y : R.circle.domain, R.circle.proj x ∈ N →
      R.circle.proj y = R.circle.proj x →
      R.slimPieces.residualFn (F.horizontal e) x.1 = R.slimPieces.residualFn (F.horizontal e) y.1)
    (hfib : ∃ p : R.circle.domain, R.circle.proj p = G.rimBase e.1) :
    CornerDescent74 F G e :=
  let hT := cornerT_descends_JN74 R N (fun x hx => (hsrc x hx).1) hconstT
  let hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (R.slimPieces.residualFn (F.horizontal e))
      (R.circle.tube (N : Set R.circle.Base)) :=
    (R.slimPieces.residualFn_contMDiffOn_JN74 (F.horizontal e)).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hsrc x hx).2)
  let hH := exists_descended_of_fibreConst_JN74 R.circle N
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
        simp only [StageCutRows74.cornerT, hxs, ↓reduceDIte]
        rw [← hx']
        exact sub_eq_zero.2 hxh
      · have h1 := (Classical.choose_spec hH).2 p hpN
        rw [hp] at h1
        rw [← h1]
        refine R.slimPieces.residualFn_eq_zero_JN74 (F.horizontal e) (F.horizontal_disk e ?_)
        exact ⟨x, ⟨hxproj, le_of_eq hxh⟩, hxp⟩ }

end Descent

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
