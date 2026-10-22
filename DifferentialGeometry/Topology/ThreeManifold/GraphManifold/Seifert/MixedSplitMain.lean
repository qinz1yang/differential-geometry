import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplitLedger
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassProof
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.CutCapExistence

set_option autoImplicit false

noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

theorem MixedStage.isTerminal_linearize {Q : ConnectedClosedOrientedManifold.{u} 3}
    (σ : MixedStage Q) (hL : TorusMappingClassLinear) :
    (σ.linearize hL).IsTerminal ↔ σ.IsTerminal :=
  forall_congr' fun j => forall_congr' fun b => by
    rw [σ.isMergeSeam_linearize hL j b, σ.isSplitSeam_linearize hL j b,
      σ.isAbsorbSeam_linearize hL j b]

theorem mixedSplit_of_sideData (hN4m : ExistsMixedSideData.{u}) : MixedSplit.{u} := by
  intro Q σ j b h
  let hL := torusMappingClassLinear_holds
  let σL := σ.linearize hL
  have hL' : σL.IsSplitSeam j b := (σ.isSplitSeam_linearize hL j b).mpr h
  have hlin : σL.IsLinearSeam j := σ.isLinearSeam_linearize hL j
  let S₀ := σL.splitData hL'
  obtain ⟨P, X, hX⟩ := sphereSystemCapping Q (σL.splitSeamTube S₀ hlin) ⟨()⟩
  have hne : Nonempty X.tubes.Index := by
    rw [hX]
    exact ⟨()⟩
  have hsub : Subsingleton X.tubes.Index := by
    rw [hX]
    exact inferInstanceAs (Subsingleton Unit)
  let a : X.tubes.Index := hne.some
  obtain ⟨δ₀, hδ₀, hD⟩ := hN4m Q σL hL' S₀ hlin hX X.capping a
  obtain ⟨δ₁, hδ₁, hCC⟩ := σL.exists_cappedConditions S₀ hlin a hX
  have hpos : 0 < min δ₁ (min δ₀ (1 / 4)) := lt_min hδ₁ (lt_min hδ₀ (by norm_num))
  have hle₁ : min δ₁ (min δ₀ (1 / 4)) ≤ δ₁ := min_le_left _ _
  have hle₀ : min δ₁ (min δ₀ (1 / 4)) ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hle : min δ₁ (min δ₀ (1 / 4)) ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D⟩ := hD _ hpos hle₀
  have hC := hCC _ hpos hle₁
  refine ⟨P, X, MixedStage.capStage D hC, MixedStage.protEquiv D hC,
    MixedStage.frozenEquiv D hC, hsub, hne, fun k hk => ?_,
    MixedStage.innerCount_capStage_lt D hC, fun k => ?_, fun i => ?_⟩
  · have hkj : k ≠ j := fun he => h.1 (he ▸ hk)
    rw [hX, ← σ.seamTorus_linearize hL k]
    exact σL.disjoint_seamTorus_surgeryRegion S₀ hlin hkj
  · refine ⟨MixedStage.capCollarLedger D hC _ _ (σ.toTorus.seam k.1) fun t s hs => ?_⟩
    exact (σ.seam_linearize_of_le hL k.1 t ((le_abs_self s).trans (hs.le.trans hle))).symm.trans
      (congrArg (fun m => σL.toTorus.seam m (t, s)) (MixedStage.seamEquiv_protEquiv D hC k).symm)
  · let L := MixedStage.capFrozenLedger D hC _ _ (MixedStage.frozenCap hL' i)
      (MixedStage.pieceEquiv_frozenEquiv D hC i)
    exact ⟨{ diffeo := L.diffeo, oriented := L.oriented, map := L.map }⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
