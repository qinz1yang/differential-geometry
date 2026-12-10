module

public import DifferentialGeometry.Topology.Combinatorics.IncidenceGraph
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Expansion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitSphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationMoves
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
public import DifferentialGeometry.Topology.FundamentalGroup.InjectiveCompHomeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Combinatorics

universe u v w

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

local macro "OIso " A:term:max ppSpace B:term:max : term =>
  `(Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $A)
    (ConnectedClosedOrientedManifold.toClosedOrientedManifold $B)))

section Transition

variable {M : ConnectedClosedOrientedManifold.{u} 3} {Q : ClosedOrientedManifold.{u} 3}
  (X : SphericalCutCapTransition M.toClosedOrientedManifold Q)

def cutCapEnds (a : X.tubes.Index) : Sym2 (ConnectedComponents X.capped.Carrier) :=
  s(X.cutCapVertex a false, X.cutCapVertex a true)

def cutCapCycleRank : ℕ := cycleRank (ConnectedComponents X.capped.Carrier) X.tubes.Index

theorem cutCapGraph_connected_of_subsingleton [Subsingleton X.tubes.Index] (a : X.tubes.Index) :
    (incidenceGraph (cutCapEnds X)).Connected := by
  have hr : ∀ K, (incidenceGraph (cutCapEnds X)).Reachable (X.cutCapVertex a false) K := by
    intro K
    rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
    · exact _root_.SimpleGraph.Reachable.refl _
    · by_cases h : X.cutCapVertex a false = X.cutCapVertex a true
      · rw [h]
      · refine _root_.SimpleGraph.Adj.reachable ?_
        rw [incidenceGraph, _root_.SimpleGraph.fromRel_adj]
        exact ⟨h, Or.inl ⟨a, rfl⟩⟩
  have : Nonempty (ConnectedComponents X.capped.Carrier) := ⟨X.cutCapVertex a false⟩
  exact ⟨fun K L => (hr K).symm.trans (hr L)⟩

private theorem card_index_eq_one [Subsingleton X.tubes.Index] (a : X.tubes.Index) :
    Nat.card X.tubes.Index = 1 := by
  have : Unique X.tubes.Index := uniqueOfSubsingleton a
  exact Nat.card_unique

theorem cutCapCycleRank_of_ne [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (h : X.cutCapVertex a false ≠ X.cutCapVertex a true) : cutCapCycleRank X = 0 := by
  have hV : Nat.card (ConnectedComponents X.capped.Carrier) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨X.cutCapVertex a false, X.cutCapVertex a true, h, ?_⟩
    ext K
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K
  rw [cutCapCycleRank, cycleRank, hV, card_index_eq_one X a]

theorem cutCapCycleRank_of_eq [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (h : X.cutCapVertex a false = X.cutCapVertex a true) : cutCapCycleRank X = 1 := by
  have hV : Nat.card (ConnectedComponents X.capped.Carrier) = 1 := by
    have : Unique (ConnectedComponents X.capped.Carrier) :=
      ⟨⟨X.cutCapVertex a false⟩, fun K => by
        rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
        · rfl
        · exact h.symm⟩
    exact Nat.card_unique
  rw [cutCapCycleRank, cycleRank, hV, card_index_eq_one X a]

theorem exists_singleTubeExpansion {S : Type v}
    (carrier : S → ConnectedClosedOrientedManifold.{u} 3)
    (Y : ConnectedClosedOrientedManifold.{u} 3) (prot : S → Type u) (pred : ∀ s, prot s → Prop)
    (G : S → Prop) (s : S) [Subsingleton X.tubes.Index] (a : X.tubes.Index)
    (stageOf : ConnectedComponents X.capped.Carrier → S)
    (hcarrier : ∀ c, OIso (X.capped.component c) (carrier (stageOf c)))
    (hG : ∀ c, G (stageOf c))
    (hsep : X.cutCapVertex a false ≠ X.cutCapVertex a true →
      OIso (connectedSum (X.capped.component (X.cutCapVertex a false))
        (X.capped.component (X.cutCapVertex a true))) M)
    (hloop : X.cutCapVertex a false = X.cutCapVertex a true →
      OIso (connectedSum (X.capped.component (X.cutCapVertex a false)) Y) M)
    (hs : OIso M (carrier s))
    (seam : prot s ≃ Σ c, prot (stageOf c))
    (hseam : ∀ p, pred s p ↔ pred (stageOf (seam p).1) (seam p).2) :
    ∃ E : Expansion carrier Y prot pred G s, E.count = cutCapCycleRank X := by
  have tr : ∀ {A B C : ConnectedClosedOrientedManifold.{u} 3}, OIso A B → OIso B C → OIso A C :=
    fun h₁ h₂ => h₁.elim fun f => h₂.elim fun g => ⟨f.trans g⟩
  have cs : ∀ {A A' B B' : ConnectedClosedOrientedManifold.{u} 3}, OIso A A' → OIso B B' →
      OIso (connectedSum A B) (connectedSum A' B') :=
    fun h₁ h₂ => h₁.elim fun f => h₂.elim fun g =>
      nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph f g
  have hc : ∀ c, OIso (carrier (stageOf c)) (X.capped.component c) :=
    fun c => (hcarrier c).elim fun f => ⟨f.symm⟩
  by_cases h : X.cutCapVertex a false = X.cutCapVertex a true
  · refine ⟨
      { Index := ConnectedComponents X.capped.Carrier
        stage := stageOf
        enum := [X.cutCapVertex a false]
        nodup := List.nodup_singleton _
        complete := fun K => ?_
        count := 1
        good := hG
        reconstruction := ?_
        seam := seam
        seam_pred := hseam }, (cutCapCycleRank_of_eq X a h).symm⟩
    · rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
      · exact List.mem_singleton_self _
      · rw [← h]
        exact List.mem_singleton_self _
    · exact tr (tr (cs (hc _) ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩) (hloop h)) hs
  · refine ⟨
      { Index := ConnectedComponents X.capped.Carrier
        stage := stageOf
        enum := [X.cutCapVertex a false, X.cutCapVertex a true]
        nodup := List.nodup_cons.mpr ⟨by simpa using h, List.nodup_singleton _⟩
        complete := fun K => ?_
        count := 0
        good := hG
        reconstruction := ?_
        seam := seam
        seam_pred := hseam }, (cutCapCycleRank_of_ne X a h).symm⟩
    · rcases DifferentialGeometry.Topology.ThreeManifold.eq_cutCapVertex_of_subsingleton X a K with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact tr (tr (cs (hc _) (hc _)) (hsep h)) hs

end Transition

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
end

section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

theorem forall_injective_iff_of_coreTrack {Q : ConnectedClosedOrientedManifold.{u} 3}
    {P : ClosedOrientedManifold.{u} 3} (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : Seifert.TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion)
    (c : ConnectedComponents X.capped.Carrier) (g : C(Torus, (X.capped.component c).Carrier))
    (htrack : ∀ τ, Seifert.coreTrack X c (G.seamTorus j τ) (g τ)) :
    (∀ t₀, Injective (FundamentalGroup.map (G.seamTorus j) t₀)) ↔
      ∀ t₀, Injective (FundamentalGroup.map g t₀) := by
  have hlift : ∀ τ, X.capping.coreInclusion (Seifert.cutCapPortCoreLift X G j havoid τ) = (g τ).val := by
    intro τ
    obtain ⟨x, hx, he⟩ := htrack τ
    have : x = Seifert.cutCapPortCoreLift X G j havoid τ := Subtype.ext hx
    rw [← this, he]
  refine forall_congr' fun t₀ => ?_
  have hc : ConnectedComponents.mk (X.capping.coreInclusion (Seifert.cutCapPortCoreLift X G j havoid t₀)) =
      c := by
    rw [hlift t₀]
    exact (g t₀).property
  subst hc
  have heq : Seifert.cutCapPortCappedMap X G j havoid t₀ = g := by
    ext τ
    apply Subtype.ext
    have h := congrArg (fun g' : C(Torus, X.capped.Carrier) => g' τ)
      (Seifert.cutCapPortCappedMap_inclusion X G j havoid t₀)
    exact h.trans (hlift τ)
  rw [Seifert.cutCapPortInjective_iff X G j havoid t₀, heq]

abbrev Stage : Type (u + 1) := Σ Q : ConnectedClosedOrientedManifold.{u} 3, Seifert.MixedStage Q

def stageProt (s : Stage.{u}) : Type u := ULift.{u} (s.2.ProtSeam ⊕ s.2.Frozen)

def stagePred (s : Stage.{u}) : stageProt s → Prop
  | ⟨.inl k⟩ => ∀ t₀, Injective (FundamentalGroup.map (s.2.toTorus.seamTorus k.1) t₀)
  | ⟨.inr _⟩ => True

abbrev sphereSummand : ConnectedClosedOrientedManifold.{u} 3 :=
  sphereTwoTimesCircleLift.ulift.{0, u}

theorem seamTorus_eq_comp_of_ledger {Q : ConnectedClosedOrientedManifold.{u} 3}
    {σ σ' : Seifert.MixedStage Q} {k : Fin σ.toTorus.pairing.count} {k' : Fin σ'.toTorus.pairing.count}
    (L : Seifert.CollarLedger Eq (σ.toTorus.seam k) (σ'.toTorus.seam k')) :
    σ'.toTorus.seamTorus k' =
      (σ.toTorus.seamTorus k).comp (L.reparam.toHomeomorph : C(Torus, Torus)) := by
  ext t
  exact (L.tracked_zero t).symm

theorem stageInc_iff_of_ledger {Q : ConnectedClosedOrientedManifold.{u} 3}
    {σ σ' : Seifert.MixedStage Q} {k : Fin σ.toTorus.pairing.count} {k' : Fin σ'.toTorus.pairing.count}
    (L : Seifert.CollarLedger Eq (σ.toTorus.seam k) (σ'.toTorus.seam k')) :
    (∀ t₀, Injective (FundamentalGroup.map (σ.toTorus.seamTorus k) t₀)) ↔
      ∀ t₀, Injective (FundamentalGroup.map (σ'.toTorus.seamTorus k') t₀) := by
  rw [seamTorus_eq_comp_of_ledger L, forall_injective_comp_homeomorph_iff]

theorem stageInc_iff_of_coreLedger {Q : ConnectedClosedOrientedManifold.{u} 3}
    {P : ClosedOrientedManifold.{u} 3} (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (σ : Seifert.MixedStage Q) (k : Fin σ.toTorus.pairing.count)
    (havoid : Disjoint (range (σ.toTorus.seamTorus k)) X.tubes.surgeryRegion)
    (c : ConnectedComponents X.capped.Carrier) (σ' : Seifert.MixedStage (X.capped.component c))
    (k' : Fin σ'.toTorus.pairing.count)
    (L : Seifert.CollarLedger (Seifert.coreTrack X c) (σ.toTorus.seam k) (σ'.toTorus.seam k')) :
    (∀ t₀, Injective (FundamentalGroup.map (σ.toTorus.seamTorus k) t₀)) ↔
      ∀ t₀, Injective (FundamentalGroup.map (σ'.toTorus.seamTorus k') t₀) := by
  let ψ : Torus ≃ₜ Torus := L.reparam.toHomeomorph
  let g : C(Torus, (X.capped.component c).Carrier) :=
    (σ'.toTorus.seamTorus k').comp (ψ.symm : C(Torus, Torus))
  have htrack : ∀ τ, Seifert.coreTrack X c (σ.toTorus.seamTorus k τ) (g τ) := by
    intro τ
    have h := L.tracked_zero (ψ.symm τ)
    have hψ : L.reparam (ψ.symm τ) = τ := ψ.apply_symm_apply τ
    rw [hψ] at h
    exact h
  rw [forall_injective_iff_of_coreTrack X σ.toTorus k havoid c g htrack]
  exact forall_injective_comp_homeomorph_iff _ ψ.symm

private theorem step_mx (hMX : Seifert.MixedMergeAbsorbExpansion.{u}) {Q : ConnectedClosedOrientedManifold.{u} 3}
    (σ : Seifert.MixedStage Q) (j : Fin σ.toTorus.pairing.count) (b : Bool)
    (h : σ.IsMergeSeam j b ∨ σ.IsAbsorbSeam j b) :
    Nonempty (Expansion Sigma.fst sphereSummand stageProt stagePred
      (fun t : Stage.{u} => t.2.innerCount < σ.innerCount) ⟨Q, σ⟩) := by
  obtain ⟨σ', e, f, hcount, hL, -⟩ := hMX Q σ j b h
  refine ⟨
    { Index := PUnit.{u + 1}
      stage := fun _ => ⟨Q, σ'⟩
      enum := [PUnit.unit]
      nodup := List.nodup_singleton _
      complete := fun _ => List.mem_singleton.mpr rfl
      count := 0
      good := fun _ => by change σ'.innerCount < σ.innerCount; omega
      reconstruction := ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
      seam := Equiv.ulift.trans ((Equiv.sumCongr e f).trans (Equiv.ulift.symm.trans
        (Equiv.uniqueSigma fun _ : PUnit.{u + 1} => stageProt ⟨Q, σ'⟩).symm))
      seam_pred := ?_ }⟩
  rintro ⟨k | i⟩
  · obtain ⟨L⟩ := hL k
    exact stageInc_iff_of_ledger L
  · exact Iff.rfl

private theorem step_split (hS : Seifert.MixedSplit.{u}) (hO : Seifert.OrientedSingleSphere.{u})
    {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : Seifert.MixedStage Q)
    (j : Fin σ.toTorus.pairing.count) (b : Bool) (hsplit : σ.IsSplitSeam j b) :
    Nonempty (Expansion Sigma.fst sphereSummand stageProt stagePred
      (fun t : Stage.{u} => t.2.innerCount < σ.innerCount) ⟨Q, σ⟩) := by
  obtain ⟨P, X, τ, e, f, hsub, ⟨a⟩, havoid, hcount, hL, -⟩ := hS Q σ j b hsplit
  let stageOf : ConnectedComponents X.capped.Carrier → Stage.{u} :=
    fun c => ⟨X.capped.component c, τ c⟩
  let seam : stageProt ⟨Q, σ⟩ ≃ Σ c, stageProt (stageOf c) :=
    (Equiv.ulift.trans ((Equiv.sumCongr e f).trans (Equiv.sigmaSumDistrib _ _).symm)).trans
      (Equiv.sigmaCongrRight fun _ => Equiv.ulift.symm)
  have hseam : ∀ p, stagePred ⟨Q, σ⟩ p ↔ stagePred (stageOf (seam p).1) (seam p).2 := by
    rintro ⟨k | i⟩
    · obtain ⟨L⟩ := hL k
      exact stageInc_iff_of_coreLedger X σ k.1 (havoid k.1 k.2) (e k).1 (τ (e k).1) (e k).2.1 L
    · exact Iff.rfl
  obtain ⟨E, -⟩ := exists_singleTubeExpansion X Sigma.fst sphereSummand stageProt stagePred
    (fun t : Stage.{u} => t.2.innerCount < σ.innerCount) ⟨Q, σ⟩ a stageOf
    (fun _ => ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩) hcount
    (hO Q P X a hsub).1 (hO Q P X a hsub).2
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩ seam hseam
  exact ⟨E⟩

theorem step (hMX : Seifert.MixedMergeAbsorbExpansion.{u}) (hS : Seifert.MixedSplit.{u}) (hO : Seifert.OrientedSingleSphere.{u}) (s : Stage.{u})
    (hs : ¬ s.2.IsTerminal) :
    Nonempty (Expansion Sigma.fst sphereSummand stageProt stagePred
      (fun t : Stage.{u} => t.2.innerCount < s.2.innerCount) s) := by
  obtain ⟨Q, σ⟩ := s
  obtain ⟨j, b, hmove⟩ := σ.exists_move_of_not_isTerminal hs
  rcases hmove with hm | hsplit | ha
  · exact step_mx hMX σ j b (Or.inl hm)
  · exact step_split hS hO σ j b hsplit
  · exact step_mx hMX σ j b (Or.inr ha)

theorem exists_terminalExpansion_of_moves (hMX : Seifert.MixedMergeAbsorbExpansion.{u}) (hS : Seifert.MixedSplit.{u})
    (hO : Seifert.OrientedSingleSphere.{u}) (s : Stage.{u}) :
    Nonempty (Expansion Sigma.fst sphereSummand stageProt stagePred
      (fun t : Stage.{u} => t.2.IsTerminal) s) :=
  exists_terminalExpansion Sigma.fst sphereSummand stageProt stagePred
    (fun t : Stage.{u} => t.2.innerCount) (fun t : Stage.{u} => t.2.IsTerminal)
    (step hMX hS hO) s

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
end

open Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

theorem geometrizes_of_exists_prime_geometric_decomposition
    {Q : ConnectedClosedOrientedManifold.{u} 3}
    (h : ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j))) :
    Geometrizes Q := by
  obtain ⟨P, hP⟩ := h
  exact ⟨{ primeData := P, geometricFactors := fun j => Classical.choice (hP j) }⟩

theorem exists_prime_geometric_decomposition_of_isPrime_of_nonempty
    {Q : ConnectedClosedOrientedManifold.{u} 3} (hQ : IsPrime Q)
    (hG : Nonempty (GeometricDecomposition Q)) :
    ∃ P : PrimeDecomposition Q,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  refine ⟨PrimeDecomposition.ofIsPrime Q hQ, ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact hG
  · exact absurd hn (by simp [PrimeDecomposition.ofIsPrime_factors])

theorem stagePred_of_collarLedger {Q : ConnectedClosedOrientedManifold.{u} 3}
    (T₀ : TorusPresentation.{u} (Geometrization.carrier Q))
    (hT₀ : ∀ k t₀, Function.Injective (FundamentalGroup.map (T₀.seamTorus k) t₀))
    (σ : MixedStage Q) (e : Fin T₀.pairing.count ≃ σ.ProtSeam)
    (hL : ∀ j, Nonempty (CollarLedger Eq (T₀.seam j) (σ.toTorus.seam (e j).1))) :
    ∀ p, Geometrization.stagePred ⟨Q, σ⟩ p := by
  rintro ⟨k | i⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    obtain ⟨L⟩ := hL j
    have heq : σ.toTorus.seamTorus (e j).1 =
        (T₀.seamTorus j).comp (L.reparam.toHomeomorph : C(Torus, Torus)) := by
      ext t
      exact (L.tracked_zero t).symm
    change ∀ t₀, Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus (e j).1) t₀)
    rw [heq, forall_injective_comp_homeomorph_iff]
    exact hT₀ j
  · trivial

end DifferentialGeometry.Topology.ThreeManifold
