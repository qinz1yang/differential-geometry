module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugSideCapping
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveTerminal

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem injOn_piece_of_fold_fibre_relation {K W : CompactCarrier.{u}}
    (D : K.Components) (hD : D.count = 2) (fold : K.Carrier → W.Carrier)
    (z : Bool → ClosureSphere.{u} → K.Carrier)
    (hrel : ∀ x y, fold x = fold y ↔ x = y ∨ ∃ a,
      (x = z false a ∧ y = z true a) ∨ (x = z true a ∧ y = z false a))
    (hzero : ∀ (i : Fin 2) (b : Bool) (a : ClosureSphere.{u}),
      z b a ∈ D.piece (Fin.cast hD.symm i) ↔ b = sphereCutBoundarySide i)
    (i : Fin 2) : InjOn fold (D.piece (Fin.cast hD.symm i)) := by
  intro x hx y hy hxy
  rcases (hrel x y).mp hxy with rfl | ⟨a, h | h⟩
  · rfl
  · have hx' := (hzero i false a).mp (h.1 ▸ hx)
    have hy' := (hzero i true a).mp (h.2 ▸ hy)
    exact (Bool.false_ne_true (hx'.trans hy'.symm)).elim
  · have hx' := (hzero i true a).mp (h.1 ▸ hx)
    have hy' := (hzero i false a).mp (h.2 ▸ hy)
    exact (Bool.false_ne_true (hy'.trans hx'.symm)).elim

theorem cross_of_fold_fibre_relation {K W : CompactCarrier.{u}}
    (D : K.Components) (hD : D.count = 2) (fold : K.Carrier → W.Carrier)
    (z : Bool → ClosureSphere.{u} → K.Carrier)
    (hrel : ∀ x y, fold x = fold y ↔ x = y ∨ ∃ a,
      (x = z false a ∧ y = z true a) ∨ (x = z true a ∧ y = z false a))
    (hzero : ∀ (i : Fin 2) (b : Bool) (a : ClosureSphere.{u}),
      z b a ∈ D.piece (Fin.cast hD.symm i) ↔ b = sphereCutBoundarySide i)
    (x : D.piece (Fin.cast hD.symm (0 : Fin 2)))
    (y : D.piece (Fin.cast hD.symm (1 : Fin 2))) :
    fold x = fold y ↔ ∃ a, x = z false a ∧ y = z true a := by
  constructor
  · intro h
    rcases (hrel x y).mp h with heq | ⟨a, h | h⟩
    · exfalso
      have hx1 : (x : K.Carrier) ∈ D.piece (Fin.cast hD.symm (1 : Fin 2)) := by
        rw [heq]
        exact y.property
      have hneq : (Fin.cast hD.symm (0 : Fin 2)) ≠ (Fin.cast hD.symm (1 : Fin 2)) := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      simpa using (D.disjoint hneq).le_bot ⟨x.property, hx1⟩
    · exact ⟨a, h.1, h.2⟩
    · have hx' := (hzero 0 true a).mp (h.1 ▸ x.property)
      simp [sphereCutBoundarySide] at hx'
  · rintro ⟨a, hx, hy⟩
    rw [hx, hy]
    exact (hrel _ _).mpr (Or.inr ⟨a, Or.inl ⟨rfl, rfl⟩⟩)

theorem cover_of_surjective_components {K W : CompactCarrier.{u}}
    (D : K.Components) (hD : D.count = 2) (fold : K.Carrier → W.Carrier)
    (hsurj : Surjective fold) (y : W.Carrier) :
    (∃ x : D.piece (Fin.cast hD.symm (0 : Fin 2)), fold x = y) ∨
      ∃ x : D.piece (Fin.cast hD.symm (1 : Fin 2)), fold x = y := by
  obtain ⟨x, hx⟩ := hsurj y
  have hm : x ∈ ⋃ i, (D.piece i : Set K.Carrier) := D.covers.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  have hi2 : i.val = 0 ∨ i.val = 1 := by
    have hlt : i.val < 2 := hD ▸ i.isLt
    omega
  rcases hi2 with h0 | h1
  · left
    have hcast : Fin.cast hD.symm (0 : Fin 2) = i := by
      apply Fin.ext
      have hval : (Fin.cast hD.symm (0 : Fin 2)).val = 0 := by
        simp
      omega
    exact ⟨⟨x, hcast ▸ hi⟩, hx⟩
  · right
    have hcast : Fin.cast hD.symm (1 : Fin 2) = i := by
      apply Fin.ext
      have hval : (Fin.cast hD.symm (1 : Fin 2)).val = 1 := by
        simp [Fin.cast]
      omega
    exact ⟨⟨x, hcast ▸ hi⟩, hx⟩

theorem isOrientedFold_restrict_piece {K W : CompactCarrier.{u}} (D : K.Components)
    (hD : D.count = 2) {F : K.Carrier → W.Carrier}
    (hF : DifferentialGeometry.Topology.ThreeManifold.Seifert.IsOrientedFold (C := K) (W := W) F)
    (hsm : ContMDiff K.model W.model ∞ F) (i : Fin 2) :
    DifferentialGeometry.Topology.ThreeManifold.Seifert.IsOrientedFold
      (C := componentCarrier K D (Fin.cast hD.symm i)) (W := W)
      (fun x => F x.val) := by
  exact hF.restrict hsm (D.piece (Fin.cast hD.symm i))

theorem sphereCutFold_isOrientedFold {W : CompactCarrier.{u}} (c : SphereCutSignedCollars W)
    (hs : ∀ j, (c j).source = sphereSignedCollarSource)
    (hd : Pairwise fun i j => Disjoint (c i).target (c j).target) :
    DifferentialGeometry.Topology.ThreeManifold.Seifert.IsOrientedFold
      (C := sphereCutCarrier c hs hd) (W := W) (sphereCutFold c) := by
  intro x
  let := sphereCutChartedSpace c hs hd
  refine ⟨(sphereCutFoldTangentEquiv c hs hd x).toLinearEquiv, ?_,
    sphereCutFold_orientation_map c hs hd x⟩
  intro v
  exact DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective_apply
    (𝓡∂ 3) W.model (sphereCutFold c)
    (sphereCutFold_mfderiv_bijective c hs hd) x v

theorem exists_twoSidedSphereCut {W : CompactCarrier.{u}}
    (c : SphereCutSignedCollars W)
    (hs : ∀ j, (c j).source = sphereSignedCollarSource)
    (hd : Pairwise fun i j => Disjoint (c i).target (c j).target)
    (A : Bool → Set W.Carrier)
    (hconnected : ∀ b, IsConnected (A b)) (hopen : ∀ b, IsOpen (A b))
    (hdisjoint : Disjoint (A false) (A true))
    (hcover : (sphereCutAmbientZero c)ᶜ = A false ∪ A true)
    (hgerm : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ b z s, 0 < s → s < η →
      c 0 (z, sphereCutSign b s) ∈ A b) :
    let K := sphereCutCarrier c hs hd
    let D := sphereCutComponents c hs hd A hconnected hopen hdisjoint hcover hgerm
    let hD := sphereCutComponents_count c hs hd A hconnected hopen hdisjoint hcover hgerm
    ∃ f0 f1 : K.Carrier → W.Carrier,
      f0 = sphereCutFold c ∧
      f1 = sphereCutFold c ∧
      InjOn f0 (D.piece (Fin.cast hD.symm (0 : Fin 2))) ∧
      InjOn f1 (D.piece (Fin.cast hD.symm (1 : Fin 2))) ∧
      f0 '' (D.piece (Fin.cast hD.symm (0 : Fin 2))) ∪
        f1 '' (D.piece (Fin.cast hD.symm (1 : Fin 2))) = Set.univ ∧
      f0 '' (D.piece (Fin.cast hD.symm (0 : Fin 2))) ∩
        f1 '' (D.piece (Fin.cast hD.symm (1 : Fin 2))) =
        sphereCutFold c '' (Set.range (sphereCutZero c 0 false)) ∧
      (∀ x ∈ D.piece (Fin.cast hD.symm (0 : Fin 2)),
        ∀ y ∈ D.piece (Fin.cast hD.symm (1 : Fin 2)),
        f0 x = f1 y ↔ ∃ a, x = sphereCutZero c 0 false a ∧
          y = sphereCutZero c 0 true a) ∧
      DifferentialGeometry.Topology.ThreeManifold.Seifert.IsOrientedFold
        (C := K) (W := W) (sphereCutFold c) := by
  dsimp only
  let K := sphereCutCarrier c hs hd
  let D := sphereCutComponents c hs hd A hconnected hopen hdisjoint hcover hgerm
  let hD := sphereCutComponents_count c hs hd A hconnected hopen hdisjoint hcover hgerm
  let f0 : K.Carrier → W.Carrier := sphereCutFold c
  let f1 : K.Carrier → W.Carrier := sphereCutFold c
  refine ⟨f0, f1, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact injOn_piece_of_fold_fibre_relation D hD (sphereCutFold c)
      (sphereCutZero c 0) (sphereCutFold_fibre_relation c hs hd)
      (fun i b a => sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
        i b a) 0
  · exact injOn_piece_of_fold_fibre_relation D hD (sphereCutFold c)
      (sphereCutZero c 0) (sphereCutFold_fibre_relation c hs hd)
      (fun i b a => sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
        i b a) 1
  · ext y
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> trivial
    · intro _
      obtain ⟨x, hx⟩ := sphereCut_projection_surjective c y
      have hm : x ∈ ⋃ i, (D.piece i : Set K.Carrier) := D.covers.symm ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      have hi2 : i.val = 0 ∨ i.val = 1 := by
        have hlt : i.val < 2 := hD ▸ i.isLt
        omega
      rcases hi2 with h0 | h1
      · left
        have hcast : Fin.cast hD.symm (0 : Fin 2) = i := by
          apply Fin.ext
          have hval : (Fin.cast hD.symm (0 : Fin 2)).val = 0 := by
            simp
          omega
        exact ⟨x, hcast ▸ hi, hx⟩
      · right
        have hcast : Fin.cast hD.symm (1 : Fin 2) = i := by
          apply Fin.ext
          have hval : (Fin.cast hD.symm (1 : Fin 2)).val = 1 := by
            simp [Fin.cast]
          omega
        exact ⟨x, hcast ▸ hi, hx⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
      have hxy : sphereCutFold c x = sphereCutFold c x' := heq.symm
      obtain ⟨a, ha, -⟩ :=
        (cross_of_fold_fibre_relation D hD (sphereCutFold c) (sphereCutZero c 0)
          (sphereCutFold_fibre_relation c hs hd)
          (fun i b a => sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
            i b a) ⟨x, hx⟩ ⟨x', hx'⟩).mp hxy
      change x = sphereCutZero c 0 false a at ha
      refine ⟨sphereCutZero c 0 false a, ⟨a, rfl⟩, ?_⟩
      change sphereCutFold c (sphereCutZero c 0 false a) = sphereCutFold c x
      rw [ha]
    · rintro ⟨a, ⟨b, rfl⟩, ha⟩
      constructor
      · refine ⟨sphereCutZero c 0 false b, ?_, ?_⟩
        · exact (sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
            0 false b).mpr (by simp [sphereCutBoundarySide])
        · simpa [f0] using ha
      · refine ⟨sphereCutZero c 0 true b, ?_, ?_⟩
        · exact (sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
            1 true b).mpr (by simp [sphereCutBoundarySide])
        · change sphereCutFold c (sphereCutZero c 0 true b) = y
          rw [← ha, sphereCutZero_fold, sphereCutZero_fold]
  · intro x hx y hy
    exact cross_of_fold_fibre_relation D hD (sphereCutFold c) (sphereCutZero c 0)
      (sphereCutFold_fibre_relation c hs hd)
      (fun i b a => sphereCutComponents_zero_mem c hs hd A hconnected hopen hdisjoint hcover hgerm
        i b a) ⟨x, hx⟩ ⟨y, hy⟩
  · simpa [f0] using sphereCutFold_isOrientedFold c hs hd

end DifferentialGeometry.Topology.ThreeManifold
end
end

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.ElementaryPresentation
open SplitTube

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b)
  (hlin : E.IsLinearSeam j)
  (d : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞) (hs : d.source = sphereSignedCollarSource)
  (hI : d.target ⊆ W.interior)
  (heq : ∀ z s, d (z, s) = E.boundedSplitTubeMap h hlin (z.down, s))
  (hc : E.toTorus.components.count = 2) (hn : E.toTorus.pairing.count = 1)
  {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (havρ : ∀ r, Disjoint ((E.toTorus.external.shrink hρ hρ1).collar r).target d.target)

local notation "c₀" => boundedPlugCutCollars d
local notation "hs₀" => boundedPlugCutCollars_source d hs
local notation "hd₀" => Subsingleton.pairwise
local notation "D₀" => E.fibrePlugCutComponents h hlin hc hn d hs heq
local notation "Cᵢ" i => E.plugComponentCutCarrier h hlin d hs heq hc hn i
local notation "Bᵢ" i => E.plugSideBoundary h hlin d hs hI heq hc hn hρ hρ1 havρ i
local notation "B₀" => E.fibrePlugCutBoundary d hs hρ hρ1 hI havρ

def plugCutFactor (i : Fin 2) : C((Cᵢ i).Carrier, W.Carrier) :=
  ⟨fun x => sphereCutFold (c₀) x.val,
    (sphereCutFold_continuous (c₀)).comp continuous_subtype_val⟩

def plugCutFactorZero (i : Fin 2) (z : ClosureSphere.{u}) : (Cᵢ i).Carrier :=
  ⟨sphereCutZero (c₀) 0 (sphereCutBoundarySide i) z,
    (E.fibrePlugCutComponents_zero_mem h hlin hc hn d hs heq
      i (sphereCutBoundarySide i) z).mpr rfl⟩

def plugCutBoundaryPorts : BoundaryTori W 2 where
  collar i := (E.toTorus.external.shrink hρ hρ1).collar (E.fibrePlugCutPortEquiv h hc hn i)
  source_eq i := (E.toTorus.external.shrink hρ hρ1).source_eq (E.fibrePlugCutPortEquiv h hc hn i)
  boundary_zero i := (E.toTorus.external.shrink hρ hρ1).boundary_zero
    (E.fibrePlugCutPortEquiv h hc hn i)
  disjoint i k hik := @BoundaryTori.disjoint W E.toTorus.externalCount
    (E.toTorus.external.shrink hρ hρ1) (E.fibrePlugCutPortEquiv h hc hn i)
    (E.fibrePlugCutPortEquiv h hc hn k)
    (fun he => hik ((E.fibrePlugCutPortEquiv h hc hn).injective he))

theorem plugCutFactor_injective (i : Fin 2) :
    Injective (E.plugCutFactor h hlin d hs heq hc hn i) := by
  intro x y hxy
  have hinj := injOn_piece_of_fold_fibre_relation D₀ rfl
    (sphereCutFold (c₀)) (sphereCutZero (c₀) 0)
    (sphereCutFold_fibre_relation (c₀) (hs₀) (hd₀))
    (fun i b a => E.fibrePlugCutComponents_zero_mem h hlin hc hn d hs heq i b a) i
  exact Subtype.ext (hinj x.property y.property hxy)

section Cross
variable {E h hlin d hs heq hc hn}

theorem plugCutFactor_cross
    {x : (Cᵢ(0 : Fin 2)).Carrier} {y : (Cᵢ(1 : Fin 2)).Carrier} :
    E.plugCutFactor h hlin d hs heq hc hn 0 x = E.plugCutFactor h hlin d hs heq hc hn 1 y ↔
      ∃ z, x = E.plugCutFactorZero h hlin d hs heq hc hn 0 z ∧
        y = E.plugCutFactorZero h hlin d hs heq hc hn 1 z := by
  constructor
  · intro hxy
    obtain ⟨z, hx, hy⟩ := (cross_of_fold_fibre_relation D₀ rfl
      (sphereCutFold (c₀)) (sphereCutZero (c₀) 0)
      (sphereCutFold_fibre_relation (c₀) (hs₀) (hd₀))
      (fun i b a => E.fibrePlugCutComponents_zero_mem h hlin hc hn d hs heq i b a)
      x y).mp hxy
    exact ⟨z, Subtype.ext hx, Subtype.ext hy⟩
  · rintro ⟨z, rfl, rfl⟩
    exact (cross_of_fold_fibre_relation D₀ rfl
      (sphereCutFold (c₀)) (sphereCutZero (c₀) 0)
      (sphereCutFold_fibre_relation (c₀) (hs₀) (hd₀))
      (fun i b a => E.fibrePlugCutComponents_zero_mem h hlin hc hn d hs heq i b a)
      (E.plugCutFactorZero h hlin d hs heq hc hn 0 z)
      (E.plugCutFactorZero h hlin d hs heq hc hn 1 z)).mpr ⟨z, rfl, rfl⟩

end Cross

theorem plugCutFactor_covers (y : W.Carrier) :
    (∃ x, E.plugCutFactor h hlin d hs heq hc hn 0 x = y) ∨
      ∃ x, E.plugCutFactor h hlin d hs heq hc hn 1 x = y := by
  rcases cover_of_surjective_components D₀ rfl (sphereCutFold (c₀))
    (sphereCut_projection_surjective (c₀)) y with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

theorem plugCutFactor_smooth (i : Fin 2) :
    ContMDiff (Cᵢ i).model W.model ∞ (E.plugCutFactor h hlin d hs heq hc hn i) := by
  have hf : ContMDiff (boundedPlugCutCarrier d hs).model W.model ∞
      (fun x : (boundedPlugCutCarrier d hs).Carrier => sphereCutFold (c₀) x) :=
    sphereCutFold_smooth (c₀) (hs₀) (hd₀)
  have hv : ContMDiff (Cᵢ i).model (boundedPlugCutCarrier d hs).model ∞
      (fun x : (Cᵢ i).Carrier => x.val) :=
    contMDiff_subtype_val (I := (boundedPlugCutCarrier d hs).model) (U := (D₀).piece i)
  exact hf.comp hv

theorem plugCutFactor_positive (i : Fin 2) :
    IsOrientedFold (E.plugCutFactor h hlin d hs heq hc hn i) := by
  exact isOrientedFold_restrict_piece (D := D₀) rfl
    (F := sphereCutFold (c₀))
    (sphereCutFold_isOrientedFold (c₀) (hs₀) (hd₀))
    (sphereCutFold_smooth (c₀) (hs₀) (hd₀)) i

theorem plugCutFactor_collar (i : Fin 2) (p : Torus × EuclideanHalfSpace 1)
    (hp : p ∈ halfCollarSource) :
    E.plugCutFactor h hlin d hs heq hc hn i ((Bᵢ i).tori.collar 0 p) =
      (E.plugCutBoundaryPorts h hc hn hρ hρ1).collar i p := by
  exact (congrArg (sphereCutFold (c₀))
    (E.plugSideBoundary_torus_apply h hlin d hs hI heq hc hn hρ hρ1 havρ i p hp)).trans
    (sphereCutRetainedCollar_fold (c₀) (hs₀) (hd₀)
      (E.toTorus.external.shrink hρ hρ1) (fun r k => havρ r)
      (E.fibrePlugCutPortEquiv h hc hn i) p hp)

theorem plugCutFactor_port (i : Fin 2) (t : Torus) :
    E.plugCutFactor h hlin d hs heq hc hn i ((Bᵢ i).tori.torusMap 0 t) =
      (E.plugCutBoundaryPorts h hc hn hρ hρ1).torusMap i t :=
  E.plugCutFactor_collar h hlin d hs hI heq hc hn hρ hρ1 havρ i
    (t, halfZero) (zero_mem_halfCollarSource t)

include hI havρ in
theorem plugCutFactor_port_exclusive (i k : Fin 2) (hik : i ≠ k) (t : Torus) :
    (E.plugCutBoundaryPorts h hc hn hρ hρ1).torusMap i t ∉
      range (E.plugCutFactor h hlin d hs heq hc hn k) := by
  rintro ⟨y, hy⟩
  let a := (B₀).tori.torusMap (E.fibrePlugCutPortEquiv h hc hn i) t
  have ha : sphereCutFold (c₀) a =
      (E.plugCutBoundaryPorts h hc hn hρ hρ1).torusMap i t :=
    sphereCutRetainedCollar_fold (c₀) (hs₀) (hd₀)
      (E.toTorus.external.shrink hρ hρ1) (fun r j => havρ r)
      (E.fibrePlugCutPortEquiv h hc hn i) (t, halfZero) (zero_mem_halfCollarSource t)
  have hoff : (E.plugCutBoundaryPorts h hc hn hρ hρ1).torusMap i t ∉
      sphereCutAmbientZero (c₀) :=
    sphereCutOldPoint_offZero (c₀) (hs₀) (E.toTorus.external.shrink hρ hρ1)
      (fun r j => havρ r) (E.fibrePlugCutPortEquiv h hc hn i)
      (((E.toTorus.external.shrink hρ hρ1).source_eq _).symm.subset
        (zero_mem_halfCollarSource t))
  have hya : y.val = a := by
    rcases (sphereCutFold_fibre_relation (c₀) (hs₀) (hd₀) y.val a).mp
      (hy.trans ha.symm) with he | ⟨z, hz | hz⟩
    · exact he
    · have hz' := congrArg (sphereCutFold (c₀)) hz.1
      rw [sphereCutZero_fold] at hz'
      exact (hoff (mem_iUnion.mpr ⟨0, z, hz'.symm.trans hy⟩)).elim
    · have hz' := congrArg (sphereCutFold (c₀)) hz.1
      rw [sphereCutZero_fold] at hz'
      exact (hoff (mem_iUnion.mpr ⟨0, z, hz'.symm.trans hy⟩)).elim
  have hm : a ∈ (D₀).piece k := hya ▸ y.property
  have hi := (E.fibrePlugCutComponents_torus_mem_iff h hlin hc hn d hs heq hρ hρ1 hI havρ
    (E.fibrePlugCutPortEquiv h hc hn i) k t).mp hm
  exact hik ((E.fibrePlugCutPortEquiv h hc hn).injective hi)

end DifferentialGeometry.Topology.ThreeManifold.Seifert.ElementaryPresentation
