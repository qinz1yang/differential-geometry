import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.PlugSideCapping
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveTerminal
import DifferentialGeometry.Topology.ThreeManifold.SphereCut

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
local notation "hd₀" => boundedPlugCutCollars_disjoint d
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
