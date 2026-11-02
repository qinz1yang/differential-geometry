import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore
import DifferentialGeometry.Analysis.Calculus.Manifold.DiffeomorphPullback

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Regular

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
  {EN' HN' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I' : ModelWithCorners ℝ EN' HN'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace HN' N']

theorem mfderiv_comp_symm_ne_zero_gen (e : X ≃ₘ⟮𝓡 3, I'⟯ N') {f : X → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : N'}
    (hy : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm y) ≠ 0) :
    mfderiv I' 𝓘(ℝ, ℝ) (f ∘ e.symm) y ≠ 0 :=
  _root_.DifferentialGeometry.mfderiv_comp_symm_ne_zero e (hf.mdifferentiableAt (by simp)) hy

end Regular

namespace SelectedSmoothCore

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [T2Space X] {A : Set X} {W : CompactCarrier.{u}}

omit [T2Space X] in
theorem range_piece (Q : SelectedSmoothCore.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    range (Q.piece Ψ e).map = e '' (Ψ '' A) :=
  Q.solid.range_toPiece Ψ e

theorem pieceBoundary_piece (Q : SelectedSmoothCore.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    Decomposition.pieceBoundary (Q.piece Ψ e) = e '' frontier (Ψ '' A) :=
  Q.solid.pieceBoundary_toPiece_frontier Ψ e

end SelectedSmoothCore

def finEquivOfFintype (ι : Type) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  (Fintype.equivFin ι).symm

namespace Decomposition

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [T2Space X]

def zeroDomainsOfExits {W : CompactCarrier.{u}} {ι : Type} [Fintype ι]
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅)
    {A : ι → Set X} (Q : ∀ i, SelectedSmoothCore.{u, v} (A i))
    (Ψ : ι → X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (Z N : ι → Set X) (F : ι → X → ℝ)
    (hΨ : ∀ i, Ψ i '' A i = Z i) (hdisj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (hN : ∀ i, IsOpen (N i)) (hFs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F i))
    (hFr : ∀ i x, F i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F i) x ≠ 0)
    (hle : ∀ i, {x | F i x ≤ 0} = Z i) (hfr : ∀ i, {x | F i x = 0} = frontier (Z i))
    (hzn : ∀ i, {x | F i x = 0} ⊆ N i) : ZeroDomains W where
  count := Fintype.card ι
  piece j := (Q (finEquivOfFintype ι j)).piece (Ψ (finEquivOfFintype ι j)) e
  disjoint j j' hjj' := by
    beta_reduce
    rw [(Q (finEquivOfFintype ι j)).range_piece (Ψ (finEquivOfFintype ι j)) e,
      (Q (finEquivOfFintype ι j')).range_piece (Ψ (finEquivOfFintype ι j')) e, hΨ, hΨ]
    exact (disjoint_image_iff e.injective).mpr
      (hdisj _ _ fun h => hjj' ((finEquivOfFintype ι).injective h))
  ratio j := F (finEquivOfFintype ι j) ∘ e.symm
  near j := ⟨e '' N (finEquivOfFintype ι j), e.toHomeomorph.isOpenMap _ (hN _)⟩
  near_interior j y _ := by
    have : BoundarylessManifold W.model W.Carrier :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty hW
    exact BoundarylessManifold.isInteriorPoint
  ratio_smooth j := (hFs _).comp e.symm.contMDiff
  ratio_regular j y hy :=
    mfderiv_comp_symm_ne_zero_gen e (hFs _) (hFr _ _ hy)
  zero_subset_near j y hy := ⟨e.symm y, hzn _ hy, e.apply_symm_apply y⟩
  boundary_eq j := by
    refine ((Q (finEquivOfFintype ι j)).pieceBoundary_piece (Ψ (finEquivOfFintype ι j)) e).trans ?_
    rw [hΨ, ← hfr]
    exact (preimage_symm e (F (finEquivOfFintype ι j)) {0}).symm
  range_eq j := by
    refine ((Q (finEquivOfFintype ι j)).range_piece (Ψ (finEquivOfFintype ι j)) e).trans ?_
    rw [hΨ, ← hle]
    exact (preimage_symm e (F (finEquivOfFintype ι j)) (Iic 0)).symm
  model j := (Q (finEquivOfFintype ι j)).model (Ψ (finEquivOfFintype ι j)) e

section Readback

variable {W : CompactCarrier.{u}} {ι : Type} [Fintype ι]
  (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅)
  {A : ι → Set X} (Q : ∀ i, SelectedSmoothCore.{u, v} (A i))
  (Ψ : ι → X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (Z N : ι → Set X) (F : ι → X → ℝ)
  (hΨ : ∀ i, Ψ i '' A i = Z i) (hdisj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
  (hN : ∀ i, IsOpen (N i)) (hFs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F i))
  (hFr : ∀ i x, F i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F i) x ≠ 0)
  (hle : ∀ i, {x | F i x ≤ 0} = Z i) (hfr : ∀ i, {x | F i x = 0} = frontier (Z i))
  (hzn : ∀ i, {x | F i x = 0} ⊆ N i)

theorem zeroDomainsOfExits_range (j : Fin (Fintype.card ι)) :
    range ((zeroDomainsOfExits e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).piece j).map =
      e '' Z (finEquivOfFintype ι j) :=
  ((Q (finEquivOfFintype ι j)).range_piece (Ψ (finEquivOfFintype ι j)) e).trans (by rw [hΨ])

theorem zeroDomainsOfExits_ratio (j : Fin (Fintype.card ι)) :
    (zeroDomainsOfExits e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).ratio j =
      F (finEquivOfFintype ι j) ∘ e.symm :=
  rfl

theorem zeroDomainsOfExits_near (j : Fin (Fintype.card ι)) :
    ((zeroDomainsOfExits e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).near j :
      Set W.Carrier) = e '' N (finEquivOfFintype ι j) :=
  rfl

theorem zeroDomainsOfExits_model (j : Fin (Fintype.card ι)) :
    (zeroDomainsOfExits e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).model j =
      (Q (finEquivOfFintype ι j)).model (Ψ (finEquivOfFintype ι j)) e :=
  rfl

theorem zeroDomainsOfExits_union :
    ⋃ j, range
        ((zeroDomainsOfExits e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).piece j).map =
      e '' ⋃ i, Z i := by
  rw [image_iUnion]
  exact (iUnion_congr
    (zeroDomainsOfExits_range e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn)).trans
    (Equiv.iSup_comp (g := fun i => e '' Z i) (finEquivOfFintype ι))

end Readback

end Decomposition

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
