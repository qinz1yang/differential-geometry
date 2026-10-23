import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74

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

theorem mfderiv_comp_symm_ne_zero_gen_R74 (e : X ≃ₘ⟮𝓡 3, I'⟯ N') {f : X → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : N'}
    (hy : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm y) ≠ 0) :
    mfderiv I' 𝓘(ℝ, ℝ) (f ∘ e.symm) y ≠ 0 := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm y) := hf.mdifferentiableAt (by simp)
  have he : MDifferentiableAt I' (𝓡 3) e.symm y := e.symm.mdifferentiable (by simp) _
  rw [mfderiv_comp y hd he]
  intro h0
  apply hy
  ext v
  obtain ⟨u, rfl⟩ := (mfderiv_diffeo_bijective_R74 e.symm y).2 v
  exact congrArg (fun L => L u) h0

end Regular

namespace SelectedSmoothCore74

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [T2Space X] {A : Set X} {W : CompactCarrier.{u}}

omit [T2Space X] in
theorem range_piece_R74 (Q : SelectedSmoothCore74.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    range (Q.piece Ψ e).map = e '' (Ψ '' A) :=
  Q.solid.range_toPiece Ψ e

theorem pieceBoundary_piece_R74 (Q : SelectedSmoothCore74.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    FC39P0.pieceBoundary (Q.piece Ψ e) = e '' frontier (Ψ '' A) :=
  Q.solid.pieceBoundary_toPiece_frontier Ψ e

end SelectedSmoothCore74

def idx74 (ι : Type) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  (Fintype.equivFin ι).symm

namespace FC39P0

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [T2Space X]

def zeroDomainsOfExits74 {W : CompactCarrier.{u}} {ι : Type} [Fintype ι]
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅)
    {A : ι → Set X} (Q : ∀ i, SelectedSmoothCore74.{u, v} (A i))
    (Ψ : ι → X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (Z N : ι → Set X) (F : ι → X → ℝ)
    (hΨ : ∀ i, Ψ i '' A i = Z i) (hdisj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (hN : ∀ i, IsOpen (N i)) (hFs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F i))
    (hFr : ∀ i x, F i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F i) x ≠ 0)
    (hle : ∀ i, {x | F i x ≤ 0} = Z i) (hfr : ∀ i, {x | F i x = 0} = frontier (Z i))
    (hzn : ∀ i, {x | F i x = 0} ⊆ N i) : ZeroDomains W where
  count := Fintype.card ι
  piece j := (Q (idx74 ι j)).piece (Ψ (idx74 ι j)) e
  disjoint j j' hjj' := by
    beta_reduce
    rw [(Q (idx74 ι j)).range_piece_R74 (Ψ (idx74 ι j)) e,
      (Q (idx74 ι j')).range_piece_R74 (Ψ (idx74 ι j')) e, hΨ, hΨ]
    exact (disjoint_image_iff e.injective).mpr
      (hdisj _ _ fun h => hjj' ((idx74 ι).injective h))
  ratio j := F (idx74 ι j) ∘ e.symm
  near j := ⟨e '' N (idx74 ι j), e.toHomeomorph.isOpenMap _ (hN _)⟩
  near_interior j y _ := by
    have : BoundarylessManifold W.model W.Carrier :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty hW
    exact BoundarylessManifold.isInteriorPoint
  ratio_smooth j := (hFs _).comp e.symm.contMDiff
  ratio_regular j y hy :=
    mfderiv_comp_symm_ne_zero_gen_R74 e (hFs _) (hFr _ _ hy)
  zero_subset_near j y hy := ⟨e.symm y, hzn _ hy, e.apply_symm_apply y⟩
  boundary_eq j := by
    refine ((Q (idx74 ι j)).pieceBoundary_piece_R74 (Ψ (idx74 ι j)) e).trans ?_
    rw [hΨ, ← hfr]
    exact (preimage_symm_R74 e (F (idx74 ι j)) {0}).symm
  range_eq j := by
    refine ((Q (idx74 ι j)).range_piece_R74 (Ψ (idx74 ι j)) e).trans ?_
    rw [hΨ, ← hle]
    exact (preimage_symm_R74 e (F (idx74 ι j)) (Iic 0)).symm
  model j := (Q (idx74 ι j)).model (Ψ (idx74 ι j)) e

section Readback

variable {W : CompactCarrier.{u}} {ι : Type} [Fintype ι]
  (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅)
  {A : ι → Set X} (Q : ∀ i, SelectedSmoothCore74.{u, v} (A i))
  (Ψ : ι → X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (Z N : ι → Set X) (F : ι → X → ℝ)
  (hΨ : ∀ i, Ψ i '' A i = Z i) (hdisj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
  (hN : ∀ i, IsOpen (N i)) (hFs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F i))
  (hFr : ∀ i x, F i x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F i) x ≠ 0)
  (hle : ∀ i, {x | F i x ≤ 0} = Z i) (hfr : ∀ i, {x | F i x = 0} = frontier (Z i))
  (hzn : ∀ i, {x | F i x = 0} ⊆ N i)

theorem zeroDomainsOfExits74_range (j : Fin (Fintype.card ι)) :
    range ((zeroDomainsOfExits74 e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).piece j).map =
      e '' Z (idx74 ι j) :=
  ((Q (idx74 ι j)).range_piece_R74 (Ψ (idx74 ι j)) e).trans (by rw [hΨ])

theorem zeroDomainsOfExits74_ratio (j : Fin (Fintype.card ι)) :
    (zeroDomainsOfExits74 e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).ratio j =
      F (idx74 ι j) ∘ e.symm :=
  rfl

theorem zeroDomainsOfExits74_near (j : Fin (Fintype.card ι)) :
    ((zeroDomainsOfExits74 e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).near j :
      Set W.Carrier) = e '' N (idx74 ι j) :=
  rfl

theorem zeroDomainsOfExits74_model (j : Fin (Fintype.card ι)) :
    (zeroDomainsOfExits74 e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).model j =
      (Q (idx74 ι j)).model (Ψ (idx74 ι j)) e :=
  rfl

theorem zeroDomainsOfExits74_union :
    ⋃ j, range
        ((zeroDomainsOfExits74 e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn).piece j).map =
      e '' ⋃ i, Z i := by
  rw [image_iUnion]
  exact (iUnion_congr
    (zeroDomainsOfExits74_range e hW Q Ψ Z N F hΨ hdisj hN hFs hFr hle hfr hzn)).trans
    (Equiv.iSup_comp (g := fun i => e '' Z i) (idx74 ι))

end Readback

end FC39P0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
