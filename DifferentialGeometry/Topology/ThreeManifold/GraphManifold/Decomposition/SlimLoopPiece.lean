module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPiecesApplications
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{0}} (O : Set W.Carrier)

open Classical in
def clopenFn (x : W.Carrier) : ℝ :=
  if x ∈ O then -1 else 1

theorem clopenFn_of_mem {x : W.Carrier} (hx : x ∈ O) : clopenFn O x = -1 :=
  by simp [clopenFn, hx]

theorem clopenFn_of_not_mem {x : W.Carrier} (hx : x ∉ O) : clopenFn O x = 1 :=
  by simp [clopenFn, hx]

theorem clopenFn_le_zero_iff {O : Set W.Carrier} {x : W.Carrier} :
    clopenFn O x ≤ 0 ↔ x ∈ O := by
  by_cases hx : x ∈ O
  · rw [clopenFn_of_mem O hx]
    exact iff_of_true (by norm_num) hx
  · rw [clopenFn_of_not_mem O hx]
    exact iff_of_false (by norm_num) hx

variable {O}

theorem clopenFn_smooth (hO : IsClopen O) : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (clopenFn O) := by
  intro x
  by_cases hx : x ∈ O
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isOpen.mem_nhds hx] with y hy
    exact clopenFn_of_mem O hy
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact clopenFn_of_not_mem O hy

theorem clopenFn_ne_zero (x : W.Carrier) : clopenFn O x ≠ 0 := by
  by_cases hx : x ∈ O
  · rw [clopenFn_of_mem O hx]
    norm_num
  · rw [clopenFn_of_not_mem O hx]
    norm_num

theorem clopenFn_reg (x : W.Carrier) (hx : clopenFn O x = 0) :
    mfderiv W.model 𝓘(ℝ, ℝ) (clopenFn O) x ≠ 0 :=
  (clopenFn_ne_zero x hx).elim

theorem clopenFn_int (x : W.Carrier) (hx : clopenFn O x = 0) : x ∈ W.interior :=
  (clopenFn_ne_zero x hx).elim

def clopenIdx {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    ConnectedComponents {x : W.Carrier // clopenFn O x ≤ 0} :=
  ConnectedComponents.mk ⟨x₀, (clopenFn_le_zero_iff).2 hx₀⟩

def clopenPiece (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) : PieceEmbedding W :=
  carrierSublevelPiece W (clopenFn O) 0 (clopenFn_smooth hO) clopenFn_reg clopenFn_int
    (clopenIdx hx₀)

theorem range_clopenPiece (hO : IsClopen O) (hc : IsPreconnected O) {x₀ : W.Carrier}
    (hx₀ : x₀ ∈ O) : range (clopenPiece hO hx₀).map = O := by
  rw [clopenPiece, range_carrierSublevelPiece]
  have hmem : x₀ ∈ {x : W.Carrier | clopenFn O x ≤ 0} := (clopenFn_le_zero_iff).2 hx₀
  have h1 := connectedComponentIn_eq_image hmem
  have h2 : connectedComponentIn {x : W.Carrier | clopenFn O x ≤ 0} x₀ = O := by
    have hset : {x : W.Carrier | clopenFn O x ≤ 0} = O :=
      Set.ext fun x => clopenFn_le_zero_iff
    have key : ∀ S : Set W.Carrier, S = O → x₀ ∈ S → connectedComponentIn S x₀ = O := by
      rintro S rfl hxS
      exact hc.connectedComponentIn hxS
    exact key _ hset hmem
  have h3 : ConnectedComponents.mk ⁻¹' {clopenIdx hx₀} =
      connectedComponent (⟨x₀, hmem⟩ : {x : W.Carrier // clopenFn O x ≤ 0}) :=
    connectedComponents_preimage_singleton
  rw [h3]
  exact h1.symm.trans h2

theorem map_mem_clopenPiece (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece hO hx₀).Piece) : (clopenPiece hO hx₀).map q ∈ O :=
  (clopenFn_le_zero_iff).1 q.1.2

theorem clopenPiece_localDiffeo (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece hO hx₀).Piece) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (clopenPiece hO hx₀).map q :=
  carrierSublevelPiece_isLocalDiffeomorphAt W (clopenFn O) 0 (clopenFn_smooth hO)
    clopenFn_reg clopenFn_int (clopenIdx hx₀) q (by
      have h := clopenFn_of_mem O (map_mem_clopenPiece hO hx₀ q)
      change clopenFn O ((clopenPiece hO hx₀).map q) < 0
      rw [h]
      norm_num)

theorem clopenPiece_boundary_empty (hO : IsClopen O) (hint : O ⊆ W.interior)
    {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    (𝓡∂ 3).boundary (clopenPiece hO hx₀).Piece = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  rcases (carrierSublevelPiece_isBoundaryPoint_iff (i := clopenIdx hx₀)).1 hq with hb | hz
  · exact ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (hint (map_mem_clopenPiece hO hx₀ q))) hb
  · exact clopenFn_ne_zero _ hz

theorem contMDiff_of_comp_localDiffeo {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] (P : PieceEmbedding W) {g : N → P.Piece} (hg : Continuous g)
    (hP : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ P.map q)
    (hgs : ContMDiff J W.model ∞ (P.map ∘ g)) : ContMDiff J (𝓡∂ 3) ∞ g :=
  DifferentialGeometry.contMDiff_of_continuous_of_comp_isLocalDiffeomorph
    (f := P.map) (g := g) hP hg hgs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
