module

public import DifferentialGeometry.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
public import DifferentialGeometry.Topology.ContinuousMap.ClosedCover

public section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_product_chart_nonseparating {T G : Set E3}
    (hT : PiecewiseLinear.IsPLTorus T) (hG : PiecewiseLinear.IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    ∃ (J Q : Set E3) (f : E3 × E3 → E3) (q : E3), PiecewiseLinear.IsPLSphere 1 J ∧
      PiecewiseLinear.IsPLSphere 1 Q ∧ PiecewiseLinear.IsPLHomeomorphOn f (J ×ˢ Q) T ∧ q ∈ Q ∧
      f '' (J ×ˢ {q}) = G := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hLo := hL.isOrientable_euclidean_three L hLc
  have hβ := hT.bettiOne_le_two
  rw [← hLT] at hβ
  have hχ := hL.eulerChar_eq_two_sub_bettiOne_of_isOrientable L hLc hLo
  have hGL : G ⊆ L.space := hLT ▸ hGT
  have hnonsep' : IsPreconnected (L.space \ G) := by rwa [hLT]
  obtain ⟨R, hRfin, hR, -, hRc, hRχ, W, ρ, -, -, -, -, hρ, hzero, -, -, hRbd,
      hWR, hcover, hGm, hGp, hdisjpm⟩ :=
    hL.exists_connected_annulus_complement L hLo hG hGL hnonsep' Filter.univ_mem
  let _ : Finite R.faces := hRfin.to_subtype
  have hRbd' := hRbd.trans (show ρ '' (G ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (G ×ˢ {(-1 : ℝ)}) ∪ ρ '' (G ×ˢ {(1 : ℝ)}) by
    rw [← singleton_union, prod_union, image_union])
  have hRχ0 : PiecewiseLinear.eulerChar R = 0 := by
    have hle := hR.eulerChar_nonpos_of_boundary_eq_union R hRc hGm hGp hdisjpm hRbd'
    omega
  obtain ⟨h, hh, hh0, hh1⟩ :=
    hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero R hRc hRχ0 hGm hGp hdisjpm hRbd'
  obtain ⟨g, hg, -, hg34⟩ :=
    PiecewiseLinear.exists_isCylindricalDiagram_of_annulus_bicollar hh hh0 hh1 hG.isPolyhedron hρ hzero hWR
  have hRW : R.space ∪ W = T := by rw [union_comm, hcover, hLT]
  obtain ⟨g', hg', hends, hgg'⟩ := hg.exists_eq_ends_of_isOrientable L
    hL.isCombinatorialManifoldWithBoundary hLo (hRW.trans hLT.symm).subset
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨J, Q, f, γ, hJ, hQ, hf, hγQ, -, hfib⟩ := hg'.exists_prod_chart_of_eq_ends hends
  refine ⟨J, Q, f, γ (3 / 4), hJ, hQ, hRW ▸ hf, hγQ _ (by norm_num), ?_⟩
  rw [hfib _ (by norm_num), image_congr fun z (hz : z ∈ PiecewiseLinear.stdSimplexBoundary 2 ×ˢ {(3 / 4 : ℝ)}) =>
    hgg' z ⟨hz.1, by rw [mem_singleton_iff.mp hz.2]; norm_num⟩, hg34]


end DifferentialGeometry.Topology.ThreeManifold
