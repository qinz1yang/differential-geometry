module

public import DifferentialGeometry.Topology.PiecewiseLinear.CollarBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CollarExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCellDecomposition
public import DifferentialGeometry.Topology.Manifold.Collar

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
noncomputable def section34AnnularCollarBase (H : Geometry.SimplicialComplex ℝ E)
    (d : Finset {v : E // ({v} : Finset E) ∈ H.faces}) : Set E :=
  ⋃ v ∈ d, (dualCell H {v.1} v.2).space

open Classical in
theorem exists_annular_collar_extension_of_initial_cells
    (K H R₀ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite H.faces] [Finite R₀.faces]
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space)
    (d₀ : Finset {v : E // ({v} : Finset E) ∈ H.faces})
    {a b : ℝ} (hab : a < b) {W₀ : Set E} {ρ₀ : E × ℝ → E}
    (hW₀K : W₀ ⊆ K.space)
    (hρ₀ : IsPLHomeomorphOn ρ₀ (section34AnnularCollarBase H d₀ ×ˢ Icc a b) W₀)
    (hbottom₀ : ∀ x ∈ section34AnnularCollarBase H d₀, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = section34AnnularCollarBase H d₀)
    (hR₀ : IsCombinatorialManifoldWithBoundary 3 R₀)
    (hR₀space : R₀.space = closure (K.space \ W₀))
    (hW₀R₀ : W₀ ∩ R₀.space ⊆ (boundaryComplex 3 R₀).space)
    (hBR₀ : (boundaryComplex 3 K).space ∩ R₀.space ⊆ (boundaryComplex 3 R₀).space)
    (hattach₀ : ∀ v ∉ d₀, (dualCell H {v.1} v.2).space ∪
      ρ₀ '' (((dualCell H {v.1} v.2).space ∩ section34AnnularCollarBase H d₀) ×ˢ Icc a b) ⊆
        (boundaryComplex 3 R₀).space) :
    ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
      IsPolyhedron W ∧ W₀ ⊆ W ∧ W ⊆ K.space ∧
      IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧
      EqOn ρ ρ₀ (section34AnnularCollarBase H d₀ ×ˢ Icc a b) ∧
      (∀ x ∈ H.space, ρ (x, a) = x) ∧ W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a b) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  simpa only [section34AnnularCollarBase] using
    (IsCombinatorialManifoldWithBoundary.exists_collar_extension K H R₀ hH hHK d₀ hab hW₀K
      (by simpa only [section34AnnularCollarBase] using hρ₀)
      (by simpa only [section34AnnularCollarBase] using hbottom₀)
      (by simpa only [section34AnnularCollarBase] using htrace₀)
      hR₀ hR₀space hW₀R₀ hBR₀
      (by simpa only [section34AnnularCollarBase] using hattach₀))

end DifferentialGeometry.Topology.PiecewiseLinear
