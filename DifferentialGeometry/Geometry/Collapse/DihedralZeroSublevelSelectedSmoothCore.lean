module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelSelectedSmoothCore
public import DifferentialGeometry.Geometry.Collapse.DihedralLocalChartFamily
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian

attribute [local instance] dihedralTinyMetricSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem dihedralTiny_nonempty_selectedSmoothCore (hβ : ∀ j, 1 ≤ j → j ≤ 3 → β j ≤ 1 / 4) (hb : b ≤ 1 / 4)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεr : 0 ≤ εr) (he : 0 < e) (hT : 1000 ≤ T) (hδT : 1 ≤ δ * T)
    (hTV : T ≤ V) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SelectedSmoothCore.{0, 0}
      {x : dihedralZeroSource | ((dihedralChartFamilyWithZeroSublevelTypes (Λ := Λ) (Δ := Δ) (σs := σs)
        (K := K) (σc := σc) (μ := μ) (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc)
        (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (vs := vs) (ζ := ζ) (Λz := Λz)
        hβ hb hδ hδ1 hεr he hT hδT hTV).zero.zero dihedralTinyBase rfl).radial x ≤ 2 / 5}) :=
  (dihedralChartFamilyWithZeroSublevelTypes (Λ := Λ) (Δ := Δ) (σs := σs) (K := K) (σc := σc) (μ := μ)
    (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ)
    (γ := γ) (vs := vs) (ζ := ζ) (Λz := Λz)
    hβ hb hδ hδ1 hεr he hT hδT hTV).nonempty_selectedSmoothCore rfl ⟨by norm_num, by norm_num⟩

theorem dihedralTiny_nonneg_metric :
    ∃ g : SmoothRiemannianMetric (𝓡 3) dihedralTinyManifold.Carrier,
      SectionalBoundedBelow g 0 :=
  exists_sectionalBoundedBelow_zero_of_isCompactNonnegativeType dihedralTinyManifold
    (Or.inr (Or.inr (Or.inl ⟨Diffeomorph.refl (𝓡 3) dihedralZeroSource ∞⟩)))

end DifferentialGeometry.Geometry.Collapse
