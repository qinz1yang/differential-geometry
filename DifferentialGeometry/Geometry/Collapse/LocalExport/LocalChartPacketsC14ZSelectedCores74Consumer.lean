import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14ZSelectedCores74
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsDihedralInhabitant

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian

attribute [local instance] dihedralTinyMetricSpace

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem dihedralTiny_selectedCore74 (hβ : ∀ j, 1 ≤ j → j ≤ 3 → β j ≤ 1 / 4) (hb : b ≤ 1 / 4)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεr : 0 ≤ εr) (he : 0 < e) (hT : 1000 ≤ T) (hδT : 1 ≤ δ * T)
    (hTV : T ≤ V) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SelectedSmoothCore74.{0, 0}
      {x : dihedralZeroSource | ((dihedral_chartPackets_withZeroSublevelTypes (Λ := Λ) (Δ := Δ) (σs := σs)
        (K := K) (σc := σc) (μ := μ) (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc)
        (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (vs := vs) (ζ := ζ) (Λz := Λz)
        hβ hb hδ hδ1 hεr he hT hδT hTV).zero.zero dihedralTinyBase rfl).radial x ≤ 2 / 5}) :=
  (dihedral_chartPackets_withZeroSublevelTypes (Λ := Λ) (Δ := Δ) (σs := σs) (K := K) (σc := σc) (μ := μ)
    (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ)
    (γ := γ) (vs := vs) (ζ := ζ) (Λz := Λz)
    hβ hb hδ hδ1 hεr he hT hδT hTV).nonempty_selectedCore74 rfl ⟨by norm_num, by norm_num⟩

theorem dihedralTiny_nonneg_metric :
    ∃ g : SmoothRiemannianMetric (𝓡 3) dihedralTinyManifold.Carrier,
      SectionalBoundedBelow g 0 :=
  exists_nonneg_metric_of_isCompactNonnegativeType74 dihedralTinyManifold
    (Or.inr (Or.inr (Or.inl ⟨Diffeomorph.refl (𝓡 3) dihedralZeroSource ∞⟩)))

end DifferentialGeometry.Geometry.Collapse
