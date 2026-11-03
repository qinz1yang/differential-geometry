module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle

@[expose] public section

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem eventually_lt_comparisonAngle_of_compact_distance_lenses
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    (y p z : X) (u v : ℕ → X) (c : ℕ → ℝ) {r θ θ' : ℝ} (hr : 0 < r)
    (hmem : ∀ᶠ i in atTop, u i ∈ K ∧ v i ∈ K)
    (hyu : Tendsto (fun i => dist y (u i)) atTop (𝓝 r))
    (hyv : Tendsto (fun i => dist y (v i)) atTop (𝓝 r))
    (hup : Tendsto (fun i => dist (u i) p) atTop (𝓝 (dist y p - r)))
    (hvz : Tendsto (fun i => dist (v i) z) atTop (𝓝 (dist y z - r)))
    (hc : Tendsto (fun i => c i - dist (u i) (v i)) atTop (𝓝 0))
    (hcompare : ∀ q ∈ K, ∀ w ∈ K,
      dist y q = r → dist y w = r →
      dist q p = dist y p - r → dist w z = dist y z - r →
      θ ≤ comparisonAngle r r (dist q w))
    (hθ : θ' < θ) :
    ∀ᶠ i in atTop, θ' < comparisonAngle r r (c i) := by
  by_contra h
  have hbad : ∃ᶠ i in atTop, comparisonAngle r r (c i) ≤ θ' := by
    simpa only [not_eventually, not_lt] using h
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hpair : ∀ᶠ i in atTop, (u (ψ i), v (ψ i)) ∈ K ×ˢ K :=
    hψ.tendsto_atTop.eventually hmem
  obtain ⟨qw, hqw, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq' hpair.frequently
  let χ := ψ ∘ φ
  have hχ : Tendsto χ atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hu : Tendsto (u ∘ χ) atTop (𝓝 qw.1) :=
    (continuous_fst.tendsto qw).comp hlim
  have hv : Tendsto (v ∘ χ) atTop (𝓝 qw.2) :=
    (continuous_snd.tendsto qw).comp hlim
  have hyq : dist y qw.1 = r :=
    tendsto_nhds_unique (tendsto_const_nhds.dist hu) (hyu.comp hχ)
  have hyw : dist y qw.2 = r :=
    tendsto_nhds_unique (tendsto_const_nhds.dist hv) (hyv.comp hχ)
  have hqp : dist qw.1 p = dist y p - r :=
    tendsto_nhds_unique (hu.dist tendsto_const_nhds) (hup.comp hχ)
  have hwz : dist qw.2 z = dist y z - r :=
    tendsto_nhds_unique (hv.dist tendsto_const_nhds) (hvz.comp hχ)
  have hcχ : Tendsto (c ∘ χ) atTop (𝓝 (dist qw.1 qw.2)) := by
    have hh := (hc.comp hχ).add (hu.dist hv)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hh
  have hangle := tendsto_comparisonAngle tendsto_const_nhds tendsto_const_nhds hcχ hr hr
  have hle : comparisonAngle r r (dist qw.1 qw.2) ≤ θ' := by
    apply le_of_tendsto hangle
    exact Eventually.of_forall fun i => hψbad (φ i)
  exact (not_lt_of_ge ((hcompare qw.1 hqw.1 qw.2 hqw.2 hyq hyw hqp hwz).trans hle)) hθ

end DifferentialGeometry.Geometry.Comparison.Toponogov
