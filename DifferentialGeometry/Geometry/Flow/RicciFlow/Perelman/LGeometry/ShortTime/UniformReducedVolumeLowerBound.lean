module

public import Mathlib.Data.Finset.Lattice.Fold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.LowerSemicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedVolumeLimit
public import DifferentialGeometry.Topology.Compactness.UniformShortTime

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff ENNReal _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

theorem exists_uniform_redVolume_gt_half
    [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (a b rho : Real) (hab : a ≤ b) (hrho : 0 < rho)
    (hreg : ∀ T ∈ Icc a b, Icc (T - rho) T ⊆ D.regular) :
    ∃ tau₀ : Real, 0 < tau₀ ∧ tau₀ < rho ∧
      ∀ T ∈ Icc a b, ∀ x : M, ∀ tau : Real,
        0 < tau → tau ≤ tau₀ →
          (1 / 2 : ENNReal) < redVolume S T x tau := by
  have _ : a ≤ b := hab
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by
    simpa only [one_div] using ENNReal.one_half_lt_one
  have hlsc : ∀ τ, 0 < τ → τ < rho → ∀ p ∈ Icc a b ×ˢ (univ : Set M),
      LowerSemicontinuousAt (fun y : ℝ × M => redVolume S y.1 y.2 τ) p := by
    intro τ hτpos hτrho p hp
    exact redVolume_lsc (I := I) S hS p.1 p.2 τ hτpos
      (fun r hr => hreg p.1 hp.1 ⟨(sub_le_sub_left hτrho.le p.1).trans hr.1, hr.2⟩)
  have htend : ∀ p ∈ Icc a b ×ˢ (univ : Set M),
      Tendsto (fun τ => redVolume S p.1 p.2 τ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro p hp
    exact tendsto_redVolume_at_zero (I := I) S hS p.1 p.2
      (hreg p.1 hp.1 ⟨by linarith [hrho], le_rfl⟩)
  have hanti : ∀ p ∈ Icc a b ×ˢ (univ : Set M),
      AntitoneOn (fun τ => redVolume S p.1 p.2 τ) (Set.Ioo 0 rho) := by
    intro p hp τ hτ τ' hτ' hle
    have hslab : Icc (p.1 - τ') p.1 ⊆ D.regular := by
      intro r hr
      exact hreg p.1 hp.1 ⟨(sub_le_sub_left hτ'.2.le p.1).trans hr.1, hr.2⟩
    exact redVolume_anti (I := I) S hS p.1 p.2 hτ.1 hle hslab
  obtain ⟨τ₀, hτ₀pos, hτ₀rho, hτ₀⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_uniform_lower_bound_of_compact_of_tendsto_of_antitone
      (K := Icc a b ×ˢ (univ : Set M)) (hK := isCompact_Icc.prod isCompact_univ)
      (f := fun p : ℝ × M => fun τ => redVolume S p.1 p.2 τ)
      (τ₁ := rho) hrho hlsc htend hanti (c := (1 / 2 : ℝ≥0∞)) hhalf
  refine ⟨τ₀, hτ₀pos, hτ₀rho, ?_⟩
  intro T hT x tau htau hle
  exact hτ₀ (T, x) ⟨hT, mem_univ x⟩ tau htau hle

end DifferentialGeometry.RicciFlow.Perelman
