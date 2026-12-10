module

public import DifferentialGeometry.Geometry.Boundary.LocalFlow
public import DifferentialGeometry.Topology.Manifold.UniformBoundaryFlow

public section

noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Boundary.Manifold
open DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {I : ModelWithCorners ℝ E H} [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]
  [IsManifold I ∞ M]

theorem exists_inward_uniformFlow
    {v : (x : M) → TangentSpace I x} {K : Set M} (hK : IsCompact K)
    (hboundary : K ⊆ I.boundary M)
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hinward : ∀ (x : BoundaryManifold I M), x.1 ∈ K →
      ∃ (w : TangentSpace hI.boundaryI x) (c : ℝ), 0 < c ∧
        v x.1 = DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x w + c • DifferentialGeometry.Geometry.Boundary.Normal.inwardCoord x) :
    ∃ ε > 0, ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      ∃ Φ : M × ℝ → M,
        (∀ y ∈ U, Φ (y, 0) = y) ∧
        ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ (U ×ˢ Ico 0 ε) ∧
        (∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ Φ (y, t)) v (Ico 0 ε)) ∧
        ∀ y ∈ U, ∀ t ∈ Ioo 0 ε, I.IsInteriorPoint (Φ (y, t)) := by
  apply exists_uniform_localFlow_of_compact hK (hv.of_le (by simp))
  intro x hx
  exact exists_inward_localFlow hv ⟨x, hboundary hx⟩ (hinward ⟨x, hboundary hx⟩ hx)


theorem exists_uniform_inward_boundary_flow
    {v : (x : M) → TangentSpace I x}
    (hK : IsCompact (I.boundary M))
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hinward : ∀ (x : BoundaryManifold I M),
      ∃ (w : TangentSpace hI.boundaryI x) (c : ℝ), 0 < c ∧
        v x.1 = DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x w + c • DifferentialGeometry.Geometry.Boundary.Normal.inwardCoord x) :
    ∃ U : TopologicalSpace.Opens M, I.boundary M ⊆ U ∧ ∃ ε > 0, ∃ Φ : M × ℝ → M,
      ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ ((U : Set M) ×ˢ Icc 0 ε) ∧
      (∀ y ∈ U, Φ (y, 0) = y) ∧
      (∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ Φ (y, t)) v (Icc 0 ε)) ∧
      (∀ y ∈ U, ∀ t ∈ Ioc 0 ε, I.IsInteriorPoint (Φ (y, t))) ∧
      ∀ t ∈ Icc 0 ε, InjOn (fun y ↦ Φ (y, t)) U := by
  obtain ⟨ε₀, hε₀, U, hU, hKU, Φ, hzero, hΦ, hcurve, hi⟩ :=
    exists_inward_uniformFlow (K := I.boundary M) hK (subset_rfl) hv
      (fun x _ ↦ hinward x)
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hεε₀ : ε < ε₀ := half_lt_self hε₀
  have hsub : Icc (0 : ℝ) ε ⊆ Ico 0 ε₀ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hεε₀⟩
  refine ⟨⟨U, hU⟩, hKU, ε, hε, Φ, ?_, hzero, ?_, ?_, ?_⟩
  · exact hΦ.mono (Set.prod_mono Subset.rfl hsub)
  · intro y hy
    exact (hcurve y hy).mono hsub
  · intro y hy t ht
    exact hi y hy t ⟨ht.1, ht.2.trans_lt hεε₀⟩
  · intro t ht y hy z hz heq
    by_cases ht0 : t = 0
    · rw [ht0] at heq
      simpa only [hzero y hy, hzero z hz] using heq
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htI : t ∈ Ioo (0 : ℝ) ε₀ := ⟨htp, ht.2.trans_lt hεε₀⟩
      have heqOn : EqOn (fun u ↦ Φ (y, u)) (fun u ↦ Φ (z, u)) (Ioo 0 ε₀) :=
        isMIntegralCurveOn_Ioo_eqOn htI (hv.of_le (by norm_num))
          ((hcurve y hy).mono Ioo_subset_Ico_self)
          ((hcurve z hz).mono Ioo_subset_Ico_self) heq
      have hy_tend : Tendsto (fun u ↦ Φ (y, u)) (𝓝[Ioo 0 ε₀] (0 : ℝ)) (𝓝 y) := by
        have hcont := (hcurve y hy).continuousWithinAt
          (show (0 : ℝ) ∈ Ico 0 ε₀ from ⟨le_rfl, hε₀⟩)
        have hcont' := hcont.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
        simpa only [hzero y hy] using hcont'
      have hz_tend : Tendsto (fun u ↦ Φ (z, u)) (𝓝[Ioo 0 ε₀] (0 : ℝ)) (𝓝 z) := by
        have hcont := (hcurve z hz).continuousWithinAt
          (show (0 : ℝ) ∈ Ico 0 ε₀ from ⟨le_rfl, hε₀⟩)
        have hcont' := hcont.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
        simpa only [hzero z hz] using hcont'
      have hne : (𝓝[Ioo (0 : ℝ) ε₀] 0).NeBot := left_nhdsWithin_Ioo_neBot hε₀
      have hevent : (fun u ↦ Φ (y, u)) =ᶠ[𝓝[Ioo 0 ε₀] (0 : ℝ)] (fun u ↦ Φ (z, u)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact heqOn hu
      exact tendsto_nhds_unique (hy_tend.congr' hevent) hz_tend

end DifferentialGeometry.Geometry.Boundary
