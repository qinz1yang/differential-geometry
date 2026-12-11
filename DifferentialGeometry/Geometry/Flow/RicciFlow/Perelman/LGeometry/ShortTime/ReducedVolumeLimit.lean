module

public import Mathlib.Data.Finset.Lattice.Fold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.SourceGaussian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.LowerSemicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.InjectivityExhaustion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedJacobianLimit
public import DifferentialGeometry.Topology.Compactness.UniformShortTime

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Integration.Measure.Chart

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem continuousOn_lReducedJacobian_mul_lSourceDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (tau : Real) (htau : 0 < tau) :
    ContinuousOn
      (fun Z : E ↦ lReducedJacobian S D T x Z tau * lSourceDensity S T x)
      (lInjDomain S D T x tau) := by
  let U : Set E := lInjDomain S D T x tau
  let Ψ := lExpPartial S hS T x tau htau
  have hsource : Ψ.source = U :=
    lExpPartial_source S hS T x tau htau
  have hden : ContinuousOn (fun Z : E ↦ lExpDensity S D T x Z tau) U := by
    have hpd : ContinuousOn
        (Analysis.Integration.Measure.Parametric.paramDensity (S.metric (T - tau)) Ψ) U := by
      simpa only [hsource] using
        (Analysis.Integration.Measure.Parametric.paramDensity_contOn (I := I) (S.metric (T - tau)) Ψ)
    apply hpd.congr
    intro Z hZ
    exact (lExpPartial_density S hS T x tau htau hZ).symm
  have hred : ContinuousOn
      (fun Z : E ↦ redDensity S T x (lExp S D T x Z tau) tau) U := by
    have hΨ : ContinuousOn (Ψ : E → M) U := by
      simpa only [← hsource] using Ψ.contMDiffOn_toFun.continuousOn
    have hl : ContinuousOn
        (fun Z : E ↦ redLength S T x (Ψ Z) tau) U := by
      intro Z hZ
      have hZ' : Z ∈ lInjDomain (E := E) (I := I) S D T x tau := hZ
      obtain ⟨V, hVopen, hΨV, hsmooth⟩ :=
        redLength_smooth S hS T x htau hZ'
      have hΨeq : Ψ Z = lExp S D T x Z tau :=
        lExpPartial_apply S hS T x tau htau hZ'
      rw [← hΨeq] at hΨV
      exact (hsmooth.continuousOn.continuousAt
        (hVopen.mem_nhds hΨV)).comp_continuousWithinAt
        (hΨ Z hZ)
    have hcore : ContinuousOn
        (fun Z : E ↦
          -redLength S T x (Ψ Z) tau -
            ((Module.finrank Real E : Real) / 2) * Real.log tau -
            ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi)) U :=
      (hl.neg.sub continuousOn_const).sub continuousOn_const
    have hexp : ContinuousOn
        (fun Z : E ↦ redDensity S T x (Ψ Z) tau) U := by
      change ContinuousOn
        (Real.exp ∘ fun Z : E ↦
          -redLength S T x (Ψ Z) tau -
            ((Module.finrank Real E : Real) / 2) * Real.log tau -
            ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi)) U
      exact Real.continuous_exp.comp_continuousOn hcore
    apply hexp.congr
    intro Z hZ
    dsimp only [Ψ]
    rw [lExpPartial_apply S hS T x tau htau hZ]
  exact (hden.mul hred).congr fun Z hZ ↦
    lReducedJacobian_mul_source S hS T x htau hZ

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem redVolume_le_one
    [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (tau : Real) (htau : 0 < tau)
    (hslab : Set.Icc (T - tau) T ⊆ D.regular) :
    redVolume S T x tau ≤ 1 := by
  rw [redVolume_lint S hS T x tau htau hslab]
  calc
    (∫⁻ Z in lInjDomain S D T x tau,
        ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z in lInjDomain S D T x tau,
          ENNReal.ofReal (lSourceGaussian S T x Z)
          ∂modelHaar (E := E) := by
      refine MeasureTheory.setLIntegral_mono'
        (lInj_isOpen S hS T x tau).measurableSet ?_
      intro Z hZ
      apply ENNReal.ofReal_le_ofReal
      rw [lSourceGaussian_eq_metric_norm]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right
          (lReducedJacobian_le_gaussian S hS T x htau hZ)
          (lSourceDensity_pos S T x).le
    _ ≤ ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
          ∂modelHaar (E := E) := by
      simpa using MeasureTheory.lintegral_mono_set
        (Set.subset_univ (lInjDomain S D T x tau))
    _ = 1 := lSourceGaussian_mass S T x

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem tendsto_redVolume_at_zero
    [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (hT : T ∈ D.regular) :
    Tendsto (fun tau : Real ↦ redVolume S T x tau)
      (𝓝[>] (0 : Real)) (𝓝 (1 : ENNReal)) := by
  classical
  let F : Real → E → ENNReal := fun tau Z ↦
    (lInjDomain S D T x tau).indicator
      (fun W ↦ ENNReal.ofReal
        (lReducedJacobian S D T x W tau * lSourceDensity S T x)) Z
  let G : E → ENNReal := fun Z ↦ ENNReal.ofReal (lSourceGaussian S T x Z)
  obtain ⟨a, b, hTab, hreg⟩ := D.exists_Icc_regular hT
  have hsmall : ∀ᶠ tau in 𝓝[>] (0 : Real), tau < T - a := by
    have hTa : 0 < T - a := sub_pos.mpr hTab.1
    exact (tendsto_order.1
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2 (T - a) hTa
  have hslab : ∀ᶠ tau in 𝓝[>] (0 : Real),
      Set.Icc (T - tau) T ⊆ D.regular := by
    filter_upwards [hsmall] with tau htau
    exact (Set.Icc_subset_Icc (by linarith) hTab.2.le).trans hreg
  have hmeas : ∀ᶠ tau in 𝓝[>] (0 : Real), Measurable (F tau) := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    have hU := (lInj_isOpen S hS T x tau).measurableSet
    have hcont := continuousOn_lReducedJacobian_mul_lSourceDensity S hS T x tau htau
    change Measurable ((lInjDomain S D T x tau).piecewise
      (ENNReal.ofReal ∘ fun Z ↦ lReducedJacobian S D T x Z tau * lSourceDensity S T x) 0)
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn hcont)
      continuous_zero.continuousOn hU
  have hbound : ∀ᶠ tau in 𝓝[>] (0 : Real),
      ∀ᵐ Z ∂modelHaar (E := E), F tau Z ≤ G Z := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    apply MeasureTheory.ae_of_all
    intro Z
    by_cases hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau
    · simp only [F, G, Set.indicator_of_mem hZ]
      apply ENNReal.ofReal_le_ofReal
      rw [lSourceGaussian_eq_metric_norm]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right
          (lReducedJacobian_le_gaussian S hS T x htau hZ)
          (lSourceDensity_pos S T x).le
    · simp only [F, Set.indicator_of_notMem hZ, zero_le]
  have hfin : ∫⁻ Z : E, G Z ∂modelHaar (E := E) ≠ (⊤ : ENNReal) := by
    rw [show (∫⁻ Z : E, G Z ∂modelHaar (E := E)) = 1 by
      simpa only [G] using lSourceGaussian_mass S T x]
    simp
  have hlim : ∀ᵐ Z ∂modelHaar (E := E),
      Tendsto (fun tau : Real ↦ F tau Z)
        (𝓝[>] (0 : Real)) (𝓝 (G Z)) := by
    apply MeasureTheory.ae_of_all
    intro Z
    have hZev := eventually_mem_lInjDomain S hS T x Z hT
    obtain ⟨rho, hZrho⟩ := hZev.exists
    have hraw := (tendsto_lReducedJacobian_at_zero S hS T x Z hZrho).mul_const
      (lSourceDensity S T x)
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hraw
    have hFeq : (fun tau : Real ↦ F tau Z) =ᶠ[𝓝[>] (0 : Real)]
        (fun tau ↦ ENNReal.ofReal
          (lReducedJacobian S D T x Z tau * lSourceDensity S T x)) := by
      filter_upwards [hZev] with tau hZ
      change (lInjDomain S D T x tau).indicator
          (fun W ↦ ENNReal.ofReal
            (lReducedJacobian S D T x W tau * lSourceDensity S T x)) Z = _
      exact Set.indicator_of_mem hZ _
    simpa only [G, lSourceGaussian_eq_metric_norm, Function.comp_apply, mul_assoc,
      mul_comm, mul_left_comm] using
      hof.congr' hFeq.symm
  have hDCT : Tendsto (fun tau : Real ↦
      ∫⁻ Z : E, F tau Z ∂modelHaar (E := E))
      (𝓝[>] (0 : Real))
      (𝓝 (∫⁻ Z : E, G Z ∂modelHaar (E := E))) :=
    MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence
      G hmeas hbound hfin hlim
  have hmass : (∫⁻ Z : E, G Z ∂modelHaar (E := E)) = 1 :=
    by simpa only [G] using lSourceGaussian_mass S T x
  rw [hmass] at hDCT
  apply hDCT.congr'
  filter_upwards [self_mem_nhdsWithin, hslab] with tau htau hslab_tau
  rw [redVolume_lint S hS T x tau htau hslab_tau]
  exact MeasureTheory.lintegral_indicator
    (lInj_isOpen S hS T x tau).measurableSet _

end DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff ENNReal _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Integration.Measure.Chart

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_uniform_redVolume_gt_half
    [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (a b rho : Real) (hrho : 0 < rho)
    (hreg : ∀ T ∈ Icc a b, Icc (T - rho) T ⊆ D.regular) :
    ∃ tau₀ : Real, 0 < tau₀ ∧ tau₀ < rho ∧
      ∀ T ∈ Icc a b, ∀ x : M, ∀ tau : Real,
        0 < tau → tau ≤ tau₀ →
          (1 / 2 : ENNReal) < redVolume S T x tau := by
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
end
