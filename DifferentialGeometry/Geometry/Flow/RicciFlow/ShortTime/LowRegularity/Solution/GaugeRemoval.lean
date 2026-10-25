import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity.JointChart
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.QuasilinearMetricShortTimeExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.ForwardFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.RicciFlowPdeAtZero
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.BoundaryExtension.SeeleyTimeExtension
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.CenteredInterval
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.MovingMfderivContinuity

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.RicciFlow.Pullback
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem neg_tangent_cmdwa
    (X : ℝ → ∀ x : M, TangentSpace I x)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (-(X q.1 q.2)) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) q₀.2
  have hfib := hXfib.neg
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 q₀.2 :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with q hq
    simpa using (e.linear ℝ hq).map_neg (X q.1 q.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).map_neg (X q₀.1 q₀.2)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem exists_conjugatingDiffeomorphismFamily
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (hT : 0 < T)
    (h_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    ∃ Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M),
      Φ_fam 0 = _root_.Diffeomorph.refl I M ∞ ∧
      (∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
          (Set.Ici (0 : ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x))))) ∧
      (∀ x : M,
        ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ici (0 : ℝ)) 0) ∧
      (∀ (x : M) (v : TangentSpace I x),
        ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) : TangentBundle I M))
          (Set.Ici (0 : ℝ)) 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2)
        (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
  let X_DT : ℝ → ∀ x : M, TangentSpace I x :=
    fun s x => -(deTurckVF (I := I) (g_DT s) g_bg x)
  have hsmoothX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
    fun q hq => neg_tangent_cmdwa
      (fun s x => (deTurckVF (I := I) (g_DT s) g_bg x : TangentSpace I x))
      (h_smooth q hq)
  obtain ⟨Xext, hXext, hXext_eq⟩ :=
    seeley_time_extend (I := I) X_DT T hT hsmoothX
  obtain ⟨Φ, hΦ0, hΦsm, hΦsymm, hΦode⟩ :=
    exists_diffeomorph_flow_on_centered_interval (I := I) Xext hXext 0 T hT
  have hΦ0' : Φ 0 = _root_.Diffeomorph.refl I M ∞ := by
    ext x
    exact hΦ0 x
  have hSet : Set.Ioo (0 - T) (0 + T) = Set.Ioo (-T) T := by ring_nf
  have hOpen : IsOpen (Set.Ioo (0 - T) (0 + T) ×ˢ (Set.univ : Set M)) :=
    isOpen_Ioo.prod isOpen_univ
  have hOpen' : IsOpen (Set.Ioo (-T) T ×ˢ (Set.univ : Set M)) :=
    isOpen_Ioo.prod isOpen_univ
  have hΦsm' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Φ q.1 q.2) (Set.Ioo (-T) T ×ˢ (Set.univ : Set M)) := by
    rw [← hSet]
    exact hΦsm
  refine ⟨Φ, hΦ0', ?_, ?_, ?_, ?_⟩
  · intro x t ht
    have ht' : t ∈ Set.Ioo (0 - T) (0 + T) := by
      constructor <;> linarith [ht.1, ht.2]
    have h := hΦode t ht' x
    have hXeq : Xext t (Φ t x) = X_DT t (Φ t x) :=
      hXext_eq t ⟨ht.1.le, ht.2.le⟩ (Φ t x)
    rw [hXeq] at h
    exact h.hasMFDerivWithinAt
  · intro x
    have hmem : (0, x) ∈ Set.Ioo (0 - T) (0 + T) ×ˢ (Set.univ : Set M) := by
      refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩ <;> linarith
    have hcont : ContinuousAt (fun q : ℝ × M => Φ q.1 q.2) (0, x) :=
      (hΦsm.contMDiffAt (hOpen.mem_nhds hmem)).continuousAt
    have hpath : ContinuousAt (fun s : ℝ => (s, x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact (ContinuousAt.comp (f := fun s : ℝ => (s, x)) hcont hpath).continuousWithinAt
  · intro x v
    let Φg : M → ℝ → M := fun y s => Φ s y
    have hΦg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => Φg q.2 q.1) (Set.Ioo (-T) T ×ˢ (Set.univ : Set M)) := by
      simpa only [Φg] using hΦsm'
    exact (slice_mfderiv_continuousAt_of_jointFlow (I := I) Φg isOpen_Ioo
      ⟨by linarith, hT⟩ hΦg x v).continuousWithinAt
  · have hIco : Set.Ico (0 : ℝ) T ⊆ Set.Ioo (-T) T := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hΦsm'.mono (Set.prod_mono hIco (subset_refl _))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricci_gauge_of_dt
    (g₀ g_bg : SmoothRiemannianMetric I M) {T : ℝ}
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hDT : Analysis.Parabolic.QuasiLinear.IsQuasilinearMetricParabolicSolution (I := I)
      (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT)
    (hJ : JointChartGramSmooth (I := I) T g_DT) :
    ∃ Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M),
      Φ_fam 0 = _root_.Diffeomorph.refl I M ∞ ∧
      (∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
          (Set.Ici (0 : ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x))))) ∧
      ∃ g_RF : ℝ → SmoothRiemannianMetric I M,
        (∀ s : ℝ, g_RF s = Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) ∧
        g_RF 0 = g₀ ∧
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
            (fun p : ℝ × M =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_RF p.1) x₀ p.2 i j)
            (Set.Ico (0 : ℝ) T ×ˢ
              (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContinuousOn
            (fun p : ℝ × M =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_RF p.1) x₀ p.2 i j)
            (Set.Ico (0 : ℝ) T ×ˢ
              (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
          HasDerivWithinAt (fun s : ℝ => (g_RF s).inner x v w)
            ((-2 : ℝ) * ricciTensor (I := I) (g_RF t) x v w)
            (Set.Ici 0) t := by
  obtain ⟨hT, hinit, hderiv⟩ := hDT
  obtain ⟨hreg, hsmooth, hgram, -, hgramE, hC2⟩ :=
    deTurckRicci_chartRegularity_of_jointChartGramSmooth
      (I := I) g_bg T g_DT hJ
  obtain ⟨Φ_fam, hΦ0, hΦode, hΦorbit0, hΦmfderiv0, hΦjoint⟩ :=
    exists_conjugatingDiffeomorphismFamily (I := I) g_DT g_bg T hT hsmooth
  obtain ⟨hΦorbit, hΦtotal⟩ :=
    conjugating_flow_orbit_pushforward_continuousOn
      (I := I) g_DT g_bg T Φ_fam hΦode hreg hΦorbit0 hΦmfderiv0
  have hgramRF :=
    conjugating_flow_pullback_jointGram_onesided
      (I := I) g_DT T Φ_fam hΦjoint hJ
  have hinterior :=
    conjugating_flow_pullback_metric_hasDerivWithinAt
      (I := I) g_DT g_bg T Φ_fam hderiv hΦode hreg hgram
  refine ⟨Φ_fam, hΦ0, hΦode,
    fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s), fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · change Diffeomorph.pullbackMetric (g_DT 0) (Φ_fam 0) = g₀
    rw [hΦ0, Diffeomorph.pullbackMetric_refl, hinit]
  · exact hgramRF
  · intro x₀ i j
    exact (hgramRF x₀ i j).continuousOn
  · intro t ht x v w
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · subst t
      have hcont :=
        gfam_inner_continuous_on
          (I := I) g_DT T Φ_fam x v w hgramE hΦorbit hΦtotal
      have hric : ContinuousOn
          (fun s : ℝ => ricciTensor (I := I)
            (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
          (Set.Ico 0 T) :=
        ricci_gfam_continuous_on
          (I := I) g_DT T Φ_fam x v w hC2 hΦorbit hΦtotal
      have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
      have hricIoo : ContinuousWithinAt
          (fun s : ℝ => ricciTensor (I := I)
            (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
          (Set.Ioo 0 T) 0 :=
        (hric.continuousWithinAt h0mem).mono Set.Ioo_subset_Ico_self
      have hricIoi : ContinuousWithinAt
          (fun s : ℝ => ricciTensor (I := I)
            (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
          (Set.Ioi 0) 0 :=
        hricIoo.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hT)
      exact ricci_flow_pde_at_zero
        (I := I) (fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s))
        hT x v w hcont (hricIoi.const_mul (-2 : ℝ))
        (fun s hs => hinterior s hs x v w)
    · exact hinterior t ⟨hpos, ht.2⟩ x v w

end DifferentialGeometry.RicciFlow
