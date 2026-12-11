module

public import DifferentialGeometry.Geometry.Metric.Family.ChartRegularity
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.FlowRealisation.LocalChart
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic

public section

open DifferentialGeometry.Geometry.Metric.Family

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators

open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deturck_vf_chartFrame_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ)
    (h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) ∧
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          fderiv ℝ (fun w : E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k w) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  have h_gram_E := fun α i j =>
    chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T (h_gram0 α) i j
  have h_partial_E := fun α l i j =>
    partialDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T l i j
      (hC2 α i j 1 (by norm_num))
  have h_partial2_E := fun α m l i j =>
    partialDeriv2_chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T m l i j
      (hC2 α i j 2 (by norm_num))
  refine ⟨fun α k => ?_, fun α k => ?_⟩
  · exact chartDeTurckVFComp_joint_continuousOn_E (I := I) g_DT g_bg α T
      (h_gram_E α) (fun l i j => h_partial_E α l i j) k
  · exact fderiv_chartDeTurckVFComp_joint_continuousOn (I := I) g_DT g_bg α T
      (h_gram_E α) (fun l i j => h_partial_E α l i j)
      (fun m l i j => h_partial2_E α m l i j) k

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_vf_joint_smoothness
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gDT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  by_cases hne : Nonempty M
  · let α : M := Classical.choice hne
    exact (DifferentialGeometry.Geometry.Metric.Family.contMDiffOn_chartChristoffel_and_inverseGram
      (I := I) g_DT g_bg α T h_gDT).2.2
  · have hempty : IsEmpty M := not_nonempty_iff.mp hne
    intro q _
    exact (hempty.false q.2).elim

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deturck_vf_continuous_up_to_zero
    (g₀ : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ (α : M) (l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ (α : M) (m l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_frame : ∀ (α : M) (p : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun x : M =>
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x : E))
        (chartLeviCivitaGoodSet (I := I) α)) :
    (ContinuousOn (fun q : ℝ × M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT q.1) g₀ q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    ∧ (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun q : ℝ × E =>
          fderiv ℝ (fun y : E =>
            DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2)
          (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  refine ⟨?_, ?_⟩
  · intro q₀ hq₀
    set α : M := q₀.2 with hα
    have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
      chartLeviCivitaGoodSet_isOpen (I := I) α
    have hα_mem : α ∈ chartLeviCivitaGoodSet (I := I) α :=
      self_mem_chartLeviCivitaGoodSet (I := I) α
    set G : ℝ × M → E := fun q : ℝ × M =>
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT q.1) g₀ q.2 : TangentSpace I q.2) with hG
    set F : ℝ × M → E := fun q : ℝ × M =>
      ∑ p : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α p (extChartAt I α q.2) •
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p q.2 : E) with hF
    have hscalar := fun p =>
      chartDeTurckVFComp_joint_continuousOn_M
        (I := I) g_DT g₀ α T (h_gram0 α) (h_partial α) p
    have hframe_joint : ∀ p : Fin (Module.finrank ℝ E),
        ContinuousOn
          (fun q : ℝ × M =>
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p q.2 : E))
          (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro p
      exact (h_frame α p).comp continuousOn_snd (fun q hq => hq.2)
    have hsum : ContinuousOn F
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      rw [hF]
      refine continuousOn_finsetSum _ (fun p _ => ?_)
      exact (hscalar p).smul (hframe_joint p)
    have heqOn : Set.EqOn G F
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro q hq
      exact deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) (g_DT q.1) g₀ α hq.2
    have hraw : ContinuousOn G
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) :=
      hsum.congr heqOn
    have hmemq₀ : q₀ ∈ Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    have hnhds : Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
        ∈ nhdsWithin q₀ (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
      have hopen_in_dom : (Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α)
          ∈ nhdsWithin q₀ (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
        refine nhdsWithin_le_nhds ?_
        exact (isOpen_univ.prod hgood_open).mem_nhds ⟨Set.mem_univ _, hα ▸ hα_mem⟩
      refine Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin hopen_in_dom) ?_
      intro x hx
      exact ⟨hx.1.1, hx.2.2⟩
    exact (hraw.continuousWithinAt hmemq₀).mono_of_mem_nhdsWithin hnhds
  · intro α k
    exact fderiv_chartDeTurckVFComp_joint_continuousOn
      (I := I) g_DT g₀ α T (h_gram0 α) (h_partial α) (h_partial2 α) k

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_solution_joint_smooth
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT q.1) (g_DT 0) q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) :=
  deturck_vf_joint_smoothness (I := I) (g_DT 0) g_DT T h_smooth

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField



open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Metric.DeTurck


variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem flat_christoffel_correction_equation
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (T' P' : ℝ → ∀ x : M, TangentSpace I x → (E →L[ℝ] E))
    (hjet : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x v)))
    (hα : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      (Φ_fam t x) ∈ chartLeviCivitaGoodSet (I := I) (Φ_fam t x))
    (hRdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      DifferentiableAt ℝ
        (chartRawRepr (I := I) (Φ_fam t x)
          ((deTurckVF (I := I) (g_DT t) g_bg :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
            ∀ y : M, TangentSpace I y))
        (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      DifferentiableAt ℝ
        (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
        (extChartAt I (Φ_fam t x) (Φ_fam t x))) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v) := by
  intro t ht x v
  have hbridge :=
    leviCivita_basepoint_eq_rawFderiv_add_corrections (I := I) (g_DT t) (Φ_fam t x)
      ((deTurckVF (I := I) (g_DT t) g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : ∀ y : M, TangentSpace I y)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (hα t ht x)
      ((deTurckVF (I := I) (g_DT t) g_bg).mdifferentiableAt)
      (hRdiff t ht x) (hCdiff t ht x)
  have hcenterSymm (w : E) :
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (Φ_fam t x)).symm w = w := by
    apply (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (Φ_fam t x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hmodel : tangentSpaceModelContinuousLinearEquiv (I := I) (Φ_fam t x)
        (show TangentSpace I (Φ_fam t x) from w) = w := rfl
    exact hmodel.symm.trans
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply (I := I) (Φ_fam t x)
        (show TangentSpace I (Φ_fam t x) from w)).symm
  have hbridge' := hbridge
  simp only [hcenterSymm, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_apply] at hbridge'
  rw [hjet t ht x v, negCovariantSlotValue, hbridge']
  abel

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField
