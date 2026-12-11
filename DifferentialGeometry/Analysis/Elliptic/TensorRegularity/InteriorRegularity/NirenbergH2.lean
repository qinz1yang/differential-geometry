module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionHeadline
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity.SmoothWeakSolutionH2

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem tensor_h2_local_chartComp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    {Ω'' : Set EuclN} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∀ i k : Fin (Module.finrank ℝ E), ∃ g_ik : EuclN → ℝ,
      MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k g_ik
        (fun y : EuclN =>
          (fderiv ℝ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
            (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set EuclN, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧
        closure Ω' ⊆ (Set.univ : Set EuclN) ∧
        IsCompact (closure Ω') ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EuclN) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin (Module.finrank ℝ E),
                    ((fderiv ℝ
                      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) x)
                        (EuclideanSpace.single j 1)) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀ x) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (WeakSolution.tensorComponentWeakRHS (I := I) (M := M)
                    g r s T F α P₀ x) ^ 2
                ∂(volume : Measure EuclN)) := by
  classical
  have h_weak :
      (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponent_isSmoothWeakSolution (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hRHS_cd : ContDiff ℝ ∞
      (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  have hRHS_cs : HasCompactSupport
      (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponentWeakRHS_hasCompactSupport (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hf_l2_local : ∀ {Ω' : Set EuclN}, IsCompact (closure Ω') →
      MemLp (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        2 ((volume : Measure EuclN).restrict Ω') := by
    intro Ω' _
    exact hRHS_cd.continuous.memLp_of_hasCompactSupport
      (μ := (volume : Measure EuclN).restrict Ω') (p := 2) hRHS_cs
  have h_room :
      Metric.cthickening 2 (closure Ω'') ⊆ (Set.univ : Set EuclN) :=
    fun y _ => Set.mem_univ y
  obtain ⟨C, hC_nn, h_eng⟩ := local_smooth_solution
    (d := Module.finrank ℝ E)
    (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
    hΩ'' hΩ''_compact_closure h_room
  intro i k
  obtain ⟨g_ik, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, hbound⟩ := h_eng h_weak hf_l2_local i k
  exact ⟨g_ik, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, C, hC_nn, hbound⟩

theorem tensor_h2_local_chartComp_all
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : ∀ P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    {Ω'' : Set EuclN} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∀ (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (i k : Fin (Module.finrank ℝ E)),
      ∃ g_ik : EuclN → ℝ,
      MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k g_ik
        (fun y : EuclN =>
          (fderiv ℝ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
            (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set EuclN, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧
        closure Ω' ⊆ (Set.univ : Set EuclN) ∧
        IsCompact (closure Ω') ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EuclN) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin (Module.finrank ℝ E),
                    ((fderiv ℝ
                      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) x)
                        (EuclideanSpace.single j 1)) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀ x) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (WeakSolution.tensorComponentWeakRHS (I := I) (M := M)
                    g r s T F α P₀ x) ^ 2
                ∂(volume : Measure EuclN)) :=
  fun P₀ => tensor_h2_local_chartComp (I := I) (M := M)
    g r s T F α hK hK_target P₀ hT_support hF_support (hT_K P₀) hweak hΩ'' hΩ''_compact_closure




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity
