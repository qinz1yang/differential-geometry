module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import all DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def fHLeibnizResidualCLM
    (g : SmoothRiemannianMetric I M) (α : M) :
    H1Compl (I := I) (M := M) g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  -((2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)) -
    (SmoothScalar.smoothMulLp (I := I) (M := M) g
      (laplacianOfChartPOU (I := I) (M := M) g α)).comp
      (H1ComplToLp (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma fHLeibnizResidualCLM_apply
    (g : SmoothRiemannianMetric I M) (α : M) (u_h : H1Compl g) :
    fHLeibnizResidualCLM (I := I) (M := M) g α u_h =
      -((2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
        SmoothScalar.smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  unfold fHLeibnizResidualCLM
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem fHLeibnizResidualCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    fHLeibnizResidualCLM (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v) =
      -((2 : ℝ) • GradInner.CLM.gradInnerSmooth (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) v) -
        SmoothScalar.smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (smoothToLp (I := I) (M := M) g v) := by
  rw [fHLeibnizResidualCLM_apply]
  rw [H1ComplToLp_smoothToH1Compl]
  rw [GradInner.CLM.gradInnerCLM_smoothToH1Compl]

noncomputable def chartAtlasPOUMulH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    H1Compl (I := I) (M := M) g :=
  Operator.resolvent (I := I) (M := M) g
    (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h)

omit [NeZero (Module.finrank ℝ E)] in
private lemma leibnizCompensatedSource_eq_smoothFactor
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h =
      leibnizCompensatedSourceOfSmoothFactor
        (I := I) (M := M) g (chartAtlasPOU I M α) u_h hu_h := by
  unfold leibnizCompensatedSource leibnizCompensatedSourceOfSmoothFactor
    leibnizCompensatedSourceResidualCLMOfSmoothFactor smoothLaplacianBundle
    laplacianOfChartPOU
  simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply]
  abel

omit [NeZero (Module.finrank ℝ E)] in
private lemma phiMulUH_eq_smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    chartAtlasPOUMulH1Compl (I := I) (M := M) g α hu_h =
      smoothMulH1Compl (I := I) (M := M) g (chartAtlasPOU I M α) u_h := by
  unfold chartAtlasPOUMulH1Compl
  rw [leibnizCompensatedSource_eq_smoothFactor (I := I) (M := M) g α hu_h]
  exact (smoothMulH1Compl_eq_resolvent_leibnizCompensatedSourceOfSmoothFactor
    (I := I) (M := M) g (chartAtlasPOU I M α) hu_h).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem phiMulU_h_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    chartAtlasPOUMulH1Compl (I := I) (M := M) g α hu_h ∈
      Operator.laplacianDomain (I := I) (M := M) g := by
  rw [phiMulUH_eq_smoothMulH1Compl (I := I) (M := M) g α hu_h]
  exact smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g (chartAtlasPOU I M α) hu_h

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomain_preimage_phiMulU_h
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨chartAtlasPOUMulH1Compl (I := I) (M := M) g α hu_h,
          phiMulU_h_mem_laplacianDomain (I := I) (M := M) g α hu_h⟩ =
      leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h := by
  have h_sub : (⟨chartAtlasPOUMulH1Compl (I := I) (M := M) g α hu_h,
        phiMulU_h_mem_laplacianDomain (I := I) (M := M) g α hu_h⟩ :
      Operator.laplacianDomain (I := I) (M := M) g) =
      ⟨smoothMulH1Compl (I := I) (M := M) g (chartAtlasPOU I M α) u_h,
        smoothMulH1Compl_mem_laplacianDomain
          (I := I) (M := M) g (chartAtlasPOU I M α) hu_h⟩ :=
    Subtype.ext (phiMulUH_eq_smoothMulH1Compl (I := I) (M := M) g α hu_h)
  rw [h_sub]
  rw [laplacianDomain_preimage_smoothMulH1Compl
    (I := I) (M := M) g (chartAtlasPOU I M α) hu_h]
  exact (leibnizCompensatedSource_eq_smoothFactor
    (I := I) (M := M) g α hu_h).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem phiMulU_h_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    chartAtlasPOUMulH1Compl (I := I) (M := M) g α
        (Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      smoothToH1Compl (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α v) := by
  unfold chartAtlasPOUMulH1Compl
  have h_lp_eq :
      leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      smoothToLp (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical := by
    apply MeasureTheory.Lp.ext
    have h_aeEq := pouScalar_oneSubLap_aeEq_fHLeibniz_smooth (I := I) (M := M) g α v
    have h_smoothToLp_coeFn :
        ((smoothToLp (I := I) (M := M) g
            (pouScalar (I := I) (M := M) α v).oneSubLapClassical :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun :=
      MemLp.coeFn_toLp
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical.memLp_two
    exact h_aeEq.symm.trans h_smoothToLp_coeFn.symm
  rw [h_lp_eq]
  exact (Operator.smoothToH1Compl_eq_resolvent_oneSubLap
    (I := I) (M := M) (pouScalar (I := I) (M := M) α v)).symm




end DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

end
