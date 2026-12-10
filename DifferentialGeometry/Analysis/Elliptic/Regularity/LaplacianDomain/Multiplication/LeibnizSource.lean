module

public import DifferentialGeometry.Analysis.Elliptic.Operator.VariationalLaplacian
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def laplacianOfChartPOU (g : SmoothRiemannianMetric I M) (α : M) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯),
    Δ_g_contMDiff (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma laplacianOfChartPOU_apply
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) :
    (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x =
      ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x := rfl

noncomputable def leibnizCompensatedSource (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  SmoothScalar.smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
      (H1ComplToLp (I := I) (M := M) g u_h -
        Operator.laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)
    - (2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h
    - SmoothScalar.smoothMulLp (I := I) (M := M) g
        (laplacianOfChartPOU (I := I) (M := M) g α)
        (H1ComplToLp (I := I) (M := M) g u_h)

abbrev fHLeibniz := leibnizCompensatedSource (I := I) (M := M)

omit [NeZero (Module.finrank ℝ E)] in
lemma fHLeibniz_def (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h =
      SmoothScalar.smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (H1ComplToLp (I := I) (M := M) g u_h -
            Operator.laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)
        - (2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h
        - SmoothScalar.smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (H1ComplToLp (I := I) (M := M) g u_h) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem fHLeibniz_smoothToH1Compl (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) :
    leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v)
        (Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      SmoothScalar.smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
        - (2 : ℝ) • GradInner.CLM.gradInnerSmooth (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) v
        - SmoothScalar.smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (smoothToLp (I := I) (M := M) g v) := by
  rw [fHLeibniz_def]
  have h_oneSubLap :
      H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v) -
        Operator.laplacianOp (I := I) (M := M) g
          ⟨smoothToH1Compl (I := I) (M := M) g v,
            Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v⟩ =
      smoothToLp (I := I) (M := M) g v.oneSubLapClassical := by
    rw [H1ComplToLp_smoothToH1Compl, Operator.laplacianOp_smoothToH1Compl]
    abel
  rw [h_oneSubLap]
  rw [GradInner.CLM.gradInnerCLM_smoothToH1Compl]
  rw [H1ComplToLp_smoothToH1Compl]



end DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

end
