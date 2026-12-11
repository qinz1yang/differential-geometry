module

public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Components
public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.JointRicciContinuity
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.MatrixChartIdentification
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.Derivative
public import DifferentialGeometry.Topology.FiberBundle.Trivialization.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointContinuity
public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise

public section

section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartGramOnE_det_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s) :
    ContinuousOn
      (fun t : ℝ => (Matrix.of fun i j => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y).det)
      s := by
  classical
  have hrewrite :
      (fun t : ℝ => (Matrix.of fun i j => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y).det)
        = fun t : ℝ =>
            ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ k : Fin (Module.finrank ℝ E),
                  (Matrix.of fun i j => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) (σ k) k := by
    funext t
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  have h := h_entry (σ k) k
  refine h.congr ?_
  intro t _
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartGramOnE_adjugate_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun t : ℝ =>
        (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y).adjugate i j)
      s := by
  classical
  have hrewrite :
      (fun t : ℝ =>
          (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y).adjugate i j)
        = fun t : ℝ =>
            ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ k : Fin (Module.finrank ℝ E),
                  ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
                    (Pi.single i (1 : ℝ))) (σ k) k := by
    funext t
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq :
        (fun t : ℝ =>
            ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
              (Pi.single i (1 : ℝ))) (σ k) k)
          = fun _ : ℝ =>
              (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k := by
      funext t
      rw [hσk, Matrix.updateRow_self]
    rw [heq]
    exact continuousOn_const
  · have heq :
        (fun t : ℝ =>
            ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
              (Pi.single i (1 : ℝ))) (σ k) k)
          = fun t : ℝ =>
              (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) (σ k) k := by
      funext t
      rw [Matrix.updateRow_ne hσk]
    rw [heq]
    have h := h_entry (σ k) k
    refine h.congr ?_
    intro t _
    rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramOnE_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α i j y) s := by
  classical
  set Gmat : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t => Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y with hGmat_def
  have hGmat_eq : ∀ t, Gmat t = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
      ((extChartAt I α).symm y) := by
    intro t
    ext a b
    rw [hGmat_def]
    simp only [Matrix.of_apply]
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
  have hcongr : ∀ t ∈ s,
      chartInvGramOnE (I := I) (g_DT t) α i j y =
        ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j := by
    intro t _
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT t) α hx
    have hdet_ne : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
        ((extChartAt I α).symm y)).det ≠ 0 := ne_of_gt hpos
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y)).det •
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y)).adjugate) i j =
      ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul]
    rw [hGmat_eq t]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContinuousOn.congr ?_ hcongr
  refine ContinuousOn.mul ?_ ?_
  · have hdet_cont : ContinuousOn (fun t : ℝ => (Gmat t).det) s := by
      have h := chartGramOnE_det_continuous_in_metric_at (I := I) g_DT α y s h_entry
      exact h
    refine hdet_cont.inv₀ ?_
    intro t _
    have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT t) α hx
    have : (Gmat t).det = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT t) α
        ((extChartAt I α).symm y)).det := by
      rw [hGmat_eq t]
    rw [this]
    exact ne_of_gt hpos
  · exact chartGramOnE_adjugate_continuous_in_metric_at (I := I) g_DT α y s h_entry i j

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s)
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (a b k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y) s := by
  classical
  have hrewrite : (fun t : ℝ => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y) =
      fun t : ℝ =>
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y) k l *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l b) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l a) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) := by
    funext t
    rw [DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_def]
  rw [hrewrite]
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · have hcongr : (fun t : ℝ => chartInvGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y) k l)
        = fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α k l y := by
      funext t
      rfl
    rw [hcongr]
    exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s h_entry hx k l
  · refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.add ?_ ?_
      · exact h_partial a l b
      · exact h_partial b l a
    · exact h_partial l a b

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_continuous_in_metric_at
    (g' : SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s)
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun t : ℝ =>
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g' α k y) s := by
  classical
  have hrewrite :
      (fun t : ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g' α k y)
        = fun t : ℝ =>
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (g_DT t) α a b y *
                (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y -
                  DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g' α a b k y) := by
    funext t
    rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s h_entry hx a b
  · refine ContinuousOn.sub ?_ ?_
    · exact chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s h_entry h_partial hx a b k
    · exact continuousOn_const

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deturck_vf_time_family_smoothness
    (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (h_metric_cont : ∀ x : M, ∀ v w : TangentSpace I x,
      ContinuousOn (fun t : ℝ => (g_DT t).inner x v w)
        (Set.Ico (0 : ℝ) T))
    (h_metric_partial_cont :
      ∀ (x : M) (l i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun t : ℝ =>
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x i j) (extChartAt I x x))
          (Set.Ico (0 : ℝ) T)) :
    ∀ x : M,
      ContinuousOn
        (fun t : ℝ =>
          (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        (Set.Ico (0 : ℝ) T) := by
  intro x
  have hrewrite : (fun t : ℝ =>
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      fun t : ℝ =>
        ∑ p : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg x p
              (extChartAt I x x) •
            DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x p := by
    funext t
    exact DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.deTurckVF_apply_eq_chartDeTurckVFComp_sum_self (I := I) (g_DT t) g_bg x
  rw [hrewrite]
  refine continuousOn_finsetSum _ ?_
  intro p _
  refine ContinuousOn.smul ?_ continuousOn_const
  have h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x i j (extChartAt I x x))
        (Set.Ico (0 : ℝ) T) := by
    intro i j
    have hreduce :
        (fun t : ℝ =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x i j (extChartAt I x x))
          = fun t : ℝ =>
              (g_DT t).inner x
                (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)
                (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x j) := by
      funext t
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
      rw [extChartAt_to_inv (I := I) x]
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
      rw [DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self (I := I) x i,
          DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self (I := I) x j]
    rw [hreduce]
    exact h_metric_cont x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x j)
  have h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x i j)
            (extChartAt I x x))
        (Set.Ico (0 : ℝ) T) := h_metric_partial_cont x
  have hx_base : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [extChartAt_to_inv (I := I) x]
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  exact chartDeTurckVFComp_continuous_in_metric_at (I := I) g_bg x
    (extChartAt I x x) (Set.Ico (0 : ℝ) T) g_DT h_entry h_partial hx_base p


end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci
end
end

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci

open _root_.Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.LieDerivative


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

section

open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fderiv_chartGramOnE_diffAt_int
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun z : E => fderiv ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z) y := by
  have hcd : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j)
      (interior (extChartAt I α).target) :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset
  have hcdAt : ContDiffAt ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  have hderiv := hcdAt.fderiv_right (m := ∞) le_rfl
  exact hderiv.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (g : SmoothRiemannianMetric I M) (α : M) (i j m l : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j)) y =
      iteratedFDeriv ℝ 2 (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y
        ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l] := by
  have hl : (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j))
      = fun z : E => fderiv ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) := by
    funext z; rfl
  rw [show DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j)) y
      = fderiv ℝ (fun z : E => fderiv ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m) from by rw [hl]; rfl]
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (fderiv_chartGramOnE_diffAt_int (I := I) g α i j hy)
    (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    (y : E) (s : Set ℝ)
    (h0 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ
    ![]).continuous
  have hcomp := hL.comp_continuousOn h0
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (l i j : Fin (Module.finrank ℝ E)) (y : E) (s : Set ℝ)
    (h1 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  have hcomp := hL.comp_continuousOn h1
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m l i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (h2 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j)) y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  have hcomp := hL.comp_continuousOn h2
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [← partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (I := I) (g_DT t) α i j m l hy]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracket_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) (y : E) (s : Set ℝ)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l j) y +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l i) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y := by
    funext t; rfl
  rw [heq]
  refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α i l j y s (h1 l j)
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α j l i y s (h1 l i)
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l i j y s (h1 i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracketDeriv_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l j)) y +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α l i)) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j)) y := by
    funext t; rfl
  rw [heq]
  refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m i l j hy s (h2 l j)
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m j l i hy s (h2 l i)
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m l i j hy s (h2 i j)

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartInvGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y =
        -∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT t) α k a y *
              chartInvGramOnE (I := I) (g_DT t) α b l y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y := by
    intro t _
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT t) α y m k l hy
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx k a
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx b l
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α m a b y s (h1 a b)

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartChristoffel_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j k) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j k) y =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y *
              chartChristoffelBracket (I := I) (g_DT t) α i j l y +
            chartInvGramOnE (I := I) (g_DT t) α k l y *
              chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) := by
    intro t _
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT t) α m i j k hy
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
  · exact partialDeriv_chartInvGramOnE_continuous_of_hC2
      (I := I) g_DT α m k l hy s hx h0 h1
  · exact chartChristoffelBracket_continuous_of_hC2 (I := I) g_DT α i j l y s h1
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx k l
  · exact chartChristoffelBracketDeriv_continuous_of_hC2 (I := I) g_DT α m i j l hy s h2

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRiemannTensor_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i j k r : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartRiemannTensor (I := I) (g_DT t) α i j k r y) s := by
  classical
  have heq : (fun t : ℝ => chartRiemannTensor (I := I) (g_DT t) α i j k r y)
      = fun t : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i k r) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j r) y +
            (∑ n : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α j n r y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i k n y -
                ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α k n r y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α i j n y)) := by
    funext t; rw [chartRiemannTensor_def]
  rw [heq]
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α j i k r hy s hx h0 h1 h2
  · exact partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α k i j r hy s hx h0 h1 h2
  · refine continuousOn_finsetSum _ (fun n _ => ?_)
    have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
        ContinuousOn (fun t : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b c y) s := by
      intro a b c
      refine chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s ?_ ?_ hx a b c
      · exact fun p q => chartGramOnE_continuous_of_hC2 (I := I) g_DT α p q y s (h0 p q)
      · exact fun p q r' =>
          partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α p q r' y s (h1 q r')
    exact ContinuousOn.sub (ContinuousOn.mul (hΓ j n r) (hΓ i k n))
      (ContinuousOn.mul (hΓ k n r) (hΓ i j n))

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRicciTensor_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartRicciTensor (I := I) (g_DT t) α i k y) s := by
  classical
  have heq : (fun t : ℝ => chartRicciTensor (I := I) (g_DT t) α i k y)
      = fun t : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (g_DT t) α i j k j y := by
    funext t; rw [chartRicciTensor_def]
  rw [heq]
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  exact chartRiemannTensor_continuous_of_hC2 (I := I) g_DT α i j k j hy s hx h0 h1 h2

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) {y : E}
    (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have h_partial : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  exact chartDeTurckVFComp_continuous_in_metric_at (I := I) g_bg α y s g_DT hentry h_partial hx k

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartDeTurckVFComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have h_partial : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b c y) s :=
    fun a b c => chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s hentry
      (fun l p q => h_partial l p q) hx a b c
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y =
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α a b) y *
              (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
            + chartInvGramOnE (I := I) (g_DT t) α a b y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT t) α a b k) y -
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)) := by
    intro t _
    exact DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) (g_DT t) g_bg α m k hy
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
  · exact partialDeriv_chartInvGramOnE_continuous_of_hC2 (I := I) g_DT α m a b hy s hx h0 h1
  · exact (hΓ a b k).sub continuousOn_const
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx a b
  · exact (partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α m a b k hy s hx h0 h1 h2).sub continuousOn_const

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLieDeTurckComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartLieDeTurckComp (I := I) (g_DT t) g_bg α i j y) s := by
  classical
  have hVF : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y) s :=
    fun k => chartDeTurckVFComp_continuous_of_hC2 (I := I) g_DT g_bg α k s hx h0 h1
  have hVFp : ∀ m k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) s :=
    fun m k => partialDeriv_chartDeTurckVFComp_continuous_of_hC2
      (I := I) g_DT g_bg α m k hy s hx h0 h1 h2
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have hgp : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  have heq : (fun t : ℝ => chartLieDeTurckComp (I := I) (g_DT t) g_bg α i j y)
      = fun t : ℝ =>
          (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i j) y)
          + (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α k j y *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                  (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y)
          + (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) α i k y *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) := by
    funext t; rw [chartLieDeTurckComp_def]
  rw [heq]
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · exact continuousOn_finsetSum _ (fun k _ => (hVF k).mul (hgp k i j))
  · exact continuousOn_finsetSum _ (fun k _ => (hgram k j).mul (hVFp i k))
  · exact continuousOn_finsetSum _ (fun k _ => (hgram i k).mul (hVFp j k))

end

section

open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection

variable (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGram_continuousOn
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
      (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ ![]).continuous
  refine (hL.comp_continuousOn (h0 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramPartial_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b)
        (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h1 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramPartialPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b))
        (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h2 a b)).congr ?_
  intro q hq
  have hy : extChartAt I α q.2 ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq)
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [← DeTurckRicci.partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (I := I) (g_DT q.1) α a b m l hy]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointDet_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp) :
    ContinuousOn (fun q : ℝ × M =>
      (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)).det) Sp := by
  classical
  have hrewrite : (fun q : ℝ × M =>
      (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)).det)
        = fun q : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α (σ k) k (extChartAt I α q.2) := by
    funext q; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  exact continuousOn_finsetProd _ (fun k _ => hentry (σ k) k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointAdjugate_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)).adjugate i j) Sp := by
  classical
  have hrewrite : (fun q : ℝ × M =>
      (Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)).adjugate i
        j)
        = fun q : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
                (extChartAt I α q.2)).updateRow j (Pi.single i (1 : ℝ))) (σ k) k := by
    funext q; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun q : ℝ × M =>
        ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun _ : ℝ × M =>
              (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k := by
      funext q; rw [hσk, Matrix.updateRow_self]
    rw [heq]; exact continuousOn_const
  · have heq : (fun q : ℝ × M =>
        ((Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun q : ℝ × M =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α (σ k) k (extChartAt I α q.2) := by
      funext q; rw [Matrix.updateRow_ne hσk]; rfl
    rw [heq]; exact hentry (σ k) k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointInvGram_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartInvGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) Sp := by
  classical
  set Gmat : ℝ × M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q => Matrix.of fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)
    with hGmat
  have hGmat_eq : ∀ q : ℝ × M, Gmat q = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2)) := by
    intro q; ext a b; rw [hGmat]; simp only [Matrix.of_apply]; rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
  have hbase : ∀ q ∈ Sp, ((extChartAt I α).symm (extChartAt I α q.2)) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro q hq
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) (hgood q hq))]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) (hgood q hq)
  have hcongr : ∀ q ∈ Sp,
      chartInvGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2) =
        ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j := by
    intro q hq
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT q.1) α (hbase q hq)
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).det •
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).adjugate) i j =
      ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul, hGmat_eq q]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContinuousOn.congr ?_ hcongr
  refine ContinuousOn.mul ?_ (jointAdjugate_continuousOn g_DT α Sp hentry i j)
  refine (jointDet_continuousOn g_DT α Sp hentry).inv₀ ?_
  intro q hq
  have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT q.1) α (hbase q hq)
  have : (Gmat q).det = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2))).det := by rw [hGmat_eq q]
  rw [this]; exact ne_of_gt hpos

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartChristoffelBracket_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => chartChristoffelBracket (I := I) (g_DT q.1) α i j l
      (extChartAt I α q.2)) Sp := by
  have heq : (fun q : ℝ × M => chartChristoffelBracket (I := I) (g_DT q.1) α i j l (extChartAt I α q.2))
      = fun q : ℝ × M =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l j) (extChartAt I α q.2) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l i) (extChartAt I α q.2) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
              (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartial_continuousOn g_DT α Sp h1 i l j).add
    (jointGramPartial_continuousOn g_DT α Sp h1 j l i)).sub
    (jointGramPartial_continuousOn g_DT α Sp h1 l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartChristoffelBracketDeriv_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l
      (extChartAt I α q.2)) Sp := by
  have heq : (fun q : ℝ × M => chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l (extChartAt I α q.2))
      = fun q : ℝ × M =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l j))
                (extChartAt I α q.2) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l i))
                (extChartAt I α q.2) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j))
                (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m i l j).add
    (jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m j l i)).sub
    (jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointInvGramPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l)
        (extChartAt I α q.2)) Sp := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  have heq : ∀ q ∈ Sp,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l) (extChartAt I α q.2) =
        -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT q.1) α k a (extChartAt I α q.2) *
              chartInvGramOnE (I := I) (g_DT q.1) α b l (extChartAt I α q.2) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b)
                (extChartAt I α q.2) := by
    intro q hq
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT q.1) α (extChartAt I α q.2) m k l
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  exact ((jointInvGram_continuousOn g_DT α Sp hgood hentry k a).mul
    (jointInvGram_continuousOn g_DT α Sp hgood hentry b l)).mul
    (jointGramPartial_continuousOn g_DT α Sp h1 m a b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChristoffel_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k (extChartAt I α q.2)) Sp := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  have heq : (fun q : ℝ × M => ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k (extChartAt I α q.2))
      = fun q : ℝ × M =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (g_DT q.1) α
              ((extChartAt I α).symm (extChartAt I α q.2)) k l *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l j)
                  (extChartAt I α q.2) +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α l i)
                  (extChartAt I α q.2) -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
                  (extChartAt I α q.2)) := by
    funext q; rw [ChartBridge.chartChristoffel_def]
  rw [heq]
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · have hcongr : (fun q : ℝ × M => chartInvGramMatrix (I := I) (g_DT q.1) α
          ((extChartAt I α).symm (extChartAt I α q.2)) k l)
        = fun q : ℝ × M => chartInvGramOnE (I := I) (g_DT q.1) α k l (extChartAt I α q.2) := by
      funext q; rfl
    rw [hcongr]
    exact jointInvGram_continuousOn g_DT α Sp hgood hentry k l
  · exact ((jointGramPartial_continuousOn g_DT α Sp h1 i l j).add
      (jointGramPartial_continuousOn g_DT α Sp h1 j l i)).sub
      (jointGramPartial_continuousOn g_DT α Sp h1 l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChristoffelPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k)
        (extChartAt I α q.2)) Sp := by
  classical
  have heq : ∀ q ∈ Sp,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g_DT q.1) α i j k) (extChartAt I α q.2) =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l)
              (extChartAt I α q.2) *
            chartChristoffelBracket (I := I) (g_DT q.1) α i j l (extChartAt I α q.2) +
          chartInvGramOnE (I := I) (g_DT q.1) α k l (extChartAt I α q.2) *
            chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l (extChartAt I α q.2)) := by
    intro q hq
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT q.1) α m i j k
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
  · exact jointInvGramPartial_continuousOn g_DT α Sp hgood h0 h1 m k l
  · exact jointChartChristoffelBracket_continuousOn g_DT α Sp h1 i j l
  · exact jointInvGram_continuousOn g_DT α Sp hgood hentry k l
  · exact jointChartChristoffelBracketDeriv_continuousOn g_DT α Sp hgood h2 m i j l
end

section

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma moving_chartCoord_continuousWithinAt
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (u : TangentSpace I x)
    (α : M) (S : Set ℝ) (s₀ : ℝ)
    (hbase0 : (Φ_fam s₀ : M → M) x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) S s₀)
    (htotal : ContinuousWithinAt
      (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x u) : TangentBundle I M)) S s₀) :
    ContinuousWithinAt
      (fun s : ℝ => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) S s₀ := by
  classical
  set e := trivializationAt E (TangentSpace I) α with he
  set F : ℝ → TangentBundle I M := fun s : ℝ =>
    (TotalSpace.mk' E ((Φ_fam s : M → M) x)
      (mfderiv I I (Φ_fam s : M → M) x u) : TangentBundle I M) with hF
  have hsrc0 : F s₀ ∈ e.source := by
    rw [he, Bundle.Trivialization.mem_source]; exact hbase0
  have hcontTriv : ContinuousWithinAt (fun p : TangentBundle I M => (e p).2) e.source (F s₀) :=
    (e.continuousOn.continuousWithinAt hsrc0).snd
  have hpre : F ⁻¹' e.source ∈ nhdsWithin s₀ S :=
    htotal.preimage_mem_nhdsWithin (e.open_source.mem_nhds hsrc0)
  have hcomp : ContinuousWithinAt (fun s : ℝ => (e (F s)).2) S s₀ :=
    hcontTriv.comp_of_preimage_mem_nhdsWithin htotal hpre
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam s₀ : M → M) x) := e.open_baseSet.mem_nhds hbase0
    have hpb : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' e.baseSet ∈ nhdsWithin s₀ S :=
      horbit.preimage_mem_nhdsWithin hbnhds
    filter_upwards [hpb] with s hs
    change e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x u) = (e (F s)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hs,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hs]
  · change e.continuousLinearMapAt ℝ ((Φ_fam s₀ : M → M) x)
        (mfderiv I I (Φ_fam s₀ : M → M) x u) = (e (F s₀)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hbase0,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hbase0]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem moving_chartCoord_jointContinuousWithinAt
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x₀ : M) (i : Fin (Module.finrank ℝ E)) (α : M)
    (S : Set (ℝ × M)) (p₀ : ℝ × M)
    (hbase0 : (Φ_fam p₀.1 : M → M) p₀.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (horbit : ContinuousWithinAt (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) S p₀)
    (htotal : ContinuousWithinAt
      (fun p : ℝ × M => (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i p.2))
          : TangentBundle I M)) S p₀) :
    ContinuousWithinAt
      (fun p : ℝ × M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i p.2))) S p₀ := by
  exact Bundle.Trivialization.continuousWithinAt_continuousLinearMapAt
    (F := E) (E := fun b : M => TangentSpace I b)
    (e := trivializationAt E (TangentSpace I) α)
    (S := S) (a0 := p₀)
    (f := fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2)
    (v := fun p : ℝ × M => mfderiv I I (Φ_fam p.1 : M → M) p.2
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i p.2))
    horbit htotal hbase0

lemma continuousWithinAt_finset_sum {ι : Type*} {N : Type*} [AddCommMonoid N] [TopologicalSpace N]
    [ContinuousAdd N] {f : ι → ℝ → N} (s : Finset ι) {t : Set ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun a : ℝ => ∑ i ∈ s, f i a) t x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousWithinAt_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

omit [NeZero (Module.finrank ℝ E)] in
private lemma repr_continuousWithinAt {S : Set ℝ} {s₀ : ℝ} {f : ℝ → E}
    (hf : ContinuousWithinAt f S s₀) (p : Fin (Module.finrank ℝ E)) :
    ContinuousWithinAt (fun s : ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (f s)) p) S s₀ := by
  have hlin : Continuous (fun y : E => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr y) p) :=
    ((Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr.toLinearMap).continuous_of_finiteDimensional
  exact hlin.continuousWithinAt.comp hf (Set.mapsTo_univ _ _)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma ricci_moving_chart_sum
    (g : SmoothRiemannianMetric I M) (α : M) {y : M}
    (hy : y ∈ chartLeviCivitaGoodSet (I := I) α)
    (vy wy : TangentSpace I y) :
    ricciTensor (I := I) g y vy wy =
      ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y vy)) p *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y wy)) q *
        chartRicciTensor (I := I) g α p q (extChartAt I α y) := by
  classical
  have hbase : y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hy
  set bv : Fin (Module.finrank ℝ E) → ℝ := fun p => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y vy)) p with hbv
  set bw : Fin (Module.finrank ℝ E) → ℝ := fun q => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y wy)) q with hbw
  have hvy : vy = ∑ p : Fin (Module.finrank ℝ E), bv p • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p y :=
    chartBasisVecFiber_recompose (I := I) α hbase vy
  have hwy : wy = ∑ q : Fin (Module.finrank ℝ E), bw q • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α q y :=
    chartBasisVecFiber_recompose (I := I) α hbase wy
  conv_lhs => rw [hvy, hwy]
  rw [map_sum (ricciTensor (I := I) g y), sum_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [map_sum (ricciTensor (I := I) g y (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p y)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_eq_mul]
  rw [ricciTensor_chartBasisVec_alpha_eq (I := I) g α p q hy]
  ring

end

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem gfam_inner_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hg_joint : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j
            (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ (chartAt H α).source))
    (hΦ_orbit : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      (Set.Ico 0 T) := by
  classical
  rw [Geometry.Metric.Pullback.pullbackMetric_inner_funext g_DT Φ_fam x v w]
  intro s₀ hs₀
  set α : M := (Φ_fam s₀ : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hbase0 : (Φ_fam s₀ : M → M) x ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hsrc0 : (Φ_fam s₀ : M → M) x ∈ (extChartAt I α).source := by
    rw [hα]; exact mem_extChartAt_source (I := I) α
  have horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ico 0 T) s₀ :=
    (hΦ_orbit x).continuousWithinAt hs₀
  have hcoordV : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) i) (Set.Ico 0 T) s₀ :=
    fun i => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x v α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x v).continuousWithinAt hs₀)) i
  have hcoordW : ∀ j : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) j) (Set.Ico 0 T) s₀ :=
    fun j => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x w α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x w).continuousWithinAt hs₀)) j
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT s) α i j
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    intro i j
    set Sp : Set (ℝ × M) := Set.Icc 0 T ×ˢ (chartAt H α).source with hSp
    have hsrc0' : (Φ_fam s₀ : M → M) x ∈ (chartAt H α).source := by
      rw [hα]; exact mem_chart_source H α
    have hpair : ContinuousWithinAt (fun s : ℝ => (s, (Φ_fam s : M → M) x))
        (Set.Ico 0 T) s₀ :=
      continuousWithinAt_id.prodMk horbit
    have hpre : (fun s : ℝ => (s, (Φ_fam s : M → M) x)) ⁻¹' Sp
        ∈ nhdsWithin s₀ (Set.Ico 0 T) := by
      have hsnhds : (chartAt H α).source ∈ nhds ((Φ_fam s₀ : M → M) x) :=
        (chartAt H α).open_source.mem_nhds hsrc0'
      have hs : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' (chartAt H α).source
          ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
        horbit.preimage_mem_nhdsWithin hsnhds
      have hself : (Set.Ico 0 T : Set ℝ) ∈ nhdsWithin s₀ (Set.Ico 0 T) := self_mem_nhdsWithin
      filter_upwards [hs, hself] with s hssrc hsico
      exact ⟨⟨hsico.1, le_of_lt hsico.2⟩, hssrc⟩
    have hpt0 : ((s₀, (Φ_fam s₀ : M → M) x) : ℝ × M) ∈ Sp :=
      ⟨⟨hs₀.1, le_of_lt hs₀.2⟩, hsrc0'⟩
    have hcomp := ((hg_joint α i j).continuousWithinAt hpt0).comp_of_preimage_mem_nhdsWithin_of_eq
      hpair hpre rfl
    simpa only [Function.comp_def] using hcomp
  have hsum : ∀ s, (Φ_fam s : M → M) x ∈ e.baseSet →
      (Φ_fam s : M → M) x ∈ (extChartAt I α).source →
      (g_DT s).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
        = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x v))) i *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x w))) j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT s) α i j
              (extChartAt I α ((Φ_fam s : M → M) x)) := by
    intro s hb hsr
    exact g_inner_eq_chart_sum (I := I) (g_DT s) α hb hsr
      (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
  have hsumcont : ContinuousWithinAt
      (fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) i *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT s) α i j
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    refine DeTurckRicci.continuousWithinAt_finset_sum _ (fun i _ => ?_)
    refine DeTurckRicci.continuousWithinAt_finset_sum _ (fun j _ => ?_)
    exact ((hcoordV i).mul (hcoordW j)).mul (hgram i j)
  refine hsumcont.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam s₀ : M → M) x) := e.open_baseSet.mem_nhds hbase0
    have hsrcnhds : (extChartAt I α).source ∈ nhds ((Φ_fam s₀ : M → M) x) :=
      (isOpen_extChartAt_source (I := I) α).mem_nhds hsrc0
    have hpb : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' e.baseSet ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hbnhds
    have hps : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' (extChartAt I α).source
        ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hsrcnhds
    filter_upwards [hpb, hps] with s hb hsr
    exact hsum s hb hsr
  · exact hsum s₀ hbase0 hsrc0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem ricci_gfam_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α))
    (hΦ0 : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => ricciTensor (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
      (Set.Ico 0 T) := by
  classical
  have hnat : (fun s : ℝ => ricciTensor (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
      = fun s : ℝ => ricciTensor (I := I) (g_DT s) (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w) := by
    funext s
    exact DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback (I := I) (g_DT s) (Φ_fam s) x v w
  rw [hnat]
  intro s₀ hs₀
  set α : M := (Φ_fam s₀ : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hgood0 : (Φ_fam s₀ : M → M) x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [hα]; exact self_mem_chartLeviCivitaGoodSet (I := I) (α := α)
  have hbase0 : (Φ_fam s₀ : M → M) x ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ico 0 T) s₀ :=
    (hΦ0 x).continuousWithinAt hs₀
  have hcoordV : ∀ p : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) p) (Set.Ico 0 T) s₀ :=
    fun p => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x v α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x v).continuousWithinAt hs₀)) p
  have hcoordW : ∀ q : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) q) (Set.Ico 0 T) s₀ :=
    fun q => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x w α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x w).continuousWithinAt hs₀)) q
  set Sp : Set (ℝ × M) := Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α with hSp
  have hgoodSp : ∀ qp ∈ Sp, qp.2 ∈ chartLeviCivitaGoodSet (I := I) α := fun qp hqp => hqp.2
  have hjet : ∀ (k : ℕ), k ≤ 2 → ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun qp : ℝ × M => iteratedFDeriv ℝ k
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT qp.1) α a b)
        (extChartAt I α qp.2)) Sp :=
    fun k hk a b => hC2 α a b k hk
  have hric : ∀ p q : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => chartRicciTensor (I := I) (g_DT s) α p q
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    intro p q
    have hjoint := DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.chartRicciTensor_joint_continuousOn g_DT α Sp hgoodSp
      (hjet 0 (by norm_num)) (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) p q
    have hpair : ContinuousWithinAt (fun s : ℝ => (s, (Φ_fam s : M → M) x))
        (Set.Ico 0 T) s₀ :=
      continuousWithinAt_id.prodMk horbit
    have hpre : (fun s : ℝ => (s, (Φ_fam s : M → M) x)) ⁻¹' Sp ∈ nhdsWithin s₀ (Set.Ico 0 T) := by
      have hgnhds : chartLeviCivitaGoodSet (I := I) α ∈ nhds ((Φ_fam s₀ : M → M) x) :=
        (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hgood0
      have hg := horbit.preimage_mem_nhdsWithin hgnhds
      have hicc : (Set.Ico 0 T : Set ℝ) ⊆ Set.Icc 0 T := Set.Ico_subset_Icc_self
      have hself : (Set.Ico 0 T : Set ℝ) ∈ nhdsWithin s₀ (Set.Ico 0 T) := self_mem_nhdsWithin
      filter_upwards [hg, hself] with s hsg hsicc
      exact ⟨hicc hsicc, hsg⟩
    have hpt0 : ((s₀, (Φ_fam s₀ : M → M) x) : ℝ × M) ∈ Sp :=
      ⟨Set.Ico_subset_Icc_self hs₀, hgood0⟩
    have hcomp := (hjoint.continuousWithinAt hpt0).comp_of_preimage_mem_nhdsWithin_of_eq
      hpair hpre rfl
    simpa only [Function.comp_def] using hcomp
  have hsum : ∀ s, (Φ_fam s : M → M) x ∈ chartLeviCivitaGoodSet (I := I) α →
      ricciTensor (I := I) (g_DT s) ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
        = ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x v))) p *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x w))) q *
            chartRicciTensor (I := I) (g_DT s) α p q (extChartAt I α ((Φ_fam s : M → M) x)) := by
    intro s hg
    exact ricci_moving_chart_sum (I := I) (g_DT s) α hg
      (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
  have hsumcont : ContinuousWithinAt
      (fun s : ℝ => ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) p *
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) q *
        chartRicciTensor (I := I) (g_DT s) α p q
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    refine DeTurckRicci.continuousWithinAt_finset_sum _ (fun p _ => ?_)
    refine DeTurckRicci.continuousWithinAt_finset_sum _ (fun q _ => ?_)
    exact ((hcoordV p).mul (hcoordW q)).mul (hric p q)
  refine hsumcont.congr_of_eventuallyEq ?_ ?_
  · have hgnhds : chartLeviCivitaGoodSet (I := I) α ∈ nhds ((Φ_fam s₀ : M → M) x) :=
      (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hgood0
    have hpg : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' chartLeviCivitaGoodSet (I := I) α
        ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hgnhds
    filter_upwards [hpg] with s hg
    exact hsum s hg
  · exact hsum s₀ hgood0

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ => ricciTensor (I := I) (g_DT s) x v w) (Set.Icc 0 T) := by
  classical
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hbridge : ∀ t : ℝ,
      ricciTensor (I := I) (g_DT t) x v w =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) k *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) i *
              chartRicciTensor (I := I) (g_DT t) x i k (extChartAt I x x) := by
    intro t
    exact ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I) (g_DT t) x
      (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (I := I) (g_DT t) x) v w
  let Sp : Set (ℝ × M) := Set.Icc 0 T ×ˢ {x}
  have hgoodSp : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) x := by
    intro q hq
    have hq2 : q.2 = x := by simpa [Sp] using hq.2
    rwa [hq2]
  have hjet : ∀ (a b : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT q.1) x a b)
          (extChartAt I x q.2)) Sp := by
    intro a b k hk
    have hcont := hC2 x x hxgood a b k hk
    refine (ContinuousOn.comp hcont continuousOn_fst Set.mapsTo_fst_prod).congr ?_
    intro q hq
    have hq2 : q.2 = x := by simpa [Sp] using hq.2
    simp only [Function.comp_apply, hq2]
  have hchart : ∀ i k : Fin (Module.finrank ℝ E), ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (I := I) (g_DT q.1) x i k (extChartAt I x q.2)) Sp := by
    intro i k
    exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.continuousOn_chart_curvature_tensor_components
      (I := I) (M := M) (P := ℝ) (g := g_DT) (α := x) (S := Sp) hgoodSp hjet).2.2 i k
  have hparam : ∀ i k : Fin (Module.finrank ℝ E), ContinuousOn (fun s : ℝ =>
      chartRicciTensor (I := I) (g_DT s) x i k (extChartAt I x x)) (Set.Icc 0 T) := by
    intro i k
    exact ContinuousOn.comp'
      (g := fun q : ℝ × M => chartRicciTensor (I := I) (g_DT q.1) x i k (extChartAt I x q.2))
      (f := fun s : ℝ => (s, x)) (s := Set.Icc 0 T) (t := Sp)
      (hchart i k) (ContinuousOn.prodMk continuousOn_id continuousOn_const)
      (fun s hs => ⟨hs, rfl⟩)
  rw [show (fun s : ℝ => ricciTensor (I := I) (g_DT s) x v w)
        = fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) k *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) i *
                chartRicciTensor (I := I) (g_DT s) x i k (extChartAt I x x) from by
    funext s; exact hbridge s]
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  exact hparam i k

open
  DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDeriv_deTurckVF_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ =>
      lieDerivMetric (I := I) (g_DT s)
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT s) g_bg) x v w) (Set.Icc 0 T) := by
  classical
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hxgood
  have hx_base : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [(extChartAt I x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hxgood)]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hxgood
  have h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 0 (by norm_num)
  have h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 1 (by norm_num)
  have h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 2 (by norm_num)
  have hbridge : ∀ t : ℝ,
      lieDerivMetric (I := I) (g_DT t)
          (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) x v w =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) i *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) j *
              chartLieDeTurckComp (I := I) (g_DT t) g_bg x i j (extChartAt I x x) := by
    intro t
    rw [lieDerivMetric_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [lieDerivMetricMatrix_def_chart,
      chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp (I := I) (g_DT t) g_bg x i j
        hxgood]
  rw [show (fun s : ℝ =>
        lieDerivMetric (I := I) (g_DT s)
          (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT s) g_bg) x v w)
        = fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) j *
                chartLieDeTurckComp (I := I) (g_DT s) g_bg x i j (extChartAt I x x) from by
    funext s; exact hbridge s]
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  exact chartLieDeTurckComp_continuous_of_hC2 (I := I) g_DT g_bg x i j hx_int (Set.Icc 0 T)
    hx_base h0 h1 h2

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci
