module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.Monoid
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace

public section

noncomputable section

open Set Function Bundle
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P]


private lemma fderiv_chartGramOnE_diffAt_int
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun z : E => fderiv ℝ (Coordinates.chartGramOnE (I := I) g α i j) z) y := by
  have hcd : ContDiffOn ℝ ∞ (Coordinates.chartGramOnE (I := I) g α i j)
      (interior (extChartAt I α).target) :=
    (Coordinates.chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset
  have hcdAt : ContDiffAt ℝ ∞ (Coordinates.chartGramOnE (I := I) g α i j) y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  have hderiv := hcdAt.fderiv_right (m := ∞) le_rfl
  exact hderiv.differentiableAt (by simp)

private lemma partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (g : SmoothRiemannianMetric I M) (α : M) (i j m l : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    partialDeriv (E := E) m (partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) g α i j)) y =
      iteratedFDeriv ℝ 2 (Coordinates.chartGramOnE (I := I) g α i j) y
        ![(chartModelBasis E) m, (chartModelBasis E) l] := by
  have hl : (partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) g α i j))
      = fun z : E => fderiv ℝ (Coordinates.chartGramOnE (I := I) g α i j) z ((chartModelBasis E) l) := by
    funext z; rfl
  rw [show partialDeriv (E := E) m
        (partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) g α i j)) y
      = fderiv ℝ (fun z : E => fderiv ℝ (Coordinates.chartGramOnE (I := I) g α i j) z
            ((chartModelBasis E) l)) y ((chartModelBasis E) m) from by rw [hl]; rfl]
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (fderiv_chartGramOnE_diffAt_int (I := I) g α i j hy)
    (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]


variable (g : P → SmoothRiemannianMetric I M) (α : M) (S : Set (P × M))

private lemma jointGram_continuousOn
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
      (extChartAt I α q.2)) S := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ ![]).continuous
  refine (hL.comp_continuousOn (h0 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply]

private lemma jointGramPartial_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h1 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

private lemma jointGramPartialPartial_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 2
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (m l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) (g q.1) α a b))
        (extChartAt I α q.2)) S := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h2 a b)).congr ?_
  intro q hq
  have hy : extChartAt I α q.2 ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq)
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [← partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (I := I) (g q.1) α a b m l hy]

private lemma jointDet_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S) :
    ContinuousOn (fun q : P × M =>
      (Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)).det) S := by
  classical
  have hrewrite : (fun q : P × M =>
      (Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b (extChartAt I α q.2)).det)
        = fun q : P × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              Coordinates.chartGramOnE (I := I) (g q.1) α (σ k) k (extChartAt I α q.2) := by
    funext q; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  exact continuousOn_finsetProd _ (fun k _ => hentry (σ k) k)

private lemma jointAdjugate_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      (Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)).adjugate i j) S := by
  classical
  have hrewrite : (fun q : P × M =>
      (Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b (extChartAt I α q.2)).adjugate i
        j)
        = fun q : P × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              ((Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b
                (extChartAt I α q.2)).updateRow j (Pi.single i (1 : ℝ))) (σ k) k := by
    funext q; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun q : P × M =>
        ((Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun _ : P × M =>
              (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k := by
      funext q; rw [hσk, Matrix.updateRow_self]
    rw [heq]; exact continuousOn_const
  · have heq : (fun q : P × M =>
        ((Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun q : P × M =>
              Coordinates.chartGramOnE (I := I) (g q.1) α (σ k) k (extChartAt I α q.2) := by
      funext q; rw [Matrix.updateRow_ne hσk]; rfl
    rw [heq]; exact hentry (σ k) k

private lemma jointInvGram_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      chartInvGramOnE (I := I) (g q.1) α i j (extChartAt I α q.2)) S := by
  classical
  set Gmat : P × M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q => Matrix.of fun a b => Coordinates.chartGramOnE (I := I) (g q.1) α a b (extChartAt I α q.2)
    with hGmat
  have hGmat_eq : ∀ q : P × M, Gmat q = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2)) := by
    intro q; ext a b; rw [hGmat]; simp only [Matrix.of_apply]; rw [Coordinates.chartGramOnE_def]
  have hbase : ∀ q ∈ S, ((extChartAt I α).symm (extChartAt I α q.2)) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro q hq
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) (hgood q hq))]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) (hgood q hq)
  have hcongr : ∀ q ∈ S,
      chartInvGramOnE (I := I) (g q.1) α i j (extChartAt I α q.2) =
        ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j := by
    intro q hq
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g q.1) α (hbase q hq)
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).det •
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).adjugate) i j =
      ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul, hGmat_eq q]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContinuousOn.congr ?_ hcongr
  refine ContinuousOn.mul ?_ (jointAdjugate_continuousOn g α S hentry i j)
  refine (jointDet_continuousOn g α S hentry).inv₀ ?_
  intro q hq
  have hpos := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g q.1) α (hbase q hq)
  have : (Gmat q).det = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2))).det := by rw [hGmat_eq q]
  rw [this]; exact ne_of_gt hpos

private lemma jointChartChristoffelBracket_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M => chartChristoffelBracket (I := I) (g q.1) α i j l
      (extChartAt I α q.2)) S := by
  have heq : (fun q : P × M => chartChristoffelBracket (I := I) (g q.1) α i j l (extChartAt I α q.2))
      = fun q : P × M =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (Coordinates.chartGramOnE (I := I) (g q.1) α l j) (extChartAt I α q.2) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (Coordinates.chartGramOnE (I := I) (g q.1) α l i) (extChartAt I α q.2) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) (g q.1) α i j)
              (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartial_continuousOn g α S h1 i l j).add
    (jointGramPartial_continuousOn g α S h1 j l i)).sub
    (jointGramPartial_continuousOn g α S h1 l i j)

private lemma jointChartChristoffelBracketDeriv_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 2
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (m i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M => chartChristoffelBracketDeriv (I := I) (g q.1) α m i j l
      (extChartAt I α q.2)) S := by
  have heq : (fun q : P × M => chartChristoffelBracketDeriv (I := I) (g q.1) α m i j l (extChartAt I α q.2))
      = fun q : P × M =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (Coordinates.chartGramOnE (I := I) (g q.1) α l j))
                (extChartAt I α q.2) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (Coordinates.chartGramOnE (I := I) (g q.1) α l i))
                (extChartAt I α q.2) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) (g q.1) α i j))
                (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartialPartial_continuousOn g α S hgood h2 m i l j).add
    (jointGramPartialPartial_continuousOn g α S hgood h2 m j l i)).sub
    (jointGramPartialPartial_continuousOn g α S hgood h2 m l i j)

private lemma jointInvGramPartial_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (m k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g q.1) α k l)
        (extChartAt I α q.2)) S := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S :=
    fun a b => jointGram_continuousOn g α S h0 a b
  have heq : ∀ q ∈ S,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g q.1) α k l) (extChartAt I α q.2) =
        -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g q.1) α k a (extChartAt I α q.2) *
              chartInvGramOnE (I := I) (g q.1) α b l (extChartAt I α q.2) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
                (extChartAt I α q.2) := by
    intro q hq
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g q.1) α (extChartAt I α q.2) m k l
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  exact ((jointInvGram_continuousOn g α S hgood hentry k a).mul
    (jointInvGram_continuousOn g α S hgood hentry b l)).mul
    (jointGramPartial_continuousOn g α S h1 m a b)

private lemma jointChristoffel_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k (extChartAt I α q.2)) S := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S :=
    fun a b => jointGram_continuousOn g α S h0 a b
  have heq : (fun q : P × M => ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k (extChartAt I α q.2))
      = fun q : P × M =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (g q.1) α
              ((extChartAt I α).symm (extChartAt I α q.2)) k l *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (Coordinates.chartGramOnE (I := I) (g q.1) α l j)
                  (extChartAt I α q.2) +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (Coordinates.chartGramOnE (I := I) (g q.1) α l i)
                  (extChartAt I α q.2) -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (Coordinates.chartGramOnE (I := I) (g q.1) α i j)
                  (extChartAt I α q.2)) := by
    funext q; rw [ChartBridge.chartChristoffel_def]
  rw [heq]
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · have hcongr : (fun q : P × M => chartInvGramMatrix (I := I) (g q.1) α
          ((extChartAt I α).symm (extChartAt I α q.2)) k l)
        = fun q : P × M => chartInvGramOnE (I := I) (g q.1) α k l (extChartAt I α q.2) := by
      funext q; rfl
    rw [hcongr]
    exact jointInvGram_continuousOn g α S hgood hentry k l
  · exact ((jointGramPartial_continuousOn g α S h1 i l j).add
      (jointGramPartial_continuousOn g α S h1 j l i)).sub
      (jointGramPartial_continuousOn g α S h1 l i j)

private lemma jointChristoffelPartial_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 2
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (m i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k)
        (extChartAt I α q.2)) S := by
  classical
  have heq : ∀ q ∈ S,
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k) (extChartAt I α q.2) =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g q.1) α k l)
              (extChartAt I α q.2) *
            chartChristoffelBracket (I := I) (g q.1) α i j l (extChartAt I α q.2) +
          chartInvGramOnE (I := I) (g q.1) α k l (extChartAt I α q.2) *
            chartChristoffelBracketDeriv (I := I) (g q.1) α m i j l (extChartAt I α q.2)) := by
    intro q hq
    exact partialDeriv_chartChristoffel_eq (I := I) (g q.1) α m i j k
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => Coordinates.chartGramOnE (I := I) (g q.1) α a b
        (extChartAt I α q.2)) S :=
    fun a b => jointGram_continuousOn g α S h0 a b
  refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
  · exact jointInvGramPartial_continuousOn g α S hgood h0 h1 m k l
  · exact jointChartChristoffelBracket_continuousOn g α S h1 i j l
  · exact jointInvGram_continuousOn g α S hgood hentry k l
  · exact jointChartChristoffelBracketDeriv_continuousOn g α S hgood h2 m i j l

private lemma jointRiemann_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 2
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (i j k r : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      Curvature.chartRiemannTensor (I := I) (g q.1) α i j k r (extChartAt I α q.2)) S := by
  classical
  have heq : (fun q : P × M => Curvature.chartRiemannTensor (I := I) (g q.1) α i j k r
    (extChartAt I α q.2))
      = fun q : P × M =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i k r)
              (extChartAt I α q.2) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j r)
              (extChartAt I α q.2) +
            (∑ n : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α j n r (extChartAt I α q.2) *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i k n (extChartAt I α q.2) -
                ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α k n r (extChartAt I α q.2) *
                  ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j n (extChartAt I α q.2))) := by
    funext q; rw [Curvature.chartRiemannTensor_def]
  rw [heq]
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact jointChristoffelPartial_continuousOn g α S hgood h0 h1 h2 j i k r
  · exact jointChristoffelPartial_continuousOn g α S hgood h0 h1 h2 k i j r
  · refine continuousOn_finsetSum _ (fun n _ => ?_)
    have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
        ContinuousOn (fun q : P × M => ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α a b c
          (extChartAt I α q.2)) S :=
      fun a b c => jointChristoffel_continuousOn g α S hgood h0 h1 a b c
    exact ((hΓ j n r).mul (hΓ i k n)).sub ((hΓ k n r).mul (hΓ i j n))

private lemma jointRicci_continuousOn
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 0
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 1
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : P × M => iteratedFDeriv ℝ 2
        (Coordinates.chartGramOnE (I := I) (g q.1) α a b) (extChartAt I α q.2)) S)
    (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : P × M =>
      Curvature.chartRicciTensor (I := I) (g q.1) α i k (extChartAt I α q.2)) S := by
  classical
  have heq : (fun q : P × M => Curvature.chartRicciTensor (I := I) (g q.1) α i k (extChartAt I α q.2))
      = fun q : P × M => ∑ j : Fin (Module.finrank ℝ E),
          Curvature.chartRiemannTensor (I := I) (g q.1) α i j k j (extChartAt I α q.2) := by
    funext q; rw [Curvature.chartRicciTensor_def]
  rw [heq]
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  exact jointRiemann_continuousOn g α S hgood h0 h1 h2 i j k j

theorem continuousOn_chart_curvature_tensor_components
    (g : P → SmoothRiemannianMetric I M) (α : M) (S : Set (P × M))
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h : ∀ i j k, k ≤ 2 → ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ k (Coordinates.chartGramOnE (I := I) (g q.1) α i j)
        (extChartAt I α q.2)) S) :
    (∀ i j k, ContinuousOn (fun q : P × M =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k (extChartAt I α q.2)) S) ∧
    (∀ i j k l, ContinuousOn (fun q : P × M =>
      Curvature.chartRiemannTensor (I := I) (g q.1) α i j k l (extChartAt I α q.2)) S) ∧
    (∀ i j, ContinuousOn (fun q : P × M =>
      Curvature.chartRicciTensor (I := I) (g q.1) α i j (extChartAt I α q.2)) S) := by
  have h0 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 0 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 0 (by norm_num)
  have h1 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 1 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 1 (by norm_num)
  have h2 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 2 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 2 (by norm_num)
  exact ⟨fun i j k => jointChristoffel_continuousOn g α S hgood h0 h1 i j k,
    fun i j k l => jointRiemann_continuousOn g α S hgood h0 h1 h2 i j k l,
    fun i j => jointRicci_continuousOn g α S hgood h0 h1 h2 i j⟩

section MetricScalar

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

private theorem continuousOn_metricScalarAt_of_chartGram_jets
    (g : P → SmoothRiemannianMetric I M) (α : M) (S : Set (P × M))
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h : ∀ i j k, k ≤ 2 → ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ k (Coordinates.chartGramOnE (I := I) (g q.1) α i j)
        (extChartAt I α q.2)) S) :
    ContinuousOn (fun q : P × M => Curvature.metricScalarAt (I := I) (g q.1) q.2) S := by
  have h0 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 0 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 0 (by norm_num)
  have h1 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 1 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 1 (by norm_num)
  have h2 : ∀ a b : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ 2 (Coordinates.chartGramOnE (I := I) (g q.1) α a b)
        (extChartAt I α q.2)) S := fun a b => h a b 2 (by norm_num)
  have hricci : ∀ i j : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      Curvature.chartRicciTensor (I := I) (g q.1) α i j (extChartAt I α q.2)) S :=
    fun i j => jointRicci_continuousOn g α S hgood h0 h1 h2 i j
  have hframe : ∀ i j : Fin (Module.finrank ℝ E), ContinuousOn (fun q : P × M =>
      Curvature.ricciTensor (I := I) (g q.1) q.2
        (Coordinates.Frame.chartBasisVecFiber (I := I) α i q.2)
        (Coordinates.Frame.chartBasisVecFiber (I := I) α j q.2)) S := by
    intro i j
    exact (hricci i j).congr
      (fun q hq => ricciTensor_chartBasisVec_alpha_eq (I := I) (g q.1) α i j (hgood q hq))
  refine (?_ : ContinuousOn (fun q : P × M => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (g q.1) α i j (extChartAt I α q.2) *
          Curvature.ricciTensor (I := I) (g q.1) q.2
            (Coordinates.Frame.chartBasisVecFiber (I := I) α i q.2)
            (Coordinates.Frame.chartBasisVecFiber (I := I) α j q.2)) S).congr
    (fun q hq => DifferentialGeometry.Geometry.Curvature.metricScalar_chartTrace_eq
      (I := I) (g q.1) α (hgood q hq))
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  exact (jointInvGram_continuousOn g α S hgood
      (fun a b => jointGram_continuousOn g α S h0 a b) i j).mul (hframe i j)

theorem continuousOn_chart_curvature_components
    (g : P → SmoothRiemannianMetric I M) (α : M) (S : Set (P × M))
    (hgood : ∀ q ∈ S, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h : ∀ i j k, k ≤ 2 → ContinuousOn (fun q : P × M =>
      iteratedFDeriv ℝ k (Coordinates.chartGramOnE (I := I) (g q.1) α i j)
        (extChartAt I α q.2)) S) :
    (∀ i j k, ContinuousOn (fun q : P × M =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (g q.1) α i j k (extChartAt I α q.2)) S) ∧
    (∀ i j k l, ContinuousOn (fun q : P × M =>
      Curvature.chartRiemannTensor (I := I) (g q.1) α i j k l (extChartAt I α q.2)) S) ∧
    (∀ i j, ContinuousOn (fun q : P × M =>
      Curvature.chartRicciTensor (I := I) (g q.1) α i j (extChartAt I α q.2)) S) ∧
    ContinuousOn (fun q : P × M => Curvature.metricScalarAt (I := I) (g q.1) q.2) S := by
  obtain ⟨hΓ, hR, hRic⟩ := continuousOn_chart_curvature_tensor_components g α S hgood h
  exact ⟨hΓ, hR, hRic, continuousOn_metricScalarAt_of_chartGram_jets g α S hgood h⟩

end MetricScalar

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

end
