module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Geodesic.Chart.TransitionJacobian
public import DifferentialGeometry.Analysis.Matrix.InverseCongruence
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Connection.MetricCompatibility.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
private lemma tangentCoordChange_eq_chartTransitionAt' [I.Boundaryless]
    (α β : M) (p : M) :
    tangentCoordChange I α β p =
      Geodesic.Chart.chartTransitionAt (I := I) α β (extChartAt I α p) := by
  rw [tangentCoordChange_def]
  rw [Geodesic.Chart.chartTransitionAt_def]
  rw [Geodesic.Chart.chartTransitionMap_def]
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]

private theorem chartGramOnE_eq_sum_chartTransition' [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) (x : E)
    (hx : x ∈ (extChartAt I α) ''
              ((chartAt H α).source ∩ (chartAt H β).source))
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j x =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β x) := by
  classical
  obtain ⟨p, ⟨hp_α_source, hp_β_source⟩, hp_eq⟩ := hx
  have hp_ext_α : p ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]; exact hp_α_source
  have hp_ext_β : p ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hp_β_source
  have hx_eq : extChartAt I α p = x := hp_eq
  have hp_symm : (extChartAt I α).symm x = p := by
    rw [← hx_eq, (extChartAt I α).left_inv hp_ext_α]
  have h_tβ : Geodesic.Chart.chartTransitionMap (I := I) α β x = extChartAt I β p := by
    change extChartAt I β ((extChartAt I α).symm x) = extChartAt I β p
    rw [hp_symm]
  have hp_triv_α : p ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change p ∈ (chartAt H α).source; exact hp_α_source
  have hp_triv_β : p ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    change p ∈ (chartAt H β).source; exact hp_β_source
  have h_lhs :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j x =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α p i j := by
    change DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α ((extChartAt I α).symm x) i j =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α p i j
    rw [hp_symm]
  have h_rhs_inner : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b
        (Geodesic.Chart.chartTransitionMap (I := I) α β x) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g β p a b := by
    intro a b
    change DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g β
        ((extChartAt I β).symm (Geodesic.Chart.chartTransitionMap (I := I) α β x)) a b =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g β p a b
    rw [h_tβ, (extChartAt I β).left_inv hp_ext_β]
  rw [h_lhs]
  rw [chartGramMatrix_pullback_eq_sum (I := I) g β α
        hp_triv_β hp_triv_α i j]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [h_rhs_inner k l]
  congr 1
  congr 1
  · rw [transitionMatrix_apply]
    rw [tangentCoordChange_eq_chartTransitionAt' (I := I) α β p]
    simp only [Geodesic.Naturality.chartTransitionAtEntry_def, hx_eq]
  · rw [transitionMatrix_apply]
    rw [tangentCoordChange_eq_chartTransitionAt' (I := I) α β p]
    simp only [Geodesic.Naturality.chartTransitionAtEntry_def, hx_eq]

private def invGramPullback
    (g : SmoothRiemannianMetric I M) (α β : M) (p : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
        (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) i a *
      Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
        (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) j b *
      chartInvGramMatrix (I := I) g β p a b

private lemma invGramPullback_eq_mul_chartInvGramMatrix_mul_transpose
    (g : SmoothRiemannianMetric I M) (α β : M) (p : M) :
    invGramPullback (I := I) g α β p =
      (Matrix.of fun i a =>
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) i a) *
      (chartInvGramMatrix (I := I) g β p *
        (Matrix.of fun i a =>
          Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) i a).transpose) := by
  ext i j
  simp only [invGramPullback, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

private lemma chartGramMatrix_transition_identities
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p =
        (Matrix.of fun a i =>
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i).transpose *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g β p *
          (Matrix.of fun a i =>
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i) ∧
      (Matrix.of fun i a =>
          Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) i a) *
        (Matrix.of fun a i =>
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i) = 1 := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := Geodesic.Chart.chartTransitionMap (I := I) α β x with hTx_def
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a i => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i with hJ_def
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i a => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx i a with hK_def
  have hx_mem : x ∈ (extChartAt I α) ''
      ((chartAt H α).source ∩ (chartAt H β).source) := by
    refine ⟨p, ⟨hp_α, hp_β⟩, rfl⟩
  have hGram : ∀ k m : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p k m =
        ∑ a, ∑ b, J a k * J b m *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g β p a b := by
    intro k m
    have h := chartGramOnE_eq_sum_chartTransition' (I := I) g α β x hx_mem k m
    have hp_ext_α : p ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hp_α
    have hsymm : (extChartAt I α).symm x = p := by
      rw [hx_def, (extChartAt I α).left_inv hp_ext_α]
    have hp_ext_β : p ∈ (extChartAt I β).source := by
      rw [extChartAt_source (I := I)]; exact hp_β
    have hTx_eq : Tx = extChartAt I β p := by
      rw [hTx_def, hx_def]
      change extChartAt I β ((extChartAt I α).symm (extChartAt I α p)) = _
      rw [(extChartAt I α).left_inv hp_ext_α]
    have hLHS : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k m x = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p k m := by
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def (I := I) g α k m x, hsymm]
    rw [hLHS] at h
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    have hGβ : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β x) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g β p a b := by
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β x),
        ← hTx_def, hTx_eq, (extChartAt I β).left_inv hp_ext_β]
    rw [hGβ]
  have hx_source : x ∈ Geodesic.Chart.chartTransitionSource (I := I) α β :=
    Geodesic.Chart.extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  have hMut : ∀ c i : Fin (Module.finrank ℝ E),
      ∑ a, J a i * K c a = (if c = i then (1 : ℝ) else 0) := by
    intro c i
    have h := Geodesic.Chart.chartTransitionJacobianEntry_mul_sum (I := I) α β hx_source c i
    rw [← hTx_def] at h
    exact h
  constructor
  · rw [Matrix.mul_assoc]
    ext k m
    rw [hGram k m]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  · ext c i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl (fun a _ => mul_comm (K c a) (J a i))]
    exact hMut c i

private theorem chartGramMatrix_mul_invGramPullback [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p *
        invGramPullback (I := I) g α β p = 1 := by
  obtain ⟨hG, hK⟩ :=
    chartGramMatrix_transition_identities (I := I) g α β hp_α hp_β
  have hp_triv_α : p ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change p ∈ (chartAt H α).source; exact hp_α
  have hinv : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p)⁻¹ =
      invGramPullback (I := I) g α β p := by
    rw [Matrix.inv_eq_mul_inv_mul_transpose_of_eq_transpose_mul_mul hG hK,
      Matrix.mul_assoc,
      invGramPullback_eq_mul_chartInvGramMatrix_mul_transpose]
    simp [chartInvGramMatrix]
  calc
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p *
        invGramPullback (I := I) g α β p =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α p)⁻¹ := by
      rw [← hinv]
    _ = 1 := by
      simpa [chartInvGramMatrix] using
        chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hp_triv_α

theorem chartInvGramMatrix_eq_sum_chartTransition [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartInvGramMatrix (I := I) g α p i j =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) i a *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) j b *
        chartInvGramMatrix (I := I) g β p a b := by
  obtain ⟨hG, hK⟩ :=
    chartGramMatrix_transition_identities (I := I) g α β hp_α hp_β
  have hinv : chartInvGramMatrix (I := I) g α p =
      invGramPullback (I := I) g α β p := by
    unfold chartInvGramMatrix
    rw [Matrix.inv_eq_mul_inv_mul_transpose_of_eq_transpose_mul_mul hG hK,
      Matrix.mul_assoc,
      invGramPullback_eq_mul_chartInvGramMatrix_mul_transpose]
    simp [chartInvGramMatrix]
  have hentry := congrFun (congrFun hinv i) j
  rw [hentry]
  rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma mem_overlap_image_of_mem_chartTransitionSource
    (α β : M) {y : E} (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    y ∈ (extChartAt I α) ''
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  obtain ⟨hy_target, hy_pre⟩ := hy
  have hy_pre' : (extChartAt I α).symm y ∈ (extChartAt I β).source := hy_pre
  set p := (extChartAt I α).symm y with hp_def
  have hp_α_ext : p ∈ (extChartAt I α).source := (extChartAt I α).map_target hy_target
  have hp_β_ext : p ∈ (extChartAt I β).source := hy_pre'
  have hp_α : p ∈ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]; exact hp_α_ext
  have hp_β : p ∈ (chartAt H β).source := by
    rw [← extChartAt_source (I := I)]; exact hp_β_ext
  refine ⟨p, ⟨hp_α, hp_β⟩, ?_⟩
  rw [hp_def]
  exact (extChartAt I α).right_inv hy_target

lemma chartGramOnE_eq_sum_chartTransition_on_source [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β)
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j y =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y b j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β y) :=
  chartGramOnE_eq_sum_chartTransition' (I := I) g α β y
    (mem_overlap_image_of_mem_chartTransitionSource (I := I) α β hy) i j

lemma chartTransitionJacobianEntry_contDiffOn [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i)
      (Geodesic.Chart.chartTransitionSource (I := I) α β) := by
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  set evalCoord : (E →L[ℝ] E) →L[ℝ] ℝ :=
    coordCLM.comp
      (ContinuousLinearMap.apply ℝ E ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) with hevalCoord
  have hfun : (fun y => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i) =
      evalCoord ∘ (fun y => (Geodesic.Chart.chartTransitionAt (I := I) α β y : E →L[ℝ] E)) := by
    funext y
    rw [Geodesic.Naturality.chartTransitionAtEntry_def, hevalCoord, hcoordCLM]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  rw [hfun]
  exact evalCoord.contDiff.comp_contDiffOn (Geodesic.Chart.chartTransitionAt_smooth (I := I) α β)

lemma chartTransitionJacobianEntry_differentiableAt [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    DifferentiableAt ℝ
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y := by
  have h_open : IsOpen (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
    Geodesic.Chart.chartTransitionSource_isOpen (I := I) α β
  have hcd : ContDiffOn ℝ ∞
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i)
      (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
    chartTransitionJacobianEntry_contDiffOn (I := I) α β a i
  exact (hcd.contDiffAt (h_open.mem_nhds hy)).differentiableAt (by simp)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_mem_interior_target [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    Geodesic.Chart.chartTransitionMap (I := I) α β y ∈ interior (extChartAt I β).target := by
  have hTy : Geodesic.Chart.chartTransitionMap (I := I) α β y ∈ Geodesic.Chart.chartTransitionSource (I := I) β α :=
    Geodesic.Chart.chartTransitionMap_mapsTo_source (I := I) α β hy
  have hTy_target : Geodesic.Chart.chartTransitionMap (I := I) α β y ∈ (extChartAt I β).target :=
    hTy.1
  rw [(isOpen_extChartAt_target (I := I) β).interior_eq]
  exact hTy_target

lemma partialDeriv_chartGramOnE_comp_chartTransitionMap [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y =
      ∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y c k *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
            (Geodesic.Chart.chartTransitionMap (I := I) α β y) := by
  classical
  set T := Geodesic.Chart.chartTransitionMap (I := I) α β with hT_def
  set Ty := T y with hTy_def
  have hTy_int : Ty ∈ interior (extChartAt I β).target := by
    rw [hTy_def, hT_def]
    exact chartTransitionMap_mem_interior_target (I := I) α β hy
  have hGβ_diff : DifferentiableAt ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) Ty := by
    have hcd : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
        (extChartAt I β).target := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g β a b
    have hcd_int : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
        (interior (extChartAt I β).target) := hcd.mono interior_subset
    exact (hcd_int.contDiffAt
      (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
  have hT_diff : DifferentiableAt ℝ T y := by
    rw [hT_def]; exact Geodesic.Chart.chartTransitionMap_differentiableAt (I := I) α β hy
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  have hcomp_eq :
      (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) =
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) ∘ T := by
    funext z; rw [hT_def]; rfl
  rw [hcomp_eq]
  rw [fderiv_comp y hGβ_diff hT_diff]
  rw [ContinuousLinearMap.comp_apply]
  have hTk : fderiv ℝ T y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
      ∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y c k • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) c := by
    have hexp : Geodesic.Chart.chartTransitionAt (I := I) α β y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
        ∑ c : Fin (Module.finrank ℝ E),
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y c k • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) c := by
      conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr
        (Geodesic.Chart.chartTransitionAt (I := I) α β y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))]
      rfl
    rw [Geodesic.Chart.chartTransitionAt_def] at hexp
    rw [hT_def]
    exact hexp
  rw [hTk]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [map_smul]
  rw [smul_eq_mul]

omit [IsManifold I ∞ M] in
lemma partialDeriv_mul (k : Fin (Module.finrank ℝ E)) (u v : E → ℝ) {y : E}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (fun z => u z * v z) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k u y * v y + u y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k v y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  have hmul : fderiv ℝ (fun z => u z * v z) y =
      u y • fderiv ℝ v y + v y • fderiv ℝ u y := fderiv_mul hu hv
  rw [hmul]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma partialDeriv_chartTransition_pullback_summand [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (a b i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y) *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y b j *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β y) +
      Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) y) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β y) +
      Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y b j *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b
            (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y) := by
  classical
  have hJa : DifferentiableAt ℝ
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hy
  have hJb : DifferentiableAt ℝ
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) y :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β b j hy
  have hG : DifferentiableAt ℝ
      (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b
        (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y := by
    set T := Geodesic.Chart.chartTransitionMap (I := I) α β with hT_def
    have hTy_int : T y ∈ interior (extChartAt I β).target := by
      rw [hT_def]; exact chartTransitionMap_mem_interior_target (I := I) α β hy
    have hGβ_diff : DifferentiableAt ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) (T y) := by
      have hcd : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
          (extChartAt I β).target := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g β a b
      have hcd_int : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
          (interior (extChartAt I β).target) := hcd.mono interior_subset
      exact (hcd_int.contDiffAt
        (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
    have hT_diff : DifferentiableAt ℝ T y := by
      rw [hT_def]; exact Geodesic.Chart.chartTransitionMap_differentiableAt (I := I) α β hy
    exact hGβ_diff.comp y hT_diff
  have hJab : DifferentiableAt ℝ
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) y := hJa.mul hJb
  rw [partialDeriv_mul k _ _ hJab hG]
  rw [partialDeriv_mul k _ _ hJa hJb]
  ring

omit [IsManifold I ∞ M] in
lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (k : Fin (Module.finrank ℝ E)) (f : ι → E → ℝ) {y : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (fun z => ∑ i ∈ s, f i z) y =
      ∑ i ∈ s, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f i) y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_sum hf]
  rw [sum_apply]

omit [IsManifold I ∞ M] in
lemma partialDeriv_double_finset_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (k : Fin (Module.finrank ℝ E)) (f : ι → κ → E → ℝ) {y : E}
    (hf : ∀ a ∈ s, ∀ b ∈ t, DifferentiableAt ℝ (f a b) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (fun z => ∑ a ∈ s, ∑ b ∈ t, f a b z) y =
      ∑ a ∈ s, ∑ b ∈ t, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f a b) y := by
  rw [partialDeriv_finset_sum s k (fun a z => ∑ b ∈ t, f a b z)
    (fun a ha => DifferentiableAt.fun_sum (fun b hb => hf a ha b hb))]
  refine Finset.sum_congr rfl ?_
  intro a ha
  exact partialDeriv_finset_sum t k (fun b z => f a b z) (fun b hb => hf a ha b hb)

theorem partialDeriv_chartGramOnE_eq_sum_chartTransition [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y) *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y b j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β y) +
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) y) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β y) +
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y a i *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y b j *
          (∑ c : Fin (Module.finrank ℝ E),
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β y c k *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
                (Geodesic.Chart.chartTransitionMap (I := I) α β y))) := by
  classical
  have h_open : IsOpen (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
    Geodesic.Chart.chartTransitionSource_isOpen (I := I) α β
  have h_nhds : Geodesic.Chart.chartTransitionSource (I := I) α β ∈ nhds y := h_open.mem_nhds hy
  have h_eventually :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j =ᶠ[nhds y]
        (fun z => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) := by
    filter_upwards [h_nhds] with z hz
    exact chartGramOnE_eq_sum_chartTransition_on_source (I := I) g α β hz i j
  have h_pd_eq : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (fun z => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [h_eventually.fderiv_eq]
  rw [h_pd_eq]
  have hdiff : ∀ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      ∀ b ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      DifferentiableAt ℝ
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y := by
    intro a _ b _
    have hJa : DifferentiableAt ℝ
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y :=
      chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hy
    have hJb : DifferentiableAt ℝ
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) y :=
      chartTransitionJacobianEntry_differentiableAt (I := I) α β b j hy
    have hG : DifferentiableAt ℝ
        (fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b
          (Geodesic.Chart.chartTransitionMap (I := I) α β z)) y := by
      set T := Geodesic.Chart.chartTransitionMap (I := I) α β with hT_def
      have hTy_int : T y ∈ interior (extChartAt I β).target := by
        rw [hT_def]; exact chartTransitionMap_mem_interior_target (I := I) α β hy
      have hGβ_diff : DifferentiableAt ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) (T y) := by
        have hcd : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
            (extChartAt I β).target := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g β a b
        have hcd_int : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
            (interior (extChartAt I β).target) := hcd.mono interior_subset
        exact (hcd_int.contDiffAt
          (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
      have hT_diff : DifferentiableAt ℝ T y := by
        rw [hT_def]; exact Geodesic.Chart.chartTransitionMap_differentiableAt (I := I) α β hy
      exact hGβ_diff.comp y hT_diff
    exact (hJa.mul hJb).mul hG
  rw [partialDeriv_double_finset_sum Finset.univ Finset.univ k
    (fun a b z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i *
      Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j *
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b (Geodesic.Chart.chartTransitionMap (I := I) α β z)) hdiff]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [partialDeriv_chartTransition_pullback_summand (I := I) g α β a b i j k hy]
  rw [partialDeriv_chartGramOnE_comp_chartTransitionMap (I := I) g α β a b k hy]

omit [IsManifold I ∞ M] in
lemma chartCoord_chartTransitionAt (α β : M) (x : E) (v : E)
    (a : Fin (Module.finrank ℝ E)) :
    Geodesic.Equation.chartCoord (E := E) a (Geodesic.Chart.chartTransitionAt (I := I) α β x v) =
      ∑ i : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i * Geodesic.Equation.chartCoord (E := E) i v := by
  classical
  unfold Geodesic.Equation.chartCoord Geodesic.Naturality.chartTransitionAtEntry
  have hexp : Geodesic.Chart.chartTransitionAt (I := I) α β x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v i •
          Geodesic.Chart.chartTransitionAt (I := I) α β x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) := by
    conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul]
  rw [hexp, map_sum]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

def chartTransitionSecondDerivCorrection (α β : M) (v w : E) (x : E) : E :=
  ∑ k : Fin (Module.finrank ℝ E),
    (∑ c : Fin (Module.finrank ℝ E),
      Geodesic.Naturality.chartTransitionAtEntry (I := I) β α (Geodesic.Chart.chartTransitionMap (I := I) α β x) k c *
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x *
            Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w)) •
      DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k

omit [IsManifold I ∞ M] in
@[simp] lemma chartTransitionSecondDerivCorrection_def
    (α β : M) (v w : E) (x : E) :
    chartTransitionSecondDerivCorrection (I := I) α β v w x =
      ∑ k : Fin (Module.finrank ℝ E),
        (∑ c : Fin (Module.finrank ℝ E),
          Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β x) k c *
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x *
                Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := rfl

lemma partialDeriv_chartTransitionJacobianEntry_swap [I.Boundaryless]
    (α β : M) (a i l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a l) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y := by
  classical
  set T := Geodesic.Chart.chartTransitionMap (I := I) α β with hT_def
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  have h_open : IsOpen (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
    Geodesic.Chart.chartTransitionSource_isOpen (I := I) α β
  have hcontDiffAt : ContDiffAt ℝ ∞ T y := by
    rw [hT_def]; exact Geodesic.Chart.chartTransitionMap_contDiffAt (I := I) α β hy
  have hsymm : IsSymmSndFDerivAt ℝ T y := by
    refine ContDiffAt.isSymmSndFDerivAt hcontDiffAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have hsmooth_on : ContDiffOn ℝ ∞ T (Geodesic.Chart.chartTransitionSource (I := I) α β) := by
    rw [hT_def]; exact Geodesic.Chart.chartTransitionMap_contDiffOn (I := I) α β
  have hT_diff : DifferentiableAt ℝ (fderiv ℝ T) y := by
    have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ T)
        (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
      hsmooth_on.fderiv_of_isOpen h_open (by rw [ENat.coe_top_add_one])
    exact (hfderiv_smooth.contDiffAt (h_open.mem_nhds hy)).differentiableAt (by simp)
  have hkey : ∀ p q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a q) y =
        coordCLM ((fderiv ℝ (fderiv ℝ T) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) p))
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) q)) := by
    intro p q
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    set L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      coordCLM.comp (ContinuousLinearMap.apply ℝ E ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) q)) with hL
    have hcomp_eq : (fun z : E =>
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a q) = L ∘ (fderiv ℝ T) := by
      funext z
      rw [Geodesic.Naturality.chartTransitionAtEntry_def, hL, hcoordCLM]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, Geodesic.Chart.chartTransitionAt_def, hT_def]
    rw [hcomp_eq, fderiv_comp y L.differentiableAt hT_diff]
    rw [ContinuousLinearMap.comp_apply, L.fderiv]
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hkey i l, hkey l i]
  rw [hsymm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)]

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_extChartAt_symm
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source) :
    (extChartAt I β).symm
        (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) = p := by
  rw [Geodesic.Chart.chartTransitionMap_apply_extChartAt (I := I) α β hp_α]
  have hp_β_source : p ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hp_β
  exact (extChartAt I β).left_inv hp_β_source

lemma chartInvGramBeta_mul_chartGramOnE_diag
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (c b : Fin (Module.finrank ℝ E)) :
    ∑ d : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g β p c d *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) =
      (if c = b then (1 : ℝ) else 0) := by
  classical
  have hp_triv_β : p ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    change p ∈ (chartAt H β).source; exact hp_β
  have hsymm : (extChartAt I β).symm
      (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) = p :=
    chartTransitionMap_extChartAt_symm (I := I) α β hp_α hp_β
  have hG : ∀ d : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g β p d b := by
    intro d
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hsymm]
  rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) =>
    congrArg (fun t => chartInvGramMatrix (I := I) g β p c d * t) (hG d))]
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g β hp_triv_β
  have := congrFun (congrFun hmul c) b
  rw [Matrix.mul_apply] at this
  rw [this, Matrix.one_apply]

lemma chartChristoffelNumerator_transitionIdentity [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j d : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) l d *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) (extChartAt I α p) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) (extChartAt I α p) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) (extChartAt I α p)) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b)
              (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d a)
              (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b)
              (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p))) *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) b j) +
      2 * ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j)
              (extChartAt I α p) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := Geodesic.Chart.chartTransitionMap (I := I) α β x with hTx_def
  have hx_source : x ∈ Geodesic.Chart.chartTransitionSource (I := I) α β :=
    Geodesic.Chart.extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a r => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a r with hJ
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun l c => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c with hK
  set dJ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun t a r => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) t
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a r) x with hdJ
  set Gb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b Tx with hGb
  set dGb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun t a b => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) t (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) Tx with hdGb
  have hFR : ∀ a d : Fin (Module.finrank ℝ E),
      ∑ l, J a l * K l d = (if a = d then (1 : ℝ) else 0) := by
    intro a d
    have h := Geodesic.Chart.chartTransitionJacobianEntry_forward_reverse_collapse (I := I) α β hp_α hp_β a d
    simpa [hJ, hK, hx_def, hTx_def] using h
  have hGbsymm : ∀ a b : Fin (Module.finrank ℝ E), Gb a b = Gb b a := by
    intro a b; rw [hGb]; exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g β a b Tx
  have hSchwarz : ∀ t a r : Fin (Module.finrank ℝ E), dJ t a r = dJ r a t := by
    intro t a r
    rw [hdJ]
    exact partialDeriv_chartTransitionJacobianEntry_swap (I := I) α β a t r hx_source
  have hDG : ∀ t r s : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) t (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α r s) x =
        ∑ a, ∑ b, (dJ t a r * J b s * Gb a b
          + J a r * dJ t b s * Gb a b
          + J a r * J b s * (∑ c, J c t * dGb c a b)) := by
    intro t r s
    have h := partialDeriv_chartGramOnE_eq_sum_chartTransition (I := I) g α β r s t hx_source
    rw [h]
  have hCol : ∀ (W : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ),
      ∑ l, ∑ a, ∑ b, (K l d * J a l) * W a b = ∑ b, W d b := by
    intro W
    have hreorder :
        (∑ l, ∑ a, ∑ b, (K l d * J a l) * W a b) =
          ∑ a, ∑ b, ∑ l, (K l d * J a l) * W a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
    rw [hreorder]
    have hinner : ∀ a b : Fin (Module.finrank ℝ E),
        (∑ l, (K l d * J a l) * W a b) =
          (if a = d then (1 : ℝ) else 0) * W a b := by
      intro a b
      rw [← Finset.sum_mul]
      congr 1
      rw [← hFR a d]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => hinner a b))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_; intro b _
    rw [Finset.sum_eq_single d]
    · rw [ite_eq_left rfl, one_mul]
    · intro a _ ha; rw [ite_eq_right ha, zero_mul]
    · intro hd; exact absurd (Finset.mem_univ d) hd
  set Acoef : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun t a => ∑ l, K l d * dJ t a l with hAcoef
  set A1 : ℝ := ∑ a, ∑ b, Acoef i a * J b j * Gb a b with hA1
  set A2 : ℝ := ∑ a, ∑ b, Acoef j a * J b i * Gb a b with hA2
  set BB : ℝ := ∑ b, Gb d b * dJ i b j with hBB
  set C1 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb a d b with hC1
  set C2 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb b d a with hC2
  set C3 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb d a b with hC3
  have hTerm1 :
      (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x) =
        A1 + BB + C1 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x =
        (∑ a, ∑ b, K l d * (dJ i a l * J b j * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (dJ i b j * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (J b j * (∑ c, J c i * dGb c a b))) := by
      intro l
      rw [hDG i l j, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    · rw [hBB]
      have := hCol (fun a b => dJ i b j * Gb a b)
      rw [this]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    · rw [hC1]
      have := hCol (fun a b => J b j * (∑ c, J c i * dGb c a b))
      rw [this]
      rw [show (∑ b, J b j * (∑ c, J c i * dGb c d b)) =
            ∑ b, ∑ c, J c i * J b j * dGb c d b from by
        refine Finset.sum_congr rfl ?_; intro b _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro c _
        ring]
      rw [Finset.sum_comm]
  have hTerm2 :
      (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x) =
        A2 + BB + C2 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x =
        (∑ a, ∑ b, K l d * (dJ j a l * J b i * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (dJ j b i * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (J b i * (∑ c, J c j * dGb c a b))) := by
      intro l
      rw [hDG j l i, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    · rw [hBB]
      have := hCol (fun a b => dJ j b i * Gb a b)
      rw [this]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hSchwarz j b i]
      ring
    · rw [hC2]
      have := hCol (fun a b => J b i * (∑ c, J c j * dGb c a b))
      rw [this]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
  have hTerm3 :
      (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x) =
        A1 + A2 + C3 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x =
        (∑ a, ∑ b, K l d * (dJ l a i * J b j * Gb a b))
          + (∑ a, ∑ b, K l d * (J a i * dJ l b j * Gb a b))
          + (∑ a, ∑ b, J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b)) := by
      intro l
      rw [hDG l i j, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [show J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b) =
            K l d * (J a i * J b j * (∑ c, J c l * dGb c a b)) from by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro c _
        ring]
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      rw [hSchwarz l a i]
      ring
    · rw [hA2]
      rw [show (∑ l, ∑ a, ∑ b, K l d * (J a i * dJ l b j * Gb a b)) =
            ∑ a, ∑ b, (∑ l, K l d * dJ j b l) * J a i * Gb a b from by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_; intro l _
        rw [hSchwarz l b j]; ring]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef, hGbsymm b a]
    · rw [hC3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [show (∑ l, J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b)) =
            J a i * J b j * (∑ c, (∑ l, K l d * J c l) * dGb c a b) from by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro c _
        rw [Finset.sum_mul]]
      congr 1
      rw [Finset.sum_eq_single d]
      · rw [show (∑ l, K l d * J d l) = (if d = d then (1 : ℝ) else 0) from by
          rw [← hFR d d]; refine Finset.sum_congr rfl ?_; intro l _; ring]
        rw [ite_eq_left rfl, one_mul]
      · intro c _ hc
        rw [show (∑ l, K l d * J c l) = (if c = d then (1 : ℝ) else 0) from by
          rw [← hFR c d]; refine Finset.sum_congr rfl ?_; intro l _; ring]
        rw [ite_eq_right hc, zero_mul]
      · intro hd; exact absurd (Finset.mem_univ d) hd
  have hSigma :
      (∑ l, K l d *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) =
        2 * BB + (C1 + C2 - C3) := by
    rw [show (∑ l, K l d *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) =
        (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x)
          + (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x)
          - (∑ l, K l d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x) from by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_; intro l _; ring]
    rw [hTerm1, hTerm2, hTerm3]
    ring
  rw [show (∑ l, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l d *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) =
      (∑ l, K l d *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) from rfl]
  rw [hSigma]
  have hRHS_S :
      (∑ a, ∑ b, (dGb a d b + dGb b d a - dGb d a b) * J a i * J b j) =
        C1 + C2 - C3 := by
    rw [hC1, hC2, hC3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_; intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_; intro b _
    ring
  rw [show (∑ a, ∑ b,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b) Tx +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d a) Tx -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) Tx) *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j) =
      (∑ a, ∑ b, (dGb a d b + dGb b d a - dGb d a b) * J a i * J b j) from rfl]
  rw [hRHS_S]
  rw [show (2 * ∑ b, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b Tx *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x) =
      2 * BB from rfl]
  ring

theorem chartChristoffel_transform [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j k : Fin (Module.finrank ℝ E)) :
    ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α p) =
      (∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) k c *
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c
                (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) *
              Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i *
              Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) b j)) +
      (∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) k c *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j)
            (extChartAt I α p)) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := Geodesic.Chart.chartTransitionMap (I := I) α β x with hTx_def
  have hsymm_α : (extChartAt I α).symm x = p := by
    rw [hx_def]
    have hp_ext_α : p ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hp_α
    exact (extChartAt I α).left_inv hp_ext_α
  have hsymm_β : (extChartAt I β).symm Tx = p := by
    rw [hTx_def, hx_def]
    exact chartTransitionMap_extChartAt_symm (I := I) α β hp_α hp_β
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun l c => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c with hK
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a r => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a r with hJ
  set Gbinv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun c d => chartInvGramMatrix (I := I) g β p c d with hGbinv
  set Gb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b Tx with hGb
  set S : Fin (Module.finrank ℝ E) → ℝ :=
    fun l => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x with hS
  set Sbar : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun a b d => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d b) Tx +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β d a) Tx -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g β a b) Tx with hSbar
  set dJ : Fin (Module.finrank ℝ E) → ℝ :=
    fun c => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x with hdJ
  have hGammaBar : ∀ a b c : Fin (Module.finrank ℝ E),
      ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx =
        (1 / 2 : ℝ) * ∑ d, Gbinv c d * Sbar a b d := by
    intro a b c
    rw [ChartBridge.chartChristoffel_def, hsymm_β]
  have hDiag : ∀ c b : Fin (Module.finrank ℝ E),
      ∑ d, Gbinv c d * Gb d b = (if c = b then (1 : ℝ) else 0) := by
    intro c b
    have h := chartInvGramBeta_mul_chartGramOnE_diag (I := I) g α β hp_α hp_β c b
    simpa [hGbinv, hGb, hx_def, hTx_def] using h
  have hRaw : ∀ d : Fin (Module.finrank ℝ E),
      ∑ l, K l d * S l =
        (∑ a, ∑ b, Sbar a b d * J a i * J b j)
          + 2 * ∑ b, Gb d b *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x := by
    intro d
    have h := chartChristoffelNumerator_transitionIdentity (I := I) g α β hp_α hp_β i j d
    rw [hK, hS]
    rw [show (∑ l, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l d *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) =
        ∑ l, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)) l d *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) (extChartAt I α p) +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) (extChartAt I α p) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) (extChartAt I α p)) from rfl]
    rw [h, hSbar, hGb]
  have hMaster : ∀ c : Fin (Module.finrank ℝ E),
      (1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l) =
        (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx * J a i * J b j)
          + dJ c := by
    intro c
    rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) =>
      congrArg (fun t => Gbinv c d * t) (hRaw d))]
    rw [show (∑ d, Gbinv c d * ((∑ a, ∑ b, Sbar a b d * J a i * J b j)
          + 2 * ∑ b, Gb d b *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x)) =
        (∑ d, Gbinv c d * (∑ a, ∑ b, Sbar a b d * J a i * J b j))
          + (∑ d, Gbinv c d * (2 * ∑ b, Gb d b *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x)) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro d _; ring]
    rw [mul_add]
    congr 1
    · have hLHS : (1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ a, ∑ b, Sbar a b d * J a i * J b j) =
          ∑ d, ∑ a, ∑ b, (1 / 2 : ℝ) * (Gbinv c d * Sbar a b d * J a i * J b j) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro d _
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        ring
      have hRHS : (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx * J a i * J b j) =
          ∑ a, ∑ b, ∑ d, (1 / 2 : ℝ) * (Gbinv c d * Sbar a b d * J a i * J b j) := by
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        rw [hGammaBar a b c]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro d _
        ring
      rw [hLHS, hRHS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
    · rw [hdJ]
      rw [show (∑ d, Gbinv c d * (2 * ∑ b, Gb d b *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x)) =
          2 * ∑ b, (∑ d, Gbinv c d * Gb d b) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x from by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        refine Finset.sum_congr rfl ?_; intro d _
        ring]
      rw [Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) =>
        show (∑ d, Gbinv c d * Gb d b) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x =
          (if c = b then DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x else 0) from by
          rw [hDiag c b]
          by_cases h : c = b
          · rw [ite_eq_left h, ite_eq_left h, one_mul]
          · rw [ite_eq_right h, ite_eq_right h, zero_mul])]
      rw [Finset.sum_ite_eq Finset.univ c
        (fun b => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z b j) x)]
      rw [ite_eq_left (Finset.mem_univ c)]
      ring
  rw [ChartBridge.chartChristoffel_def, hsymm_α]
  rw [show ((1 / 2 : ℝ) * ∑ l, chartInvGramMatrix (I := I) g α p k l *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x)) =
      ∑ c, K k c * ((1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l)) from by
    rw [Finset.mul_sum]
    have hExpand : ∀ l, (1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g α p k l * S l) =
        ∑ c, ∑ d, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l := by
      intro l
      rw [chartInvGramMatrix_eq_sum_chartTransition (I := I) g α β hp_α hp_β k l]
      rw [← hx_def, ← hTx_def]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro c _
      refine Finset.sum_congr rfl ?_; intro d _
      rw [hK, hGbinv]
      ring
    rw [show (∑ l, (1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g α p k l *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x))) =
          ∑ l, ∑ c, ∑ d, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l from by
      refine Finset.sum_congr rfl ?_; intro l _
      rw [show chartInvGramMatrix (I := I) g α p k l *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) x +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) x -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) x) =
          chartInvGramMatrix (I := I) g α p k l * S l from rfl]
      rw [hExpand l]]
    rw [show (∑ c, K k c * ((1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l))) =
          ∑ c, ∑ d, ∑ l, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l from by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro c _
      refine Finset.sum_congr rfl ?_; intro d _
      refine Finset.sum_congr rfl ?_; intro l _
      ring]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_; intro c _
    rw [Finset.sum_comm]]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => K k c * t) (hMaster c))]
  rw [show (∑ c, K k c *
        ((∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx * J a i * J b j) + dJ c)) =
      (∑ c, K k c * (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx * J a i * J b j))
        + (∑ c, K k c * dJ c) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_; intro c _; ring]

private lemma sum5_reorder {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j) =
      ∑ i, ∑ j, ∑ c, ∑ a, ∑ b, F c a b i j := by
  classical
  have hi : (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j)
      = ∑ i, ∑ c, ∑ a, ∑ b, ∑ j, F c a b i j := by
    have s1 : (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j)
        = ∑ c, ∑ a, ∑ i, ∑ b, ∑ j, F c a b i j := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
    have s2 : (∑ c, ∑ a, ∑ i, ∑ b, ∑ j, F c a b i j)
        = ∑ c, ∑ i, ∑ a, ∑ b, ∑ j, F c a b i j := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_comm]
    have s3 : (∑ c, ∑ i, ∑ a, ∑ b, ∑ j, F c a b i j)
        = ∑ i, ∑ c, ∑ a, ∑ b, ∑ j, F c a b i j := by
      rw [Finset.sum_comm]
    rw [s1, s2, s3]
  rw [hi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have t1 : (∑ c, ∑ a, ∑ b, ∑ j, F c a b i j)
      = ∑ c, ∑ a, ∑ j, ∑ b, F c a b i j := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  have t2 : (∑ c, ∑ a, ∑ j, ∑ b, F c a b i j)
      = ∑ c, ∑ j, ∑ a, ∑ b, F c a b i j := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
  have t3 : (∑ c, ∑ j, ∑ a, ∑ b, F c a b i j)
      = ∑ j, ∑ c, ∑ a, ∑ b, F c a b i j := by
    rw [Finset.sum_comm]
  rw [t1, t2, t3]

private lemma sum3_reorder {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ c, ∑ i, ∑ j, F c i j) = ∑ i, ∑ j, ∑ c, F c i j := by
  classical
  have hi : (∑ c, ∑ i, ∑ j, F c i j) = ∑ i, ∑ c, ∑ j, F c i j := by
    rw [Finset.sum_comm]
  rw [hi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

private lemma chartTransitionContractionReorderMain
    {n : ℕ} (K : Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (J : Fin n → Fin n → ℝ) (vi wj : Fin n → ℝ) :
    (∑ c, K c *
        (∑ a, ∑ b, Γ a b c *
          (∑ i, J a i * vi i) * (∑ j, J b j * wj j))) =
      ∑ i, ∑ j, (∑ c, K c *
        (∑ a, ∑ b, Γ a b c * J a i * J b j)) * vi i * wj j := by
  classical
  have hLHS : (∑ c, K c *
        (∑ a, ∑ b, Γ a b c *
          (∑ i, J a i * vi i) * (∑ j, J b j * wj j))) =
      ∑ c, ∑ a, ∑ b, ∑ i, ∑ j,
        K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_assoc (Γ a b c), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hRHS : (∑ i, ∑ j, (∑ c, K c *
        (∑ a, ∑ b, Γ a b c * J a i * J b j)) * vi i * wj j) =
      ∑ i, ∑ j, ∑ c, ∑ a, ∑ b,
        K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hLHS, hRHS]
  exact sum5_reorder
    (fun c a b i j => K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)))

private lemma chartTransitionContractionReorderCorrection
    {n : ℕ} (K : Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (vi wj : Fin n → ℝ) :
    (∑ c, K c *
        (∑ i, ∑ j, D c i j * vi i * wj j)) =
      ∑ i, ∑ j, (∑ c, K c * D c i j) * vi i * wj j := by
  classical
  have hLHS : (∑ c, K c *
        (∑ i, ∑ j, D c i j * vi i * wj j)) =
      ∑ c, ∑ i, ∑ j, K c * (D c i j * vi i * wj j) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have hRHS : (∑ i, ∑ j, (∑ c, K c * D c i j) * vi i * wj j) =
      ∑ i, ∑ j, ∑ c, K c * (D c i j * vi i * wj j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [hLHS, hRHS]
  exact sum3_reorder (fun c i j => K c * (D c i j * vi i * wj j))

theorem chartChristoffelContraction_transform [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (v w : E) :
    Geodesic.Equation.chartChristoffelContraction (I := I) g α v w (extChartAt I α p) =
      Geodesic.Chart.chartTransitionAt (I := I) β α
          (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p))
          (Geodesic.Equation.chartChristoffelContraction (I := I) g β
            (Geodesic.Chart.chartTransitionAt (I := I) α β (extChartAt I α p) v)
            (Geodesic.Chart.chartTransitionAt (I := I) α β (extChartAt I α p) w)
            (Geodesic.Chart.chartTransitionMap (I := I) α β (extChartAt I α p)))
        + chartTransitionSecondDerivCorrection (I := I) α β v w
            (extChartAt I α p) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := Geodesic.Chart.chartTransitionMap (I := I) α β x with hTx_def
  set Jv := Geodesic.Chart.chartTransitionAt (I := I) α β x v with hJv
  set Jw := Geodesic.Chart.chartTransitionAt (I := I) α β x w with hJw
  refine (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).ext_elem (fun l => ?_)
  change Geodesic.Equation.chartCoord (E := E) l
      (Geodesic.Equation.chartChristoffelContraction (I := I) g α v w x) =
    Geodesic.Equation.chartCoord (E := E) l
      (Geodesic.Chart.chartTransitionAt (I := I) β α Tx
          (Geodesic.Equation.chartChristoffelContraction (I := I) g β Jv Jw Tx)
        + chartTransitionSecondDerivCorrection (I := I) α β v w x)
  rw [ParallelTransport.chartCoord_chartChristoffelContraction (I := I) g α v w x l]
  have hcoord_add : ∀ a b : E,
      Geodesic.Equation.chartCoord (E := E) l (a + b) =
        Geodesic.Equation.chartCoord (E := E) l a + Geodesic.Equation.chartCoord (E := E) l b := by
    intro a b; simp [Geodesic.Equation.chartCoord, map_add]
  rw [hcoord_add]
  rw [chartCoord_chartTransitionAt (I := I) β α Tx
    (Geodesic.Equation.chartChristoffelContraction (I := I) g β Jv Jw Tx) l]
  have hcorr : Geodesic.Equation.chartCoord (E := E) l
      (chartTransitionSecondDerivCorrection (I := I) α β v w x) =
      ∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x *
              Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w) := by
    rw [chartTransitionSecondDerivCorrection_def, Geodesic.Equation.chartCoord, map_sum,
      Finsupp.finsetSum_apply]
    rw [← hTx_def]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self_apply l l, ite_eq_left rfl, mul_one]
    · intro k _ hkl
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self_apply k l, ite_eq_right hkl, mul_zero]
  rw [hcorr]
  have hinner : ∀ c : Fin (Module.finrank ℝ E),
      Geodesic.Equation.chartCoord (E := E) c
          (Geodesic.Equation.chartChristoffelContraction (I := I) g β Jv Jw Tx) =
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx *
            (∑ i, Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
              Geodesic.Equation.chartCoord (E := E) i v) *
            (∑ j, Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j *
              Geodesic.Equation.chartCoord (E := E) j w) := by
    intro c
    rw [ParallelTransport.chartCoord_chartChristoffelContraction (I := I) g β Jv Jw Tx c]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hJv, hJw,
      chartCoord_chartTransitionAt (I := I) α β x v a,
      chartCoord_chartTransitionAt (I := I) α β x w b]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c * t)
      (hinner c))]
  have htrans : ∀ i j : Fin (Module.finrank ℝ E),
      ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l x =
        (∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
          (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
            Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j)) +
        (∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x) := by
    intro i j
    rw [hx_def, hTx_def]
    exact chartChristoffel_transform (I := I) g α β hp_α hp_β i j l
  calc
    (∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l x *
        Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w)
      = ∑ i, ∑ j,
          (((∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
            (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx *
              Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
              Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j)) +
          (∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x))
            * Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [htrans i j]
    _ = (∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
            (∑ a, ∑ b, ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx *
              (∑ i, Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i *
                Geodesic.Equation.chartCoord (E := E) i v) *
              (∑ j, Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x b j *
                Geodesic.Equation.chartCoord (E := E) j w)))
        + (∑ c, Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c *
            (∑ i, ∑ j,
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x *
                Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w)) := by
        rw [chartTransitionContractionReorderMain
              (fun c => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c)
              (fun a b c => ChartBridge.Christoffel.chartChristoffel (I := I) g β a b c Tx)
              (fun a i => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a i)
              (fun i => Geodesic.Equation.chartCoord (E := E) i v)
              (fun j => Geodesic.Equation.chartCoord (E := E) j w)]
        rw [chartTransitionContractionReorderCorrection
              (fun c => Geodesic.Naturality.chartTransitionAtEntry (I := I) β α Tx l c)
              (fun c i j => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z c j) x)
              (fun i => Geodesic.Equation.chartCoord (E := E) i v)
              (fun j => Geodesic.Equation.chartCoord (E := E) j w)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring

omit [IsManifold I ∞ M] in
lemma fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv
    (α β : M) (a i : Fin (Module.finrank ℝ E)) (y v : E) :
    fderiv ℝ (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y v =
      ∑ k : Fin (Module.finrank ℝ E),
        Geodesic.Equation.chartCoord (E := E) k v *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      Geodesic.Equation.chartCoord (E := E) k v • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

theorem chartTransitionJacobianEntry_comp_hasDerivAt [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E))
    {cE : ℝ → E} {cE' : ℝ → E} {t : ℝ}
    (hc : HasDerivAt cE (cE' t) t)
    (hmem : cE t ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    HasDerivAt (fun s => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (cE s) a i)
      (∑ k : Fin (Module.finrank ℝ E),
        Geodesic.Equation.chartCoord (E := E) k (cE' t) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) (cE t)) t := by
  classical
  have hdiff : DifferentiableAt ℝ
      (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) (cE t) :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hmem
  have hchain : HasDerivAt
      (fun s => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (cE s) a i)
      (fderiv ℝ (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) (cE t)
        (cE' t)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hc
  rw [fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv (I := I) α β a i] at hchain
  exact hchain

theorem chartCoord_chartTransitionAt_comp_hasDerivAt [I.Boundaryless]
    (α β : M) (a : Fin (Module.finrank ℝ E)) (v : E)
    {cE : ℝ → E} {cE' : ℝ → E} {t : ℝ}
    (hc : HasDerivAt cE (cE' t) t)
    (hmem : cE t ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) :
    HasDerivAt
      (fun s => Geodesic.Equation.chartCoord (E := E) a (Geodesic.Chart.chartTransitionAt (I := I) α β (cE s) v))
      (∑ i : Fin (Module.finrank ℝ E),
        (∑ k : Fin (Module.finrank ℝ E),
          Geodesic.Equation.chartCoord (E := E) k (cE' t) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) (cE t)) *
          Geodesic.Equation.chartCoord (E := E) i v) t := by
  classical
  have hfun : (fun s => Geodesic.Equation.chartCoord (E := E) a
        (Geodesic.Chart.chartTransitionAt (I := I) α β (cE s) v)) =
      (fun s => ∑ i : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (cE s) a i *
          Geodesic.Equation.chartCoord (E := E) i v) := by
    funext s
    rw [chartCoord_chartTransitionAt (I := I) α β (cE s) v a]
  rw [hfun]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hJ : HasDerivAt (fun s => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β (cE s) a i)
      (∑ k : Fin (Module.finrank ℝ E),
        Geodesic.Equation.chartCoord (E := E) k (cE' t) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a i) (cE t)) t :=
    chartTransitionJacobianEntry_comp_hasDerivAt (I := I) α β a i hc hmem
  simpa using hJ.mul_const (Geodesic.Equation.chartCoord (E := E) i v)

lemma chartCoord_fderiv_chartTransitionAt [I.Boundaryless]
    (α β : M) {x : E} (hx : x ∈ Geodesic.Chart.chartTransitionSource (I := I) α β)
    (a : Fin (Module.finrank ℝ E)) (v w : E) :
    Geodesic.Equation.chartCoord (E := E) a
        ((fderiv ℝ (fun z => Geodesic.Chart.chartTransitionAt (I := I) α β z) x v) w) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j) x *
          Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w := by
  classical
  set A : E → (E →L[ℝ] E) := fun z => Geodesic.Chart.chartTransitionAt (I := I) α β z with hA
  have hcA : DifferentiableAt ℝ A x := by
    have h_open : IsOpen (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
      Geodesic.Chart.chartTransitionSource_isOpen (I := I) α β
    have hcd : ContDiffOn ℝ ∞
        (fun z => (Geodesic.Chart.chartTransitionAt (I := I) α β z : E →L[ℝ] E))
        (Geodesic.Chart.chartTransitionSource (I := I) α β) :=
      Geodesic.Chart.chartTransitionAt_smooth (I := I) α β
    exact (hcd.contDiffAt (h_open.mem_nhds hx)).differentiableAt (by simp)
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  set eval : (E →L[ℝ] E) →L[ℝ] ℝ :=
    coordCLM.comp (ContinuousLinearMap.apply ℝ E w) with heval
  have hstep1 :
      Geodesic.Equation.chartCoord (E := E) a ((fderiv ℝ A x v) w) = eval (fderiv ℝ A x v) := by
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      hcoordCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    rfl
  have hstep2 : eval (fderiv ℝ A x v) = fderiv ℝ (fun z => eval (A z)) x v := by
    have hcomp_hasD : HasFDerivAt (fun z => eval (A z))
        (eval.comp (fderiv ℝ A x)) x :=
      eval.hasFDerivAt.comp x hcA.hasFDerivAt
    rw [hcomp_hasD.fderiv]
    rfl
  have heval_eq : (fun z => eval (A z)) =
      (fun z => ∑ j : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j * Geodesic.Equation.chartCoord (E := E) j w) := by
    funext z
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hA,
      hcoordCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    change Geodesic.Equation.chartCoord (E := E) a (Geodesic.Chart.chartTransitionAt (I := I) α β z w) = _
    exact chartCoord_chartTransitionAt (I := I) α β z w a
  rw [hstep1, hstep2, heval_eq]
  have hsum_fderiv :
      fderiv ℝ (fun z => ∑ j : Fin (Module.finrank ℝ E),
          Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j * Geodesic.Equation.chartCoord (E := E) j w) x v =
        ∑ j : Fin (Module.finrank ℝ E),
          fderiv ℝ (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j *
            Geodesic.Equation.chartCoord (E := E) j w) x v := by
    have hdiff : ∀ j : Fin (Module.finrank ℝ E),
        DifferentiableAt ℝ (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j *
          Geodesic.Equation.chartCoord (E := E) j w) x := by
      intro j
      exact (chartTransitionJacobianEntry_differentiableAt (I := I) α β a j hx).mul_const _
    rw [fderiv_fun_sum (fun j _ => hdiff j)]
    rw [sum_apply]
  rw [hsum_fderiv]
  have hLHS_expand :
      (∑ j : Fin (Module.finrank ℝ E),
          fderiv ℝ (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j *
            Geodesic.Equation.chartCoord (E := E) j w) x v) =
        ∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z a j) x *
            Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fderiv_mul_const (chartTransitionJacobianEntry_differentiableAt (I := I) α β a j hx) _]
    rw [smul_apply, smul_eq_mul]
    rw [fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv (I := I) α β a j x v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hLHS_expand]
  rw [Finset.sum_comm]

lemma fderiv_chartTransitionAt_apply_eq_pushCorrection [I.Boundaryless]
    (α β : M) {x : E} (hx : x ∈ Geodesic.Chart.chartTransitionSource (I := I) α β) (v w : E) :
    (fderiv ℝ (fun z => Geodesic.Chart.chartTransitionAt (I := I) α β z) x v) w =
      Geodesic.Chart.chartTransitionAt (I := I) α β x
        (chartTransitionSecondDerivCorrection (I := I) α β v w x) := by
  classical
  refine (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).ext_elem (fun a => ?_)
  change Geodesic.Equation.chartCoord (E := E) a
      ((fderiv ℝ (fun z => Geodesic.Chart.chartTransitionAt (I := I) α β z) x v) w) =
    Geodesic.Equation.chartCoord (E := E) a
      (Geodesic.Chart.chartTransitionAt (I := I) α β x
        (chartTransitionSecondDerivCorrection (I := I) α β v w x))
  rw [chartCoord_fderiv_chartTransitionAt (I := I) α β hx a v w]
  rw [chartCoord_chartTransitionAt (I := I) α β x
    (chartTransitionSecondDerivCorrection (I := I) α β v w x) a]
  have hcorrCoord : ∀ c : Fin (Module.finrank ℝ E),
      Geodesic.Equation.chartCoord (E := E) c
          (chartTransitionSecondDerivCorrection (I := I) α β v w x) =
        ∑ d : Fin (Module.finrank ℝ E),
          Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
            (Geodesic.Chart.chartTransitionMap (I := I) α β x) c d *
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z d j) x *
                Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w) := by
    intro c
    rw [chartTransitionSecondDerivCorrection_def, Geodesic.Equation.chartCoord, map_sum,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self_apply c c, ite_eq_left rfl, mul_one]
    · intro k _ hkc
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self_apply k c, ite_eq_right hkc, mul_zero]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a c * t) (hcorrCoord c))]
  set D : Fin (Module.finrank ℝ E) → ℝ := fun d =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun z => Geodesic.Naturality.chartTransitionAtEntry (I := I) α β z d j) x *
        Geodesic.Equation.chartCoord (E := E) i v * Geodesic.Equation.chartCoord (E := E) j w with hD_def
  symm
  calc
    (∑ c : Fin (Module.finrank ℝ E),
        Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a c *
          (∑ d : Fin (Module.finrank ℝ E),
            Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
              (Geodesic.Chart.chartTransitionMap (I := I) α β x) c d * D d))
        = ∑ d : Fin (Module.finrank ℝ E),
            (∑ c : Fin (Module.finrank ℝ E),
              Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a c *
                Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
                  (Geodesic.Chart.chartTransitionMap (I := I) α β x) c d) * D d := by
          rw [show (∑ c : Fin (Module.finrank ℝ E),
                Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a c *
                  (∑ d : Fin (Module.finrank ℝ E),
                    Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
                      (Geodesic.Chart.chartTransitionMap (I := I) α β x) c d * D d)) =
              ∑ c : Fin (Module.finrank ℝ E), ∑ d : Fin (Module.finrank ℝ E),
                Geodesic.Naturality.chartTransitionAtEntry (I := I) α β x a c *
                  (Geodesic.Naturality.chartTransitionAtEntry (I := I) β α
                    (Geodesic.Chart.chartTransitionMap (I := I) α β x) c d * D d) from by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.mul_sum]]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          ring
    _ = ∑ d : Fin (Module.finrank ℝ E),
            (if a = d then (1 : ℝ) else 0) * D d := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Geodesic.Chart.chartTransitionJacobianEntry_reverse_mul_sum (I := I) α β hx a d]
    _ = D a := by
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
          · rw [ite_eq_left rfl, one_mul]
          · intro k _ hka
            rw [ite_eq_right (fun h => hka h.symm), zero_mul]




end DifferentialGeometry.Geometry.Connection.MetricCompatibility.Chart
