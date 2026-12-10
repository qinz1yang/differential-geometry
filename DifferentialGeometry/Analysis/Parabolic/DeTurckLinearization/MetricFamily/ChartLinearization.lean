module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol.SecondOrder
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.PrincipalSymbol
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
public import DifferentialGeometry.Analysis.Calculus.MixedDerivative
public import DifferentialGeometry.Analysis.Calculus.MatrixRiccati
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold BigOperators Matrix.Norms.Operator

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily



open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation
open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci
open DifferentialGeometry.Analysis.Calculus.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_fderiv_comm
    (Φ : ℝ × E → ℝ) (y₀ : E) (v : E)
    (hΦ : ContDiffAt ℝ ∞ Φ (0, y₀)) :
    HasDerivAt
      (fun s => fderiv ℝ (fun y => Φ (s, y)) y₀ v)
      (fderiv ℝ (fun y => deriv (fun s => Φ (s, y)) 0) y₀ v)
      0 := by
  exact DifferentialGeometry.Analysis.hasDerivAt_fderiv_comm_of_contDiffAt Φ 0 y₀ v hΦ
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partialDeriv_comm
    (Φ : ℝ × E → ℝ) (p : Fin (Module.finrank ℝ E)) (y₀ : E)
    (hΦ : ContDiffAt ℝ ∞ Φ (0, y₀)) :
    HasDerivAt
      (fun s => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (fun y => Φ (s, y)) y₀)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (fun y => deriv (fun s => Φ (s, y)) 0) y₀) 0 := by
  exact DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt Φ p 0 y₀ hΦ
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_partialDeriv
    (Ψ : ℝ → E → ℝ) (q : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hΨ : ContDiffAt ℝ ∞ (fun r : ℝ × E => Ψ r.1 r.2) (0, y₀)) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun y => Ψ p.1 y) p.2) (0, y₀) := by
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.partialDeriv_joint_contDiffAt Ψ q (s₀ := 0) (y₀ := y₀) hΨ
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam r.1) α i j r.2) (0, y₀) :=
  hfam.2.2.1 i j hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless] in
private lemma symm_mem_baseSet_of_interior {α : M} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
  have hy_t : y ∈ (extChartAt I α).target := interior_subset hy
  have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_t
  rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
  exact hsource

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma s_contDiffAt_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞ (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) 0 := by
  have hjoint := hfam.2.2.1 i j hy
  have hcomp : (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) =
      (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) ∘
        (fun s : ℝ => (s, y)) := by
    funext s; rfl
  rw [hcomp]
  refine hjoint.comp 0 ?_
  exact (contDiffAt_id).prodMk contDiffAt_const

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma s_contDiffAt_det_and_ne
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
        (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α ((extChartAt I α).symm y)).det) 0 ∧
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam 0) α ((extChartAt I α).symm y)).det ≠ 0 := by
  classical
  set x : M := (extChartAt I α).symm y with hx_def
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    symm_mem_baseSet_of_interior (I := I) hy
  refine ⟨?_, ?_⟩
  · have hdet_eq : (fun s : ℝ =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).det) =
        (fun s : ℝ => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x (σ k) k) := by
      funext s
      rw [Matrix.det_apply]
      simp [Units.smul_def]
    rw [hdet_eq]
    refine ContDiffAt.sum (fun σ _ => ?_)
    refine contDiffAt_const.mul ?_
    refine contDiffAt_prod (fun k _ => ?_)
    have hentry : (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x (σ k) k) =
        (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α (σ k) k y) := by
      funext s; rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
    rw [hentry]
    exact s_contDiffAt_chartGramOnE (I := I) hfam (σ k) k hy
  · exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (gfam 0) α hx_base)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma s_contDiffAt_adjugate
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun s : ℝ =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α ((extChartAt I α).symm y)).adjugate i j) 0 := by
  classical
  set x : M := (extChartAt I α).symm y with hx_def
  have hexp : (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).adjugate i j) =
      (fun s : ℝ => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k, (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).updateRow j
              (Pi.single i (1 : ℝ)) (σ k) k) := by
    funext s
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiffAt.sum (fun σ _ => ?_)
  refine contDiffAt_const.mul ?_
  refine contDiffAt_prod (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).updateRow j
        (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun _ : ℝ => (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i
          (1 : ℝ)) k) := by
      funext s; rw [hσk, Matrix.updateRow_self]
    rw [heq]; exact contDiffAt_const
  · have heq : (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).updateRow j
        (Pi.single i (1 : ℝ)) (σ k) k) =
        (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α (σ k) k y) := by
      funext s; rw [Matrix.updateRow_ne hσk, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
    rw [heq]
    exact s_contDiffAt_chartGramOnE (I := I) hfam (σ k) k hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma s_contDiffAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞ (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y) 0 := by
  classical
  set x : M := (extChartAt I α).symm y with hx_def
  obtain ⟨hdet_smooth, hdet_ne⟩ := s_contDiffAt_det_and_ne (I := I) hfam hy
  have hcongr : (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y) =
      (fun s : ℝ => ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).det)⁻¹ *
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).adjugate k l) := by
    funext s
    rw [chartInvGramOnE_def]
    change (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x)⁻¹ k l = _
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).det •
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gfam s) α x).adjugate) k l = _
    rw [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  refine ContDiffAt.mul ?_ (s_contDiffAt_adjugate (I := I) hfam k l hy)
  exact (contDiffAt_inv _ hdet_ne).comp 0 hdet_smooth

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma s_differentiableAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y) 0 :=
  (s_contDiffAt_chartInvGramOnE (I := I) hfam k l hy).differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (gfam p.1) α k l p.2) (0, y₀) := by
  have hG : DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilyJointSmoothOn (I := I) gfam α ({0} : Set ℝ) := by
    intro i j s₀ y₀ hs hy
    rw [Set.mem_singleton_iff] at hs
    subst s₀
    exact joint_contDiffAt_chartGramOnE (I := I) hfam i j hy
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartInvGramOnE_joint_contDiffAt (I := I) gfam α hG k l (by simp) hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_partial_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
        (fun y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam r.1) α i j y) r.2) (0, y₀) :=
  joint_contDiffAt_partialDeriv
    (fun s y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) p
    (joint_contDiffAt_chartGramOnE (I := I) hfam i j hy)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_chartChristoffelBracket
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j l : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) (0, y₀) := by
  have hG : DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilyJointSmoothOn (I := I) gfam α ({0} : Set ℝ) := by
    intro i j s₀ y₀ hs hy
    rw [Set.mem_singleton_iff] at hs
    subst s₀
    exact joint_contDiffAt_chartGramOnE (I := I) hfam i j hy
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffelBracket_joint_contDiffAt (I := I) gfam α hG i j l (by simp) hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartChristoffel
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam r.1) α i j k r.2) (0, y₀) := by
  have hG : DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilyJointSmoothOn (I := I) gfam α ({0} : Set ℝ) := by
    intro i j s₀ y₀ hs hy
    rw [Set.mem_singleton_iff] at hs
    subst s₀
    exact joint_contDiffAt_chartGramOnE (I := I) hfam i j hy
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffel_joint_contDiffAt (I := I) gfam α hG i j k (by simp) hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma gfam_zero {g₀ : SmoothRiemannianMetric I M} {α : M}
    {h : ChartMetricPerturbation E} {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam) : gfam 0 = g₀ := hfam.1

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (h i j y) 0 :=
  hfam.2.1 i j hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_partial_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j) y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h i j) y) 0 :=
  hfam.2.2.2.1 i j p hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_partial2_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p q : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j)) y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j)) y) 0 :=
  hfam.2.2.2.2 i j p q hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y)
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α k p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q l y)) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have hsub : (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y) =
      (fun s : ℝ => chartInvGramOnE (I := I) g₀ α k l y +
        (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s) α k p y *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α p q y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α p q y) *
            chartInvGramOnE (I := I) g₀ α q l y)) := by
    funext s
    have := Spectral.Intrinsic.DeTurckCoefficients.Chart.invGramOnE_sub_eq (I := I) (gfam s) g₀ α k l hy
    linarith [this]
  rw [hsub]
  have hconst : HasDerivAt (fun _ : ℝ => chartInvGramOnE (I := I) g₀ α k l y) 0 0 :=
    hasDerivAt_const 0 _
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s) α k p y *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α p q y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α p q y) *
            chartInvGramOnE (I := I) g₀ α q l y)
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α k p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q l y)) 0 := by
    rw [show (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y * h p q y *
              chartInvGramOnE (I := I) g₀ α q l y)) =
          (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y * (-(h p q y)) *
              chartInvGramOnE (I := I) g₀ α q l y) from by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring]
    refine HasDerivAt.fun_sum (fun q _ => ?_)
    refine HasDerivAt.fun_sum (fun p _ => ?_)
    set A : ℝ → ℝ := fun s => chartInvGramOnE (I := I) (gfam s) α k p y with hA
    set B : ℝ → ℝ := fun s =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α p q y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α p q y with hB
    have hA_diff : DifferentiableAt ℝ A 0 :=
      s_differentiableAt_chartInvGramOnE (I := I) hfam k p hy
    have hA0 : A 0 = chartInvGramOnE (I := I) g₀ α k p y := by simp only [hA, hg0]
    have hB_deriv : HasDerivAt B (-(h p q y)) 0 := by
      have hconstB : HasDerivAt (fun _ : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α p q y) 0 0 :=
        hasDerivAt_const 0 _
      have hg := hasDerivAt_chartGramOnE (I := I) hfam p q hy
      have := hconstB.sub hg
      refine (this.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by
          rw [hB]
          simp only [Pi.sub_apply])).congr_deriv ?_
      ring
    have hB0 : B 0 = 0 := by simp [hB, hg0]
    have hAB : HasDerivAt (fun s => A s * B s)
        (chartInvGramOnE (I := I) g₀ α k p y * (-(h p q y))) 0 := by
      have := hA_diff.hasDerivAt.mul hB_deriv
      rw [hA0, hB0] at this
      refine (this.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      ring
    have hABC := hAB.mul_const (chartInvGramOnE (I := I) g₀ α q l y)
    have hgoal_eq : (fun s : ℝ =>
          chartInvGramOnE (I := I) (gfam s) α k p y *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α p q y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α p q y) *
            chartInvGramOnE (I := I) g₀ α q l y) =
        (fun s : ℝ => A s * B s * chartInvGramOnE (I := I) g₀ α q l y) := by
      funext s; rw [hA, hB]
    rw [hgoal_eq]
    refine hABC.congr_deriv ?_
    ring
  have hfinal := hconst.add hsum
  rw [zero_add] at hfinal
  exact hfinal

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartChristoffelBracket
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y) 0 := by
  have h1 := hasDerivAt_partial_chartGramOnE (I := I) hfam l j i hy
  have h2 := hasDerivAt_partial_chartGramOnE (I := I) hfam l i j hy
  have h3 := hasDerivAt_partial_chartGramOnE (I := I) hfam i j l hy
  have hsum := (h1.add h2).sub h3
  have heq : (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l j) y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l i) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j) y) := by
    funext s; rw [chartChristoffelBracket]
  rw [heq]; exact hsum

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartGramOnE_gfam_zero
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam 0) α i j y = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j y := by
  rw [hfam.1]

def christoffelFirstOrderCorrection (g₀ : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k p y * h p q y *
          chartInvGramOnE (I := I) g₀ α q l y)) *
      chartChristoffelBracket (I := I) g₀ α i j l y

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_chartInvGramOnE_of_hasDerivAt
    {gfam : ℝ → SmoothRiemannianMetric I M} {α : M} {f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ} {s₀ : ℝ}
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y)
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
            chartInvGramOnE (I := I) (gfam s₀) α q l y)) s₀ := by
  classical
  set G : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
      (gfam s) α ((extChartAt I α).symm y) with hG
  set G' : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun p q => f p q y) with hG'
  have hbase : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    symm_mem_baseSet_of_interior (I := I) hy
  have hunit : IsUnit (G s₀) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr
      (ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I)
        (gfam s₀) α hbase))
  have hGderiv : HasDerivAt G G' s₀ := by
    refine DifferentialGeometry.Analysis.hasDerivAt_matrix G G' s₀ (fun p q => ?_)
    simpa [G, G', DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def] using hderiv p q y hy
  have f := DifferentialGeometry.Analysis.hasDerivAt_inv_mul G (fun _ : ℝ => 1) G' 0 s₀
    hGderiv (hasDerivAt_const s₀ (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)) hunit
  have hfun : (fun s : ℝ => (G s)⁻¹ * 1) = fun s : ℝ => (G s)⁻¹ := by
    funext s
    rw [Matrix.mul_one]
  rw [hfun] at f
  have hfun2 : (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y) =
      fun s : ℝ => (G s)⁻¹ k l := by
    funext s
    simp [G, chartInvGramOnE, chartInvGramMatrix]
  rw [hfun2]
  have hentry : HasDerivAt (fun s : ℝ => (G s)⁻¹ k l)
      (-((G s₀)⁻¹ * G' * (G s₀)⁻¹) k l) s₀ := by
    simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp f k) l)
  refine hentry.congr_deriv ?_
  simp only [G, G', chartInvGramOnE, chartInvGramMatrix, Matrix.of_apply,
    Matrix.mul_apply, Finset.sum_mul]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartGramOnE_of_hasDerivAt
    {gfam : ℝ → SmoothRiemannianMetric I M} {α : M} {f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ} {s₀ : ℝ}
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α a b) y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f a b) y) s₀ := by
  let Φ : ℝ × E → ℝ := fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam r.1) α a b r.2
  have fΦ : ContDiffAt ℝ ∞ Φ (s₀, y) := by
    simpa [Φ] using hjoint a b y hy
  have hcomm := DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
    Φ m s₀ y fΦ
  have hev : (fun z : E => deriv (fun u : ℝ => Φ (u, z)) s₀) =ᶠ[nhds y] f a b := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact (hderiv a b z hz).deriv
  have hcomm' : HasDerivAt
      (fun s : ℝ => fderiv ℝ (fun z : E => Φ (s, z)) y
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m))
      (fderiv ℝ (f a b) y
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m)) s₀ := by
    simpa [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, hev.fderiv_eq] using hcomm
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  exact hcomm'

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartChristoffelBracket_of_hasDerivAt
    {gfam : ℝ → SmoothRiemannianMetric I M} {α : M} {f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ} {s₀ : ℝ}
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (f l j) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (f l i) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f i j) y) s₀ := by
  have h1 := hasDerivAt_partial_chartGramOnE_of_hasDerivAt (I := I) hderiv hjoint
    (m := i) (a := l) (b := j) hy
  have h2 := hasDerivAt_partial_chartGramOnE_of_hasDerivAt (I := I) hderiv hjoint
    (m := j) (a := l) (b := i) hy
  have h3 := hasDerivAt_partial_chartGramOnE_of_hasDerivAt (I := I) hderiv hjoint
    (m := l) (a := i) (b := j) hy
  have heq : (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l j) y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l i) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j) y) := by
    funext s; rw [chartChristoffelBracket]
  rw [heq]
  exact (h1.add h2).sub h3

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_chartChristoffel
    (gfam : ℝ → SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ) (s₀ : ℝ)
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y)
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s₀) α k l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (f l j) y +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (f l i) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f i j) y) +
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
                chartInvGramOnE (I := I) (gfam s₀) α q l y)) *
            chartChristoffelBracket (I := I) (gfam s₀) α i j l y) s₀ := by
  classical
  have heq : (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y) =
      (fun s : ℝ => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α k l y *
          chartChristoffelBracket (I := I) (gfam s) α i j l y) := by
    funext s; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  rw [heq]
  set D : ℝ := ∑ l : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
            chartInvGramOnE (I := I) (gfam s₀) α q l y)) *
        chartChristoffelBracket (I := I) (gfam s₀) α i j l y +
      chartInvGramOnE (I := I) (gfam s₀) α k l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (f l j) y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (f l i) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f i j) y)) with hD
  have hsum_deriv : HasDerivAt
      (fun s : ℝ => ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α k l y *
          chartChristoffelBracket (I := I) (gfam s) α i j l y)
      D s₀ := by
    rw [hD]
    refine HasDerivAt.fun_sum (fun l _ => ?_)
    have hG := hasDerivAt_chartInvGramOnE_of_hasDerivAt (I := I) hderiv k l hy
    have hbr := hasDerivAt_chartChristoffelBracket_of_hasDerivAt (I := I) hderiv hjoint i j l hy
    have hprod := hG.mul hbr
    refine hprod.congr_deriv ?_
    simp only [chartChristoffelBracket]
  have hfinal := hsum_deriv.const_mul (1 / 2 : ℝ)
  refine hfinal.congr_deriv ?_
  rw [hD]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_chartDeTurckVFComp_of_hasDerivAt
    {gfam : ℝ → SmoothRiemannianMetric I M} {α : M}
    {f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ} {s₀ : ℝ}
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (g_bg : SmoothRiemannianMetric I M) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y)
      ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s₀) α a b y *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (gfam s₀) α k l y *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y))) +
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) (gfam s₀) α a p y * f p q y *
                  chartInvGramOnE (I := I) (gfam s₀) α q b y)) *
              (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s₀) α a b k y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
            chartInvGramOnE (I := I) (gfam s₀) α a b y *
              ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                    chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
                      chartInvGramOnE (I := I) (gfam s₀) α q l y)) *
                  chartChristoffelBracket (I := I) (gfam s₀) α a b l y))) s₀ := by
  classical
  have heq : (fun s : ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) =
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α a b y *
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α a b k y -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)) := by
    funext s; rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp_def]
  rw [heq]
  have hd : HasDerivAt
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α a b y *
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α a b k y -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y))
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (gfam s₀) α a p y * f p q y *
                chartInvGramOnE (I := I) (gfam s₀) α q b y)) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s₀) α a b k y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
          chartInvGramOnE (I := I) (gfam s₀) α a b y *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) (gfam s₀) α k l y *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y) +
              (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                    chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
                      chartInvGramOnE (I := I) (gfam s₀) α q l y)) *
                  chartChristoffelBracket (I := I) (gfam s₀) α a b l y))) s₀ := by
    refine HasDerivAt.fun_sum (fun a _ => ?_)
    refine HasDerivAt.fun_sum (fun b _ => ?_)
    have hG := hasDerivAt_chartInvGramOnE_of_hasDerivAt (I := I) hderiv a b hy
    have hΓ := hasDerivAt_chartChristoffel (I := I) gfam α f s₀ hderiv hjoint a b k hy
    have hΓbg : HasDerivAt (fun _ : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) 0 s₀ :=
      hasDerivAt_const s₀ _
    have hprod := hG.mul (hΓ.sub hΓbg)
    refine hprod.congr_deriv ?_
    simp only [Pi.sub_apply, sub_zero]
  refine hd.congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartChristoffel_family
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y)
      (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
        christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) 0 := by
  simpa [hfam.1, chartLinearizedChristoffelPrincipal_def, christoffelFirstOrderCorrection] using hasDerivAt_chartChristoffel (I := I) gfam α h 0
    hfam.2.1 hfam.2.2.1 i j k hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartChristoffelBracketDeriv
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracketDeriv (I := I) (gfam s) α m i j l y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j)) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j)) y) 0 := by
  have h1 := hasDerivAt_partial2_chartGramOnE (I := I) hfam l j m i hy
  have h2 := hasDerivAt_partial2_chartGramOnE (I := I) hfam l i m j hy
  have h3 := hasDerivAt_partial2_chartGramOnE (I := I) hfam i j m l hy
  have hsum := (h1.add h2).sub h3
  have heq : (fun s : ℝ => chartChristoffelBracketDeriv (I := I) (gfam s) α m i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l j)) y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α l i)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j)) y) := by
    funext s; rw [chartChristoffelBracketDeriv]
  rw [heq]; exact hsum

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m j p : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (gfam s) α j p) y)
      (-(∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α j r y * h r q y *
                  chartInvGramOnE (I := I) g₀ α q a y)) *
              chartInvGramOnE (I := I) g₀ α b p y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α a b) y +
            chartInvGramOnE (I := I) g₀ α j a y *
              (-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g₀ α b r y * h r q y *
                    chartInvGramOnE (I := I) g₀ α q p y)) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α a b) y +
            chartInvGramOnE (I := I) g₀ α j a y *
              chartInvGramOnE (I := I) g₀ α b p y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h a b) y))) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (gfam s) α j p) y) =
      (fun s : ℝ => -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α j a y *
          chartInvGramOnE (I := I) (gfam s) α b p y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α a b) y) := by
    funext s
    rw [partialDeriv_chartInvGramOnE_eq (I := I) (gfam s) α y m j p hy]
  rw [heq]
  refine HasDerivAt.neg ?_
  refine HasDerivAt.fun_sum (fun a _ => ?_)
  refine HasDerivAt.fun_sum (fun b _ => ?_)
  have hG1 := hasDerivAt_chartInvGramOnE (I := I) hfam j a hy
  have hG2 := hasDerivAt_chartInvGramOnE (I := I) hfam b p hy
  have hGd := hasDerivAt_partial_chartGramOnE (I := I) hfam a b m hy
  have hprod := (hG1.mul hG2).mul hGd
  have hG1v : chartInvGramOnE (I := I) (gfam 0) α j a y = chartInvGramOnE (I := I) g₀ α j a y := by
    rw [hg0]
  have hG2v : chartInvGramOnE (I := I) (gfam 0) α b p y = chartInvGramOnE (I := I) g₀ α b p y := by
    rw [hg0]
  have hGdv : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam 0) α a b) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α a b) y := by rw [hg0]
  rw [hG1v, hG2v, hGdv] at hprod
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, hg0]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partial_chartGramOnE_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (p l b : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l b)) y₀ := by
  have hcd : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l b) (extChartAt I α).target :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α l b
  have hcd_int : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l b)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l b))
      (interior (extChartAt I α).target) :=
    hcd_int.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
  have hpd : ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l b))
      (interior (extChartAt I α).target) := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    exact hfderiv.clm_apply contDiffOn_const
  exact (hpd.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma christoffelFirstOrderCorrection_differentiableAt
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {i j k : Fin (Module.finrank ℝ E)} {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀ := by
  classical
  unfold christoffelFirstOrderCorrection
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul ?_ ?_
  · refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => ?_)
    refine DifferentiableAt.fun_sum (fun p _ => ?_)
    refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
    · exact RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k p hy
    · exact (h.differentiableAt p q y₀)
    · exact RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy
  · unfold chartChristoffelBracket
    refine DifferentiableAt.sub (DifferentiableAt.add ?_ ?_) ?_
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α i l j hy
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α j l i hy
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α l i j hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartChristoffel
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y) y₀)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) y₀ +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀) 0 := by
  classical
  have hderiv_eq : (fun y => deriv (fun s : ℝ =>
        ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y) 0) =ᶠ[nhds y₀]
      (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
        christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact (hasDerivAt_chartChristoffel_family (I := I) hfam i j k hy').deriv
  have hcomm := hasDerivAt_partialDeriv_comm
    (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam p.1) α i j k p.2) m y₀
    (joint_contDiffAt_chartChristoffel (I := I) hfam i j k hy)
  have hrhs : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y => deriv (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j k y) 0) y₀ =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) y₀ +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀ := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [Filter.EventuallyEq.fderiv_eq hderiv_eq]
    rw [show (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
          christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) =
        (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) +
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) from rfl]
    rw [fderiv_add]
    · rfl
    · exact (RicciLinearization.Symbol.chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g₀ α h i j k hy)
    · exact christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy
  rw [hrhs] at hcomm
  exact hcomm

def ricciDerivFirstOrderRemainder (g₀ : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y)) +
    (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
      (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i k m y +
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α j m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
        ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i j m y +
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i j m y))))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y) y₀ := by
  classical
  have heq : (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y) =
      (fun y => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y * chartChristoffelBracket (I := I) g α i j l y) := by
    funext y; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  rw [heq]
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α k l hy) ?_
  unfold chartChristoffelBracket
  exact ((partial_chartGramOnE_differentiableAt (I := I) g α i l j hy).add
    (partial_chartGramOnE_differentiableAt (I := I) g α j l i hy)).sub
    (partial_chartGramOnE_differentiableAt (I := I) g α l i j hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartRicciTensor
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartRicciTensor (I := I) (gfam s) α i k y)
      (RicciLinearization.Symbol.chartRicciSecondOrderPart (I := I) g₀ α h i k y +
        ricciDerivFirstOrderRemainder (I := I) g₀ α h i k y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have hSO : HasDerivAt
      (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y)
      (RicciLinearization.Symbol.chartRicciSecondOrderPart (I := I) g₀ α h i k y +
        (∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y))) 0 := by
    have heq : (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y) =
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i k j y') y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j j y') y)) := by
      funext s; rw [chartRicciSecondOrderTerm]
    rw [heq]
    have hdsum : HasDerivAt
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i k j y') y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j j y') y))
        (∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (fun y' => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k j y') y +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y) -
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (fun y' => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j j y') y +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y))) 0 := by
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      exact (hasDerivAt_partial_chartChristoffel (I := I) hfam j i k j hy).sub
        (hasDerivAt_partial_chartChristoffel (I := I) hfam k i j j hy)
    refine hdsum.congr_deriv ?_
    rw [RicciLinearization.Symbol.chartRicciSecondOrderPart_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hFO : HasDerivAt
      (fun s : ℝ => chartRicciFirstOrderTerm (I := I) (gfam s) α i k y)
      (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
              christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i k m y +
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α j m j y *
            (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
              christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
          ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
              christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i j m y +
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k m j y *
            (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
              christoffelFirstOrderCorrection (I := I) g₀ α h i j m y)))) 0 := by
    have heq : (fun s : ℝ => chartRicciFirstOrderTerm (I := I) (gfam s) α i k y) =
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α j m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i k m y -
            ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α k m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s) α i j m y)) := by
      funext s; rw [chartRicciFirstOrderTerm]
    rw [heq]
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hΓ1 := hasDerivAt_chartChristoffel_family (I := I) hfam j m j hy
    have hΓ2 := hasDerivAt_chartChristoffel_family (I := I) hfam i k m hy
    have hΓ3 := hasDerivAt_chartChristoffel_family (I := I) hfam k m j hy
    have hΓ4 := hasDerivAt_chartChristoffel_family (I := I) hfam i j m hy
    have hp1 := (hΓ1.mul hΓ2)
    have hp2 := (hΓ3.mul hΓ4)
    have hsub := hp1.sub hp2
    rw [show ChartBridge.Christoffel.chartChristoffel (I := I) (gfam 0) α j m j y =
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α j m j y from by rw [hg0],
      show ChartBridge.Christoffel.chartChristoffel (I := I) (gfam 0) α i k m y =
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i k m y from by rw [hg0],
      show ChartBridge.Christoffel.chartChristoffel (I := I) (gfam 0) α k m j y =
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k m j y from by rw [hg0],
      show ChartBridge.Christoffel.chartChristoffel (I := I) (gfam 0) α i j m y =
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i j m y from by rw [hg0]] at hsub
    refine hsub.congr_deriv ?_
    ring
  have htotal := hSO.add hFO
  have heq : (fun s : ℝ => chartRicciTensor (I := I) (gfam s) α i k y) =
      (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y +
        chartRicciFirstOrderTerm (I := I) (gfam s) α i k y) := by
    funext s; rw [chartRicciTensor_eq_secondOrder_add_firstOrder]
  rw [heq]
  refine htotal.congr_deriv ?_
  rw [ricciDerivFirstOrderRemainder]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_const_s_chartChristoffel
    (g_bg : SmoothRiemannianMetric I M) (α : M)
    (a b k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k r.2) (0, y₀) := by
  classical
  have hcd : ContDiffOn ℝ ∞ (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
      (interior (extChartAt I α).target) := by
    have heq : (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) =
        (fun y => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g_bg α k l y * chartChristoffelBracket (I := I) g_bg α a b l y) := by
      funext y; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
    rw [heq]
    refine contDiffOn_const.mul (ContDiffOn.sum (fun l _ => ?_))
    refine ContDiffOn.mul ((chartInvGramOnE_contDiffOn (I := I) g_bg α k l).mono interior_subset) ?_
    unfold chartChristoffelBracket
    have hp : ∀ p₁ p₂ p₃ : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p₁ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g_bg α p₂ p₃))
          (interior (extChartAt I α).target) := by
      intro p₁ p₂ p₃
      have hcdg : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g_bg α p₂ p₃)
          (interior (extChartAt I α).target) :=
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g_bg α p₂ p₃).mono interior_subset
      have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g_bg α p₂ p₃))
          (interior (extChartAt I α).target) :=
        hcdg.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
      unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      exact hfderiv.clm_apply contDiffOn_const
    exact ((hp a l b).add (hp b l a)).sub (hp l a b)
  have hcdat : ContDiffAt ℝ ∞ (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) y₀ :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  have hcomp : (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k r.2) =
      (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) ∘ (fun r : ℝ × E => r.2) := rfl
  rw [hcomp]
  exact hcdat.comp (0, y₀) contDiffAt_snd

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartDeTurckVFComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam r.1) g_bg α k r.2) (0, y₀) := by
  have heq : (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam r.1) g_bg α k r.2) =
      (fun r : ℝ × E => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam r.1) α a b r.2 *
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam r.1) α a b k r.2 -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k r.2)) := by
    funext r; rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp_def]
  rw [heq]
  refine ContDiffAt.sum (fun a _ => ?_)
  refine ContDiffAt.sum (fun b _ => ?_)
  refine (joint_contDiffAt_chartInvGramOnE (I := I) hfam a b hy).mul ?_
  exact (joint_contDiffAt_chartChristoffel (I := I) hfam a b k hy).sub
    (joint_contDiffAt_const_s_chartChristoffel (I := I) g_bg α a b k hy)

def deTurckVFFirstOrderCorrection (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      chartInvGramOnE (I := I) g₀ α a b y *
        christoffelFirstOrderCorrection (I := I) g₀ α h a b k y)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartDeTurckVFComp_family
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y)
      (PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
        deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) 0 := by
  simpa [hfam.1, PrincipalSymbol.chartLinearizedDeTurckVFPrincipal_def, deTurckVFFirstOrderCorrection,
    chartLinearizedChristoffelPrincipal_def, christoffelFirstOrderCorrection] using
    hasDerivAt_chartDeTurckVFComp_of_hasDerivAt (I := I) hfam.2.1 hfam.2.2.1 g_bg k hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma deTurckVFFirstOrderCorrection_differentiableAt
    {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {k : Fin (Module.finrank ℝ E)} {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀ := by
  classical
  unfold deTurckVFFirstOrderCorrection
  refine DifferentiableAt.fun_sum (fun a _ => ?_)
  refine DifferentiableAt.fun_sum (fun b _ => ?_)
  refine DifferentiableAt.add (DifferentiableAt.mul ?_ ?_) ?_
  · refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => ?_)
    refine DifferentiableAt.fun_sum (fun p _ => ?_)
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
      (h.differentiableAt p q y₀)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  · exact (chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  · exact (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul
      (christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartDeTurckVFComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (m k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) y₀)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) y₀ +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀) 0 := by
  classical
  have hderiv_eq : (fun y => deriv (fun s : ℝ =>
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) 0) =ᶠ[nhds y₀]
      (fun y => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
        deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact (hasDerivAt_chartDeTurckVFComp_family (I := I) hfam g_bg k hy').deriv
  have hcomm := hasDerivAt_partialDeriv_comm
    (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam p.1) g_bg α k p.2) m y₀
    (joint_contDiffAt_chartDeTurckVFComp (I := I) hfam g_bg k hy)
  have hrhs : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y => deriv (fun s : ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) 0) y₀ =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) y₀ +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀ := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [Filter.EventuallyEq.fderiv_eq hderiv_eq]
    rw [show (fun y => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
          deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) =
        (fun y => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) +
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) from rfl]
    rw [fderiv_add]
    · rfl
    · exact PrincipalSymbol.chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g₀ α h k hy
    · exact deTurckVFFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) (g_bg := g_bg) hy
  rw [hrhs] at hcomm
  exact hcomm

def lieDerivFirstOrderRemainder (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      ((PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
            deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (h k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (h i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartLieDeTurckComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y)
      (PrincipalSymbol.chartDeTurckCorrectionSecondOrderPart (I := I) g₀ α h i j y +
        lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y) =
      (fun s : ℝ =>
        (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
        + (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)) := by
    funext s; rw [Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp_def]
  rw [heq]
  have hT1 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j) y)
      (∑ k : Fin (Module.finrank ℝ E),
        ((PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
              deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y)) 0 := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hW := hasDerivAt_chartDeTurckVFComp_family (I := I) hfam g_bg k hy
    have hG := hasDerivAt_partial_chartGramOnE (I := I) hfam i j k hy
    have hprod := hW.mul hG
    simp only [hg0] at hprod
    exact hprod
  have hT2 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
      ((∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y' => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y') y) +
        ∑ k : Fin (Module.finrank ℝ E),
          (h k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hG := hasDerivAt_chartGramOnE (I := I) hfam k j hy
    have hW := hasDerivAt_partial_chartDeTurckVFComp (I := I) hfam g_bg i k hy
    have hprod := hG.mul hW
    simp only [hg0] at hprod
    refine hprod.congr_deriv ?_
    ring
  have hT3 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
      ((∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y') y) +
        ∑ k : Fin (Module.finrank ℝ E),
          (h i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hG := hasDerivAt_chartGramOnE (I := I) hfam i k hy
    have hW := hasDerivAt_partial_chartDeTurckVFComp (I := I) hfam g_bg j k hy
    have hprod := hG.mul hW
    simp only [hg0] at hprod
    refine hprod.congr_deriv ?_
    ring
  have htotal := (hT1.add hT2).add hT3
  refine htotal.congr_deriv ?_
  rw [PrincipalSymbol.chartDeTurckCorrectionSecondOrderPart_def, lieDerivFirstOrderRemainder]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartPushforwardFrameVec_eq_chartBasisVecFiber
    (α : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.chartPushforwardFrameVec (I := I) α i x =
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma chartFComponentOnE_deTurckRicciRHS_eq
    (g_bg g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.chartFComponentOnE (I := I)
        (DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg) g α i j y =
      Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I) g g_bg α i j y := by
  have hy_t : y ∈ (extChartAt I α).target := interior_subset hy
  set z : M := (extChartAt I α).symm y with hz_def
  have hz_source : z ∈ (extChartAt I α).source := (extChartAt I α).map_target hy_t
  have hz_base : z ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    symm_mem_baseSet_of_interior (I := I) hy
  have hyz : extChartAt I α z = y := (extChartAt I α).right_inv hy_t
  have hz_pre : z ∈ (extChartAt I α) ⁻¹' interior ((extChartAt I α).target : Set E) := by
    simp only [Set.mem_preimage, hyz]; exact hy
  have hz_good : z ∈ DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet (I := I) α :=
    ⟨⟨hz_source, hz_base⟩, hz_pre⟩
  rw [DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.chartFComponentOnE]
  simp only [chartPushforwardFrameVec_eq_chartBasisVecFiber]
  rw [Spectral.Intrinsic.DeTurckCoefficients.Chart.deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS (I := I) g g_bg α i j hz_good,
    hyz]

def metricFamilyDeTurckRicciFirstOrderRemainder
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (-2 : ℝ) * ricciDerivFirstOrderRemainder (I := I) g₀ α h i j y +
    lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_chartFComponentOnE_deTurckRicciRHS
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.chartFComponentOnE (I := I)
        (DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg) (gfam s) α i j y)
      (((-2 : ℝ) * RicciLinearization.Symbol.chartRicciSecondOrderPart (I := I) g₀ α h i j y +
          PrincipalSymbol.chartDeTurckCorrectionSecondOrderPart (I := I) g₀ α h i j y) +
        metricFamilyDeTurckRicciFirstOrderRemainder (I := I) g₀ g_bg α h i j y) 0 := by
  have hcongr : (fun s : ℝ => DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.chartFComponentOnE (I := I)
        (DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg) (gfam s) α i j y) =
      (fun s : ℝ => Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I) (gfam s) g_bg α i j y) := by
    funext s
    exact chartFComponentOnE_deTurckRicciRHS_eq (I := I) g_bg (gfam s) α i j hy
  rw [hcongr]
  have hcomp : (fun s : ℝ => Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I) (gfam s) g_bg α i j y) =
      (fun s : ℝ => -2 * chartRicciTensor (I := I) (gfam s) α i j y +
        Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y) := by
    funext s; rw [Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS_def]
  rw [hcomp]
  have hR := hasDerivAt_chartRicciTensor (I := I) hfam i j hy
  have hL := hasDerivAt_chartLieDeTurckComp (I := I) hfam g_bg i j hy
  have htotal := (hR.const_mul (-2 : ℝ)).add hL
  refine htotal.congr_deriv ?_
  rw [metricFamilyDeTurckRicciFirstOrderRemainder]
  ring

section FirstOrderVanish

variable {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E} {y : E}
  (hval : ∀ a b, h a b y = 0)
  (hjet : ∀ p a b, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h a b) y = 0)

include hval hjet

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hval in
private lemma chartLinearizedChristoffelPrincipal_vanish
    (a b k : Fin (Module.finrank ℝ E)) :
    chartLinearizedChristoffelPrincipal (I := I) g₀ α h a b k y = 0 := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
  rw [hjet a l b, hjet b l a, hjet l a b]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hjet in
private lemma christoffelFirstOrderCorrection_vanish
    (a b k : Fin (Module.finrank ℝ E)) :
    christoffelFirstOrderCorrection (I := I) g₀ α h a b k y = 0 := by
  classical
  rw [christoffelFirstOrderCorrection]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
  refine mul_eq_zero_of_left ?_ _
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun p _ => ?_))
  rw [hval p q]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hval in
private lemma chartLinearizedDeTurckVFPrincipal_vanish
    (k : Fin (Module.finrank ℝ E)) :
    PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y = 0 := by
  classical
  rw [PrincipalSymbol.chartLinearizedDeTurckVFPrincipal_def]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [chartLinearizedChristoffelPrincipal_vanish hjet a b k]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hjet in
private lemma deTurckVFFirstOrderCorrection_vanish
    (k : Fin (Module.finrank ℝ E)) :
    deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y = 0 := by
  classical
  rw [deTurckVFFirstOrderCorrection]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [christoffelFirstOrderCorrection_vanish hval a b k]
  have hc : (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a p y * h p q y *
        chartInvGramOnE (I := I) g₀ α q b y)) = 0 := by
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun p _ => ?_))
    rw [hval p q]; ring
  rw [hc]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_invGram_h_invGram_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a b c d : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
      (fun y' => chartInvGramOnE (I := I) g₀ α a b y' * h b c y' *
        chartInvGramOnE (I := I) g₀ α c d y') y = 0 := by
  have hG1 := RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy
  have hG2 := RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α c d hy
  have hh := h.differentiableAt b c y
  rw [Calculus.PartialDerivative.partialDeriv_mul (E := E)
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' * h b c y')
        (chartInvGramOnE (I := I) g₀ α c d) (hG1.mul hh) hG2,
    Calculus.PartialDerivative.partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b) (h b c) hG1 hh]
  rw [hval b c, hjet p b c]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelCorrectionCoeff_partial_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
      (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) y = 0 := by
  classical
  rw [show (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) =
      (fun y' => (-1 : ℝ) * ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y') from by funext y'; ring]
  have hdiff_summand : ∀ q r : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q l y') y :=
    fun q r => ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (h.differentiableAt r q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  rw [Calculus.PartialDerivative.partialDeriv_const_mul (E := E) (-1 : ℝ) _
        (DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ =>
          hdiff_summand q r)))]
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ _ (fun q _ => DifferentiableAt.fun_sum (fun r _ =>
    hdiff_summand q r))]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun q _ => ?_))
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ _ (fun r _ => hdiff_summand q r)]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  exact partialDeriv_invGram_h_invGram_vanish hval hjet hy p a r q l

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_christoffelFirstOrderCorrection_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a b k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
      (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y = 0 := by
  classical
  have hcorr_eq : (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') =
      (fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k r y' * h r q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') := by
    funext y'; rw [christoffelFirstOrderCorrection]
  rw [hcorr_eq]
  set C : Fin (Module.finrank ℝ E) → E → ℝ := fun l y' =>
    -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α k r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q l y') with hC
  have hC_diff : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (C l) y := by
    intro l
    rw [hC]
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k r hy).mul
      (h.differentiableAt r q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  have hB_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffelBracket (I := I) g₀ α a b l) y := by
    intro l
    unfold chartChristoffelBracket
    exact ((partial_chartGramOnE_differentiableAt (I := I) g₀ α a l b hy).add
      (partial_chartGramOnE_differentiableAt (I := I) g₀ α b l a hy)).sub
      (partial_chartGramOnE_differentiableAt (I := I) g₀ α l a b hy)
  rw [Calculus.PartialDerivative.partialDeriv_const_mul (E := E) (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E), C l y' * chartChristoffelBracket (I := I) g₀ α a b l y')
        (DifferentiableAt.fun_sum (fun l _ => (hC_diff l).mul (hB_diff l)))]
  refine mul_eq_zero_of_right _ ?_
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ (fun l y' => C l y' * chartChristoffelBracket (I := I) g₀ α a b l y')
    (fun l _ => (hC_diff l).mul (hB_diff l))]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_mul (E := E) (C l) (chartChristoffelBracket (I := I) g₀ α a b l) (hC_diff l) (hB_diff l)]
  have hCval : C l y = 0 := by
    rw [hC]; rw [neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
    rw [hval r q]; ring
  have hCpartial : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (C l) y = 0 := by
    rw [hC]; exact christoffelCorrectionCoeff_partial_vanish hval hjet hy p k l
  rw [hCval, hCpartial]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_deTurckVFFirstOrderCorrection_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
      (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y = 0 := by
  classical
  have hcorr_eq : (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') =
      (fun y' => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
                chartInvGramOnE (I := I) g₀ α q b y')) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')) := by
    funext y'; rw [deTurckVFFirstOrderCorrection]
  rw [hcorr_eq]
  set C : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ := fun a b y' =>
    -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q b y') with hC
  have hC_diff : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (C a b) y := by
    intro a b; rw [hC]
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (h.differentiableAt r q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  have hΓdiff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y :=
    fun a b => (chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  have hcorr_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y :=
    fun a b => christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' =>
        C a b y' * (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y :=
    fun a b => ((hC_diff a b).mul (hΓdiff a b)).add
      ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul (hcorr_diff a b))
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ _ (fun a _ => DifferentiableAt.fun_sum (fun b _ =>
    hsummand_diff a b))]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ _ (fun b _ => hsummand_diff a b)]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_add (E := E)
        (fun y' => C a b y' * (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y'))
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' *
          christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')
        ((hC_diff a b).mul (hΓdiff a b))
        ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul (hcorr_diff a b))]
  rw [Calculus.PartialDerivative.partialDeriv_mul (E := E) (C a b)
    (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
      ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') (hC_diff a b) (hΓdiff a b)]
  rw [Calculus.PartialDerivative.partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b)
    (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')
    (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy) (hcorr_diff a b)]
  have hCval : C a b y = 0 := by
    rw [hC, neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
    rw [hval r q]; ring
  have hCpartial : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (C a b) y = 0 := by
    rw [hC]; exact christoffelCorrectionCoeff_partial_vanish hval hjet hy p a b
  have hcorrval : christoffelFirstOrderCorrection (I := I) g₀ α h a b k y = 0 :=
    christoffelFirstOrderCorrection_vanish hval a b k
  have hcorrpartial : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
      (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y = 0 :=
    partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy p a b k
  rw [hCval, hCpartial, hcorrval, hcorrpartial]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciDerivFirstOrderRemainder_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciDerivFirstOrderRemainder (I := I) g₀ α h i k y = 0 := by
  classical
  rw [ricciDerivFirstOrderRemainder]
  have h1 : (∑ j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy j i k j,
      partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy k i j j]
    ring
  have h2 : (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
      (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i k m y +
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α j m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
        ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i j m y +
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i j m y)))) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun m _ => ?_))
    rw [chartLinearizedChristoffelPrincipal_vanish hjet j m j,
      christoffelFirstOrderCorrection_vanish hval j m j,
      chartLinearizedChristoffelPrincipal_vanish hjet i k m,
      christoffelFirstOrderCorrection_vanish hval i k m,
      chartLinearizedChristoffelPrincipal_vanish hjet k m j,
      christoffelFirstOrderCorrection_vanish hval k m j,
      chartLinearizedChristoffelPrincipal_vanish hjet i j m,
      christoffelFirstOrderCorrection_vanish hval i j m]
    ring
  rw [h1, h2]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieDerivFirstOrderRemainder_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y = 0 := by
  classical
  rw [lieDerivFirstOrderRemainder]
  have h1 : (∑ k : Fin (Module.finrank ℝ E),
      ((PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
            deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [chartLinearizedDeTurckVFPrincipal_vanish hjet k,
      deTurckVFFirstOrderCorrection_vanish hval k, hjet k i j]
    ring
  have h2 : (∑ k : Fin (Module.finrank ℝ E),
      (h k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hval k j, partialDeriv_deTurckVFFirstOrderCorrection_vanish hval hjet hy i k]
    ring
  have h3 : (∑ k : Fin (Module.finrank ℝ E),
      (h i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hval i k, partialDeriv_deTurckVFFirstOrderCorrection_vanish hval hjet hy j k]
    ring
  rw [h1, h2, h3]; ring

end FirstOrderVanish

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricFamilyDeTurckRicciFirstOrderRemainder_vanish
    {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E} {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hval : ∀ a b, h a b y = 0)
    (hjet : ∀ p a b, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h a b) y = 0)
    (i j : Fin (Module.finrank ℝ E)) :
    metricFamilyDeTurckRicciFirstOrderRemainder (I := I) g₀ g_bg α h i j y = 0 := by
  rw [metricFamilyDeTurckRicciFirstOrderRemainder,
    ricciDerivFirstOrderRemainder_vanish hval hjet hy i j,
    lieDerivFirstOrderRemainder_vanish hval hjet hy i j]
  ring



end DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily


namespace DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily




open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci
open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation
open DifferentialGeometry.Analysis.Calculus.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

private lemma hasDerivAt_of_shift {F : ℝ → ℝ} {F' s₀ : ℝ}
    (hshift : HasDerivAt (fun u : ℝ => F (s₀ + u)) F' 0) : HasDerivAt F F' s₀ := by
  have h0 : s₀ - s₀ = 0 := by ring
  have h := HasDerivAt.comp_sub_const (f := fun u : ℝ => F (s₀ + u)) s₀ s₀ (by rw [h0]; exact hshift)
  have heq : (fun s : ℝ => F (s₀ + (s - s₀))) = F := by funext s; congr 1; ring
  rwa [heq] at h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma isMetricPerturbationFamily_shift
    {gfam : ℝ → SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E} {s₀ : ℝ}
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (h i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y)) :
    IsMetricPerturbationFamily (I := I) (gfam s₀) α h (fun u => gfam (s₀ + u)) := by
  classical
  have hjoint' : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞
        (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam (s₀ + p.1)) α i j p.2) (0, y) := by
    intro i j y hy
    have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × E => (s₀ + p.1, p.2)) (0, y) :=
      (contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd
    have hjoint0 : ContDiffAt ℝ ∞
        (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀ + 0, y) := by
      simpa using hjoint i j y hy
    have h := hjoint0.comp (0, y) hmap
    simpa [Function.comp_def] using h
  refine ⟨by simp, ?_, hjoint', ?_, ?_⟩
  · intro i j y hy
    have h : HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (h i j y) (s₀ + 0) := by
      simpa using hderiv i j y hy
    exact h.comp_const_add s₀ 0
  · intro i j p y hy
    let Φ : ℝ × E → ℝ := fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam (s₀ + r.1)) α i j r.2
    have hΦ : ContDiffAt ℝ ∞ Φ (0, y) := hjoint' i j y hy
    have hcomm := DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
      Φ p 0 y hΦ
    have hev : (fun z : E => deriv (fun u : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam (s₀ + u)) α i j z) 0)
        =ᶠ[nhds y] h i j := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      have h : HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j z) (h i j z) (s₀ + 0) := by
        simpa using hderiv i j z hz
      exact (h.comp_const_add s₀ 0).deriv
    have hpd : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
        (fun z : E => deriv (fun u : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam (s₀ + u)) α i j z) 0) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p (h i j) y := by
      unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      rw [hev.fderiv_eq]
    rw [hpd] at hcomm
    exact hcomm
  · intro i j p q y hy
    let Φ : ℝ × E → ℝ := fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam (s₀ + r.1)) α i j r.2
    have hΦ : ContDiffAt ℝ ∞ Φ (0, y) := hjoint' i j y hy
    have hΦ1 : ContDiffAt ℝ ∞
        (fun r : ℝ × E =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun z => Φ (r.1, z)) r.2) (0, y) :=
      DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.partialDeriv_joint_contDiffAt
        (fun s y => Φ (s, y)) q (s₀ := 0) (y₀ := y) hΦ
    have hcomm := DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
      (fun r : ℝ × E =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun z => Φ (r.1, z)) r.2)
      p 0 y hΦ1
    have hderiv_q : ∀ z ∈ interior (extChartAt I α).target,
        deriv (fun u : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun w => Φ (u, w)) z) 0 =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j) z := by
      intro z hz
      have hΦz : ContDiffAt ℝ ∞ Φ (0, z) := hjoint' i j z hz
      have hc := DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
        Φ q 0 z hΦz
      have hevz : (fun w : E => deriv (fun u : ℝ => Φ (u, w)) 0) =ᶠ[nhds z] h i j := by
        filter_upwards [isOpen_interior.mem_nhds hz] with w hw
        have h : HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j w) (h i j w) (s₀ + 0) := by
          simpa using hderiv i j w hw
        exact (h.comp_const_add s₀ 0).deriv
      have hpdz : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q
          (fun w : E => deriv (fun u : ℝ => Φ (u, w)) 0) z =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j) z := by
        unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
        rw [hevz.fderiv_eq]
      rw [hpdz] at hc
      exact hc.deriv
    have hev : (fun z : E =>
        deriv (fun u : ℝ =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun w => Φ (u, w)) z) 0)
        =ᶠ[nhds y] DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j) := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      exact hderiv_q z hz
    have hpd : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
        (fun z : E =>
          deriv (fun u : ℝ =>
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun w => Φ (u, w)) z) 0) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j)) y := by
      change fderiv ℝ (fun z : E =>
          deriv (fun u : ℝ =>
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun w => Φ (u, w)) z) 0) y
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p) =
        fderiv ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (h i j)) y
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E p)
      rw [hev.fderiv_eq]
    rw [hpd] at hcomm
    exact hcomm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] in
theorem hasDerivAt_chartDeTurckVFComp
    (gfam : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ) (s₀ : ℝ)
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (f i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y)
      ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (gfam s₀) α a b y *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (gfam s₀) α k l y *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y))) +
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) (gfam s₀) α a p y * f p q y *
                  chartInvGramOnE (I := I) (gfam s₀) α q b y)) *
              (ChartBridge.Christoffel.chartChristoffel (I := I) (gfam s₀) α a b k y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
            chartInvGramOnE (I := I) (gfam s₀) α a b y *
              ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                    chartInvGramOnE (I := I) (gfam s₀) α k p y * f p q y *
                      chartInvGramOnE (I := I) (gfam s₀) α q l y)) *
                  chartChristoffelBracket (I := I) (gfam s₀) α a b l y))) s₀ :=
  DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily.hasDerivAt_chartDeTurckVFComp_of_hasDerivAt
    (I := I) (gfam := gfam) (α := α) (f := f) hderiv hjoint g_bg k hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] in
theorem hasDerivAt_chartLieDeTurckComp_of_hasDerivAt
    (gfam : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (s₀ : ℝ)
    (hderiv : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam s) α i j y) (h i j y) s₀)
    (hjoint : ∀ (i j : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ interior (extChartAt I α).target →
      ContDiffAt ℝ ∞ (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y))
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y)
      (PrincipalSymbol.chartDeTurckCorrectionSecondOrderPart (I := I) (gfam s₀) α h i j y +
        lieDerivFirstOrderRemainder (I := I) (gfam s₀) g_bg α h i j y) s₀ := by
  have hfam := isMetricPerturbationFamily_shift (I := I) (gfam := gfam) (α := α) (h := h)
    (s₀ := s₀) hderiv hjoint
  exact hasDerivAt_of_shift
    (DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily.hasDerivAt_chartLieDeTurckComp
      (I := I) hfam g_bg i j hy)




end DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily

end
