module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.AnisotropicJoint
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial

public section

section

open Set
open scoped BigOperators ContDiff Matrix Topology

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity



open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section AnisotropicChartRegularity

variable {g : ℝ → SmoothRiemannianMetric I M} {α : M} {V : Set E} {T : ℝ} {k : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramMatrix_det_anisotropicJointContDiffOn
    (hV : IsOpen V)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y)).det) := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      AnisotropicJointContDiffOn k T V
        (fun t y => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y) (σ i) i) := by
    intro σ
    refine AnisotropicJointContDiffOn.smul hV ?_ _
    exact anisoOn_finsetProd hV Finset.univ (fun i _ => hg (σ i) i)
  have hsum := anisoOn_finsetSum hV Finset.univ (fun σ _ => hterm σ)
  refine hsum.congr hV _ (fun t ht y hy => ?_)
  beta_reduce
  rw [Matrix.det_apply']

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramMatrix_adjugate_anisotropicJointContDiffOn
    (hV : IsOpen V)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (a b : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y)).adjugate a b) := by
  classical
  have hentry : ∀ r c : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y =>
          ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y)).updateRow b
            (Pi.single a 1)) r c) := by
    intro r c
    by_cases hr : r = b
    · have hconst := anisoOn_const (k := k) (T := T) (V := V)
        (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) a 1 c)
      refine hconst.congr hV _ (fun t ht y hy => ?_)
      beta_reduce
      rw [Matrix.updateRow_apply, ite_eq_left hr]
    · refine (hg r c).congr hV _ (fun t ht y hy => ?_)
      beta_reduce
      rw [Matrix.updateRow_apply, ite_eq_right hr]
      rfl
  have hterm : ∀ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      AnisotropicJointContDiffOn k T V
        (fun t y => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y)).updateRow b
              (Pi.single a 1)) (σ i) i) := by
    intro σ
    refine AnisotropicJointContDiffOn.smul hV ?_ _
    exact anisoOn_finsetProd hV Finset.univ (fun i _ => hentry (σ i) i)
  have hsum := anisoOn_finsetSum hV Finset.univ (fun σ _ => hterm σ)
  refine hsum.congr hV _ (fun t ht y hy => ?_)
  beta_reduce
  rw [Matrix.adjugate_apply, Matrix.det_apply']

omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramMatrix_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (a b : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y =>
        chartInvGramMatrix (I := I) (g t) α ((extChartAt I α).symm y) a b) := by
  classical
  have hdet := chartGramMatrix_det_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
    (k := k) hV hg
  have hdet_ne : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ V,
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g t) α ((extChartAt I α).symm y)).det ≠ 0 := by
    intro t _ y hy
    have hy_t : y ∈ (extChartAt I α).target := interior_subset (hVsub hy)
    have hsrc : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      have := (extChartAt I α).map_target hy_t
      rwa [extChartAt_source (I := I)] at this
    have hbase : (extChartAt I α).symm y ∈
        (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source
        (I := I)]
      exact hsrc
    exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g t) α hbase)
  have hinv := hdet.inv hV hdet_ne
  have hadj := chartGramMatrix_adjugate_anisotropicJointContDiffOn (g := g) (α := α)
    (T := T) (k := k) hV hg a b
  refine (hinv.mul hV hadj).congr hV _ (fun t ht y hy => ?_)
  rw [chartInvGramMatrix, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (i j c : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α i j c y) := by
  classical
  have hterm : ∀ l : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => chartInvGramMatrix (I := I) (g t) α ((extChartAt I α).symm y) c l *
          (dirDeriv (chartModelBasis E i) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α l j) y +
            dirDeriv (chartModelBasis E j) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α l i) y -
            dirDeriv (chartModelBasis E l) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α i j) y)) := by
    intro l
    refine (chartInvGramMatrix_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
      (k := k) hV hVsub hg c l).mul hV ?_
    exact (((hg l j).pdShift hV (chartModelBasis E i)).add hV
      ((hg l i).pdShift hV (chartModelBasis E j))).sub hV
      ((hg i j).pdShift hV (chartModelBasis E l))
  have hsum := (anisoOn_finsetSum hV Finset.univ (fun l _ => hterm l)).smul hV (1 / 2 : ℝ)
  refine hsum.congr hV _ (fun t ht y hy => ?_)
  rw [DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_def]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannTensor_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (i j l c : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => DifferentialGeometry.Geometry.Curvature.chartRiemannTensor (I := I) (g t) α i j l c y) := by
  classical
  have hchr := fun a b d =>
    chartChristoffel_anisotropicJointContDiffOn (g := g) (α := α) (T := T) (k := k)
      hV hVsub hg a b d
  have hterm : AnisotropicJointContDiffOn k T V
      (fun t y =>
        dirDeriv (chartModelBasis E j) (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α i l c) y -
          dirDeriv (chartModelBasis E l) (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α i j c) y +
          (∑ m : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α j m c y *
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α i l m y -
              DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α l m c y *
                DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α i j m y))) := by
    refine (((hchr i l c).pdShift hV (chartModelBasis E j)).sub hV
      ((hchr i j c).pdShift hV (chartModelBasis E l))).add hV ?_
    refine anisoOn_finsetSum hV Finset.univ (fun m _ => ?_)
    exact ((hchr j m c).mul hV (hchr i l m)).sub hV
      ((hchr l m c).mul hV (hchr i j m))
  refine hterm.congr hV _ (fun t ht y hy => ?_)
  rw [DifferentialGeometry.Geometry.Curvature.chartRiemannTensor_def]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y)) :
    ∀ i j : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Curvature.chartRicciTensor (I := I) (g t) α i j y) := by
  intro i j
  have hsum := anisoOn_finsetSum hV Finset.univ
    (fun l _ => chartRiemannTensor_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
      (k := k) hV hVsub hg i l j l)
  refine hsum.congr hV _ (fun t ht y hy => ?_)
  rw [DifferentialGeometry.Geometry.Curvature.chartRicciTensor_def]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (g_bg : SmoothRiemannianMetric I M) (c : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => chartDeTurckVFComp (I := I) (g t) g_bg α c y) := by
  classical
  have hterm : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => chartInvGramMatrix (I := I) (g t) α ((extChartAt I α).symm y) a b *
          (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g t) α a b c y -
            DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b c y)) := by
    intro a b
    refine (chartInvGramMatrix_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
      (k := k) hV hVsub hg a b).mul hV ?_
    refine (chartChristoffel_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
      (k := k) hV hVsub hg a b c).sub hV ?_
    exact anisoOn_timeIndep hV
      ((chartChristoffel_contDiffOn_interior (I := I) g_bg α a b c).mono hVsub)
  have hsum := anisoOn_finsetSum hV Finset.univ
    (fun a _ => anisoOn_finsetSum hV Finset.univ (fun b _ => hterm a b))
  refine hsum.congr hV _ (fun t ht y hy => ?_)
  rw [chartDeTurckVFComp_def]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieDeTurckComp_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => chartLieDeTurckComp (I := I) (g t) g_bg α i j y) := by
  classical
  have hvf := fun c =>
    chartDeTurckVFComp_anisotropicJointContDiffOn (g := g) (α := α) (T := T) (k := k)
      hV hVsub hg g_bg c
  have h1 : AnisotropicJointContDiffOn k T V
      (fun t y => ∑ c : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) (g t) g_bg α c y *
          dirDeriv (chartModelBasis E c) (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α i j) y) :=
    anisoOn_finsetSum hV Finset.univ (fun c _ => (hvf c).mul hV
      ((hg i j).pdShift hV (chartModelBasis E c)))
  have h2 : AnisotropicJointContDiffOn k T V
      (fun t y => ∑ c : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α c j y *
          dirDeriv (chartModelBasis E i)
            (chartDeTurckVFComp (I := I) (g t) g_bg α c) y) :=
    anisoOn_finsetSum hV Finset.univ (fun c _ => (hg c j).mul hV
      ((hvf c).pdShift hV (chartModelBasis E i)))
  have h3 : AnisotropicJointContDiffOn k T V
      (fun t y => ∑ c : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α i c y *
          dirDeriv (chartModelBasis E j)
            (chartDeTurckVFComp (I := I) (g t) g_bg α c) y) :=
    anisoOn_finsetSum hV Finset.univ (fun c _ => (hg i c).mul hV
      ((hvf c).pdShift hV (chartModelBasis E j)))
  refine ((h1.add hV h2).add hV h3).congr hV _ (fun t ht y hy => ?_)
  rw [chartLieDeTurckComp_def]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckRicciRHS_anisotropicJointContDiffOn
    (hV : IsOpen V) (hVsub : V ⊆ interior (extChartAt I α).target)
    (hg : ∀ a b : Fin (Module.finrank ℝ E),
      AnisotropicJointContDiffOn k T V
        (fun t y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) α a b y))
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) :
    AnisotropicJointContDiffOn k T V
      (fun t y => Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS (I := I) (g t) g_bg α i j y) := by
  have hric := chartRicciTensor_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
    (k := k) hV hVsub hg i j
  have hlie := chartLieDeTurckComp_anisotropicJointContDiffOn (g := g) (α := α) (T := T)
    (k := k) hV hVsub hg g_bg i j
  refine ((hric.smul hV (-2 : ℝ)).add hV hlie).congr hV _ (fun t ht y hy => ?_)
  rw [Spectral.Intrinsic.DeTurckCoefficients.Chart.chartDeTurckRicciRHS_def]

end AnisotropicChartRegularity



end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity

end
