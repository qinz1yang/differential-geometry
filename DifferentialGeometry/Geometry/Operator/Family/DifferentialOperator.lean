module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem jointScalarOnE_contDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval} {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => scalarOnE (I := I) α (ρ p.1) p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) := by
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target :=
    contMDiffOn_extChartAt_symm (I := I) α
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => p.1) (D.regular ×ˢ interior (extChartAt I α).target) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hmaps2 : Set.MapsTo (fun p : ℝ × E => p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) (extChartAt I α).target :=
    fun p hp => interior_subset hp.2
  have hσ2 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞
      (fun p : ℝ × E => (extChartAt I α).symm p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) :=
    hsymm.comp (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn hmaps2
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (D.regular ×ˢ interior (extChartAt I α).target) :=
    hσ1.prodMk hσ2
  have hmaps : Set.MapsTo (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (D.regular ×ˢ interior (extChartAt I α).target)
      (D.regular ×ˢ (Set.univ : Set M)) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hcomp := hρ.comp hσ hmaps
  exact hcomp.contDiffOn

private theorem jointScalarPartialOnE_contDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) (i : Fin (Module.finrank ℝ E)) {p : ℝ × E}
    (hp : p ∈ D.regular ×ˢ interior (extChartAt I α).target) :
    ContDiffWithinAt ℝ ∞
      (fun q : ℝ × E => partialDeriv (E := E) i
        (fun y => scalarOnE (I := I) α (ρ q.1) y) q.2)
      (D.regular ×ˢ interior (extChartAt I α).target) p := by
  have hΨ := jointScalarOnE_contDiffOn (I := I) hρ α
  exact contDiffWithinAt_partialDeriv (S := D.regular)
    (U := interior (extChartAt I α).target) isOpen_interior hp
    (hΨ.contDiffWithinAt hp) i

private theorem jointScalarPartialOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval} {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun p : ℝ × E => partialDeriv (E := E) i
        (fun y => scalarOnE (I := I) α (ρ p.1) y) p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  exact (jointScalarPartialOnE_contDiffWithinAt (I := I) hρ α i hp).continuousWithinAt

private theorem jointScalarSecondPartialOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval} {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun p : ℝ × E => partialDeriv (E := E) i
        (fun y => partialDeriv (E := E) j
          (fun z => scalarOnE (I := I) α (ρ p.1) z) y) p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  have h1 := jointScalarPartialOnE_contDiffWithinAt (I := I) hρ α j hp
  exact (contDiffWithinAt_partialDeriv (S := D.regular)
    (U := interior (extChartAt I α).target) isOpen_interior hp h1 i).continuousWithinAt

def chartGradientNormSqOfScalar (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    (Ψ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) (g p.1) α i j p.2 *
      partialDeriv (E := E) j (fun y => Ψ (p.1, y)) p.2 *
      partialDeriv (E := E) i (fun y => Ψ (p.1, y)) p.2

def chartLaplacianOfScalar (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    (Ψ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) (g p.1) α i j p.2 *
      (partialDeriv (E := E) i
          (fun y => partialDeriv (E := E) j (fun z => Ψ (p.1, z)) y) p.2 -
        ∑ k : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2 *
            partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)

theorem continuousOn_gradient_norm_sq_chart_of_chartGram
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (hG : ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E},
      s₀ ∈ J → y₀ ∈ interior (extChartAt I α).target →
      ContDiffWithinAt ℝ ∞
        (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
        (J ×ˢ interior (extChartAt I α).target) (s₀, y₀))
    {Ψ : ℝ × E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ interior (extChartAt I α).target)) :
    ContinuousOn (chartGradientNormSqOfScalar (I := I) g α Ψ)
      (J ×ˢ interior (extChartAt I α).target) := by
  unfold chartGradientNormSqOfScalar
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  intro p hp
  obtain ⟨s₀, y₀⟩ := p
  have hFirst : ∀ k : Fin (Module.finrank ℝ E), ContinuousWithinAt
      (fun p : ℝ × E => partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
      (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    intro k
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp
      (hΨ.contDiffWithinAt hp) k).continuousWithinAt
  have hx_base : (extChartAt I α).symm y₀ ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsource : (extChartAt I α).symm y₀ ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target (interior_subset hp.2)
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    exact hsource
  have hdet : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
      (I := I) (g s₀) α ((extChartAt I α).symm y₀)).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos
      (I := I) (g s₀) α hx_base)
  have hGent : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffWithinAt ℝ ∞
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) (g q.1) α ((extChartAt I α).symm q.2) a b)
        (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    intro a b
    simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def] using hG a b hp.1 hp.2
  have hinv := contDiffWithinAt_inv_entry_of_entries (S := J)
    (U := interior (extChartAt I α).target) (G := fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
        (g q.1) α ((extChartAt I α).symm q.2)) (p := (s₀, y₀)) hGent hdet i j
  exact (hinv.continuousWithinAt.mul (hFirst j)).mul (hFirst i)

theorem continuousOn_laplacian_chart_of_chartGram
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (hG : ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E},
      s₀ ∈ J → y₀ ∈ interior (extChartAt I α).target →
      ContDiffWithinAt ℝ ∞
        (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
        (J ×ˢ interior (extChartAt I α).target) (s₀, y₀))
    {Ψ : ℝ × E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ interior (extChartAt I α).target)) :
    ContinuousOn (chartLaplacianOfScalar (I := I) g α Ψ)
      (J ×ˢ interior (extChartAt I α).target) := by
  unfold chartLaplacianOfScalar
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  intro p hp
  obtain ⟨s₀, y₀⟩ := p
  have hFirst : ∀ k : Fin (Module.finrank ℝ E), ContinuousWithinAt
      (fun p : ℝ × E => partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
      (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    intro k
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp
      (hΨ.contDiffWithinAt hp) k).continuousWithinAt
  have hSecond : ContinuousWithinAt
      (fun p : ℝ × E => partialDeriv (E := E) i
        (fun y => partialDeriv (E := E) j (fun z => Ψ (p.1, z)) y) p.2)
      (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    have h1 : ContDiffWithinAt ℝ ∞
        (fun p : ℝ × E => partialDeriv (E := E) j (fun y => Ψ (p.1, y)) p.2)
        (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) :=
      contDiffWithinAt_partialDeriv (S := J)
        (U := interior (extChartAt I α).target) isOpen_interior hp
        (hΨ.contDiffWithinAt hp) j
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp h1 i).continuousWithinAt
  have hx_base : (extChartAt I α).symm y₀ ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsource : (extChartAt I α).symm y₀ ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target (interior_subset hp.2)
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    exact hsource
  have hdet : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
      (I := I) (g s₀) α ((extChartAt I α).symm y₀)).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos
      (I := I) (g s₀) α hx_base)
  have hGent : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffWithinAt ℝ ∞
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) (g q.1) α ((extChartAt I α).symm q.2) a b)
        (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    intro a b
    simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def] using hG a b hp.1 hp.2
  have hinv := contDiffWithinAt_inv_entry_of_entries (S := J)
    (U := interior (extChartAt I α).target) (G := fun q : ℝ × E =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
        (g q.1) α ((extChartAt I α).symm q.2)) (p := (s₀, y₀)) hGent hdet i j
  have hterm : ∀ k : Fin (Module.finrank ℝ E), ContinuousWithinAt
      (fun p : ℝ × E =>
        ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2 *
          partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
      (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    intro k
    have hchrist := contDiffWithinAt_chartChristoffelOfGram (S := J)
      (U := interior (extChartAt I α).target) (G := fun q : ℝ × E =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
          (g q.1) α ((extChartAt I α).symm q.2)) (p := (s₀, y₀))
      isOpen_interior hp hGent hdet i j k
    exact hchrist.continuousWithinAt.mul (hFirst k)
  have hInner : ContinuousWithinAt
      (fun p : ℝ × E => ∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2 *
          partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
      (J ×ˢ interior (extChartAt I α).target) (s₀, y₀) := by
    classical
    refine Finset.induction_on
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) ?_ ?_
    · simpa using (continuousWithinAt_const
        (b := (0 : ℝ)) (x := (s₀, y₀))
        (s := J ×ˢ interior (extChartAt I α).target) :
        ContinuousWithinAt (fun _ : ℝ × E => (0 : ℝ))
          (J ×ˢ interior (extChartAt I α).target) (s₀, y₀))
    · intro a s ha ih
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact (hinv.continuousWithinAt.mul (hSecond.sub hInner))

theorem continuousOn_gradient_norm_sq_chart_of_joint_scalar
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (α : M) {Ψ : ℝ × E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ interior (extChartAt I α).target)) :
    ContinuousOn
      (fun p : ℝ × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            partialDeriv (E := E) j (fun y => Ψ (p.1, y)) p.2 *
            partialDeriv (E := E) i (fun y => Ψ (p.1, y)) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  have hFirst : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
        (J ×ˢ interior (extChartAt I α).target) := by
    intro k p hp
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp
      (hΨ.contDiffWithinAt hp) k).continuousWithinAt
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  exact ((DifferentialGeometry.Geometry.Metric.Family.Regularity.chartInvGramOnE_continuousOn_of_contMDiffOn (I := I) g hg α i j).mul
    (hFirst j)).mul (hFirst i)

theorem continuousOn_laplacian_chart_of_joint_scalar
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (hJ : UniqueDiffOn ℝ J) (α : M) {Ψ : ℝ × E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ interior (extChartAt I α).target)) :
    ContinuousOn
      (fun p : ℝ × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            (partialDeriv (E := E) i
                (fun y => partialDeriv (E := E) j (fun z => Ψ (p.1, z)) y) p.2 -
              ∑ k : Fin (Module.finrank ℝ E),
                ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2 *
                  partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  have hFirst : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => partialDeriv (E := E) k (fun y => Ψ (p.1, y)) p.2)
        (J ×ˢ interior (extChartAt I α).target) := by
    intro k p hp
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp
      (hΨ.contDiffWithinAt hp) k).continuousWithinAt
  have hSecond : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E => partialDeriv (E := E) i
          (fun y => partialDeriv (E := E) j (fun z => Ψ (p.1, z)) y) p.2)
        (J ×ˢ interior (extChartAt I α).target) := by
    intro i j p hp
    have h1 : ContDiffWithinAt ℝ ∞
        (fun p : ℝ × E => partialDeriv (E := E) j (fun y => Ψ (p.1, y)) p.2)
        (J ×ˢ interior (extChartAt I α).target) p :=
      contDiffWithinAt_partialDeriv (S := J)
        (U := interior (extChartAt I α).target) isOpen_interior hp
        (hΨ.contDiffWithinAt hp) j
    exact (contDiffWithinAt_partialDeriv (S := J)
      (U := interior (extChartAt I α).target) isOpen_interior hp h1 i).continuousWithinAt
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  refine ((DifferentialGeometry.Geometry.Metric.Family.Regularity.chartInvGramOnE_continuousOn_of_contMDiffOn (I := I) g hg α i j).mul ?_)
  refine (hSecond i j).sub ?_
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact ((DifferentialGeometry.Geometry.Metric.Family.Regularity.chartChristoffelOnE_continuousOn_of_contMDiffOn (I := I) g hg hJ α i j k).mul
    (hFirst k))

private theorem jointGradientNormSqOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M} {ρ : ℝ → M → ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) :
    ContinuousOn
      (fun p : ℝ × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            partialDeriv (E := E) j (fun y => scalarOnE (I := I) α (ρ p.1) y) p.2 *
            partialDeriv (E := E) i (fun y => scalarOnE (I := I) α (ρ p.1) y) p.2)
      (D.regular ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  exact ((DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) hg
      (J := D.regular) Subset.rfl α i j).continuousOn.mul
    (jointScalarPartialOnE_continuousOn (I := I) hρ α j)).mul
    (jointScalarPartialOnE_continuousOn (I := I) hρ α i)

private theorem jointLaplacianOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M} {ρ : ℝ → M → ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    (α : M) :
    ContinuousOn
      (fun p : ℝ × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            (partialDeriv (E := E) i
                (fun y => partialDeriv (E := E) j
                  (fun z => scalarOnE (I := I) α (ρ p.1) z) y) p.2 -
              ∑ k : Fin (Module.finrank ℝ E),
                ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2 *
                  partialDeriv (E := E) k
                    (fun y => scalarOnE (I := I) α (ρ p.1) y) p.2))
      (D.regular ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  refine ((DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) hg
      (J := D.regular) Subset.rfl α i j).continuousOn.mul ?_)
  refine (jointScalarSecondPartialOnE_continuousOn (I := I) hρ α i j).sub ?_
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact ((DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) hg
      (J := D.regular) Subset.rfl D.regular_isOpen.uniqueDiffOn α i j k).continuousOn.mul
    (jointScalarPartialOnE_continuousOn (I := I) hρ α k))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem slice_contMDiff
    {D : Analysis.TimeInterval.RealTimeInterval} {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M)))
    {t : ℝ} (ht : t ∈ D.regular) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ t) := by
  refine contMDiffOn_univ.mp ?_
  intro x _
  have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (t, x) :=
    hρ.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
  exact (hAt.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

theorem continuousOn_gradient_norm_sq_of_joint_scalar [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun p : ℝ × M => (g p.1).inner p.2
        (gradientFun (I := I) (g p.1) (ρ p.1) p.2)
        (gradientFun (I := I) (g p.1) (ρ p.1) p.2))
      (D.regular ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (ℝ × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) α⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (ℝ × M) := D.regular ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (D.regular ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal := (jointGradientNormSqOnE_continuousOn (I := I) hg hρ α).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    change (g q.1).inner q.2
        (gradFun (I := I) (g q.1) (ρ q.1) q.2)
        (gradFun (I := I) (g q.1) (ρ q.1) q.2) = _
    rw [grad_norm_sq_chart (I := I) (g q.1) α
      ((slice_contMDiff (I := I) hρ hq.1).mdifferentiable (by simp) q.2)
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

theorem continuousOn_laplacian_of_joint_scalar [I.Boundaryless] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (D.regular ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun p : ℝ × M => laplacian (I := I) (leviCivitaConnection (I := I) (g p.1))
        (g p.1) (ρ p.1) p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (ℝ × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) α⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (ℝ × M) := D.regular ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (D.regular ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal := (jointLaplacianOnE_continuousOn (I := I) hg hρ α).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    have htrace := laplacian_eq_chart_hessian_trace (I := I) (g q.1) α
      (slice_contMDiff (I := I) hρ hq.1)
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)
    rw [htrace]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

end DifferentialGeometry.Geometry.Operator
