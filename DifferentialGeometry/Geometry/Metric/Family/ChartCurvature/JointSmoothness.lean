module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs
public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity

@[expose] public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Bundle
open scoped Topology Manifold BigOperators ContDiff Matrix

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_joint_contDiffAt
    (Ψ : ℝ → E → ℝ) (q : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E}
    (hΨ : ContDiffAt ℝ ∞ (fun r : ℝ × E => Ψ r.1 r.2) (s₀, y₀)) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q (fun y => Ψ p.1 y) p.2) (s₀, y₀) := by
  have hf : ContDiffAt ℝ ∞
      (Function.uncurry (fun (p : ℝ × E) (y : E) => Ψ p.1 y))
      ((s₀, y₀), (fun p : ℝ × E => p.2) (s₀, y₀)) := by
    have huncurry : (Function.uncurry (fun (p : ℝ × E) (y : E) => Ψ p.1 y)) =
        (fun r : ℝ × E => Ψ r.1 r.2) ∘ (fun z : (ℝ × E) × E => (z.1.1, z.2)) := by
      funext z; rfl
    rw [huncurry]
    refine hΨ.comp ((s₀, y₀), y₀) ?_
    exact (contDiffAt_fst.comp ((s₀, y₀), y₀) contDiffAt_fst).prodMk contDiffAt_snd
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × E => p.2) (s₀, y₀) := contDiffAt_snd
  have hfd := ContDiffAt.fderiv hf hg (le_refl _)
  exact (ContinuousLinearMap.apply ℝ ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E q)).contDiff.contDiffAt.comp (s₀, y₀) hfd

variable (gfam : ℝ → SmoothRiemannianMetric I M) (α : M)

def chartGramFamilyJointSmoothOn (S : Set ℝ) : Prop :=
  ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E}, s₀ ∈ S →
    y₀ ∈ interior (extChartAt I α).target →
    ContDiffAt ℝ ∞ (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2) (s₀, y₀)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramFamilyJointSmoothOn_const
    (g : SmoothRiemannianMetric I M) (α : M) (S : Set ℝ) :
    chartGramFamilyJointSmoothOn (I := I) (fun _ : ℝ => g) α S := by
  intro i j s₀ y₀ _ hy
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (s₀, y₀) := contDiffAt_snd
  exact (((Coordinates.chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset).contDiffAt
    (isOpen_interior.mem_nhds hy)).comp (s₀, y₀) hsnd

private def chartGramMatrixOnE (gfam : ℝ → SmoothRiemannianMetric I M) (α : M) :
    ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  fun p => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
    (gfam p.1) α ((extChartAt I α).symm p.2)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartGramMatrixOnE_entry_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S) {s₀ : ℝ} {y₀ : E}
    (hs : s₀ ∈ S) (hy : y₀ ∈ interior (extChartAt I α).target)
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => chartGramMatrixOnE (I := I) gfam α q a b)
      (s₀, y₀) := by
  simpa only [chartGramMatrixOnE, Coordinates.chartGramOnE_def] using hG a b hs hy

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartGramMatrixOnE_det_ne
    (gfam : ℝ → SmoothRiemannianMetric I M) (α : M) {s₀ : ℝ} {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    (chartGramMatrixOnE (I := I) gfam α (s₀, y₀)).det ≠ 0 := by
  have hx_base : (extChartAt I α).symm y₀ ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have hy_t : y₀ ∈ (extChartAt I α).target := interior_subset hy
    have hsource : (extChartAt I α).symm y₀ ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy_t
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    exact hsource
  exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos
    (I := I) (gfam s₀) α hx_base)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartGramMatrixOnE_entry_contDiffOn {S : Set ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (gfam p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartGramMatrixOnE (I := I) gfam α q a b)
      (S ×ˢ interior (extChartAt I α).target) := by
  simpa only [chartGramMatrixOnE, Coordinates.chartGramOnE_def] using hg a b

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartGramMatrixOnE_det_ne_of_mem {S : Set ℝ} {p : ℝ × E}
    (hp : p ∈ S ×ˢ interior (extChartAt I α).target) :
    (chartGramMatrixOnE (I := I) gfam α p).det ≠ 0 :=
  chartGramMatrixOnE_det_ne (I := I) gfam α hp.2

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartGramDet_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        (I := I) (g p.1) α ((extChartAt I α).symm p.2)).det)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_det_of_entries (G := chartGramMatrixOnE (I := I) g α)
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b)

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartGramAdjugate_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        (I := I) (g p.1) α ((extChartAt I α).symm p.2)).adjugate a b)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_adjugate_of_entries (G := chartGramMatrixOnE (I := I) g α)
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b) a b

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartInvGramOnE_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (g p.1) α a b p.2)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_inv_entry_of_entries (G := chartGramMatrixOnE (I := I) g α)
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b)
    (fun _ hp => chartGramMatrixOnE_det_ne_of_mem (I := I) (gfam := g) (α := α) hp) a b

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartChristoffel_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) α i j k p.2)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_chartChristoffelOfGram (G := chartGramMatrixOnE (I := I) g α)
    isOpen_interior
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b)
    (fun _ hp => chartGramMatrixOnE_det_ne_of_mem (I := I) (gfam := g) (α := α) hp) i j k

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartRiemannTensor_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => Curvature.chartRiemannTensor (I := I) (g p.1) α i j k l p.2)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_chartRiemannTensorOfGram (G := chartGramMatrixOnE (I := I) g α)
    isOpen_interior
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b)
    (fun _ hp => chartGramMatrixOnE_det_ne_of_mem (I := I) (gfam := g) (α := α) hp) i j k l

omit [NeZero (Module.finrank ℝ E)] in
theorem contDiffOn_chartRicciTensor_of_chartGram {g : ℝ → SmoothRiemannianMetric I M}
    {S : Set ℝ} {α : M}
    (hg : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (S ×ˢ interior (extChartAt I α).target))
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => Curvature.chartRicciTensor (I := I) (g p.1) α i k p.2)
      (S ×ˢ interior (extChartAt I α).target) :=
  Curvature.contDiffOn_chartRicciTensorOfGram (G := chartGramMatrixOnE (I := I) g α)
    isOpen_interior
    (fun a b => chartGramMatrixOnE_entry_contDiffOn (I := I) (gfam := g) (α := α) hg a b)
    (fun _ hp => chartGramMatrixOnE_det_ne_of_mem (I := I) (gfam := g) (α := α) hp) i k

omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (k l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (gfam p.1) α k l p.2) (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have hdet := chartGramMatrixOnE_det_ne (I := I) gfam α (s₀ := s₀) hy
  have hinv := Curvature.contDiffWithinAt_inv_entry_of_entries (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    (fun a b => (hGent a b).contDiffWithinAt) hdet k l
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => (chartGramMatrixOnE (I := I) gfam α q)⁻¹ k l) (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using hinv
  exact hAt


omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffelBracket_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have h := Curvature.contDiffWithinAt_chartChristoffelBracketOfGram (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    isOpen_univ (by simp) (fun a b => (hGent a b).contDiffWithinAt) i j l
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => Curvature.chartChristoffelBracketOfGram (chartGramMatrixOnE (I := I) gfam α) i j l q)
      (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using h
  exact hAt


omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam r.1) α i j k r.2) (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have hdet := chartGramMatrixOnE_det_ne (I := I) gfam α (s₀ := s₀) hy
  have h := Curvature.contDiffWithinAt_chartChristoffelOfGram (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    isOpen_univ (by simp) (fun a b => (hGent a b).contDiffWithinAt) hdet i j k
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => Curvature.chartChristoffelOfGram (chartGramMatrixOnE (I := I) gfam α) i j k q)
      (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using h
  exact hAt


omit [NeZero (Module.finrank ℝ E)] in
lemma partial_chartChristoffel_joint_contDiffAt {S : Set ℝ}
    (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (m i j k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun y => ChartBridge.Christoffel.chartChristoffel (I := I) (gfam r.1) α i j k y) r.2)
      (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have hdet := chartGramMatrixOnE_det_ne (I := I) gfam α (s₀ := s₀) hy
  have hbase := Curvature.contDiffWithinAt_chartChristoffelOfGram (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    isOpen_univ (by simp) (fun a b => (hGent a b).contDiffWithinAt) hdet i j k
  have h := Curvature.contDiffWithinAt_partialDeriv (S := (Set.univ : Set ℝ)) (U := (Set.univ : Set E))
    (Ψ := fun q : ℝ × E => Curvature.chartChristoffelOfGram (chartGramMatrixOnE (I := I) gfam α) i j k q)
    isOpen_univ (p := (s₀, y₀)) (by simp) hbase m
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y => Curvature.chartChristoffelOfGram (chartGramMatrixOnE (I := I) gfam α) i j k (q.1, y)) q.2)
      (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using h
  exact hAt


omit [NeZero (Module.finrank ℝ E)] in
lemma chartRiemannTensor_joint_contDiffAt {S : Set ℝ} (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i j k l : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => Curvature.chartRiemannTensor (I := I) (gfam r.1) α i j k l r.2) (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have hdet := chartGramMatrixOnE_det_ne (I := I) gfam α (s₀ := s₀) hy
  have h := Curvature.contDiffWithinAt_chartRiemannTensorOfGram (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    isOpen_univ (by simp) (fun a b => (hGent a b).contDiffWithinAt) hdet i j k l
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => Curvature.chartRiemannTensorOfGram (chartGramMatrixOnE (I := I) gfam α) i j k l q)
      (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using h
  exact hAt


omit [NeZero (Module.finrank ℝ E)] in
lemma chartRicciTensor_joint_contDiffAt {S : Set ℝ} (hG : chartGramFamilyJointSmoothOn (I := I) gfam α S)
    (i k : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E} (hs : s₀ ∈ S)
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => Curvature.chartRicciTensor (I := I) (gfam r.1) α i k r.2) (s₀, y₀) := by
  classical
  have hGent := fun a b : Fin (Module.finrank ℝ E) =>
    chartGramMatrixOnE_entry_contDiffAt (I := I) gfam α hG hs hy a b
  have hdet := chartGramMatrixOnE_det_ne (I := I) gfam α (s₀ := s₀) hy
  have h := Curvature.contDiffWithinAt_chartRicciTensorOfGram (S := (Set.univ : Set ℝ))
    (U := (Set.univ : Set E)) (G := chartGramMatrixOnE (I := I) gfam α) (p := (s₀, y₀))
    isOpen_univ (by simp) (fun a b => (hGent a b).contDiffWithinAt) hdet i k
  have hAt : ContDiffAt ℝ ∞
      (fun q : ℝ × E => Curvature.chartRicciTensorOfGram (chartGramMatrixOnE (I := I) gfam α) i k q)
      (s₀, y₀) := by
    simpa only [contDiffWithinAt_univ, univ_prod_univ] using h
  exact hAt


end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature
