module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.Cartesian
public import DifferentialGeometry.Analysis.Matrix.ContDiff

public section

open Set Function Bundle Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff Topology BigOperators

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_jointContMDiffOn_of_chartGram_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2)))
      (Set.Ioo a b ×ˢ Set.univ) := by
  set gsh : ℝ → SmoothRiemannianMetric I M := fun s => g (s + a) with hgsh
  have haddC : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 + a, p.2)) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have hsubC : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 - a, p.2)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have hgram_sh : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gsh p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) (b - a) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    have hmaps : Set.MapsTo (fun p : ℝ × M => (p.1 + a, p.2))
        (Set.Ioo (0 : ℝ) (b - a) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      rintro ⟨s, m⟩ ⟨hs, hm⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hm⟩
    exact (hgram x₀ i j).comp haddC.contMDiffOn hmaps
  have hsh := Family.metricCLMSection_jointContMDiffOn_of_chartGram (I := I) gsh (b - a) hgram_sh
  have hmaps2 : Set.MapsTo (fun p : ℝ × M => (p.1 - a, p.2))
      (Set.Ioo a b ×ˢ (Set.univ : Set M))
      (Set.Ioo (0 : ℝ) (b - a) ×ˢ (Set.univ : Set M)) := by
    rintro ⟨t, m⟩ ⟨ht, _⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, Set.mem_univ _⟩
  have hcomp := hsh.comp hsubC.contMDiffOn hmaps2
  refine hcomp.congr ?_
  rintro ⟨t, m⟩ _
  simp only [Function.comp_apply, hgsh, sub_add_cancel]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contOn_partial_iteratedFDeriv_of_contDiffOn
    {F : ℝ × E → ℝ} {U : Set (ℝ × E)} (hUopen : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (k : ℕ) :
    ContinuousOn
      (fun q : ℝ × E => iteratedFDeriv ℝ k (fun z : E => F (q.1, z)) q.2) U := by
  rw [hUopen.continuousOn_iff]
  intro q hq
  obtain ⟨P, Q, hPopen, hqP, hQopen, hqQ, hPQ⟩ :=
    mem_nhds_prod_iff'.mp (hUopen.mem_nhds hq)
  have hF' : ContDiffOn ℝ ∞ F (P ×ˢ Q) := hF.mono hPQ
  let G : ℝ → E → ℝ := fun t z => F (t, z)
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (P ×ˢ Q) := by
    change ContDiffOn ℝ ∞ (fun p : ℝ × E => F p) (P ×ˢ Q)
    exact hF'
  have hcont : ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ k (G p.1) p.2) (P ×ˢ Q) :=
    DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn hQopen hG k
  have hnhds : P ×ˢ Q ∈ nhds q :=
    prod_mem_nhds (hPopen.mem_nhds hqP) (hQopen.mem_nhds hqQ)
  simpa only [G] using hcont.continuousOn.continuousAt hnhds

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem chartGram_iteratedFDeriv_jointContinuousOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Sp : Set (ℝ × M)}
    (hSp : Sp ⊆ Set.Ioo a b ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : ℕ) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) Sp := by
  have hF := chartGramOnE_jointContDiffOn (I := I) g a b α hsmooth i j
  have hUopen : IsOpen (Set.Ioo a b ×ˢ interior ((extChartAt I α).target)) :=
    isOpen_Ioo.prod isOpen_interior
  have hcore := contOn_partial_iteratedFDeriv_of_contDiffOn hUopen hF k
  have hΨcont : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2)) Sp :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) (hSp hq).2))
  have hΨmaps : Set.MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) Sp
      (Set.Ioo a b ×ˢ interior ((extChartAt I α).target)) :=
    fun q hq => ⟨(hSp hq).1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hSp hq).2⟩
  refine (hcore.comp hΨcont hΨmaps).congr ?_
  intro q _
  rfl

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricFrameComp_jointContMDiffOn_of_chartGram
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Idx : Type} (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (i j : Idx) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (frame i p.2) (frame j p.2))
      (Set.Ioo a b ×ˢ u) := by
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2)))
      (Set.Ioo a b ×ˢ u) :=
    (metricCLMSection_jointContMDiffOn_of_chartGram_Ioo (I := I) g a b hsmooth).mono
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame i p.2)) (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn i).comp contMDiffOn_snd (fun p hp => hp.2)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame j p.2)) (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn j).comp contMDiffOn_snd (fun p hp => hp.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ)
    (b := fun p : ℝ × M => p.2)
    (s := Set.Ioo a b ×ˢ u)
    (ψ := fun p : ℝ × M => (g p.1).inner p.2)
    (v := fun p : ℝ × M => frame i p.2)
    (w := fun p : ℝ × M => frame j p.2)
    hψ hv hw
  intro p hp
  have hpx := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpx
  exact hpx.2

omit [NeZero (Module.finrank ℝ E)] in
theorem cartesianInverseMetric_contDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) E) (K : Set ℝ)
    (hg : ContDiffOn ℝ ∞ (Geometry.Metric.Family.cartesianMetricFamily g) (K ×ˢ (univ : Set E)))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartInvGramMatrix (g p.1) p.2 p.2 i j)
      (K ×ˢ (univ : Set E)) := by
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun p => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := 𝓘(ℝ, E)) (g p.1) p.2 p.2
  have hA : ∀ a b, ContDiffOn ℝ ∞ (fun p => A p a b) (K ×ˢ (univ : Set E)) := by
    intro a b
    have hpair := (hg.clm_apply (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E a))).clm_apply
      (contDiffOn_const (c := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E b))
    apply hpair.congr
    intro p _
    simp only [A, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber, TangentBundle.symmL_model_space]
    rfl
  have hdet : ∀ p ∈ K ×ˢ (univ : Set E), (A p).det ≠ 0 := by
    intro p _
    exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (g p.1) p.2
      (FiberBundle.mem_baseSet_trivializationAt' p.2))
  have hfull := DifferentialGeometry.Analysis.contDiffOn_matrix_inv_of_det_ne_zero hA hdet
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p)⁻¹ i j) (K ×ˢ (univ : Set E))
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hfull i) j)

end DifferentialGeometry.Geometry.Metric
