module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

private theorem contMDiffAt_of_contDiffAt_productChart
    {P E F H M : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [IsManifold I n M]
    {α x : M} (hx : x ∈ (extChartAt I α).source) (t : P) (e : E ≃L[ℝ] F)
    {f : P × M → ℝ}
    (hf : ContDiffAt ℝ n
      (fun q : P × F => f (q.1, (extChartAt I α).symm (e.symm q.2)))
      (t, e (extChartAt I α x))) :
    ContMDiffAt ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, ℝ) n f (t, x) := by
  have hcoords : ContMDiffAt ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, P × F) n
      (fun q : P × M => (q.1, e (extChartAt I α q.2))) (t, x) := by
    have hα : ContMDiffAt I 𝓘(ℝ, E) n (extChartAt I α) x :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
    have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n e (extChartAt I α x) :=
      contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
    have heα : ContMDiffAt I 𝓘(ℝ, F) n
        (fun y : M => e (extChartAt I α y)) x :=
      he.comp x hα
    have hsnd : ContMDiffAt (𝓘(ℝ, P).prod I) I n (Prod.snd : P × M → M) (t, x) :=
      contMDiffAt_snd
    have hsecond : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) n
        (fun q : P × M => e (extChartAt I α q.2)) (t, x) :=
      ContMDiffAt.comp (I := 𝓘(ℝ, P).prod I) (I' := I)
        (I'' := 𝓘(ℝ, F)) (f := (Prod.snd : P × M → M)) (t, x) heα hsnd
    exact contMDiffAt_fst.prodMk_space hsecond
  have hraw : ContMDiffAt 𝓘(ℝ, P × F) 𝓘(ℝ, ℝ) n
      (fun q : P × F => f (q.1, (extChartAt I α).symm (e.symm q.2)))
      (t, e (extChartAt I α x)) :=
    contMDiffAt_iff_contDiffAt.mpr hf
  have hcomp : ContMDiffAt ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, ℝ) n
      ((fun q : P × F => f (q.1, (extChartAt I α).symm (e.symm q.2))) ∘
        fun q : P × M => (q.1, e (extChartAt I α q.2))) (t, x) :=
    hraw.comp (t, x) hcoords
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source α).mem_nhds hx)] with q hq
  simp only [Function.comp_apply, e.symm_apply_apply, (extChartAt I α).left_inv hq]

theorem contMDiffAt_of_contDiffOn_compact_product_chart
    {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {f : P × M → ℝ} {t : P} {x : M} {s : Set P}
    (hs : IsOpen s) (ht : t ∈ s)
    (h : ∀ Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen Ω → IsCompact (closure Ω) →
      (toEuclidean (E := E)).symm '' closure Ω ⊆ (extChartAt I x).target →
      ContDiffOn ℝ ∞
        (fun q : P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          f (q.1, (extChartAt I x).symm ((toEuclidean (E := E)).symm q.2)))
        (s ×ˢ Ω)) :
    ContMDiffAt ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, ℝ) ∞ f (t, x) := by
  let e := toEuclidean (E := E)
  let y := e (extChartAt I x x)
  have hy : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hyU : y ∈ e.symm ⁻¹' (extChartAt I x).target := by
    change e.symm (e (extChartAt I x x)) ∈ (extChartAt I x).target
    simpa only [e.symm_apply_apply] using hy
  have hU : IsOpen (e.symm ⁻¹' (extChartAt I x).target) :=
    (isOpen_extChartAt_target x).preimage e.symm.continuous
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hyU)
  let Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := Metric.ball y r
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hyΩ : y ∈ Ω := Metric.mem_ball_self hr
  have hΩc : IsCompact (closure Ω) :=
    (isCompact_closedBall y r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hΩt : e.symm '' closure Ω ⊆ (extChartAt I x).target := by
    rintro z ⟨w, hw, rfl⟩
    exact hball (Metric.closure_ball_subset_closedBall hw)
  have hsmooth : ContDiffOn ℝ ∞
      (fun q : P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        f (q.1, (extChartAt I x).symm (e.symm q.2)))
      (s ×ˢ Ω) := h Ω hΩ hΩc hΩt
  have hsAt : ContDiffAt ℝ ∞
      (fun q : P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        f (q.1, (extChartAt I x).symm (e.symm q.2))) (t, y) :=
    hsmooth.contDiffAt ((hs.prod hΩ).mem_nhds ⟨ht, hyΩ⟩)
  exact contMDiffAt_of_contDiffAt_productChart (I := I) (e := e)
    (mem_extChartAt_source x) t (by simpa only [y] using hsAt)

end DifferentialGeometry.Analysis
