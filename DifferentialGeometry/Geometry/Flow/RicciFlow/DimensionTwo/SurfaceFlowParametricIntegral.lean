module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral
public import DifferentialGeometry.Analysis.Integration.L2.Parametric.FiberInnerSmoothness
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

local instance potentialMeasurable : MeasurableSpace M := borel M
private local instance potentialBorel : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem contDiffOn_integral_of_contMDiffOn_Ioo (μ : Measure M) [IsFiniteMeasure μ] {a b : ℝ}
    (G : ℝ → M → ℝ)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q.1 q.2)
      (Ioo a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, G t x ∂μ) (Ioo a b) := by
  intro t₁ ht₁
  set c := (a + t₁) / 2 with hc
  set d := (t₁ + b) / 2 with hd
  have hac : a < c := by rw [hc]; linarith [ht₁.1]
  have hct : c < t₁ := by rw [hc]; linarith [ht₁.1]
  have htd : t₁ < d := by rw [hd]; linarith [ht₁.2]
  have hdb : d < b := by rw [hd]; linarith [ht₁.2]
  have hmap : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : M × ℝ => (c + p.2, p.1)) :=
    (contMDiff_const.add contMDiff_snd).prodMk contMDiff_fst
  have hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => G (c + p.2) p.1)
      (univ ×ˢ Icc (0 : ℝ) (d - c)) := by
    refine hG.comp hmap.contMDiffOn ?_
    rintro ⟨x, s⟩ ⟨-, hs⟩
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ x⟩
  have hint := contDiffOn_integral_of_jointContMDiffOn_Icc μ (fun x s => G (c + s) x) hf
  have hat : ContDiffAt ℝ ∞ (fun s => ∫ x, G (c + s) x ∂μ) (t₁ - c) :=
    hint.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcomp := hat.comp t₁ (contDiffAt_id.sub contDiffAt_const)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).contDiffWithinAt
  simp only [Function.comp_apply, id, add_sub_cancel]

omit [I.Boundaryless] in
theorem surfaceFlow_contDiffOn_integral
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (G : ℝ → M → ℝ)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q.1 q.2)
      (Ioo 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, G t x ∂riemannianVolumeMeasure I M (S.metric t))
      (Ioo 0 T) := by
  let q := S.metric (T / 2)
  let _ : IsFiniteMeasure (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) q
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Analysis.Integration.Measure.riemannianVolumeDensity q (S.metric p.1) p.2) (Ioo 0 T ×ˢ univ) :=
    Analysis.Integration.Measure.riemannianVolumeDensity_family_contMDiffOn q S.metric isOpen_Ioo
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := (S.family (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)))
        (fun _ h => h) α i j)
  have hH := contDiffOn_integral_of_contMDiffOn_Ioo (riemannianVolumeMeasure I M q)
    (fun t x => Analysis.Integration.Measure.riemannianVolumeDensity q (S.metric t) x * G t x) (hρ.mul hG)
  refine hH.congr fun t _ => ?_
  simpa only [smul_eq_mul] using
    Analysis.Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (S.metric t) (G t)

end DifferentialGeometry.Geometry

end
