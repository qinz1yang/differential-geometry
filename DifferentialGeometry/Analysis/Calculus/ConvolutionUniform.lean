module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology Convolution NNReal

namespace ContDiffBump

theorem tendstoUniformlyOn_convolution_compact_family
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (f : K → EuclideanSpace ℝ (Fin d) → F) (hf : Continuous (Function.uncurry f))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) :
    TendstoUniformlyOn
      (fun i (p : K × EuclideanSpace ℝ (Fin d)) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (Function.uncurry f) l (univ ×ˢ s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlocal : TendstoLocallyUniformly
      (fun i (p : K × E) =>
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f p.1) p.2)
      (Function.uncurry f) l := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro p
    have hparam : Tendsto (fun q : (ι × (K × E)) × E => (q.1.2.1, q.2))
        ((l ×ˢ 𝓝 p) ×ˢ 𝓝 p.2) (𝓝 (p.1, p.2)) :=
      ((continuous_fst.tendsto p).comp (tendsto_snd.comp tendsto_fst)).prodMk_nhds
        tendsto_snd
    have hconv : Tendsto
        (fun q : ι × (K × E) =>
          ((φ q.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            f q.2.1) q.2.2)
        (l ×ˢ 𝓝 p) (𝓝 (f p.1 p.2)) := by
      apply ContDiffBump.convolution_tendsto_right
        (φ := fun q : ι × (K × E) => φ q.1)
        (g := fun q : ι × (K × E) => f q.2.1)
        (k := fun q : ι × (K × E) => q.2.2)
      · exact hφ.comp tendsto_fst
      · exact Eventually.of_forall fun q =>
          (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hf.tendsto p).comp hparam
      · exact (continuous_snd.tendsto p).comp tendsto_snd
    exact (((hf.tendsto p).comp tendsto_snd).prodMk_nhds hconv).mono_right
      (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_univ.prod hs)).mp hlocal.tendstoLocallyUniformlyOn

end ContDiffBump
