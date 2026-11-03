module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold _root_.Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
  [TopologicalSpace N] [ChartedSpace G N]

def partialDiffeomorphOfInjectiveLocalDiffeomorph (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    PartialDiffeomorph I J M N ∞ := by
  let hopen := hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  let e := hopen.toOpenPartialHomeomorph f
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hf.contMDiff.contMDiffOn
    contMDiffOn_invFun := ?_ }
  change ContMDiffOn J I ∞ e.symm e.target
  intro y hy
  have hyrange : y ∈ range f := by
    simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using hy
  obtain ⟨x, rfl⟩ := hyrange
  have heq : (e.symm : N → M) =ᶠ[nhds (f x)] (hf x).localInverse := by
    filter_upwards [e.open_target.mem_nhds hy,
      (hf x).localInverse_open_source.mem_nhds (hf x).localInverse_mem_source]
      with q hq hqsrc
    have hqrange : q ∈ range f := by
      simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using hq
    apply hinj
    rw [hopen.toOpenPartialHomeomorph_right_inv f hqrange,
      (hf x).localInverse_right_inv hqsrc]
  exact ((hf x).contMDiffAt_localInverse.congr_of_eventuallyEq heq).contMDiffWithinAt

@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_apply (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) (x : M) :
    partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj x = f x := rfl

@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_source (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    (partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj).source = univ := rfl

@[simp] theorem partialDiffeomorphOfInjectiveLocalDiffeomorph_target (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) :
    (partialDiffeomorphOfInjectiveLocalDiffeomorph f hf hinj).target = range f := by
  exact (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).toOpenPartialHomeomorph_target f

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
