module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.LocalRetraction

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

theorem contMDiffAt_of_contDiffAt_comp_embedding
    {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {d : ℕ} (e : Q → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ e)
    (hemb : Topology.IsEmbedding e) {f : ℝ → Q} {x : ℝ}
    (hi : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e (f x)))
    (hf : ContDiffAt ℝ ∞ (e ∘ f) x) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ f x := by
  obtain ⟨r, U, hU, hxU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_local_retraction_of_embedding
      he hemb (f x) hi
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (r ∘ e ∘ f) x :=
    (hr.contMDiffAt (hU.mem_nhds hxU)).comp x hf.contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (hU.mem_nhds hxU)] with y hy
  exact (hleft (f y) hy).symm

end DifferentialGeometry.Geometry.Manifold
