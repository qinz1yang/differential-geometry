module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian
namespace IsLocalDiffeomorph

open Set Filter
open _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem exists_partialDiffeomorph_isometry
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    {f : M → N} (hf : _root_.IsLocalDiffeomorph I J ∞ f) {x0 : M}
    (hiso : ∀ᶠ x in 𝓝 x0, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w)) :
    ∃ F : PartialDiffeomorph I J M N ∞,
      EqOn f F F.source ∧ x0 ∈ F.source ∧
      (∀ x ∈ F.source, ∀ v w : TangentSpace I x,
        g.inner x v w = h.inner (F x)
          (mfderiv I J (F : M → N) x v) (mfderiv I J (F : M → N) x w)) ∧
      metricScalarAt g x0 = metricScalarAt h (F x0) := by
  obtain ⟨F, hx0F, hfF⟩ := hf x0
  rcases eventually_nhds_iff.mp hiso with ⟨U0, hisoU0, hU0, hx0U0⟩
  let U : Set M := F.source ∩ U0
  have hU : IsOpen U := F.open_source.inter hU0
  let G : PartialDiffeomorph I J M N ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.restrict F U hU
  have hGsource : G.source = U := by
    change F.source ∩ U = U
    exact Set.inter_eq_right.mpr (fun _ hx => hx.1)
  have hx0G : x0 ∈ G.source := by
    rw [hGsource]
    exact ⟨hx0F, hx0U0⟩
  have hGcoe : (G : M → N) = F := by
    rfl
  have hsourceF : G.source ⊆ F.source := by
    rw [hGsource]
    exact inter_subset_left
  have hFG : EqOn f G G.source := by
    intro x hx
    exact hfF (hsourceF hx)
  have hisoG : ∀ x ∈ G.source, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (G x)
        (mfderiv I J (G : M → N) x v) (mfderiv I J (G : M → N) x w) := by
    intro x hx v w
    have hxU : x ∈ U := by simpa only [hGsource] using hx
    have hxU0 : x ∈ U0 := hxU.2
    have hxFs : x ∈ F.source := hxU.1
    have hev : f =ᶠ[𝓝 x] F := hfF.eventuallyEq_of_mem (F.open_source.mem_nhds hxFs)
    have hfx : f x = F x := hev.self_of_nhds
    have hder : mfderiv I J f x = mfderiv I J F x := hev.mfderiv_eq
    have hpoint := hisoU0 x hxU0
    rw [hfx, hder] at hpoint
    rw [hGcoe]
    exact hpoint v w
  refine ⟨G, hFG, hx0G, hisoG, ?_⟩
  let Uo : TopologicalSpace.Opens M := ⟨G.source, G.open_source⟩
  have hUo : (Uo : Set M) ⊆ G.source := fun _ hx => hx
  have hinner : ∀ y ∈ Uo, ∀ v w : TangentSpace I y,
      g.inner y v w = h.inner (G y)
        (mfderiv I J (G : M → N) y v) (mfderiv I J (G : M → N) y w) := by
    intro y hy
    exact hisoG y hy
  exact DifferentialGeometry.Geometry.Curvature.metricScalarAt_eq_of_partialDiffeomorph_inner
    (I := I) (J := J) g h G Uo hUo hinner (x := x0) hx0G

end IsLocalDiffeomorph
end DifferentialGeometry.Geometry.Riemannian
