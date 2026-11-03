module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
public import DifferentialGeometry.Topology.Manifold.Quotient

@[expose] public section

noncomputable section

open Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem contMDiff_of_lift_through_localDiffeomorph
    {E F G H H' H'' W M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace M] [ChartedSpace H' M]
    [TopologicalSpace N] [ChartedSpace H'' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {L : ModelWithCorners ℝ G H''}
    {p : N → M} (hp : IsLocalDiffeomorph L J ∞ p)
    {f : W → M} (hf : ContMDiff I J ∞ f)
    (g : C(W, N)) (hpg : ∀ x, p (g x) = f x) : ContMDiff I L ∞ g :=
  IsLocalDiffeomorph.contMDiff_of_continuous_of_comp hp g.continuous
    (by simpa only [Function.comp_def, hpg] using hf) le_rfl

theorem exists_smooth_lift_of_simplyConnected
    {E F G H H' H'' W M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    [TopologicalSpace W] [ChartedSpace H W] [SimplyConnectedSpace W]
    [TopologicalSpace M] [ChartedSpace H' M]
    [TopologicalSpace N] [ChartedSpace H'' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {L : ModelWithCorners ℝ G H''}
    {p : N → M} (hp : IsCoveringMap p) (hps : IsLocalDiffeomorph L J ∞ p)
    (f : W → M) (hf : ContMDiff I J ∞ f) (w₀ : W) (n₀ : N) (hn₀ : p n₀ = f w₀) :
    ∃ g : C(W, N), g w₀ = n₀ ∧ (∀ x, p (g x) = f x) ∧ ContMDiff I L ∞ g := by
  have : LocallyPathConnectedSpace W :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  obtain ⟨g, ⟨hg₀, hpg⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨f, hf.continuous⟩ w₀ n₀ hn₀
  have hpg' : ∀ x, p (g x) = f x := fun x ↦ congrFun hpg x
  exact ⟨g, hg₀, hpg', contMDiff_of_lift_through_localDiffeomorph hps hf g hpg'⟩

theorem contMDiff_one_of_lift_through_localDiffeomorph
    {E F G H H' H'' W M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace M] [ChartedSpace H' M]
    [TopologicalSpace N] [ChartedSpace H'' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {L : ModelWithCorners ℝ G H''}
    {p : N → M} (hp : IsLocalDiffeomorph L J ∞ p)
    {f : W → M} (hf : ContMDiff I J 1 f)
    (g : C(W, N)) (hpg : ∀ x, p (g x) = f x) : ContMDiff I L 1 g :=
  IsLocalDiffeomorph.contMDiff_of_continuous_of_comp hp g.continuous
    (by simpa only [Function.comp_def, hpg] using hf) (by exact WithTop.coe_le_coe.mpr le_top)

end DifferentialGeometry.Topology
