module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open Bundle Manifold Set Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v

section ChartedSpace

variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
variable (M : ι → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]

def sigmaAtlas : Set (OpenPartialHomeomorph (Σ i, M i) H) :=
  ⋃ i, (fun e : OpenPartialHomeomorph (M i) H =>
    e.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))) '' atlas H (M i)

private theorem mem_sigmaAtlas_iff {e : OpenPartialHomeomorph (Σ i, M i) H} :
    e ∈ sigmaAtlas M ↔ ∃ (i : ι) (f : OpenPartialHomeomorph (M i) H),
      f ∈ atlas H (M i) ∧ f.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i)) = e := by
  simp only [sigmaAtlas, Set.mem_iUnion, Set.mem_image]

@[instance_reducible]
instance sigmaChartedSpace : ChartedSpace H (Σ i, M i) where
  atlas := sigmaAtlas M
  chartAt := fun x => (chartAt H x.2).lift_openEmbedding
    (IsOpenEmbedding.sigmaMk (i := x.1))
  mem_chart_source := by
    rintro ⟨i, x⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact mem_image_of_mem _ (mem_chart_source H x)
  chart_mem_atlas := by
    rintro ⟨i, x⟩
    exact (mem_sigmaAtlas_iff M).mpr ⟨i, chartAt H x, chart_mem_atlas H x, rfl⟩

theorem sigmaChartedSpace_chartAt (x : Σ i, M i) :
    chartAt H x = (chartAt H x.2).lift_openEmbedding
      (IsOpenEmbedding.sigmaMk (i := x.1)) := rfl

private theorem sigmaChartedSpace_atlas : atlas H (Σ i, M i) = sigmaAtlas M := rfl

end ChartedSpace

section Manifold

variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
variable {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
variable [∀ i, IsManifold I n (M i)]

instance sigmaIsManifold : IsManifold I n (Σ i, M i) where
  compatible := by
    intro e e' he he'
    rw [sigmaChartedSpace_atlas] at he he'
    obtain ⟨i, f, hf, rfl⟩ := (mem_sigmaAtlas_iff M).mp he
    obtain ⟨i', f', hf', rfl⟩ := (mem_sigmaAtlas_iff M).mp he'
    by_cases hii : i = i'
    · subst hii
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact StructureGroupoid.compatible (contDiffGroupoid n I) hf hf'
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      ext z
      simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
        OpenPartialHomeomorph.lift_openEmbedding_symm_source,
        OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
        OpenPartialHomeomorph.lift_openEmbedding_source, Set.mem_image, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro - ⟨y, -, hy⟩
      exact hii (Sigma.mk.inj_iff.mp hy).1.symm

end Manifold

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v

section Orientation

variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
variable {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : ModelWithCorners ℝ E H} [∀ i, IsManifold I ∞ (M i)]
variable {k : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem mem_sigmaTrivializationAt_baseSet_self {i : ι} (p y : M i) :
    (⟨i, y⟩ : Σ j, M j) ∈
        (trivializationAt E (TangentSpace I) (⟨i, p⟩ : Σ j, M j)).baseSet ↔
      y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
    sigmaChartedSpace_chartAt, OpenPartialHomeomorph.lift_openEmbedding_source]
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact sigma_mk_injective hzy ▸ hz
  · exact fun hy => ⟨y, hy, rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem not_mem_sigmaTrivializationAt_baseSet_of_ne {i i' : ι} (h : i ≠ i')
    (p : M i) (y : M i') :
    (⟨i', y⟩ : Σ j, M j) ∉
      (trivializationAt E (TangentSpace I) (⟨i, p⟩ : Σ j, M j)).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, sigmaChartedSpace_chartAt,
    OpenPartialHomeomorph.lift_openEmbedding_source]
  rintro ⟨z, -, hzy⟩
  exact h (congrArg Sigma.fst hzy)

omit [FiniteDimensional ℝ E] [∀ i, IsManifold I ∞ (M i)] in
private theorem extend_sigma_aux {i : ι} (p x : M i) :
    ((chartAt H (⟨i, p⟩ : Σ j, M j)).extend I) ∘
        ((chartAt H (⟨i, x⟩ : Σ j, M j)).extend I).symm =
      ((chartAt H p).extend I) ∘ ((chartAt H x).extend I).symm := by
  funext u
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, sigmaChartedSpace_chartAt,
    OpenPartialHomeomorph.lift_openEmbedding_symm,
    OpenPartialHomeomorph.lift_openEmbedding_apply]

omit [FiniteDimensional ℝ E] [∀ i, IsManifold I ∞ (M i)] in
private theorem extend_sigma_aux_apply {i : ι} (x : M i) :
    ((chartAt H (⟨i, x⟩ : Σ j, M j)).extend I) (⟨i, x⟩ : Σ j, M j) =
      ((chartAt H x).extend I) x := by
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    sigmaChartedSpace_chartAt, OpenPartialHomeomorph.lift_openEmbedding_apply]

omit [FiniteDimensional ℝ E] in
private theorem tangentChartEquiv_sigma_apply {i : ι} (p x : M i)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hx' : (⟨i, x⟩ : Σ j, M j) ∈
      (trivializationAt E (TangentSpace I) (⟨i, p⟩ : Σ j, M j)).baseSet)
    (v : TangentSpace I x) :
    tangentChartEquiv I (Σ j, M j) (⟨i, p⟩ : Σ j, M j) ⟨i, x⟩ hx'
        (show TangentSpace I (⟨i, x⟩ : Σ j, M j) from v) =
      tangentChartEquiv I (M i) p x hx v := by
  rw [tangentChartEquiv, tangentChartEquiv, Trivialization.linearEquivAt_apply,
    Trivialization.linearEquivAt_apply, TangentBundle.trivializationAt_apply,
    TangentBundle.trivializationAt_apply, extend_sigma_aux, extend_sigma_aux_apply]

omit [FiniteDimensional ℝ E] in
private theorem tangentChartEquiv_sigma {i : ι} (p x : M i)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hx' : (⟨i, x⟩ : Σ j, M j) ∈
      (trivializationAt E (TangentSpace I) (⟨i, p⟩ : Σ j, M j)).baseSet) :
    tangentChartEquiv I (Σ j, M j) (⟨i, p⟩ : Σ j, M j) ⟨i, x⟩ hx' =
      tangentChartEquiv I (M i) p x hx := by
  apply LinearEquiv.ext
  intro v
  exact tangentChartEquiv_sigma_apply p x hx hx' v

def manifoldOrientationUnion (hdim : Module.finrank ℝ E = k)
    (o : ∀ i, ManifoldOrientation I (M i) k) : ManifoldOrientation I (Σ i, M i) k where
  dimension_eq := hdim
  orientation x := (o x.1).orientation x.2
  locally_constant := by
    intro p x hx
    obtain ⟨i, p₀⟩ := p
    obtain ⟨i', x₀⟩ := x
    by_cases hii : i' = i
    · subst i'
      have hx₀ := (mem_sigmaTrivializationAt_baseSet_self p₀ x₀).mp hx
      obtain ⟨U, hUopen, hxU, hUsub, hconst⟩ := (o i).locally_constant p₀ x₀ hx₀
      have hU'sub : Sigma.mk i '' U ⊆
          (trivializationAt E (TangentSpace I) (⟨i, p₀⟩ : Σ j, M j)).baseSet := by
        rintro _ ⟨y, hy, rfl⟩
        exact (mem_sigmaTrivializationAt_baseSet_self p₀ y).mpr (hUsub hy)
      refine ⟨Sigma.mk i '' U, (IsOpenEmbedding.sigmaMk (i := i)).isOpenMap U hUopen,
        ⟨x₀, hxU, rfl⟩, hU'sub, ?_⟩
      intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      rw [tangentChartEquiv_sigma p₀ y₀ (hUsub hy₀) (hU'sub ⟨y₀, hy₀, rfl⟩),
        tangentChartEquiv_sigma p₀ x₀ hx₀ hx]
      exact hconst y₀ hy₀
    · exact absurd hx (not_mem_sigmaTrivializationAt_baseSet_of_ne (Ne.symm hii) p₀ x₀)

omit [FiniteDimensional ℝ E] in
theorem manifoldOrientationUnion_orientation (hdim : Module.finrank ℝ E = k)
    (o : ∀ i, ManifoldOrientation I (M i) k) (i : ι) (y : M i) :
    (manifoldOrientationUnion hdim o).orientation (⟨i, y⟩ : Σ j, M j) = (o i).orientation y :=
  rfl

end Orientation

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v

section SigmaEmbedding

variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
variable {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
variable [∀ i, IsManifold I n (M i)]

private theorem lift_openEmbedding_extend_apply {X X' Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Z] [Nonempty Z] {f : X → X'}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (e : OpenPartialHomeomorph X Z) (hf : IsOpenEmbedding f)
    (J : ModelWithCorners 𝕜 E' Z) (x : X) :
    (e.lift_openEmbedding hf).extend J (f x) = e.extend J x := by
  rw [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe,
    Function.comp_apply, Function.comp_apply]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]

theorem sigmaMk_isImmersionOfComplement (i : ι) :
    IsImmersionOfComplement Unit I I n (Sigma.mk i : M i → Σ j, M j) := by
  intro x
  apply IsImmersionAtOfComplement.mk_of_continuousAt (equiv := (.prodUnique 𝕜 E _))
    (by fun_prop) _ _ (mem_chart_source H x) (mem_chart_source H (Sigma.mk i x))
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (Sigma.mk i x))
  intro y hy
  simp only [Function.comp_apply]
  rw [sigmaChartedSpace_chartAt, lift_openEmbedding_extend_apply,
    PartialEquiv.right_inv _ hy]
  simp

theorem isSmoothEmbedding_sigmaMk (i : ι) :
    IsSmoothEmbedding I I n (Sigma.mk i : M i → Σ j, M j) :=
  ⟨(sigmaMk_isImmersionOfComplement (I := I) (n := n) i).isImmersion,
    (IsOpenEmbedding.sigmaMk (i := i)).toIsEmbedding⟩

end SigmaEmbedding

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v
variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
  {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [∀ i, IsManifold I n (M i)]

theorem isLocalDiffeomorph_sigmaMk (i : ι) :
    IsLocalDiffeomorph I I n (Sigma.mk i : M i → Σ j, M j) := by
  intro x
  let c := chartAt H x
  let d := c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))
  let e := c.trans d.symm
  have hc : ContMDiffOn I I n c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn I I n c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn I I n d d.source :=
    contMDiffOn_chart (I := I) (n := n) (x := (⟨i, x⟩ : Σ j, M j))
  have hd' : ContMDiffOn I I n d.symm d.target :=
    contMDiffOn_chart_symm (I := I) (n := n) (x := (⟨i, x⟩ : Σ j, M j))
  let D : PartialDiffeomorph I I (M i) (Σ j, M j) n :=
    { e with
      contMDiffOn_toFun := hd'.comp' hc
      contMDiffOn_invFun := hc'.comp' hd }
  refine ⟨D, ⟨mem_chart_source H x, c.map_source (mem_chart_source H x)⟩, ?_⟩
  intro y hy
  change Sigma.mk i y = Sigma.mk i (c.symm (c y))
  rw [c.left_inv hy.1]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Manifold

universe u v

section SigmaSmooth

variable {ι : Type*} {H : Type*} [TopologicalSpace H] [Nonempty H]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [∀ i, IsManifold I ∞ (X i)]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiffAt_sigma {f : (Σ j, X j) → N} {i : ι} {x : X i}
    (hf : ContMDiffAt I J ∞ (fun y : X i => f ⟨i, y⟩) x) :
    ContMDiffAt I J ∞ f ⟨i, x⟩ := by
  obtain ⟨Φ, hx, hΦ⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i x
  have hΦx : Φ x = ⟨i, x⟩ := (hΦ hx).symm
  have hxt : (⟨i, x⟩ : Σ j, X j) ∈ Φ.target := by
    rw [← hΦx]
    exact Φ.map_source hx
  have hsym : Φ.symm ⟨i, x⟩ = x := by
    rw [← hΦx]
    exact Φ.left_inv hx
  have hinv : ContMDiffAt I I ∞ Φ.symm ⟨i, x⟩ :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hxt)
  have hcomp : ContMDiffAt I J ∞ ((fun y : X i => f ⟨i, y⟩) ∘ Φ.symm) ⟨i, x⟩ := by
    refine ContMDiffAt.comp _ ?_ hinv
    rw [hsym]
    exact hf
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds hxt] with y hy
  have h1 : Φ (Φ.symm y) = y := Φ.right_inv hy
  have h2 : Φ (Φ.symm y) = ⟨i, Φ.symm y⟩ := (hΦ (Φ.map_target hy)).symm
  exact congrArg f (h1.symm.trans h2)

theorem contMDiff_sigma {f : (Σ j, X j) → N}
    (hf : ∀ i, ContMDiff I J ∞ (fun y : X i => f ⟨i, y⟩)) : ContMDiff I J ∞ f := by
  rintro ⟨i, x⟩
  exact contMDiffAt_sigma (hf i x)

theorem mfderiv_sigma_bijective {f : (Σ j, X j) → N} {i : ι} {x : X i}
    (hf : MDifferentiableAt I J f ⟨i, x⟩)
    (hb : Function.Bijective (mfderiv I J (fun y : X i => f ⟨i, y⟩) x)) :
    Function.Bijective (mfderiv I J f ⟨i, x⟩) := by
  have hl := DifferentialGeometry.Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i x
  have hmk : MDifferentiableAt I I (Sigma.mk i : X i → Σ j, X j) x :=
    hl.mdifferentiableAt (by simp)
  have hc := mfderiv_comp x hf hmk
  have hcb : Function.Bijective (mfderiv I I (Sigma.mk i : X i → Σ j, X j) x) :=
    (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
  change Function.Bijective (mfderiv I J (f ∘ Sigma.mk i) x) at hb
  rw [hc] at hb
  have hsurj : Function.Surjective (mfderiv I J f ⟨i, x⟩) := by
    intro w
    obtain ⟨v, hv⟩ := hb.2 w
    exact ⟨_, hv⟩
  refine ⟨fun a b hab => ?_, hsurj⟩
  obtain ⟨a', rfl⟩ := hcb.2 a
  obtain ⟨b', rfl⟩ := hcb.2 b
  exact congrArg _ (hb.1 hab)

theorem isInteriorPoint_sigmaMk_iff {i : ι} (x : X i) :
    I.IsInteriorPoint (⟨i, x⟩ : Σ j, X j) ↔ I.IsInteriorPoint x :=
  ((DifferentialGeometry.Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i x).isInteriorPoint_iff
    (by simp)).symm

theorem exists_sigmaMkPD [∀ i, Nonempty (X i)] (i : ι) :
    ∃ Φ : PartialDiffeomorph I I (X i) (Σ j, X j) ∞, Φ.toPartialEquiv.source = univ ∧
      Φ.toPartialEquiv.target = range (Sigma.mk i) ∧ Φ.toFun = Sigma.mk i := by
  obtain ⟨Φ, h1, h2, h3⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    ((DifferentialGeometry.Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).isLocalDiffeomorphOn univ)
    isOpen_univ univ_nonempty sigma_mk_injective.injOn
  exact ⟨Φ, h1, by rw [h2, image_univ], h3⟩

end SigmaSmooth

end DifferentialGeometry.Topology.Manifold
