module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

@[expose] public section

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F H G X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace G Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

theorem exists_partialDiffeomorph_of_injOn [Nonempty X]
    {f : X → Y} {S : Set X} {n : ℕ∞ω} (hS : IsOpen S)
    (hf : IsLocalDiffeomorphOn I J n f S) (hinj : InjOn f S) :
    ∃ d : PartialDiffeomorph I J X Y n,
      d.source = S ∧ d.target = f '' S ∧ (d : X → Y) = f := by
  let e₀ := hinj.toPartialEquiv f S
  have hopen : IsOpenMap (S.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (f x.1) ≤ Filter.map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, hS.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact (hf.isLocalHomeomorphOn.map_nhds_eq x.2).ge
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hf.contMDiffOn.continuousOn hopen hS
  have hi : ContMDiffOn J I n e.symm e.target := by
    intro y hy
    obtain ⟨d, hxd, heq⟩ := hf ⟨e.symm y, e.map_target hy⟩
    have hpoint : d (e.symm y) = y := (heq hxd).symm.trans (e.right_inv hy)
    have hdy : y ∈ d.target := by
      rw [← hpoint]
      exact d.toOpenPartialHomeomorph.map_source hxd
    have hleft : d.symm y = e.symm y := by
      conv_lhs => rw [← hpoint]
      exact d.toOpenPartialHomeomorph.left_inv hxd
    let U := d.target ∩ d.symm ⁻¹' S
    have hU : IsOpen U := d.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hS
    have hyU : y ∈ U := ⟨hdy, by change d.symm y ∈ S; rw [hleft]; exact e.map_target hy⟩
    have hmatch : ∀ z ∈ U, e.symm z = d.symm z := by
      intro z hz
      have hdz := d.toOpenPartialHomeomorph.map_target hz.1
      have hright : f (d.symm z) = z := by
        exact (heq (show d.symm z ∈ d.source from hdz)).trans
          (d.toOpenPartialHomeomorph.right_inv hz.1)
      have hze : z ∈ e.target := ⟨d.symm z, hz.2, hright⟩
      exact hinj (e.map_target hze) hz.2 ((e.right_inv hze).trans hright.symm)
    exact ((d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds hdy)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hyU) hmatch)).contMDiffWithinAt
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := hS
           open_target := e.open_target
           contMDiffOn_toFun := hf.contMDiffOn
           contMDiffOn_invFun := hi }, rfl, rfl, rfl⟩

theorem exists_partialDiffeomorph_of_compact_injective_immersion
    {E H P E' H' M E'' H'' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [Nonempty M]
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold I'' ∞ N] [T2Space N]
    (e : P → M) (he : IsSmoothEmbedding I I' ∞ e)
    (hP : IsCompact (univ : Set P))
    (F : M → N) {U : Set M} (hU : IsOpen U) (hUe : range e ⊆ U)
    (hF : ContMDiffOn I' I'' ∞ F U)
    (hinj : InjOn F (range e))
    (himm : ∀ x, x ∈ range e → Function.Injective (mfderiv I' I'' F x))
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E'') :
    ∃ psi : PartialDiffeomorph I' I'' M N ∞,
      range e ⊆ psi.source ∧ EqOn psi F (range e) := by
  have hK : IsCompact (range e) := by
    simpa only [image_univ] using hP.image he.isEmbedding.continuous
  have hloc : ∀ x ∈ range e, IsLocalDiffeomorphAt I' I'' ∞ F x := by
    intro x hx
    have hinj' : Function.Injective (mfderiv I' I'' F x) := himm x hx
    have hsurj : Function.Surjective (mfderiv I' I'' F x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj'
    let A : E' ≃L[ℝ] E'' :=
      ContinuousLinearEquiv.ofBijective (mfderiv I' I'' F x)
        (LinearMap.ker_eq_bot.mpr hinj') (LinearMap.range_eq_top.mpr hsurj)
    have hA : (A : E' →L[ℝ] E'') = mfderiv I' I'' F x := by
      ext v
      rfl
    have hmd : MDifferentiableAt I' I'' F x :=
      (hF.contMDiffAt (hU.mem_nhds (hUe hx))).mdifferentiableAt (by simp)
    have hmd' : HasMFDerivAt I' I'' F x (A : E' →L[ℝ] E'') := by
      rw [hA]
      exact hmd.hasMFDerivAt
    exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv F hF hU x
      (hUe hx) A hmd'
  obtain ⟨V, hV, hKV, hinjV⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hloc x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨d, hxd, heq⟩ := hloc x hx
      exact ⟨d.source, d.open_source.mem_nhds hxd, fun _ hy _ hz he =>
        d.injOn hy hz ((heq hy).symm.trans (he.trans (heq hz)))⟩)
  have hW : IsOpen {x : M | IsLocalDiffeomorphAt I' I'' ∞ F x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨d, hxd, heq⟩ := hx
    filter_upwards [d.open_source.mem_nhds hxd] with y hy
    exact ⟨d, hy, heq⟩
  obtain ⟨psi, hsrc, -, hpsi⟩ := exists_partialDiffeomorph_of_injOn (I := I') (J := I'')
    (hV.inter hW) (fun x => x.2.2) (hinjV.mono inter_subset_left)
  refine ⟨psi, ?_, ?_⟩
  · rw [hsrc]
    exact subset_inter hKV (fun x hx => hloc x hx)
  · rw [hpsi]
    exact fun _ _ => rfl

end DifferentialGeometry.Topology.Manifold
