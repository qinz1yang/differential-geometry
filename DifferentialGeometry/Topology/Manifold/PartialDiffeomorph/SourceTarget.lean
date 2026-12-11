module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology Filter
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

noncomputable def sourceTargetDiffeomorph
    (e : PartialDiffeomorph I J M N ∞) :
    Diffeomorph I J (⟨e.source, e.open_source⟩ : TopologicalSpace.Opens M)
      (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens N) ∞ := by
  let s : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
  let t : TopologicalSpace.Opens N := ⟨e.target, e.open_target⟩
  change Diffeomorph I J s t ∞
  refine
    { toEquiv := e.toPartialEquiv.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · have hbase : ContMDiff I J ∞ (fun x : s => (e (x : M) : N)) := by
      intro x
      exact (contMDiffAt_subtype_iff (U := s) (f := fun y : M => e y) (x := x)).2
        (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.2))
    exact (ContMDiff.subtypeVal_comp_iff t (fun x : s => (⟨e (x : M),
      e.toPartialEquiv.map_source x.2⟩ : t))).mp (by
        simpa only [Function.comp_def] using hbase)
  · have hbase : ContMDiff J I ∞ (fun y : t => (e.symm (y : N) : M)) := by
      intro y
      exact (contMDiffAt_subtype_iff (I := J) (I' := I) (U := t)
        (f := fun z : N => e.symm z) (x := y)).2
        (e.symm.contMDiffOn_toFun.contMDiffAt (e.open_target.mem_nhds y.2))
    exact (ContMDiff.subtypeVal_comp_iff (I := J) (I' := I) s
      (fun y : t => (⟨e.symm (y : N), e.symm.toPartialEquiv.map_source y.2⟩ : s))).mp (by
        simpa only [Function.comp_def] using hbase)

theorem injOn_of_subset_source (Φ : PartialDiffeomorph I J M N ∞) {s : Set M}
    (hs : s ⊆ Φ.source) : InjOn (Φ : M → N) s := by
  intro x hx y hy hxy
  have h := congrArg Φ.invFun hxy
  rwa [Φ.left_inv' (hs hx), Φ.left_inv' (hs hy)] at h

theorem image_inter_of_subset_source (Φ : PartialDiffeomorph I J M N ∞) {s t : Set M}
    (hs : s ⊆ Φ.source) (ht : t ⊆ Φ.source) :
    Φ '' (s ∩ t) = Φ '' s ∩ Φ '' t :=
  Set.image_inter_on fun _x hx _y hy hxy =>
    injOn_of_subset_source Φ (Set.union_subset hs ht)
      (Or.inr hx) (Or.inl hy) hxy

theorem symm_apply_of_mem_target {η : N → M} (O : PartialDiffeomorph I J M N ∞)
    (hO : ∀ x, x ∈ O.source → η (O x) = x) {y : N} (hy : y ∈ O.target) : O.symm y = η y := by
  have h := hO (O.symm y) (O.map_target hy)
  have hr : O.toPartialEquiv (O.symm.toPartialEquiv y) = y := O.toPartialEquiv.right_inv hy
  rw [hr] at h
  exact h.symm

section PullbackTransition

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {n : ℕ} [NeZero n]

theorem coe_mem_target_of_coe_comp_eq
    (I : ModelWithCorners ℝ E H)
    (c : ι → OpenPartialHomeomorph X (EuclideanHalfSpace n))
    (a : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      M (EuclideanSpace ℝ (Fin n)) ∞)
    (f : X → M)
    (hsource : ∀ i x, x ∈ (c i).source → f x ∈ (a i).source)
    (hforward : ∀ i x, x ∈ (c i).source → (c i x).val = a i (f x))
    (i : ι) (y : EuclideanHalfSpace n) (hy : y ∈ (c i).target) :
    y.val ∈ (a i).target := by
  have hx := (c i).map_target hy
  have he := hforward i ((c i).symm y) hx
  rw [(c i).right_inv hy] at he
  exact he ▸ (a i).map_source (hsource i ((c i).symm y) hx)

theorem apply_symm_of_coe_comp_eq
    (I : ModelWithCorners ℝ E H)
    (c : ι → OpenPartialHomeomorph X (EuclideanHalfSpace n))
    (a : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      M (EuclideanSpace ℝ (Fin n)) ∞)
    (f : X → M)
    (hsource : ∀ i x, x ∈ (c i).source → f x ∈ (a i).source)
    (hforward : ∀ i x, x ∈ (c i).source → (c i x).val = a i (f x))
    (i : ι) (y : EuclideanHalfSpace n) (hy : y ∈ (c i).target) :
    f ((c i).symm y) = (a i).symm y.val := by
  have hx := (c i).map_target hy
  have he := hforward i ((c i).symm y) hx
  rw [(c i).right_inv hy] at he
  exact ((congrArg (a i).symm he).trans
    ((a i).left_inv (hsource i ((c i).symm y) hx))).symm

end PullbackTransition

end PartialDiffeomorph
