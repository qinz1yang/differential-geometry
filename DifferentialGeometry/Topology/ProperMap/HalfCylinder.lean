module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Bornology.Real
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem uniform_scalar_divergence_of_isProperMap_of_compact_sublevel
    (R : M → ℝ) (hcompact : ∀ B : ℝ, IsCompact {x : M | R x ≤ B})
    (f : N × ℝ≥0 → M) (hf : IsProperMap f) (B : ℝ) :
    ∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t)) := by
  have hK : IsCompact (f ⁻¹' {x : M | R x ≤ B}) := hf.isCompact_preimage (hcompact B)
  obtain ⟨T, hT⟩ := hK.bddAbove_image
    (continuous_subtype_val.comp continuous_snd).continuousOn
  let U : ℝ≥0 := ⟨max T 0 + 1, by positivity⟩
  refine ⟨U, ?_⟩
  intro x t ht
  by_contra h
  have hx : (x, t) ∈ f ⁻¹' {x : M | R x ≤ B} := not_lt.mp h
  have hu : t.val ≤ T := hT ⟨(x, t), hx, rfl⟩
  have htu : max T 0 + 1 ≤ t.val := ht
  linarith [le_max_left T 0]

theorem isProperMap_of_uniform_scalar_divergence
    [CompactSpace N] [T2Space M] [CompactlyCoherentSpace M]
    (R : M → ℝ) (hR : UpperSemicontinuous R) (f : N × ℝ≥0 → M) (hf : Continuous f)
    (hdiv : ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t))) :
    IsProperMap f := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := (hR.upperSemicontinuousOn K).bddAbove_of_isCompact hK
  obtain ⟨T, hT⟩ := hdiv B
  apply (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T))).of_isClosed_subset
    (hK.isClosed.preimage hf)
  intro z hz
  refine ⟨mem_univ _, zero_le, ?_⟩
  by_contra h
  have hbound := hB ⟨f z, hz, rfl⟩
  exact (not_lt_of_ge hbound) (hT z.1 z.2 (not_le.mp h).le)

theorem isProperMap_iff_uniform_scalarDivergence
    [CompactSpace N] [T2Space M] [CompactlyCoherentSpace M]
    (R : M → ℝ) (hR : UpperSemicontinuous R)
    (hsub : ∀ B : ℝ, IsCompact {x : M | R x ≤ B})
    (f : N × ℝ≥0 → M) (hf : Continuous f) :
    IsProperMap f ↔ ∀ B : ℝ, ∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t)) := by
  constructor
  · intro hproper B
    exact uniform_scalar_divergence_of_isProperMap_of_compact_sublevel R hsub f hproper B
  · intro hdiv
    exact isProperMap_of_uniform_scalar_divergence R hR f hf hdiv

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem closure_image_positive_half_cylinder_of_isProperMap
    (f : N × ℝ≥0 → M) (hf : IsProperMap f) :
    closure (f '' (univ ×ˢ Ioi (0 : ℝ≥0))) = range f := by
  rw [hf.isClosedMap.closure_image_eq_of_continuous hf.continuous,
    closure_prod_eq, closure_univ, closure_Ioi]
  have hnonneg : Ici (0 : ℝ≥0) = univ := by
    apply eq_univ_of_forall
    intro t
    exact t.property
  rw [hnonneg, univ_prod_univ, image_univ]

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem range_sdiff_image_positive_half_cylinder
    (f : N × ℝ≥0 → M) (hf : Function.Injective f) :
    range f \ f '' (univ ×ˢ Ioi (0 : ℝ≥0)) = range (fun x => f (x, 0)) := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, t⟩, rfl⟩, hy⟩
    have ht : t = 0 := by
      by_contra h
      have hpos : (0 : ℝ≥0) < t :=
        lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm h)
      exact hy ⟨(x, t), ⟨mem_univ _, hpos⟩, rfl⟩
    exact ⟨x, by rw [ht]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self (x, 0), ?_⟩
    rintro ⟨⟨z, t⟩, ht, heq⟩
    have hz := congrArg Prod.snd (hf heq)
    exact ne_of_gt (show (0 : ℝ≥0) < t from ht.2) hz

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem range_prodNNReal_eq_range_halfCylinder (f : N × ℝ → M) :
    range (fun p : N × ℝ≥0 => f (p.1, p.2)) =
      range (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨⟨(x, t), t.2⟩, rfl⟩
  · rintro ⟨⟨⟨x, t⟩, ht⟩, rfl⟩
    exact ⟨(x, ⟨t, ht⟩), rfl⟩

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem image_prodNNReal_Ioi_eq_image_prod_Ioi (f : N × ℝ → M) :
    (fun p : N × ℝ≥0 => f (p.1, p.2)) '' (univ ×ˢ Ioi (0 : ℝ≥0)) =
      f '' (univ ×ˢ Ioi (0 : ℝ)) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨(x, t), ⟨mem_univ x, ht.2⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨(x, ⟨t, ht.2.le⟩), ⟨mem_univ x, ht.2⟩, rfl⟩

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem range_zero_prodNNReal_eq_range_zero (f : N × ℝ → M) :
    range (fun p : N × ℝ≥0 => f (p.1, 0)) = range (fun x : N => f (x, 0)) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), rfl⟩

omit [TopologicalSpace N] [TopologicalSpace M] in
theorem injective_prodNNReal_of_injOn_halfCylinder (f : N × ℝ → M)
    (hf : Set.InjOn f (univ ×ˢ Ici (0 : ℝ))) :
    Function.Injective (fun p : N × ℝ≥0 => f (p.1, p.2)) := by
  intro p q hpq
  have hp : (p.1, (p.2 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) :=
    ⟨mem_univ p.1, p.2.2⟩
  have hq : (q.1, (q.2 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) :=
    ⟨mem_univ q.1, q.2.2⟩
  have h := hf hp hq hpq
  have h1 : p.1 = q.1 := congrArg (fun z : N × ℝ => z.1) h
  have h2 : p.2 = q.2 := Subtype.ext (congrArg (fun z : N × ℝ => z.2) h)
  exact Prod.ext h1 h2

theorem image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    [CompactSpace N] [PreconnectedSpace N] {M : Type*} [TopologicalSpace M]
    (f : N × ℝ≥0 → M) (hproper : IsProperMap f) (hinj : Function.Injective f)
    (hopen : IsOpen (f '' (univ ×ˢ Ioi (0 : ℝ≥0)))) (x : N) {t : ℝ≥0} (ht : 0 < t) :
    f '' (univ ×ˢ Ioi (0 : ℝ≥0)) =
        connectedComponentIn (range (fun z : N => f (z, 0)))ᶜ (f (x, t)) ∧
      closure (f '' (univ ×ˢ Ioi (0 : ℝ≥0))) = range f ∧
      frontier (f '' (univ ×ˢ Ioi (0 : ℝ≥0))) =
        range (fun z : N => f (z, 0)) := by
  let P : Set M := f '' (univ ×ˢ Ioi (0 : ℝ≥0))
  let B : Set M := range (fun z : N => f (z, 0))
  have hPB : P ⊆ Bᶜ := by
    rintro y ⟨⟨z, u⟩, hu, rfl⟩ ⟨w, hw⟩
    have hzu : (w, (0 : ℝ≥0)) = (z, u) := hinj hw
    exact (ne_of_gt hu.2) (by simpa using (congrArg Prod.snd hzu).symm)
  have hsdiff : range f \ P = B := range_sdiff_image_positive_half_cylinder f hinj
  have hclosure : closure P = range f :=
    closure_image_positive_half_cylinder_of_isProperMap f hproper
  have hfrontier : frontier P = B := by
    rw [frontier, hclosure, hopen.interior_eq, hsdiff]
  have hcomponent : P = connectedComponentIn Bᶜ (f (x, t)) := by
    apply Subset.antisymm
    · have hN : IsConnected (univ : Set N) := ⟨⟨x, mem_univ x⟩, isPreconnected_univ⟩
      have hI : IsConnected (Ioi (0 : ℝ≥0)) := isConnected_Ioi
      have hP : IsConnected P := hN.prod hI |>.image f hproper.continuous.continuousOn
      exact hP.isPreconnected.subset_connectedComponentIn
        ⟨(x, t), ⟨mem_univ x, ht⟩, rfl⟩ hPB
    · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
      · have hxP : f (x, t) ∈ P := ⟨(x, t), ⟨mem_univ x, ht⟩, rfl⟩
        exact ⟨f (x, t), mem_connectedComponentIn (hPB hxP), hxP⟩
      · rintro y ⟨hyclosure, hycomponent⟩
        have hyrange : y ∈ range f := hclosure ▸ hyclosure
        have hyB : y ∉ B := connectedComponentIn_subset Bᶜ _ hycomponent
        by_contra hyP
        exact hyB (hsdiff ▸ ⟨hyrange, hyP⟩)
  exact ⟨hcomponent, hclosure, hfrontier⟩

end DifferentialGeometry.Topology

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Topology

def halfCylinderHomeomorphProdNNReal (N : Type*) [TopologicalSpace N] :
    {p : N × ℝ // 0 ≤ p.2} ≃ₜ N × ℝ≥0 where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun p := ⟨(p.1, p.2), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {N M : Type*}

theorem range_half_cylinder_eq_image (f : N × ℝ → M) :
    range (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1) =
      f '' (univ ×ˢ Ici (0 : ℝ)) := by
  ext y
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2⟩, rfl⟩

theorem uniform_scalar_divergence_nnreal_iff (R : M → ℝ) (f : N × ℝ → M) (B : ℝ) :
    (∃ T : ℝ≥0, ∀ (x : N) (t : ℝ≥0), T ≤ t → B < R (f (x, t))) ↔
      ∃ T : ℝ, ∀ (x : N) (t : ℝ), T ≤ t → B < R (f (x, t)) := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro x t ht
    exact hT x ⟨t, T.property.trans ht⟩ ht
  · rintro ⟨T, hT⟩
    refine ⟨⟨max T 0, le_max_right T 0⟩, ?_⟩
    intro x t ht
    exact hT x t ((le_max_left T 0).trans ht)

variable [TopologicalSpace N] [TopologicalSpace M]

theorem isProperMap_half_cylinder_iff (f : N × ℝ → M) :
    IsProperMap (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1) ↔
      IsProperMap (fun p : N × ℝ≥0 => f (p.1, p.2)) := by
  constructor
  · intro hf
    exact hf.comp (halfCylinderHomeomorphProdNNReal N).symm.isProperMap
  · intro hf
    exact hf.comp (halfCylinderHomeomorphProdNNReal N).isProperMap

theorem uniform_scalar_divergence_of_isProperMap_half_cylinder
    (R : M → ℝ) (hcompact : ∀ B : ℝ, IsCompact {x : M | R x ≤ B})
    (f : N × ℝ → M) (hf : IsProperMap (fun p : {p : N × ℝ // 0 ≤ p.2} => f p.1))
    (B : ℝ) :
    ∃ T : ℝ, ∀ (x : N) (t : ℝ), T ≤ t → B < R (f (x, t)) := by
  exact (uniform_scalar_divergence_nnreal_iff R f B).mp
    (uniform_scalar_divergence_of_isProperMap_of_compact_sublevel R hcompact
      (fun p : N × ℝ≥0 => f (p.1, p.2)) ((isProperMap_half_cylinder_iff f).mp hf) B)

end DifferentialGeometry.Topology
