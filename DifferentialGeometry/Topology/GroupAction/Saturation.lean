module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Constructions
public import Mathlib.Algebra.Notation

@[expose] public section

open scoped Pointwise

namespace DifferentialGeometry.GroupAction

open Set

theorem isClosed_saturation_of_subset_locallyFinite {G X ι : Type*}
    [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G ι] (T : ι → Set X) (hT : LocallyFinite T)
    (hTsmul : ∀ (g : G) (i : ι), g • T i = T (g • i))
    (A : Set X) (hA : IsClosed A) (i : ι) (hsub : A ⊆ T i)
    (hinv : ∀ g ∈ MulAction.stabilizer G i, ∀ x ∈ A, g • x ∈ A) :
    IsClosed (⋃ g : G, g • A) := by
  classical
  let F : ι → Set X := fun j => ⋃ g : G, ⋃ (_ : g • i = j), g • A
  have hFsub : ∀ j, F j ⊆ T j := by
    intro j x hx
    obtain ⟨g, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hgj, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rw [← hgj, ← hTsmul]
    exact Set.smul_mem_smul_set (hsub hy)
  have hstab_set : ∀ g ∈ MulAction.stabilizer G i, g • A = A := by
    intro g hg
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      exact hinv g hg y hy
    · intro x hx
      have hx' : g⁻¹ • x ∈ A := hinv g⁻¹ ((MulAction.stabilizer G i).inv_mem hg) x hx
      have hmem : g • (g⁻¹ • x) ∈ g • A := Set.smul_mem_smul_set hx'
      simpa only [smul_inv_smul] using hmem
  have hFclosed : ∀ j, IsClosed (F j) := by
    intro j
    by_cases hj : ∃ g : G, g • i = j
    · obtain ⟨g, rfl⟩ := hj
      have hF : F (g • i) = g • A := by
        apply Set.Subset.antisymm
        · rintro x hx
          obtain ⟨g', hx⟩ := Set.mem_iUnion.mp hx
          obtain ⟨hg', hx⟩ := Set.mem_iUnion.mp hx
          have hstab : g⁻¹ * g' ∈ MulAction.stabilizer G i := by
            rw [MulAction.mem_stabilizer_iff]
            calc
              (g⁻¹ * g') • i = g⁻¹ • (g' • i) := mul_smul _ _ _
              _ = g⁻¹ • (g • i) := by rw [hg']
              _ = i := by rw [smul_smul, inv_mul_cancel, one_smul]
          have hg'eq : g' = g * (g⁻¹ * g') := (mul_inv_cancel_left g g').symm
          rw [hg'eq, mul_smul, hstab_set (g⁻¹ * g') hstab] at hx
          exact hx
        · intro x hx
          exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩
      rw [hF]
      exact hA.smul g
    · have hF : F j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨g, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hg, _⟩ := Set.mem_iUnion.mp hx
        exact hj ⟨g, hg⟩
      rw [hF]
      exact isClosed_empty
  have hU : (⋃ g : G, g • A) = ⋃ j : ι, F j := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr
        ⟨g • i, Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩
    · intro hx
      obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨g, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨g, hx⟩
  rw [hU]
  exact (hT.subset hFsub).isClosed_iUnion hFclosed

theorem isClosed_orbitImage_of_isClosed_saturation {G X : Type*}
    [Group G] [TopologicalSpace X] [MulAction G X] (A : Set X)
    (hsat : IsClosed (⋃ g : G, g • A)) :
    IsClosed (Quotient.mk (MulAction.orbitRel G X) '' A) := by
  let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  have hpre : π ⁻¹' (π '' A) = ⋃ g : G, g • A := by
    ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      obtain ⟨g, hg⟩ := Quotient.exact hax.symm
      exact Set.mem_iUnion.mpr ⟨g, Set.mem_smul_set.mpr ⟨a, ha, hg⟩⟩
    · intro hx
      obtain ⟨g, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
      refine ⟨a, ha, ?_⟩
      exact (Quotient.sound (show MulAction.orbitRel G X (g • a) a from ⟨g, rfl⟩)).symm
  rw [← isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage]
  change IsClosed (π ⁻¹' (π '' A))
  rw [hpre]
  exact hsat

end DifferentialGeometry.GroupAction
