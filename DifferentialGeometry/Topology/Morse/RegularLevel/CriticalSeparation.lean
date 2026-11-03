module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Morse.CriticalPoints
public import DifferentialGeometry.Topology.Connected.FiniteSeparation
public import DifferentialGeometry.Topology.Order.RegularLevelSeparation

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem exists_regular_level_between_of_finite_criticalPoints
    {f : M → ℝ} (hfinite : {p | IsCriticalPointAt I f p}.Finite)
    {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ p, f p = c → ¬ IsCriticalPointAt I f p := by
  have hvalues : (insert a (insert b (f '' {p | IsCriticalPointAt I f p}))).Finite :=
    ((hfinite.image f).insert b).insert a
  obtain ⟨L, _, hdisj, hbetween⟩ := hvalues.exists_finite_disjoint_inter_Ioo_nonempty
  obtain ⟨c, hcL, hac, hcb⟩ := hbetween a (mem_insert _ _)
    b (mem_insert_of_mem _ (mem_insert _ _)) hab
  refine ⟨c, ⟨hac, hcb⟩, ?_⟩
  intro p hp hc
  exact disjoint_left.mp hdisj
    (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨p, hc, hp⟩)) hcL

theorem exists_finite_regular_levels_separating_criticalPoints
    {f : M → ℝ} (hf : Continuous f) (hfinite : {p | IsCriticalPointAt I f p}.Finite)
    (hinj : InjOn f {p | IsCriticalPointAt I f p}) :
    ∃ L : Set ℝ, L.Finite ∧
      (∀ t ∈ L, ∀ p, f p = t → ¬ IsCriticalPointAt I f p) ∧
      ∀ S : Set M, IsPreconnected S → Disjoint S (f ⁻¹' L) →
        (S ∩ {p | IsCriticalPointAt I f p}).Subsingleton := by
  obtain ⟨L, hL, hreg, hsep⟩ :=
    DifferentialGeometry.Topology.exists_finite_regular_levels_separating_finite_set
      hf hfinite hinj
  exact ⟨L, hL, fun t ht p hp hpc => hreg t ht p hpc hp, hsep⟩

theorem exists_finite_regular_levels_separating_criticalPoints_of_isNondegenerate
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M] [CompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hnd : ∀ p, IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    (hinj : InjOn f {p | IsCriticalPointAt I f p}) :
    ∃ L : Set ℝ, L.Finite ∧
      (∀ t ∈ L, ∀ p, f p = t → ¬ IsCriticalPointAt I f p) ∧
      ∀ S : Set M, IsPreconnected S → Disjoint S (f ⁻¹' L) →
        (S ∩ {p | IsCriticalPointAt I f p}).Subsingleton := by
  have hfinite : {p | IsCriticalPointAt I f p}.Finite := by
    simpa only [univ_inter, criticalPoints] using finite_inter_criticalPoints_of_isCompact hf isCompact_univ
      (fun p _ hp => hnd p hp)
  obtain ⟨L, hL, hreg, hsep⟩ :=
    DifferentialGeometry.Topology.exists_finite_regular_levels_separating_finite_set
      hf.continuous hfinite hinj
  exact ⟨L, hL, fun t ht p hp hpc => hreg t ht p hpc hp, hsep⟩

theorem exists_pos_regular_strip_sdiff [I.Boundaryless] [IsManifold I 1 M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) {c : ℝ}
    (hlevel : ∀ x ∈ K, f x = c → IsCriticalPointAt I f x → x ∈ U) :
    ∃ δ > 0, IsCompact ((K ∩ f ⁻¹' Icc (c - δ) (c + δ)) \ U) ∧
      ∀ x ∈ (K ∩ f ⁻¹' Icc (c - δ) (c + δ)) \ U,
        ¬ IsCriticalPointAt I f x := by
  obtain ⟨δ, hδ, hsep⟩ :=
    DifferentialGeometry.Topology.exists_pos_forall_notMem_of_compact_inter_level_subset_open
      hf.continuous (isClosed_criticalPoints_of_contMDiff_one f hf) hK hU hlevel
  refine ⟨δ, hδ, (hK.inter_right (isClosed_Icc.preimage hf.continuous)).diff hU, ?_⟩
  intro x hx hxcrit
  apply hsep x hx.1.1 _ hx.2 hxcrit
  rw [abs_le]
  constructor <;> linarith [hx.1.2.1, hx.1.2.2]

end DifferentialGeometry.Topology.Morse
