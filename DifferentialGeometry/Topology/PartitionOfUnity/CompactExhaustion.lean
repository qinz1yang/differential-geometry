module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.Regular

@[expose] public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem exists_compactExhaustion_cutoff_of_eventually_contains
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (U : ℕ → Set M) (hU : ∀ n, IsOpen (U n))
    (hcover : ∀ K : Set M, IsCompact K → ∃ n0, ∀ n ≥ n0, K ⊆ U n) :
    ∃ (K : ℕ → Set M) (χ : ℕ → M → ℝ),
      (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ U n) ∧
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n)) ∧
      (∀ (n : ℕ) (x : M), χ n x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (χ n) ⊆ U n) ∧
      (∀ n, ∃ W : Set M, IsOpen W ∧ K n ⊆ W ∧ ∀ x ∈ W, χ n x = 1) ∧
      (∀ K' : Set M, IsCompact K' → ∃ n0, ∀ n ≥ n0, K' ⊆ K n) := by
  classical
  have hE : LocallyCompactSpace E := inferInstance
  have hH : LocallyCompactSpace H := I.locallyCompactSpace
  have hM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hW : WeaklyLocallyCompactSpace M := inferInstance
  have hN : NormalSpace M := inferInstance
  let Kx : CompactExhaustion M := CompactExhaustion.choice M
  let fits : ℕ → Prop := fun n => ∃ j ≤ n, (Kx j : Set M) ⊆ U n
  let jidx : ℕ → ℕ := fun n => Nat.findGreatest (fun j => (Kx j : Set M) ⊆ U n) n
  let K : ℕ → Set M := fun n => if fits n then (Kx (jidx n) : Set M) else ∅
  have hKcompact : ∀ n, IsCompact (K n) := by
    intro n
    by_cases h : fits n
    · rw [show K n = Kx (jidx n) from by simp only [K]; rw [ite_eq_left h]]
      exact Kx.isCompact (jidx n)
    · rw [show K n = ∅ from by simp only [K]; rw [ite_eq_right h]]
      exact isCompact_empty
  have hKsub : ∀ n, K n ⊆ U n := by
    intro n
    by_cases h : fits n
    · have hKval : K n = Kx (jidx n) := by simp only [K]; rw [ite_eq_left h]
      obtain ⟨m, hm, hmU⟩ := h
      rw [hKval]
      exact Nat.findGreatest_spec (P := fun j => (Kx j : Set M) ⊆ U n) hm hmU
    · rw [show K n = ∅ from by simp only [K]; rw [ite_eq_right h]]
      exact Set.empty_subset _
  have hKcover : ∀ K' : Set M, IsCompact K' → ∃ n0, ∀ n ≥ n0, K' ⊆ K n := by
    intro K' hK'
    obtain ⟨j0, hj0⟩ := Kx.exists_superset_of_isCompact hK'
    obtain ⟨n0, hn0⟩ := hcover (Kx j0) (Kx.isCompact j0)
    refine ⟨max j0 n0, fun n hn => ?_⟩
    have hjn : j0 ≤ n := (le_max_left j0 n0).trans hn
    have hnn : n0 ≤ n := (le_max_right j0 n0).trans hn
    have hP : (Kx j0 : Set M) ⊆ U n := hn0 n hnn
    have hfit : fits n := ⟨j0, hjn, hP⟩
    have hle : j0 ≤ jidx n := Nat.le_findGreatest hjn hP
    calc
      K' ⊆ Kx j0 := hj0
      _ ⊆ Kx (jidx n) := Kx.subset hle
      _ = K n := by simp only [K]; rw [ite_eq_left hfit]
  have hchoice : ∀ n, ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x : M, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      tsupport f ⊆ U n ∧
      (∃ W : Set M, IsOpen W ∧ K n ⊆ W ∧ ∀ x ∈ W, f x = 1) := by
    intro n
    have hKc : IsCompact (K n) := hKcompact n
    have hKU : K n ⊆ U n := hKsub n
    obtain ⟨V, hVopen, hKV, hVcl⟩ :=
      normal_exists_closure_subset hKc.isClosed (hU n) hKU
    have hKVint : K n ⊆ interior V := by
      rwa [hVopen.interior_eq]
    obtain ⟨f, hf1, hf0, hf01⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := I) (M := M)
        (n := (⊤ : ℕ∞)) hKc.isClosed hKVint
    have hsupp : Function.support (fun x => f x) ⊆ V := by
      intro x hx
      by_contra hxV
      exact hx (hf0 x hxV)
    have htsupp : tsupport (fun x => f x) ⊆ U n :=
      (closure_mono hsupp).trans hVcl
    obtain ⟨W, hWopen, hKW, hWsub⟩ := mem_nhdsSet_iff_exists.mp hf1
    exact ⟨fun x => f x, f.contMDiff, hf01, htsupp,
      ⟨W, hWopen, hKW, fun x hx => hWsub hx⟩⟩
  choose χ hχsmooth hχ01 hχsupp hχone using hchoice
  exact ⟨K, χ, hKcompact, hKsub, hχsmooth, hχ01, hχsupp, hχone, hKcover⟩

end DifferentialGeometry.Topology
