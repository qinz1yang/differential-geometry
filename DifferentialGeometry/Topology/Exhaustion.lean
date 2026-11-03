module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

structure ExhaustsByOpen {M : Type*} [TopologicalSpace M]
    (U : Nat -> Set M) : Prop where
  isOpen : forall k : Nat, IsOpen (U k)
  mono_step : forall k : Nat, U k ⊆ U (k + 1)
  subset :
    forall K : Set M, IsCompact K ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ U k

namespace ExhaustsByOpen

theorem monotone {M : Type*} [TopologicalSpace M] {U : Nat -> Set M}
    (hU : ExhaustsByOpen U) :
    Monotone U := by
  intro i j hij
  induction hij with
  | refl => intro x hx; exact hx
  | step hle ih =>
      exact Set.Subset.trans ih (hU.mono_step _)

theorem subset_of_le {M : Type*} [TopologicalSpace M] {U : Nat -> Set M}
    (hU : ExhaustsByOpen U) {i j : Nat} (hij : i <= j) :
    U i ⊆ U j :=
  hU.monotone hij

theorem comp_subseq {M : Type*} [TopologicalSpace M]
    {U : Nat -> Set M} (hU : ExhaustsByOpen U)
    {φ : Nat -> Nat} (hφ : StrictMono φ) :
    ExhaustsByOpen (fun k => U (φ k)) := by
  refine ⟨fun k => hU.isOpen (φ k),
    fun k => hU.subset_of_le (hφ.monotone (Nat.le_succ k)), ?_⟩
  intro K hK
  obtain ⟨k0, hk0⟩ := hU.subset K hK
  exact ⟨k0, fun k hk => hk0 (φ k) (le_trans hk (hφ.id_le k))⟩

end ExhaustsByOpen

end CheegerGromovCompactness

open Filter Set

private theorem exists_connected_open_exhaustion_of_compact_exhaustion
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [LocallyConnectedSpace M]
    [R1Space M] (K : CompactExhaustion M) (p : M) :
    ∃ V : ℕ → Set M, Monotone V ∧ (∀ n, IsOpen (V n)) ∧
      (∀ n, IsConnected (V n)) ∧ (∀ n, IsCompact (closure (V n))) ∧
      (∀ n, p ∈ V n) ∧ ∀ C, IsCompact C → ∃ n, C ⊆ V n := by
  classical
  obtain ⟨N, hN⟩ := K.exists_mem p
  let W : ℕ → Set M := fun n => interior (K (n + N + 1))
  have hWopen : ∀ n, IsOpen (W n) := fun n => isOpen_interior
  have hWmono : Monotone W := fun i j hij => interior_mono (K.subset (by omega))
  have hp : ∀ n, p ∈ W n := fun n => K.subset_interior (by omega) hN
  let V : ℕ → Set M := fun n => _root_.connectedComponentIn (W n) p
  have hVopen : ∀ n, IsOpen (V n) := fun n => (hWopen n).connectedComponentIn
  have hVmono : Monotone V := fun i j hij =>
    _root_.connectedComponentIn_mono p (hWmono hij)
  have hpV : ∀ n, p ∈ V n := fun n => _root_.mem_connectedComponentIn (hp n)
  have hVconn : ∀ n, IsConnected (V n) := fun n =>
    _root_.isConnected_connectedComponentIn_iff.mpr (hp n)
  have hVcompact : ∀ n, IsCompact (closure (V n)) := by
    intro n
    exact (K.isCompact (n + N + 1)).closure_of_subset
      ((_root_.connectedComponentIn_subset (W n) p).trans interior_subset)
  have hWcover : ∀ y : M, ∃ n, y ∈ W n := by
    intro y
    obtain ⟨m, hm⟩ := K.exists_mem y
    exact ⟨m, K.subset_interior (by omega) hm⟩
  let S : Set M := ⋃ n, V n
  have hSopen : IsOpen S := isOpen_iUnion hVopen
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨n, hn⟩ := hWcover y
    refine ⟨_root_.connectedComponentIn (W n) y, ?_, (hWopen n).connectedComponentIn,
      _root_.mem_connectedComponentIn hn⟩
    intro z hz hzS
    obtain ⟨m, hm⟩ := mem_iUnion.mp hzS
    have hz1 := _root_.connectedComponentIn_mono y (hWmono (le_max_left n m)) hz
    have hz2 := _root_.connectedComponentIn_mono p (hWmono (le_max_right n m)) hm
    have heq := (_root_.connectedComponentIn_eq hz1).trans
      (_root_.connectedComponentIn_eq hz2).symm
    apply hy
    apply mem_iUnion.mpr
    refine ⟨max n m, ?_⟩
    change y ∈ _root_.connectedComponentIn (W (max n m)) p
    rw [← heq]
    exact _root_.mem_connectedComponentIn (hWmono (le_max_left n m) hn)
  have hS : S = univ := by
    obtain ⟨n, hn⟩ := hWcover p
    exact (show IsClopen S from ⟨hSclosed, hSopen⟩).eq_univ
      ⟨p, mem_iUnion.mpr ⟨n, _root_.mem_connectedComponentIn hn⟩⟩
  have hVcover : ∀ C, IsCompact C → ∃ n, C ⊆ V n := by
    intro C hC
    have hCsub : C ⊆ ⋃ n, V n := by
      have hS' : (⋃ n, V n) = univ := hS
      rw [hS']
      exact subset_univ C
    exact hC.elim_directed_cover V hVopen hCsub hVmono.directed_le
  exact ⟨V, hVmono, hVopen, hVconn, hVcompact, hpV, hVcover⟩

theorem exists_strictMono_and_connected_compact_exhaustion_subset
    {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    [PreconnectedSpace M] [SigmaCompactSpace M] [R1Space M]
    (U : ℕ → Set M) (hU : ∀ K, IsCompact K → ∀ᶠ i in Filter.atTop, K ⊆ U i) (x : M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ V : ℕ → Set M, Monotone V ∧
      (∀ n, IsOpen (V n) ∧ IsConnected (V n) ∧ IsCompact (closure (V n)) ∧
        x ∈ V n ∧ V n ⊆ U (k n)) ∧
      ∀ K, IsCompact K → ∃ n, K ⊆ V n := by
  classical
  obtain ⟨W, hWmono, hWopen, hWconn, hWcompact, hxW, hWcover⟩ :=
    exists_connected_open_exhaustion_of_compact_exhaustion
      (default : CompactExhaustion M) x
  have hN : ∀ n, ∃ N, ∀ i ≥ N, W n ⊆ U i := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hU (closure (W n)) (hWcompact n))
    exact ⟨N, fun i hi => (subset_closure).trans (hN i hi)⟩
  choose N hN using hN
  let k : ℕ → ℕ := Nat.rec (N 0) (fun n j => max (j + 1) (N (n + 1)))
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (k n)).trans_le (le_max_left _ _)
  have hk_ge : ∀ n, N n ≤ k n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨k, hk, W, hWmono, ?_, hWcover⟩
  intro n
  exact ⟨hWopen n, hWconn n, hWcompact n, hxW n,
    hN n (k n) (hk_ge n)⟩

end DifferentialGeometry
