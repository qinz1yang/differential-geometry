import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Chart.Density
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.Partition
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.ChartC1Approximation

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

private theorem flatJoin_stable
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) {k n : Nat} (hkn : k ≤ n) {s : Real}
    (hs : s ≤ t k) :
    flatJoin x t f n s = flatJoin x t f k s := by
  induction n with
  | zero => simp only [Nat.le_zero.mp hkn, flatJoin]
  | succ n hn =>
      rcases hkn.eq_or_lt with rfl | hkn
      · rfl
      · rw [flatJoin, (Iic (t n)).piecewise_eq_of_mem]
        · exact hn (Nat.le_of_lt_succ hkn)
        · exact hs.trans (ht (Nat.le_of_lt_succ hkn))

private theorem flatJoin_node
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) (hzero : x = f 0 (t 0))
    (hnode : ∀ i, f i (t (i + 1)) = f (i + 1) (t (i + 1)))
    {n i : Nat} (hi : i < n) :
    flatJoin x t f n (t i) = f i (t i) := by
  have hbase : ∀ j, flatJoin x t f j (t j) = f j (t j) := by
    intro j
    induction j with
    | zero => simpa only [flatJoin] using hzero
    | succ j hj =>
        rw [flatJoin]
        by_cases heq : t (j + 1) ≤ t j
        · have hnodes : t (j + 1) = t j :=
            le_antisymm heq (ht (Nat.le_succ j))
          rw [(Iic (t j)).piecewise_eq_of_mem _ _ heq]
          simpa only [hnodes] using hj.trans (by simpa only [hnodes] using hnode j)
        · exact ((Iic (t j)).piecewise_eq_of_notMem _ _ heq).trans (hnode j)
  calc
    flatJoin x t f n (t i) = flatJoin x t f i (t i) :=
      flatJoin_stable x t f ht (Nat.le_of_lt hi) le_rfl
    _ = f i (t i) := hbase i

private theorem flatJoin_closed
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) (hzero : x = f 0 (t 0))
    (hnode : ∀ i, f i (t (i + 1)) = f (i + 1) (t (i + 1)))
    {n i : Nat} (hi : i < n) {s : Real}
    (hs : s ∈ Icc (t i) (t (i + 1))) :
    flatJoin x t f n s = f i s := by
  rcases hs.1.eq_or_lt with rfl | hlt
  · exact flatJoin_node x t f ht hzero hnode hi
  · exact flatJoin_eq x t f ht hi hlt hs.2

theorem exists_mem_Icc_of_monotone
    {m : Nat} (hm : 0 < m) (t : Fin (m + 1) → Real)
    (ht : Monotone t) {a b s : Real} (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (hs : s ∈ Icc a b) :
    ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
  let P : Nat → Prop := fun k ↦ ∃ hk : k < m + 1, s ≤ t ⟨k, hk⟩
  have hP : ∃ k, P k := by
    refine ⟨m, Nat.lt_succ_self m, ?_⟩
    have hlast : t ⟨m, Nat.lt_succ_self m⟩ = b := by
      simpa only [Fin.last] using htlast
    simpa only [hlast] using hs.2
  let k := Nat.find hP
  rcases Nat.find_spec hP with ⟨hklt, hks⟩
  by_cases hk0 : k = 0
  · let i : Fin m := ⟨0, hm⟩
    refine ⟨i, ?_⟩
    have hsa : s = a := by
      apply le_antisymm
      · have hidx : (⟨k, hklt⟩ : Fin (m + 1)) = 0 := by
          ext
          exact hk0
        rw [hidx, ht0] at hks
        exact hks
      · exact hs.1
    subst s
    constructor
    · have hidx : i.castSucc = (0 : Fin (m + 1)) := by ext; rfl
      rw [hidx, ht0]
    · rw [← ht0]
      exact ht (Fin.zero_le _)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkle : k ≤ m := Nat.le_of_lt_succ hklt
    let i : Fin m := ⟨k - 1, by omega⟩
    have hprev : ¬ P (k - 1) := Nat.find_min hP (by omega)
    refine ⟨i, ?_⟩
    constructor
    · have hnot : ¬ s ≤ t ⟨k - 1, by omega⟩ := by
        intro hle
        exact hprev ⟨by omega, hle⟩
      exact le_of_lt (lt_of_not_ge hnot)
    · have hidx : i.succ = (⟨k, hklt⟩ : Fin (m + 1)) := by
        ext
        change k - 1 + 1 = k
        omega
      rw [hidx]
      exact hks

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

omit [CompleteSpace E] in
theorem exists_c1_of_flat_const_nhds_endpoints
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop ∧
      (∀ n, alpha n =ᶠ[𝓝 a] fun _ ↦ gamma a) ∧
      (∀ n, alpha n =ᶠ[𝓝 b] fun _ ↦ gamma b) := by
  exact exists_contMDiff_approximation_of_chart_partition a b t htmono ht0 htlast p gamma
    (fun i => (uLim i).toFun) hsrcLim hrepLim K hKc hKtar v hvC1 hvleft hvright hvzero hvlast hvK huLimK hvlim

omit [CompleteSpace E] in
theorem exists_c1_of_flat
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop := by
  obtain ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform, _, _⟩ :=
    exists_c1_of_flat_const_nhds_endpoints a b t htmono ht0 htlast p gamma uLim
      hsrcLim hrepLim K hKc hKtar v hvC1 hvleft hvright hvzero hvlast hvK huLimK hvlim
  exact ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform⟩

end DifferentialGeometry.RicciFlow.Perelman

end
