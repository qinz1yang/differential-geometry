module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequence
public import DifferentialGeometry.Analysis.Order.DiagonalSubsequence

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

theorem exists_lt_apply_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (m : ℕ) :
    ∃ j : ℕ, m < f j := by
  refine ⟨m + 1, ?_⟩
  have h0 : f 0 + m ≤ f m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : f m < f (m + 1) := hf (Nat.lt_succ_self m)
      omega
  have h1 : f 0 + (m + 1) ≤ f (m + 1) := by
    have hlt : f m < f (m + 1) := hf (Nat.lt_succ_self m)
    omega
  omega

theorem le_apply_self_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : f n < f (n + 1) := hf (Nat.lt_succ_self n)
    omega

theorem exists_strictMono_forall_shift_of_forall_exists_subseq
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ n (φ ψ : ℕ → ℕ), P n φ → StrictMono ψ → P n (φ ∘ ψ))
    (hstep : ∀ n (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P n (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, P n (fun k => φ (n + k)) :=
  DifferentialGeometry.Analysis.Order.exists_strictMono_forall_shift P hsub hstep

theorem exists_strictMono_forall_shift_ne :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n k : ℕ, φ (n + k) ≠ n := by
  refine DifferentialGeometry.Analysis.Order.exists_strictMono_forall_shift
    (fun n φ => ∀ k : ℕ, φ k ≠ n) ?_ ?_
  · intro n φ ψ hφ _ k
    exact hφ (ψ k)
  · intro n φ hφ
    refine ⟨fun k => n + 1 + k, strictMono_nat_of_lt_succ fun k => by omega, ?_⟩
    intro k
    change φ (n + 1 + k) ≠ n
    have h := le_apply_self_of_strictMono hφ (n + 1 + k)
    omega

def windowInterval (n : ℕ) : RealTimeInterval :=
  RealTimeInterval.closed (-(n : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg n))

@[simp] theorem windowInterval_carrier (n : ℕ) :
    (windowInterval n).carrier = Set.Icc (-(n : ℝ)) 0 := rfl

@[simp] theorem windowInterval_regular (n : ℕ) :
    (windowInterval n).regular = Set.Ioo (-(n : ℝ)) 0 := rfl

theorem windowInterval_carrier_mono {n m : ℕ} (h : n ≤ m) :
    (windowInterval n).carrier ⊆ (windowInterval m).carrier := by
  intro t ht
  rw [windowInterval_carrier] at ht ⊢
  exact ⟨by linarith [ht.1, Nat.cast_le (α := ℝ).mpr h], ht.2⟩

theorem windowInterval_carrier_subset_closed_iff {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (windowInterval n).carrier ⊆
      (RealTimeInterval.closed (-B) 0 (neg_nonpos.mpr hB)).carrier ↔ (n : ℝ) ≤ B := by
  constructor
  · intro h
    have hmem : -(n : ℝ) ∈ (windowInterval n).carrier := by
      rw [windowInterval_carrier]
      exact ⟨le_rfl, neg_nonpos.mpr (Nat.cast_nonneg n)⟩
    exact neg_le_neg_iff.mp (h hmem).1
  · intro h t ht
    rw [windowInterval_carrier] at ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem exists_mem_windowInterval_carrier_iff {t : ℝ} :
    (∃ n : ℕ, t ∈ (windowInterval n).carrier) ↔ t ≤ 0 := by
  constructor
  · rintro ⟨n, ht⟩
    rw [windowInterval_carrier] at ht
    exact ht.2
  · intro ht
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact ⟨n, by rw [windowInterval_carrier]; exact ⟨by linarith, ht⟩⟩

theorem eventually_windowInterval_carrier_subset_closed
    (horizon : ℕ → ℝ) (hpos : ∀ i, 0 ≤ horizon i)
    (htendsto : Tendsto horizon atTop atTop) (n : ℕ) :
    ∀ᶠ i in atTop,
      (windowInterval n).carrier ⊆
        (RealTimeInterval.closed (-(horizon i)) 0 (neg_nonpos.mpr (hpos i))).carrier := by
  filter_upwards [htendsto.eventually_ge_atTop (n : ℝ)] with i hi
  exact (windowInterval_carrier_subset_closed_iff (hpos i)).mpr hi

theorem tendsto_mul_atTop_of_pos_le (theta : ℝ) (htheta : 0 < theta)
    (t Q : ℕ → ℝ) (ht : ∀ i, theta ≤ t i) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun i => t i * Q i) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_cases hB : B ≤ 0
  · filter_upwards [hQ.eventually_ge_atTop 0] with i hi
    have hti : 0 ≤ t i := htheta.le.trans (ht i)
    nlinarith [mul_nonneg hti hi]
  · have hB0 : 0 < B := lt_of_not_ge hB
    filter_upwards [hQ.eventually_ge_atTop (B / theta)] with i hi
    have hQ0 : 0 ≤ Q i := (div_nonneg hB0.le htheta.le).trans hi
    have h1 : B ≤ theta * Q i := by
      have hmul := mul_le_mul_of_nonneg_left hi htheta.le
      rwa [mul_div_cancel₀ B (ne_of_gt htheta)] at hmul
    have h2 : theta * Q i ≤ t i * Q i := mul_le_mul_of_nonneg_right (ht i) hQ0
    linarith

theorem iUnion_windowInterval_carrier :
    (⋃ n : ℕ, (windowInterval n).carrier) = Set.Iic 0 := by
  ext t
  rw [Set.mem_iUnion]
  exact exists_mem_windowInterval_carrier_iff

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
  (windowInterval windowInterval_carrier windowInterval_regular
    exists_strictMono_forall_shift_of_forall_exists_subseq)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
  (ancientTimeInterval ancientTimeInterval_carrier ancientTimeInterval_regular)
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

namespace PointedFlowData

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {D : RealTimeInterval}

def restrictWindow (F : PointedFlowData.{u, uE, uH} (I := I) D) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ D.carrier)
    (hreg : (windowInterval n).regular ⊆ D.regular) :
    PointedFlowData.{u, uE, uH} (I := I) (windowInterval n) :=
  F.timeRestrict _ hcar hreg

@[simp] theorem restrictWindow_atTime (F : PointedFlowData.{u, uE, uH} (I := I) D) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ D.carrier)
    (hreg : (windowInterval n).regular ⊆ D.regular) (t : ℝ) :
    (F.restrictWindow n hcar hreg).atTime t = F.atTime t := rfl

@[simp] theorem restrictWindow_basepoint (F : PointedFlowData.{u, uE, uH} (I := I) D) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ D.carrier)
    (hreg : (windowInterval n).regular ⊆ D.regular) :
    (F.restrictWindow n hcar hreg).basepoint = F.basepoint := rfl

end PointedFlowData

namespace PointedFlowSeq

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

def restrictWindow (X : PointedFlowSeq.{u, uE, uH} (I := I)) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ X.D.carrier)
    (hreg : (windowInterval n).regular ⊆ X.D.regular) :
    PointedFlowSeq.{u, uE, uH} (I := I) where
  D := windowInterval n
  term i := (X.term i).restrictWindow n hcar hreg

@[simp] theorem restrictWindow_D (X : PointedFlowSeq.{u, uE, uH} (I := I)) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ X.D.carrier)
    (hreg : (windowInterval n).regular ⊆ X.D.regular) :
    (X.restrictWindow n hcar hreg).D = windowInterval n := rfl

@[simp] theorem restrictWindow_atTime (X : PointedFlowSeq.{u, uE, uH} (I := I)) (n : ℕ)
    (hcar : (windowInterval n).carrier ⊆ X.D.carrier)
    (hreg : (windowInterval n).regular ⊆ X.D.regular) (t : ℝ) :
    (X.restrictWindow n hcar hreg).atTime t = X.atTime t := rfl

end PointedFlowSeq

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem windowInterval_carrier_subset_of_eq_ancient {D : RealTimeInterval}
    (hD : D = ancientTimeInterval) (n : ℕ) :
    (windowInterval n).carrier ⊆ D.carrier := by
  rw [hD, ancientTimeInterval_carrier]
  intro t ht
  rw [windowInterval_carrier] at ht
  exact ht.2

theorem windowInterval_regular_subset_of_eq_ancient {D : RealTimeInterval}
    (hD : D = ancientTimeInterval) (n : ℕ) :
    (windowInterval n).regular ⊆ D.regular := by
  rw [hD, ancientTimeInterval_regular]
  intro t ht
  rw [windowInterval_regular] at ht
  exact ht.2

def WindowConverges (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (n : ℕ) (φ : ℕ → ℕ) : Prop :=
  Nonempty (SmoothCGHConverges (I := I)
    (X.restrictWindow n (windowInterval_carrier_subset_of_eq_ancient hD n)
      (windowInterval_regular_subset_of_eq_ancient hD n))
    (L.restrictWindow n (windowInterval_carrier_subset_of_eq_ancient rfl n)
      (windowInterval_regular_subset_of_eq_ancient rfl n))
    φ)

theorem exists_strictMono_forall_shift_of_windowConverges
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) (hD : X.D = ancientTimeInterval)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (hsub : ∀ n (φ ψ : ℕ → ℕ), WindowConverges X hD L n φ → StrictMono ψ →
      WindowConverges X hD L n (φ ∘ ψ))
    (hstep : ∀ n (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WindowConverges X hD L n (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n : ℕ, WindowConverges X hD L n (fun k => φ (n + k)) :=
  DifferentialGeometry.Analysis.Order.exists_strictMono_forall_shift
    (fun n φ => WindowConverges X hD L n φ) hsub hstep

end CheegerGromovCompactness
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
  (windowInterval windowInterval_carrier windowInterval_carrier_subset_closed_iff
    eventually_windowInterval_carrier_subset_closed tendsto_mul_atTop_of_pos_le)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem highCurvatureInterval_window_carrier_subset_iff {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (n i : ℕ) :
    (windowInterval n).carrier ⊆ (highCurvatureInterval hT S x t htpos hpos i).carrier ↔
      (n : ℝ) ≤ t i * S.scalar (t i) (x i) := by
  have hB : 0 ≤ t i * S.scalar (t i) (x i) :=
    (mul_pos (htpos i) (hpos i)).le
  rw [highCurvatureInterval_carrier]
  exact windowInterval_carrier_subset_closed_iff hB

omit [T2Space M] [SigmaCompactSpace M] in
theorem eventually_windowInterval_carrier_subset_highCurvatureInterval {T theta : ℝ}
    (hT : 0 < T) (htheta : 0 < theta)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (htle : ∀ i, theta ≤ t i)
    (hscalar : Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop)
    (n : ℕ) :
    ∀ᶠ i in Filter.atTop,
      (windowInterval n).carrier ⊆
        (highCurvatureInterval hT S x t htpos hpos i).carrier := by
  have hhorizon : Filter.Tendsto (fun i => t i * S.scalar (t i) (x i)) Filter.atTop
      Filter.atTop :=
    tendsto_mul_atTop_of_pos_le theta htheta t (fun i => S.scalar (t i) (x i)) htle hscalar
  have hpos' : ∀ i, 0 ≤ t i * S.scalar (t i) (x i) :=
    fun i => (mul_pos (htpos i) (hpos i)).le
  have hclosed := eventually_windowInterval_carrier_subset_closed
    (fun i => t i * S.scalar (t i) (x i)) hpos' hhorizon n
  filter_upwards [hclosed] with i hi
  rwa [highCurvatureInterval_carrier]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
