import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Topology

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "R2" => EuclideanSpace ℝ (Fin 2)

def planeL : E3 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i : Fin 2 => x (Fin.castSucc i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

@[simp] theorem planeL_apply (x : E3) (i : Fin 2) :
    planeL x i = x (Fin.castSucc i) := rfl

theorem norm_sq_planeL (x : E3) : ‖x‖ ^ 2 = ‖planeL x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

theorem norm_planeL_le (x : E3) : ‖planeL x‖ ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sq_planeL x]
  nlinarith [sq_nonneg (x 2)]

def latticeVec (L : Fin 3 → ℝ) (n : Fin 3 → ℤ) : E3 :=
  WithLp.toLp 2 fun i => ((n i : ℤ) : ℝ) * L i

@[simp] theorem latticeVec_apply (L : Fin 3 → ℝ) (n : Fin 3 → ℤ) (i : Fin 3) :
    latticeVec L n i = ((n i : ℤ) : ℝ) * L i := rfl

def torNode (R : ℝ) (a b : ℤ) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 => if i = 0 then R * a else if i = 1 then R * b else 0

@[simp] theorem torNode_zero (R : ℝ) (a b : ℤ) : torNode R a b 0 = R * a := by
  simp [torNode]

@[simp] theorem torNode_one (R : ℝ) (a b : ℤ) : torNode R a b 1 = R * b := by
  simp [torNode]

@[simp] theorem torNode_two (R : ℝ) (a b : ℤ) : torNode R a b 2 = 0 := by
  simp [torNode]

structure TorusPeriods where
  L : Fin 3 → ℝ
  pos : ∀ i, 0 < L i
  X : Type
  metric : MetricSpace X
  π : E3 → X
  surj : Function.Surjective π
  period : ∀ (x : E3) (n : Fin 3 → ℤ), π (x + latticeVec L n) = π x
  fiber : ∀ x y : E3, π x = π y ↔ ∃ n : Fin 3 → ℤ, y = x + latticeVec L n
  dist_le : ∀ x y : E3, @dist X metric.toDist (π x) (π y) ≤ ‖planeL (x - y)‖ + L 2 / 2
  dist_ge : ∀ (x y : E3) (r : ℝ), π x ≠ π y →
    (∀ n : Fin 3 → ℤ, r ≤ ‖x - (y + latticeVec L n)‖) →
    r ≤ @dist X metric.toDist (π x) (π y)

namespace TorusPeriods

def dist (T : TorusPeriods) (x y : T.X) : ℝ := @Dist.dist T.X T.metric.toDist x y

def centres (T : TorusPeriods) (R : ℝ) (N : ℕ) : Set T.X :=
  T.π '' ((fun m : ℤ × ℤ => torNode R m.1 m.2) '' (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N))

theorem mem_centres {T : TorusPeriods} {R : ℝ} {N : ℕ} {j : T.X} :
    j ∈ centres T R N ↔ ∃ a b : ℤ, a ∈ Ico (0 : ℤ) N ∧ b ∈ Ico (0 : ℤ) N ∧
      j = T.π (torNode R a b) := by
  simp only [centres, mem_image, mem_prod, mem_Ico]
  constructor
  · rintro ⟨z, ⟨m, hm, rfl⟩, hzj⟩
    obtain ⟨a, b⟩ := m
    exact ⟨a, b, hm.1, hm.2, hzj.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨torNode R a b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, rfl⟩

theorem torNode_add_lattice {T : TorusPeriods} {R : ℝ} {N : ℕ}
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (a b k0 k1 : ℤ) :
    torNode R (a + N * k0) (b + N * k1) =
      torNode R a b + latticeVec T.L (fun i : Fin 3 =>
        if i = 0 then k0 else if i = 1 then k1 else 0) := by
  ext i
  fin_cases i <;> simp [torNode, latticeVec, hL0, hL1] <;> ring

theorem torPi_node_shift {T : TorusPeriods} {R : ℝ} {N : ℕ}
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (a b k0 k1 : ℤ) :
    T.π (torNode R (a + N * k0) (b + N * k1)) = T.π (torNode R a b) := by
  rw [torNode_add_lattice hL0 hL1]
  exact T.period _ _

end TorusPeriods

end DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.FlatTorus
namespace TorusPeriods

theorem exists_cover (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (hL2 : T.L 2 ≤ R / 2)
    (p : T.X) :
    ∃ j ∈ centres T R N, T.dist p j ≤ R := by
  obtain ⟨y, rfl⟩ := T.surj p
  let z0 : ℤ := round (y 0 / R)
  let z1 : ℤ := round (y 1 / R)
  have hz0 : |y 0 / R - z0| ≤ 1 / 2 := abs_sub_round _
  have hz1 : |y 1 / R - z1| ≤ 1 / 2 := abs_sub_round _
  have hNZ : (0 : ℤ) < N := by
    have hpos : (0 : ℝ) < (N : ℝ) * R := by rw [← hL0]; exact T.pos 0
    have hNR : 0 < (N : ℝ) := by
      rw [mul_comm] at hpos
      exact pos_of_mul_pos_right hpos hR.le
    exact_mod_cast hNR
  refine ⟨T.π (torNode R (z0 % N) (z1 % N)), ?_, ?_⟩
  · rw [mem_centres]
    exact ⟨z0 % N, z1 % N, ⟨Int.emod_nonneg _ hNZ.ne', Int.emod_lt_of_pos _ hNZ⟩,
      ⟨Int.emod_nonneg _ hNZ.ne', Int.emod_lt_of_pos _ hNZ⟩, rfl⟩
  · have hshift : T.π (torNode R (z0 % N) (z1 % N)) = T.π (torNode R z0 z1) := by
      have h := torPi_node_shift (T := T) (R := R) (N := N) hL0 hL1
        (z0 % N) (z1 % N) (z0 / N) (z1 / N)
      rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at h
      exact h.symm
    rw [hshift]
    have hle := T.dist_le y (torNode R z0 z1)
    have e0 : (y - torNode R z0 z1) 0 = R * (y 0 / R - z0) := by
      simp only [PiLp.sub_apply, torNode_zero]
      field_simp
    have e1 : (y - torNode R z0 z1) 1 = R * (y 1 / R - z1) := by
      simp only [PiLp.sub_apply, torNode_one]
      field_simp
    have h0 : |(y - torNode R z0 z1) 0| ≤ R / 2 := by
      rw [e0, abs_mul, abs_of_pos hR]
      nlinarith
    have h1 : |(y - torNode R z0 z1) 1| ≤ R / 2 := by
      rw [e1, abs_mul, abs_of_pos hR]
      nlinarith
    have hn : ‖planeL (y - torNode R z0 z1)‖ ≤ 3 * R / 4 := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, planeL_apply]
      have a0 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
      have a1 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      change (y - torNode R z0 z1) 0 ^ 2 + (y - torNode R z0 z1) 1 ^ 2 ≤ _
      nlinarith
    calc
      T.dist (T.π y) (T.π (torNode R z0 z1))
          ≤ ‖planeL (y - torNode R z0 z1)‖ + T.L 2 / 2 := hle
      _ ≤ 3 * R / 4 + R / 4 := by nlinarith
      _ = R := by ring

end TorusPeriods

end DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace TorusPeriods

theorem exists_sep (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R)
    {a b a' b' : ℤ} (ha : a ∈ Ico (0 : ℤ) N) (hb : b ∈ Ico (0 : ℤ) N)
    (ha' : a' ∈ Ico (0 : ℤ) N) (hb' : b' ∈ Ico (0 : ℤ) N)
    (hne : ¬ (a = a' ∧ b = b')) :
    R ≤ T.dist (T.π (torNode R a b)) (T.π (torNode R a' b')) := by
  have hNZ : (0 : ℤ) < N := by
    have hpos : (0 : ℝ) < (N : ℝ) * R := by rw [← hL0]; exact T.pos 0
    have hNR : 0 < (N : ℝ) := by
      rw [mul_comm] at hpos
      exact pos_of_mul_pos_right hpos hR.le
    exact_mod_cast hNR
  have hdistinct : T.π (torNode R a b) ≠ T.π (torNode R a' b') := by
    intro heq
    obtain ⟨n, hn⟩ := (T.fiber _ _).mp heq
    have h0' : a' = a + N * n 0 := by
      have h0R : R * (a' : ℝ) = R * ((a + N * n 0 : ℤ) : ℝ) := by
        have h := congrArg (fun z : E3 => z 0) hn
        simp only [PiLp.add_apply, torNode_zero, latticeVec_apply, hL0] at h
        rw [h]
        push_cast
        ring
      exact_mod_cast (mul_left_cancel₀ hR.ne' h0R)
    have h1' : b' = b + N * n 1 := by
      have h1R : R * (b' : ℝ) = R * ((b + N * n 1 : ℤ) : ℝ) := by
        have h := congrArg (fun z : E3 => z 1) hn
        simp only [PiLp.add_apply, torNode_one, latticeVec_apply, hL1] at h
        rw [h]
        push_cast
        ring
      exact_mod_cast (mul_left_cancel₀ hR.ne' h1R)
    have hn0 : n 0 = 0 := by
      have hdvd : (N : ℤ) ∣ a' - a := ⟨n 0, by linarith⟩
      have hlt : |a' - a| < N := by
        rw [abs_lt]
        constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2]
      have hz := Int.eq_zero_of_abs_lt_dvd (m := N) (x := a' - a) hdvd hlt
      have hsum : (N : ℤ) * n 0 = 0 := by
        have : a' = a := by linarith
        rw [this] at h0'
        linarith
      exact (mul_eq_zero.mp hsum).resolve_left hNZ.ne' 
    have hn1 : n 1 = 0 := by
      have hdvd : (N : ℤ) ∣ b' - b := ⟨n 1, by linarith⟩
      have hlt : |b' - b| < N := by
        rw [abs_lt]
        constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]
      have hz := Int.eq_zero_of_abs_lt_dvd (m := N) (x := b' - b) hdvd hlt
      have hsum : (N : ℤ) * n 1 = 0 := by
        have : b' = b := by linarith
        rw [this] at h1'
        linarith
      exact (mul_eq_zero.mp hsum).resolve_left hNZ.ne' 
    have haeq : a = a' := by
      rw [hn0, mul_zero, add_zero] at h0'
      linarith
    have hbeq : b = b' := by
      rw [hn1, mul_zero, add_zero] at h1'
      linarith
    exact hne ⟨haeq, hbeq⟩
  refine T.dist_ge (torNode R a b) (torNode R a' b') R hdistinct ?_
  intro n
  let d := torNode R a b - (torNode R a' b' + latticeVec T.L n)
  have hc0 : d 0 = R * ((a - a' - N * n 0 : ℤ) : ℝ) := by
    simp only [d, PiLp.sub_apply, PiLp.add_apply, torNode_zero, latticeVec_apply, hL0]
    push_cast
    ring
  have hc1 : d 1 = R * ((b - b' - N * n 1 : ℤ) : ℝ) := by
    simp only [d, PiLp.sub_apply, PiLp.add_apply, torNode_one, latticeVec_apply, hL1]
    push_cast
    ring
  have hbig : ∀ (i : Fin 3) (k : ℤ), k ≠ 0 → d i = R * (k : ℝ) → R ≤ ‖d‖ := by
    intro i k hk hik
    have h1 := PiLp.norm_apply_le d i
    rw [hik, Real.norm_eq_abs, abs_mul, abs_of_pos hR] at h1
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith
  by_cases hA : a - a' - N * n 0 = 0
  · by_cases hB : b - b' - N * n 1 = 0
    · exfalso
      apply hne
      constructor
      · have hdvd : (N : ℤ) ∣ a - a' := ⟨n 0, by linarith⟩
        have hlt : |a - a'| < N := by
          rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2]
        have hz := Int.eq_zero_of_abs_lt_dvd (m := N) (x := a - a') hdvd hlt
        linarith
      · have hdvd : (N : ℤ) ∣ b - b' := ⟨n 1, by linarith⟩
        have hlt : |b - b'| < N := by
          rw [abs_lt]
          constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]
        have hz := Int.eq_zero_of_abs_lt_dvd (m := N) (x := b - b') hdvd hlt
        linarith
    · exact hbig 1 _ hB hc1
  · exact hbig 0 _ hA hc0

end TorusPeriods

end DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace TorusPeriods

theorem exists_lift_of_dist_lt (T : TorusPeriods) {x : E3} {q : T.X} {r : ℝ}
    (h : T.dist (T.π x) q < r) :
    ∃ y : E3, T.π y = q ∧ ‖x - y‖ < r := by
  obtain ⟨y0, rfl⟩ := T.surj q
  by_cases hxq : T.π x = T.π y0
  · have hr : 0 < r := by
      have h0 : T.dist (T.π x) (T.π x) = 0 := by
        change @Dist.dist T.X T.metric.toDist (T.π x) (T.π x) = 0
        exact @dist_self T.X T.metric.toPseudoMetricSpace (T.π x)
      rw [← hxq, h0] at h
      exact h
    exact ⟨x, hxq, by simpa using hr⟩
  · by_contra hno
    push Not at hno
    have hge : r ≤ T.dist (T.π x) (T.π y0) := by
      refine T.dist_ge x y0 r hxq ?_
      intro n
      exact hno (y0 + latticeVec T.L n) (T.period y0 n)
    linarith

theorem near_subset_image (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (x : E3) :
    ∃ B : Finset (ℤ × ℤ), B.card = 401 * 401 ∧
      centres T R N ∩ {j | T.dist (T.π x) j < 200 * R} ⊆
        (fun z : ℤ × ℤ => T.π (torNode R z.1 z.2)) '' (B : Set (ℤ × ℤ)) := by
  let c0 : ℤ := ⌊x 0 / R⌋
  let c1 : ℤ := ⌊x 1 / R⌋
  refine ⟨Finset.Icc (c0 - 200) (c0 + 200) ×ˢ Finset.Icc (c1 - 200) (c1 + 200), ?_, ?_⟩
  · rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    congr 1 <;> omega
  · rintro j ⟨hj, hdist⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_centres.mp hj
    obtain ⟨y, hy, hxy⟩ := exists_lift_of_dist_lt T (x := x) (q := T.π (torNode R a b))
      (r := 200 * R) hdist
    obtain ⟨n, hn⟩ := (T.fiber (torNode R a b) y).mp hy.symm
    have hy0 : y 0 = R * ((a + N * n 0 : ℤ) : ℝ) := by
      rw [hn]
      simp only [PiLp.add_apply, torNode_zero, latticeVec_apply, hL0]
      push_cast
      ring
    have hy1 : y 1 = R * ((b + N * n 1 : ℤ) : ℝ) := by
      rw [hn]
      simp only [PiLp.add_apply, torNode_one, latticeVec_apply, hL1]
      push_cast
      ring
    have hbd : ∀ (i : Fin 3) (z : ℤ), y i = R * (z : ℝ) →
        (⌊x i / R⌋ - 200 : ℤ) ≤ z ∧ z ≤ ⌊x i / R⌋ + 200 := by
      intro i z hz
      have h1 := PiLp.norm_apply_le (x - y) i
      rw [PiLp.sub_apply, hz, Real.norm_eq_abs] at h1
      have h2 : |x i - R * z| < 200 * R := lt_of_le_of_lt h1 hxy
      rw [abs_lt] at h2
      have h3 : x i / R - 200 < z := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hR]
        nlinarith [h2.2]
      have h4 : (z : ℝ) < x i / R + 200 := by
        have e : x i / R + 200 = (x i + 200 * R) / R := by field_simp
        rw [e, lt_div_iff₀ hR]
        nlinarith [h2.1]
      have h5 := Int.floor_le (x i / R)
      have h6 := Int.lt_floor_add_one (x i / R)
      have h7 : (⌊x i / R⌋ : ℝ) - 200 < z := by linarith
      have h8 : (z : ℝ) < ⌊x i / R⌋ + 201 := by linarith
      have h9 : (⌊x i / R⌋ : ℤ) - 200 < z := by exact_mod_cast h7
      have h10 : z < (⌊x i / R⌋ : ℤ) + 201 := by exact_mod_cast h8
      constructor <;> omega
    refine ⟨(a + N * n 0, b + N * n 1), ?_, ?_⟩
    · have e0 := hbd 0 _ hy0
      have e1 := hbd 1 _ hy1
      simp only [Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc]
      exact ⟨⟨e0.1, e0.2⟩, ⟨e1.1, e1.2⟩⟩
    · exact torPi_node_shift (T := T) (R := R) (N := N) hL0 hL1 a b _ _

theorem ncard_le (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (x : T.X) :
    (centres T R N ∩ {j | T.dist x j < 200 * R}).ncard ≤ 401 ^ 2 := by
  obtain ⟨x0, rfl⟩ := T.surj x
  obtain ⟨B, hB, hsub⟩ := near_subset_image T hR N hL0 hL1 x0
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_image_le (f := fun z : ℤ × ℤ => T.π (torNode R z.1 z.2))
    (B.finite_toSet)
  rw [Set.ncard_coe_finset, hB] at h2
  exact h1.trans h2

theorem exists_separated_net (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (hL2 : T.L 2 ≤ R / 2) :
    (∀ j ∈ centres T R N, ∀ j' ∈ centres T R N, j ≠ j' → R ≤ T.dist j j') ∧
    (∀ p, ∃ j ∈ centres T R N, T.dist p j ≤ R) ∧
    (∀ p, (centres T R N ∩ {j | T.dist p j < 200 * R}).ncard ≤ 401 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj j' hj' hne
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_centres.mp hj
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_centres.mp hj'
    refine exists_sep T hR N hL0 hL1 ha hb ha' hb' ?_
    intro h
    exact hne (by rw [h.1, h.2])
  · exact exists_cover T hR N hL0 hL1 hL2
  · exact ncard_le T hR N hL0 hL1

end TorusPeriods

end DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.FlatTorus

theorem exists_separated_net (T : TorusPeriods) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hL0 : T.L 0 = N * R) (hL1 : T.L 1 = N * R) (hL2 : T.L 2 ≤ R / 2) :
    (∀ j ∈ TorusPeriods.centres T R N, ∀ j' ∈ TorusPeriods.centres T R N,
      j ≠ j' → R ≤ TorusPeriods.dist T j j') ∧
    (∀ p, ∃ j ∈ TorusPeriods.centres T R N, TorusPeriods.dist T p j ≤ R) ∧
    (∀ p, (TorusPeriods.centres T R N ∩
      {j | TorusPeriods.dist T p j < 200 * R}).ncard ≤ 401 ^ 2) :=
  TorusPeriods.exists_separated_net T hR N hL0 hL1 hL2

end DifferentialGeometry.FlatTorus
