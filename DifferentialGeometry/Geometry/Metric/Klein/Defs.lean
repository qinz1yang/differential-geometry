module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Manifold.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Klein

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure KleinPeriods where
  a : ℝ
  b : ℝ
  L : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  L_pos : 0 < L

def kSign (k : ℤ) : ℤ := (k.negOnePow : ℤ)

theorem kSign_add (k k' : ℤ) : kSign (k + k') = kSign k * kSign k' := by
  simp [kSign, Int.negOnePow_add]

theorem kSign_zero : kSign 0 = 1 := by simp [kSign]

theorem kSign_neg (k : ℤ) : kSign (-k) = kSign k := by
  simp [kSign, Int.negOnePow_neg]

theorem kSign_mul_self (k : ℤ) : kSign k * kSign k = 1 := by
  rw [← abs_mul_abs_self, kSign, Int.abs_negOnePow]
  norm_num

theorem kSign_real_mul_self (k : ℤ) : (kSign k : ℝ) * (kSign k : ℝ) = 1 := by
  exact_mod_cast kSign_mul_self k

@[ext] structure KleinGroup (_P : KleinPeriods) where
  m : ℤ
  n : ℤ
  k : ℤ

variable {P : KleinPeriods}

instance : Mul (KleinGroup P) :=
  ⟨fun g h => ⟨g.m + h.m, g.n + kSign g.k * h.n, g.k + h.k⟩⟩

instance : One (KleinGroup P) := ⟨⟨0, 0, 0⟩⟩

instance : Inv (KleinGroup P) := ⟨fun g => ⟨-g.m, -(kSign g.k * g.n), -g.k⟩⟩

@[simp] theorem kleinMul_m (g h : KleinGroup P) : (g * h).m = g.m + h.m := rfl
@[simp] theorem kleinMul_n (g h : KleinGroup P) :
    (g * h).n = g.n + kSign g.k * h.n := rfl
@[simp] theorem kleinMul_k (g h : KleinGroup P) : (g * h).k = g.k + h.k := rfl
@[simp] theorem kleinOne_m : (1 : KleinGroup P).m = 0 := rfl
@[simp] theorem kleinOne_n : (1 : KleinGroup P).n = 0 := rfl
@[simp] theorem kleinOne_k : (1 : KleinGroup P).k = 0 := rfl
@[simp] theorem kleinInv_m (g : KleinGroup P) : g⁻¹.m = -g.m := rfl
@[simp] theorem kleinInv_n (g : KleinGroup P) : g⁻¹.n = -(kSign g.k * g.n) := rfl
@[simp] theorem kleinInv_k (g : KleinGroup P) : g⁻¹.k = -g.k := rfl

instance (P : KleinPeriods) : Group (KleinGroup P) :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext
      · simp only [kleinMul_m]; ring
      · simp only [kleinMul_n, kleinMul_k, kSign_add]; ring
      · simp only [kleinMul_k]; ring)
    (fun a => by
      ext
      · simp
      · simp [kSign_zero]
      · simp)
    (fun a => by
      ext
      · simp
      · simp only [kleinMul_n, kleinInv_n, kleinInv_k, kSign_neg,
          kleinOne_n]
        ring
      · simp)

def kleinLin (k : ℤ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, (kSign k : ℝ) * v 1, v 2]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp; ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp; ring }

theorem kleinLin_apply (k : ℤ) (v : E3) :
    kleinLin k v = WithLp.toLp 2 ![v 0, (kSign k : ℝ) * v 1, v 2] := rfl

def kleinVec (P : KleinPeriods) (g : KleinGroup P) : E3 :=
  WithLp.toLp 2 ![(g.m : ℝ) * P.a, (g.n : ℝ) * P.b, (g.k : ℝ) * (P.L / 2)]

instance (P : KleinPeriods) : MulAction (KleinGroup P) E3 where
  smul g v := kleinLin g.k v + kleinVec P g
  one_smul v := by
    change kleinLin (1 : KleinGroup P).k v + kleinVec P 1 = v
    ext i
    fin_cases i <;> simp [kleinLin_apply, kleinVec, kSign_zero]
  mul_smul g h v := by
    change kleinLin (g * h).k v + kleinVec P (g * h) =
      kleinLin g.k (kleinLin h.k v + kleinVec P h) + kleinVec P g
    ext i
    fin_cases i <;> simp [kleinLin_apply, kleinVec, kSign_add] <;> ring

theorem kleinSmul_def (g : KleinGroup P) (v : E3) :
    g • v = kleinLin g.k v + kleinVec P g := rfl

theorem kleinSmul_zero (g : KleinGroup P) (v : E3) :
    (g • v) 0 = v 0 + (g.m : ℝ) * P.a := by
  simp [kleinSmul_def, kleinLin_apply, kleinVec]

theorem kleinSmul_one (g : KleinGroup P) (v : E3) :
    (g • v) 1 = (kSign g.k : ℝ) * v 1 + (g.n : ℝ) * P.b := by
  simp [kleinSmul_def, kleinLin_apply, kleinVec]

theorem kleinSmul_two (g : KleinGroup P) (v : E3) :
    (g • v) 2 = v 2 + (g.k : ℝ) * (P.L / 2) := by
  simp [kleinSmul_def, kleinLin_apply, kleinVec]

theorem kleinLin_kleinLin (k : ℤ) (v : E3) : kleinLin k (kleinLin k v) = v := by
  ext i
  fin_cases i <;> simp [kleinLin_apply, ← mul_assoc, kSign_real_mul_self]

instance (P : KleinPeriods) : ContinuousConstSMul (KleinGroup P) E3 :=
  ⟨fun g => (kleinLin g.k).continuous.add continuous_const⟩

instance (P : KleinPeriods) : IsCancelSMul (KleinGroup P) E3 where
  left_cancel' g x y h := by
    rw [kleinSmul_def, kleinSmul_def] at h
    have h' := congrArg (kleinLin g.k) (add_right_cancel h)
    rwa [kleinLin_kleinLin, kleinLin_kleinLin] at h'
  right_cancel' g h x hgh := by
    have h0 := congrArg (fun v : E3 => v 0) hgh
    have h1 := congrArg (fun v : E3 => v 1) hgh
    have h2 := congrArg (fun v : E3 => v 2) hgh
    simp only [kleinSmul_zero, kleinSmul_one, kleinSmul_two] at h0 h1 h2
    have hm : g.m = h.m := by
      have := mul_right_cancel₀ P.a_pos.ne' (add_left_cancel h0)
      exact_mod_cast this
    have hk : g.k = h.k := by
      have := mul_right_cancel₀ (half_pos P.L_pos).ne' (add_left_cancel h2)
      exact_mod_cast this
    rw [hk] at h1
    have hn : g.n = h.n := by
      have := mul_right_cancel₀ P.b_pos.ne' (add_left_cancel h1)
      exact_mod_cast this
    exact KleinGroup.ext hm hn hk

instance (P : KleinPeriods) : ContMDiffConstSMul 𝓘(ℝ, E3) ∞ (KleinGroup P) E3 :=
  ⟨fun g => ((kleinLin g.k).contDiff.add contDiff_const).contMDiff⟩

theorem finite_kleinGroup_bounded (P : KleinPeriods) (B : ℝ) :
    {g : KleinGroup P | |(g.m : ℝ)| * P.a ≤ B ∧ |(g.n : ℝ)| * P.b ≤ B ∧
      |(g.k : ℝ)| * (P.L / 2) ≤ B}.Finite := by
  have hbox : ∀ c : ℝ, 0 < c → ∀ z : ℤ, |(z : ℝ)| * c ≤ B →
      z ∈ Icc (-⌈B / c⌉) ⌈B / c⌉ := by
    intro c hc z hz
    have h2 : |(z : ℝ)| ≤ B / c := by rwa [le_div_iff₀ hc]
    have h3 : (z : ℝ) ≤ ((⌈B / c⌉ : ℤ) : ℝ) := (le_abs_self _).trans (h2.trans (Int.le_ceil _))
    have h4 : -(z : ℝ) ≤ ((⌈B / c⌉ : ℤ) : ℝ) := (neg_le_abs _).trans (h2.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast (by linarith : -((⌈B / c⌉ : ℤ) : ℝ) ≤ (z : ℝ)),
      by exact_mod_cast h3⟩
  have hfin := ((Set.finite_Icc (-⌈B / P.a⌉) ⌈B / P.a⌉).prod
    ((Set.finite_Icc (-⌈B / P.b⌉) ⌈B / P.b⌉).prod
      (Set.finite_Icc (-⌈B / (P.L / 2)⌉) ⌈B / (P.L / 2)⌉))).image
    (fun z : ℤ × ℤ × ℤ => (⟨z.1, z.2.1, z.2.2⟩ : KleinGroup P))
  refine hfin.subset fun g hg => ?_
  exact ⟨(g.m, g.n, g.k), ⟨hbox P.a P.a_pos g.m hg.1, hbox P.b P.b_pos g.n hg.2.1,
    hbox (P.L / 2) (half_pos P.L_pos) g.k hg.2.2⟩, rfl⟩

instance (P : KleinPeriods) : ProperlyDiscontinuousSMul (KleinGroup P) E3 where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨r, hr⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall (0 : E3)
    refine (finite_kleinGroup_bounded P (2 * r)).subset fun g hg => ?_
    obtain ⟨y, ⟨x, hx, rfl⟩, hyL⟩ := hg
    have hx' := hr (Or.inl hx)
    have hy' := hr (Or.inr hyL)
    rw [mem_closedBall, dist_zero_right] at hx' hy'
    have hc : ∀ (v : E3) (i : Fin 3), ‖v‖ ≤ r → |v i| ≤ r := fun v i hv => by
      have := PiLp.norm_apply_le v i
      rw [Real.norm_eq_abs] at this
      linarith
    have hx0 := hc x 0 hx'
    have hx1 := hc x 1 hx'
    have hx2 := hc x 2 hx'
    have hy0 := hc _ 0 hy'
    have hy1 := hc _ 1 hy'
    have hy2 := hc _ 2 hy'
    rw [kleinSmul_zero] at hy0
    rw [kleinSmul_one] at hy1
    rw [kleinSmul_two] at hy2
    have hs : |(kSign g.k : ℝ) * x 1| ≤ r := by
      rw [abs_mul]
      have : |(kSign g.k : ℝ)| = 1 := by
        rw [kSign]
        exact_mod_cast Int.abs_negOnePow g.k
      rw [this, one_mul]
      exact hx1
    refine ⟨?_, ?_, ?_⟩
    · rw [← abs_of_pos P.a_pos, ← abs_mul]
      have := abs_sub (x 0 + (g.m : ℝ) * P.a) (x 0)
      rw [add_sub_cancel_left] at this
      linarith
    · rw [← abs_of_pos P.b_pos, ← abs_mul]
      have := abs_sub ((kSign g.k : ℝ) * x 1 + (g.n : ℝ) * P.b) ((kSign g.k : ℝ) * x 1)
      rw [add_sub_cancel_left] at this
      linarith
    · have hL2 := half_pos P.L_pos
      rw [← abs_of_pos hL2, ← abs_mul]
      have := abs_sub (x 2 + (g.k : ℝ) * (P.L / 2)) (x 2)
      rw [add_sub_cancel_left] at this
      linarith

end DifferentialGeometry.Klein

namespace DifferentialGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open DifferentialGeometry.Klein

abbrev Klein (P : KleinPeriods) : Type :=
  MulAction.orbitRel.Quotient (KleinGroup P) E3

end DifferentialGeometry

namespace DifferentialGeometry.Klein

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def kleinPi (P : KleinPeriods) : E3 → Klein P := Quotient.mk''

theorem kleinPi_surjective (P : KleinPeriods) : Surjective (kleinPi P) :=
  Quotient.mk''_surjective

theorem pi_eq_iff {P : KleinPeriods} {x y : E3} :
    kleinPi P x = kleinPi P y ↔ ∃ g : KleinGroup P, y = g • x := by
  change (Quotient.mk'' x : Klein P) = Quotient.mk'' y ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_symm,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩

theorem kleinPi_isLocalDiffeomorph (P : KleinPeriods) :
    IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (kleinPi P) :=
  MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul 𝓘(ℝ, E3)

theorem kleinPi_isCoveringMap (P : KleinPeriods) : IsCoveringMap (kleinPi P) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

theorem contMDiff_kleinPi (P : KleinPeriods) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (kleinPi P) :=
  (kleinPi_isLocalDiffeomorph P).contMDiff

theorem exists_int_reduce (u c : ℝ) (hc : 0 < c) :
    ∃ z : ℤ, 0 ≤ u + (z : ℝ) * c ∧ u + (z : ℝ) * c < c := by
  refine ⟨-⌊u / c⌋, ?_, ?_⟩
  · have h1 := Int.floor_le (u / c)
    rw [le_div_iff₀ hc] at h1
    push_cast
    linarith
  · have h2 := Int.lt_floor_add_one (u / c)
    rw [div_lt_iff₀ hc] at h2
    push_cast
    linarith

theorem exists_box_rep (P : KleinPeriods) (x : E3) :
    ∃ g : KleinGroup P, (0 ≤ (g • x) 0 ∧ (g • x) 0 < P.a) ∧
      (0 ≤ (g • x) 1 ∧ (g • x) 1 < P.b) ∧ (0 ≤ (g • x) 2 ∧ (g • x) 2 < P.L / 2) := by
  obtain ⟨k, hk⟩ := exists_int_reduce (x 2) (P.L / 2) (half_pos P.L_pos)
  obtain ⟨n, hn⟩ := exists_int_reduce ((kSign k : ℝ) * x 1) P.b P.b_pos
  obtain ⟨m, hm⟩ := exists_int_reduce (x 0) P.a P.a_pos
  refine ⟨⟨m, n, k⟩, ?_, ?_, ?_⟩
  · rw [kleinSmul_zero]; exact hm
  · rw [kleinSmul_one]; exact hn
  · rw [kleinSmul_two]; exact hk

theorem exists_mem_closedBall_kleinPi_eq (P : KleinPeriods) (x : E3) :
    ∃ y ∈ closedBall (0 : E3) (P.a + P.b + P.L), kleinPi P y = kleinPi P x := by
  obtain ⟨g, h0, h1, h2⟩ := exists_box_rep P x
  refine ⟨g • x, ?_, (pi_eq_iff.mpr ⟨g, rfl⟩).symm⟩
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have la := P.a_pos
  have lb := P.b_pos
  have lL := P.L_pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have a0 : ((g • x) 0) ^ 2 ≤ P.a ^ 2 := by nlinarith
  have a1 : ((g • x) 1) ^ 2 ≤ P.b ^ 2 := by nlinarith
  have a2 : ((g • x) 2) ^ 2 ≤ P.L ^ 2 := by nlinarith
  nlinarith [mul_pos la lb, mul_pos la lL, mul_pos lb lL]

instance (P : KleinPeriods) : CompactSpace (Klein P) := by
  refine ⟨?_⟩
  have h : (univ : Set (Klein P)) =
      kleinPi P '' closedBall (0 : E3) (P.a + P.b + P.L) := by
    ext z
    obtain ⟨x, rfl⟩ := kleinPi_surjective P z
    obtain ⟨y, hy, hyx⟩ := exists_mem_closedBall_kleinPi_eq P x
    exact ⟨fun _ => ⟨y, hy, hyx⟩, fun _ => mem_univ _⟩
  rw [h]
  exact (isCompact_closedBall _ _).image (contMDiff_kleinPi P).continuous

end DifferentialGeometry.Klein
