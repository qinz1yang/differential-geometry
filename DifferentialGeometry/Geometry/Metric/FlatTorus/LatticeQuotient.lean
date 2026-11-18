module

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
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Net

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure LatticePeriods where
  L : Fin 3 → ℝ
  pos : ∀ i, 0 < L i

def TorusGroup (_Λ : LatticePeriods) : Type := Multiplicative (Fin 3 → ℤ)

instance (Λ : LatticePeriods) : Group (TorusGroup Λ) :=
  inferInstanceAs (Group (Multiplicative (Fin 3 → ℤ)))

def TorusGroup.toInts {Λ : LatticePeriods} (n : TorusGroup Λ) : Fin 3 → ℤ :=
  Multiplicative.toAdd (α := Fin 3 → ℤ) n

def TorusGroup.ofInts (Λ : LatticePeriods) (m : Fin 3 → ℤ) : TorusGroup Λ :=
  Multiplicative.ofAdd (α := Fin 3 → ℤ) m

theorem toInts_one (Λ : LatticePeriods) : (1 : TorusGroup Λ).toInts = 0 := rfl

theorem toInts_mul {Λ : LatticePeriods} (a b : TorusGroup Λ) :
    (a * b).toInts = a.toInts + b.toInts := rfl

theorem toInts_ofInts (Λ : LatticePeriods) (m : Fin 3 → ℤ) :
    (TorusGroup.ofInts Λ m).toInts = m := rfl

namespace LatticePeriods

def latticeVec (Λ : LatticePeriods) (n : TorusGroup Λ) : E3 :=
  WithLp.toLp 2 fun i => ((n.toInts i : ℤ) : ℝ) * Λ.L i

private theorem latticeVec_eq_general (Λ : LatticePeriods) (n : TorusGroup Λ) :
    latticeVec Λ n = DifferentialGeometry.FlatTorus.latticeVec Λ.L n.toInts := rfl

theorem latticeVec_apply (Λ : LatticePeriods) (n : TorusGroup Λ) (i : Fin 3) :
    latticeVec Λ n i = ((n.toInts i : ℤ) : ℝ) * Λ.L i := by
  simpa only [latticeVec_eq_general] using
    DifferentialGeometry.FlatTorus.latticeVec_apply Λ.L n.toInts i

theorem latticeVec_one (Λ : LatticePeriods) : latticeVec Λ 1 = 0 := by
  ext i
  simp [latticeVec_apply, toInts_one]

theorem latticeVec_mul (Λ : LatticePeriods) (a b : TorusGroup Λ) :
    latticeVec Λ (a * b) = latticeVec Λ a + latticeVec Λ b := by
  ext i
  simp [latticeVec_apply, toInts_mul, add_mul]

end LatticePeriods

instance (Λ : LatticePeriods) : MulAction (TorusGroup Λ) E3 where
  smul n x := x + LatticePeriods.latticeVec Λ n
  one_smul x := by
    change x + LatticePeriods.latticeVec Λ 1 = x
    rw [LatticePeriods.latticeVec_one, add_zero]
  mul_smul a b x := by
    change x + LatticePeriods.latticeVec Λ (a * b) = (x + LatticePeriods.latticeVec Λ b) + LatticePeriods.latticeVec Λ a
    rw [LatticePeriods.latticeVec_mul]
    abel

theorem smul_def (Λ : LatticePeriods) (n : TorusGroup Λ) (x : E3) :
    n • x = x + LatticePeriods.latticeVec Λ n := rfl

theorem abs_toInts_mul_le_norm (Λ : LatticePeriods) (n : TorusGroup Λ) (i : Fin 3) :
    |((n.toInts i : ℤ) : ℝ)| * Λ.L i ≤ ‖LatticePeriods.latticeVec Λ n‖ := by
  have h := PiLp.norm_apply_le (LatticePeriods.latticeVec Λ n) i
  rw [LatticePeriods.latticeVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Λ.pos i)] at h
  exact h

theorem LatticePeriods.latticeVec_injective (Λ : LatticePeriods) :
    Injective (LatticePeriods.latticeVec Λ) := by
  intro a b h
  have h' : a.toInts = b.toInts := by
    funext i
    have hi := congrArg (fun v : E3 => v i) h
    simp only [LatticePeriods.latticeVec_apply] at hi
    exact_mod_cast mul_right_cancel₀ (Λ.pos i).ne' hi
  exact h'

instance (Λ : LatticePeriods) : ContinuousConstSMul (TorusGroup Λ) E3 :=
  ⟨fun _ => continuous_id.add continuous_const⟩

instance (Λ : LatticePeriods) : IsCancelSMul (TorusGroup Λ) E3 where
  left_cancel' a x y h := by
    rw [smul_def, smul_def] at h
    exact add_right_cancel h
  right_cancel' a b x h := by
    rw [smul_def, smul_def] at h
    exact LatticePeriods.latticeVec_injective Λ (add_left_cancel h)

instance (Λ : LatticePeriods) : ContMDiffConstSMul 𝓘(ℝ, E3) ∞ (TorusGroup Λ) E3 :=
  ⟨fun _ => (contDiff_id.add contDiff_const).contMDiff⟩

theorem finite_norm_latticeVec_le (Λ : LatticePeriods) (B : ℝ) :
    {n : TorusGroup Λ | ‖LatticePeriods.latticeVec Λ n‖ ≤ B}.Finite := by
  have hfin : (Set.pi (Set.univ : Set (Fin 3)) fun i =>
      Set.Icc (-⌈B / Λ.L i⌉) ⌈B / Λ.L i⌉).Finite :=
    Set.Finite.pi fun i => Set.finite_Icc _ _
  refine (hfin.image (TorusGroup.ofInts Λ)).subset fun n hn => ?_
  refine ⟨n.toInts, fun i _ => ?_, rfl⟩
  have h1 := abs_toInts_mul_le_norm Λ n i
  have h2 : |((n.toInts i : ℤ) : ℝ)| ≤ B / Λ.L i := by
    rw [le_div_iff₀ (Λ.pos i)]
    exact h1.trans hn
  have h3 : ((n.toInts i : ℤ) : ℝ) ≤ ((⌈B / Λ.L i⌉ : ℤ) : ℝ) :=
    (le_abs_self _).trans (h2.trans (Int.le_ceil _))
  have h4 : -((n.toInts i : ℤ) : ℝ) ≤ ((⌈B / Λ.L i⌉ : ℤ) : ℝ) :=
    (neg_le_abs _).trans (h2.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast (by linarith : -((⌈B / Λ.L i⌉ : ℤ) : ℝ) ≤ ((n.toInts i : ℤ) : ℝ)),
    by exact_mod_cast h3⟩

instance (Λ : LatticePeriods) : ProperlyDiscontinuousSMul (TorusGroup Λ) E3 where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨r, hr⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall (0 : E3)
    refine (finite_norm_latticeVec_le Λ (2 * r)).subset fun n hn => ?_
    obtain ⟨y, ⟨x, hx, rfl⟩, hyL⟩ := hn
    have hx' := hr (Or.inl hx)
    have hy' := hr (Or.inr hyL)
    rw [mem_closedBall, dist_zero_right] at hx' hy'
    change ‖LatticePeriods.latticeVec Λ n‖ ≤ 2 * r
    have : LatticePeriods.latticeVec Λ n = (n • x) - x := by rw [smul_def]; abel
    rw [this]
    calc ‖n • x - x‖ ≤ ‖n • x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith

abbrev Tor (Λ : LatticePeriods) : Type :=
  MulAction.orbitRel.Quotient (TorusGroup Λ) E3

def torPi (Λ : LatticePeriods) : E3 → Tor Λ := Quotient.mk''

theorem torPi_surjective (Λ : LatticePeriods) : Surjective (torPi Λ) :=
  Quotient.mk''_surjective

theorem torPi_eq_iff {Λ : LatticePeriods} {x y : E3} :
    torPi Λ x = torPi Λ y ↔ ∃ n : TorusGroup Λ, y = x + LatticePeriods.latticeVec Λ n := by
  change (Quotient.mk'' x : Tor Λ) = Quotient.mk'' y ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_symm,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← hn, smul_def]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [smul_def, hn]⟩

theorem torPi_isLocalDiffeomorph (Λ : LatticePeriods) :
    IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (torPi Λ) :=
  MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul 𝓘(ℝ, E3)

theorem torPi_isCoveringMap (Λ : LatticePeriods) : IsCoveringMap (torPi Λ) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

theorem contMDiff_torPi (Λ : LatticePeriods) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (torPi Λ) :=
  (torPi_isLocalDiffeomorph Λ).contMDiff

section

variable (Λ : LatticePeriods) {f : ℝ} (hf0 : 0 < f) (hf : ∀ i, f ≤ Λ.L i)

theorem isOpen_torChartPre (p : Tor Λ) :
    IsOpen (torPi Λ ⁻¹' (chartAt E3 p).source) :=
  (chartAt E3 p).open_source.preimage (contMDiff_torPi Λ).continuous

include hf0 hf in
theorem torPi_inj_of_close {y y' : E3} (h : ‖y - y'‖ < f)
    (he : torPi Λ y = torPi Λ y') : y = y' := by
  obtain ⟨n, hn⟩ := torPi_eq_iff.mp he
  by_cases h1 : n = 1
  · subst h1
    rw [LatticePeriods.latticeVec_one, add_zero] at hn
    exact hn.symm
  · exfalso
    have h2 : f ≤ ‖LatticePeriods.latticeVec Λ n‖ := by
      by_contra hlt0
      have hlt := not_le.mp hlt0
      apply h1
      apply LatticePeriods.latticeVec_injective Λ
      rw [LatticePeriods.latticeVec_one]
      ext i
      have hcoord := abs_toInts_mul_le_norm Λ n i
      by_contra hne
      have hz : (n.toInts i : ℤ) ≠ 0 := by
        intro h0
        apply hne
        simp [LatticePeriods.latticeVec_apply, h0]
      have hone : (1 : ℝ) ≤ |((n.toInts i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hz
      have hfL := hf i
      nlinarith [Λ.pos i]
    have h3 : LatticePeriods.latticeVec Λ n = y' - y := by rw [hn]; abel
    rw [h3, ← norm_neg, neg_sub] at h2
    linarith

include hf0 hf in
theorem torPi_injOn_ball (pt : E3) {R : ℝ} (hRf : R ≤ f / 2) :
    InjOn (torPi Λ) (ball pt R) := by
  intro y hy y' hy' he
  rw [mem_ball, dist_eq_norm] at hy hy'
  refine torPi_inj_of_close Λ hf0 hf ?_ he
  calc ‖y - y'‖ = ‖(y - pt) - (y' - pt)‖ := by congr 1; abel
    _ ≤ ‖y - pt‖ + ‖y' - pt‖ := norm_sub_le _ _
    _ < f := by linarith

end


theorem exists_mem_closedBall_torPi_eq (Λ : LatticePeriods) (x : E3) :
    ∃ y ∈ closedBall (0 : E3) (Λ.L 0 + Λ.L 1 + Λ.L 2), torPi Λ y = torPi Λ x := by
  let m : Fin 3 → ℤ := fun i => -⌊x i / Λ.L i⌋
  let n : TorusGroup Λ := TorusGroup.ofInts Λ m
  refine ⟨x + LatticePeriods.latticeVec Λ n, ?_, ?_⟩
  · have hcoord : ∀ i, |(x + LatticePeriods.latticeVec Λ n) i| ≤ Λ.L i := fun i => by
      have hL := Λ.pos i
      have h1 := Int.floor_le (x i / Λ.L i)
      have h2 := Int.lt_floor_add_one (x i / Λ.L i)
      rw [le_div_iff₀ hL] at h1
      rw [div_lt_iff₀ hL] at h2
      have hv : (x + LatticePeriods.latticeVec Λ n) i = x i - (⌊x i / Λ.L i⌋ : ℤ) * Λ.L i := by
        simp [LatticePeriods.latticeVec_apply, n, m, toInts_ofInts]
        ring
      rw [hv, abs_le]
      constructor <;> nlinarith
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have l0 := Λ.pos 0
    have l1 := Λ.pos 1
    have l2 := Λ.pos 2
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have l0 := Λ.pos 0
    have l1 := Λ.pos 1
    have l2 := Λ.pos 2
    have a0 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
    have a1 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have a2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
    nlinarith [mul_pos l0 l1, mul_pos l0 l2, mul_pos l1 l2]
  · exact (torPi_eq_iff.mpr ⟨n, rfl⟩).symm

instance (Λ : LatticePeriods) : CompactSpace (Tor Λ) := by
  refine ⟨?_⟩
  have h : (univ : Set (Tor Λ)) =
      torPi Λ '' closedBall (0 : E3) (Λ.L 0 + Λ.L 1 + Λ.L 2) := by
    ext z
    obtain ⟨x, rfl⟩ := torPi_surjective Λ z
    obtain ⟨y, hy, hyx⟩ := exists_mem_closedBall_torPi_eq Λ x
    exact ⟨fun _ => ⟨y, hy, hyx⟩, fun _ => mem_univ _⟩
  rw [h]
  exact (isCompact_closedBall _ _).image (contMDiff_torPi Λ).continuous

end DifferentialGeometry.FlatTorus
