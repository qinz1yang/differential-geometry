module

public import DifferentialGeometry.Analysis.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelFill
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

section SolidSource
open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

variable {Q : ConnectedClosedOrientedManifold.{u} 3} (E : ElementaryPresentation (Geometrization.carrier Q))
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)
  {N : ClosedOrientedManifold.{u} 3}
  (K : SphericalCapping Q.toClosedOrientedManifold N (E.splitSeamTube j b h hlin))

structure SideCap (t : Bool) where
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  Φ : E3 → N.Carrier
  loc : ∀ x : E3, ‖x‖ < 5 / 2 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x
  inj : InjOn Φ (ball 0 (5 / 2))
  cap_in : ∀ x : E3, ‖x‖ ≤ 1 → ∃ w : ClosedCell 3, Φ x = K.cap ((), t) w
  cap_surj : ∀ w : ClosedCell 3, ∃ x : E3, ‖x‖ ≤ 1 ∧ Φ x = K.cap ((), t) w
  shell : ∀ x : E3, 1 ≤ ‖x‖ → ‖x‖ < 5 / 2 →
    ∃ z : S2, Φ x = coreMap K ((E.splitCharts h hlin).tubeMap (z, sgnR t * ‖x‖))
  shell' : ∀ x : E3, 1 + r / 2 ≤ ‖x‖ → ‖x‖ < 5 / 2 →
    Φ x = coreMap K ((E.splitCharts h hlin).tubeMap
      (Manifold.sphereDirection SphericalCapping.poleS2 x, sgnR t * ‖x‖))
  G : E3 ≃ₘ[ℝ] E3
  G_ball : ∀ q : ℂ × Circle, ‖q.1‖ < 3 → sgnR t * E.sideLevel h t q ≤ 2 →
    ‖G.symm (torusPD q)‖ ≤ 1
  G_onto : ∀ x : E3, ‖x‖ ≤ 1 → ∃ q : ℂ × Circle, ‖q.1‖ < 3 ∧
    sgnR t * E.sideLevel h t q ≤ 2 ∧ G x = torusPD q
  V : Set E3
  V_open : IsOpen V
  V_sphere : sphere (0 : E3) 1 ⊆ V
  V_shell : V ⊆ shellSet
  G_shell : ∀ x ∈ V, G x = E.shellMap h hlin t x

theorem nonempty_sideCap (t : Bool) : Nonempty (E.SideCap h hlin K t) := by
  obtain ⟨r, hr, hr2, Φ, hloc, hinj, hin, hsurj, hsh, hsh'⟩ :=
    (E.splitCharts h hlin).exists_sideBall K t
  obtain ⟨G, hG1, hG2, V, hV, hSV, hVs, hGV⟩ := E.exists_capFill h hlin t
  exact ⟨⟨r, hr, hr2, Φ, hloc, hinj, hin, hsurj, hsh, hsh', G, hG1, hG2, V, hV, hSV, hVs, hGV⟩⟩

variable {E h hlin K}

theorem liftMap_ne_tubeMap {t : Bool} {q : ℂ × Circle} (hq : E.sideDom h t q)
    {z : S2} {lv : ℝ} (hlv : |lv| < 3) (hne : E.sideLevel h t q ≠ lv) :
    (E.splitCharts h hlin).liftMap t q ≠ (E.splitCharts h hlin).tubeMap (z, lv) := by
  intro he
  obtain ⟨q', hq', -, hlev, he'⟩ := E.exists_liftMap_eq_tubeMap h hlin t z hlv
  rw [← he'] at he
  have := E.liftMap_injOn h hlin t hq hq' he
  rw [this] at hne
  exact hne hlev

theorem liftMap_mem_core {t : Bool} {q : ℂ × Circle} (hq : E.sideDom h t q)
    (hlev : 1 < |E.sideLevel h t q|) :
    (E.splitCharts h hlin).liftMap t q ∈ (E.splitSeamTube j b h hlin).core := by
  intro hmem
  simp only [mem_iUnion, SphericalTubeSystem.removedBand, mem_image] at hmem
  obtain ⟨a, y, hy, he⟩ := hmem
  have he' : (E.splitCharts h hlin).tubeMap (y.1, y.2.val) =
      (E.splitCharts h hlin).liftMap t q := he
  have hy1 : |y.2.val| < 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
  refine liftMap_ne_tubeMap hq (by linarith) ?_ he'.symm
  intro h0
  rw [h0] at hlev
  linarith

theorem liftMap_ne_boundarySphere {t : Bool} {q : ℂ × Circle} (hq : E.sideDom h t q)
    (hlev : 1 < |E.sideLevel h t q|) (c : (E.splitSeamTube j b h hlin).Boundary) (z : S2) :
    (E.splitSeamTube j b h hlin).boundarySphere c z ≠ (E.splitCharts h hlin).liftMap t q := by
  rw [show (E.splitSeamTube j b h hlin).boundarySphere c z =
    (E.splitCharts h hlin).tubeMap (z, sgnR c.2) from (E.splitCharts h hlin).boundarySphere_eq c z]
  have hs : |sgnR c.2| = 1 := by rcases sgnR_eq c.2 with e | e <;> rw [e] <;> norm_num
  refine (liftMap_ne_tubeMap hq (by rw [hs]; norm_num) ?_).symm
  intro h0
  rw [h0, hs] at hlev
  exact lt_irrefl _ hlev

theorem isLocalDiffeomorphAt_coreMap_liftMap {t : Bool} {q : ℂ × Circle}
    (hq : q ∈ E.liftDom h t) (hlev : 1 < |E.sideLevel h t q|) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞
      (coreMap K ∘ (E.splitCharts h hlin).liftMap t) q := by
  have hd := E.sideDom_of_mem_liftDom h hq
  exact (E.isLocalDiffeomorphAt_liftMap_of_mem h hlin hq).comp (𝓡 3) N.Carrier
    (isLocalDiffeomorphAt_coreMap K ⟨_, liftMap_mem_core hd hlev⟩
      (SphericalCapping.isInteriorPoint_core_of_forall_ne K _ fun c z => liftMap_ne_boundarySphere hd hlev c z))

namespace SideCap

variable {t : Bool} (S : E.SideCap h hlin K t)

def solMap (q : ℂ × Circle) : N.Carrier :=
  if ‖q.1‖ < 3 ∧ sgnR t * E.sideLevel h t q ≤ 2 then S.Φ ((2 : ℝ) • S.G.symm (torusPD q))
  else coreMap K ((E.splitCharts h hlin).liftMap t q)

theorem solMap_of_fake {q : ℂ × Circle} (h3 : ‖q.1‖ < 3) (h2 : sgnR t * E.sideLevel h t q ≤ 2) :
    S.solMap q = S.Φ ((2 : ℝ) • S.G.symm (torusPD q)) :=
  ite_eq_left_of_eq_true _ _ (eq_true ⟨h3, h2⟩)

theorem solMap_of_real {q : ℂ × Circle} (h2 : 2 < sgnR t * E.sideLevel h t q) :
    S.solMap q = coreMap K ((E.splitCharts h hlin).liftMap t q) :=
  ite_eq_right_of_eq_false _ _ (eq_false fun hc => absurd hc.2 (not_le.mpr h2))

theorem norm_two_smul_le {q : ℂ × Circle} (h3 : ‖q.1‖ < 3) (h2 : sgnR t * E.sideLevel h t q ≤ 2) :
    ‖(2 : ℝ) • S.G.symm (torusPD q)‖ ≤ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have := S.G_ball q h3 h2
  linarith

theorem fake_eq_real {q : ℂ × Circle} (h3 : ‖q.1‖ < 3) (hV : S.G.symm (torusPD q) ∈ S.V) :
    S.Φ ((2 : ℝ) • S.G.symm (torusPD q)) = coreMap K ((E.splitCharts h hlin).liftMap t q) := by
  set x := S.G.symm (torusPD q) with hx
  have hxs := S.V_shell hV
  obtain ⟨h1, h2, -⟩ := E.shellMap_spec h hlin t hxs
  have hGx : S.G x = torusPD q := S.G.apply_symm_apply _
  rw [S.G_shell x hV] at hGx
  have hq : E.liftInv h hlin t ((E.splitCharts h hlin).tubeMap (shellDir t x)) = q :=
    torusPD_injOn (show ‖_‖ < 4 by linarith [h1.1]) (show ‖q.1‖ < 4 by linarith) hGx
  rw [hq] at h2
  rw [h2]
  have hx0 : x ≠ 0 := fun h0 => by have := hxs.1; rw [h0, norm_zero] at this; linarith
  have hn : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have r2 := S.r_le
  rw [S.shell' _ (by rw [hn]; linarith [hxs.1]) (by rw [hn]; linarith [hxs.2])]
  congr 2
  refine Prod.ext ?_ ?_
  · change Manifold.sphereDirection SphericalCapping.poleS2 ((2 : ℝ) • x) = Manifold.sphereDirection SphericalCapping.poleS2 x
    conv_lhs => rw [← Manifold.norm_smul_sphereDirection SphericalCapping.poleS2 hx0, smul_smul]
    exact Manifold.sphereDirection_pos_smul SphericalCapping.poleS2 _ (by positivity)
  · change sgnR t * ‖(2 : ℝ) • x‖ = 2 * sgnR t * ‖x‖
    rw [hn]
    ring

end SideCap

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
end SolidSource

section LocalSource
open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {E : ElementaryPresentation (Geometrization.carrier Q)}
  {j : Fin E.toTorus.pairing.count} {b : Bool} {h : E.IsSplitSeam j b} {hlin : E.IsLinearSeam j}
  {N : ClosedOrientedManifold.{u} 3}
  {K : SphericalCapping Q.toClosedOrientedManifold N (E.splitSeamTube j b h hlin)}

namespace SideCap

variable {t : Bool} (S : E.SideCap h hlin K t)

theorem symm_mem_V_of_level {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.sideLevel h t q = 2) : S.G.symm (torusPD q) ∈ S.V := by
  have hL : E.sideLevel h t q = 2 * sgnR t := by
    calc E.sideLevel h t q = (sgnR t * sgnR t) * E.sideLevel h t q := by
          rw [sgnR_mul_self, one_mul]
      _ = sgnR t * (sgnR t * E.sideLevel h t q) := by rw [mul_assoc]
      _ = sgnR t * 2 := by rw [h2]
      _ = 2 * sgnR t := by rw [mul_comm]
  have hlev3 : |E.sideLevel h t q| < 3 := by
    rw [hL, mul_comm, SplitCharts.abs_sgnR_mul]
    norm_num
  have hqd : q ∈ E.liftDom h t := ⟨h3, by rw [h2]; norm_num⟩
  obtain ⟨p, hp⟩ := E.exists_tubeMap_eq_liftMap h hlin t (E.sideDom_of_mem_liftDom h hqd) hlev3
  have hpn : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
  have hdir : shellDir t (p : E3) = (p, E.sideLevel h t q) := by
    refine Prod.ext ?_ ?_
    · change Manifold.sphereDirection SphericalCapping.poleS2 (p : E3) = p
      have := Manifold.sphereDirection_pos_smul SphericalCapping.poleS2 p one_pos
      rwa [one_smul] at this
    · change 2 * sgnR t * ‖(p : E3)‖ = _
      rw [hpn, hL, mul_one]
  have hpV : (p : E3) ∈ S.V := S.V_sphere p.2
  have hG : S.G (p : E3) = torusPD q := by
    rw [S.G_shell _ hpV, shellMap, hdir, hp, E.liftInv_liftMap h hlin hqd]
  rw [← hG, S.G.symm_apply_apply]
  exact hpV

def fakeMap (q : ℂ × Circle) : N.Carrier := S.Φ ((2 : ℝ) • S.G.symm (torusPD q))

theorem isLocalDiffeomorphAt_fakeMap {q : ℂ × Circle} (h4 : ‖q.1‖ < 4)
    (h5 : ‖(2 : ℝ) • S.G.symm (torusPD q)‖ < 5 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ S.fakeMap q := by
  have : ContinuousSMul ℝ E3 := IsBoundedSMul.continuousSMul
  let L : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) (by norm_num))).toContinuousLinearEquiv
  have a1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ torusPD q :=
    torusPD.isLocalDiffeomorphAt _ _ ∞ (x := q) h4
  have a2 := a1.comp _ _ (S.G.symm.isLocalDiffeomorph (torusPD q))
  have a3 := a2.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph (S.G.symm (torusPD q)))
  exact a3.comp _ _ (S.loc _ h5)

theorem solMap_eq_fakeMap_of_mem {q : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (hV : S.G.symm (torusPD q) ∈ S.V) : S.solMap q = S.fakeMap q := by
  by_cases h2 : sgnR t * E.sideLevel h t q ≤ 2
  · exact S.solMap_of_fake h3 h2
  · rw [S.solMap_of_real (not_le.mp h2)]
    exact (S.fake_eq_real h3 hV).symm

theorem continuousOn_symm_torusPD :
    ContinuousOn (fun q : ℂ × Circle => S.G.symm (torusPD q)) {q | ‖q.1‖ < 4} :=
  S.G.symm.continuous.comp_continuousOn torusPD.toOpenPartialHomeomorph.continuousOn

theorem isLocalDiffeomorphAt_solMap {q : ℂ × Circle} (h3 : ‖q.1‖ < 3) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ S.solMap q := by
  have hcn : Continuous fun q : ℂ × Circle => ‖q.1‖ := continuous_norm.comp continuous_fst
  have hO3 : IsOpen {q : ℂ × Circle | ‖q.1‖ < 3} := isOpen_lt hcn continuous_const
  by_cases hV : S.G.symm (torusPD q) ∈ S.V
  · have hU : IsOpen ({q : ℂ × Circle | ‖q.1‖ < 3} ∩
        (fun q : ℂ × Circle => S.G.symm (torusPD q)) ⁻¹' S.V) :=
      (S.continuousOn_symm_torusPD.mono (t := {q : ℂ × Circle | ‖q.1‖ < 3})
        fun q (hq : ‖q.1‖ < 3) => show ‖q.1‖ < 4 by linarith).isOpen_inter_preimage hO3 S.V_open
    refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ (S.isLocalDiffeomorphAt_fakeMap
      (by linarith) ?_)
    · exact eventuallyEq_of_mem (hU.mem_nhds ⟨h3, hV⟩) fun q' hq' =>
        S.solMap_eq_fakeMap_of_mem hq'.1 hq'.2
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [(S.V_shell hV).2]
  · rcases lt_trichotomy (sgnR t * E.sideLevel h t q) 2 with hlt | heq | hgt
    · refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ (S.isLocalDiffeomorphAt_fakeMap
        (by linarith) ?_)
      · exact eventuallyEq_of_mem ((E.isOpen_fakeSet h t).mem_nhds ⟨h3, hlt⟩) fun q' hq' =>
          S.solMap_of_fake hq'.1 hq'.2.le
      · linarith [S.norm_two_smul_le h3 hlt.le]
    · exact absurd (S.symm_mem_V_of_level h3 heq) hV
    · have hc : ContinuousOn (fun q : ℂ × Circle => sgnR t * E.sideLevel h t q)
          {q | ‖q.1‖ < 3} :=
        (continuousOn_const.mul (E.continuousOn_sideLevel h t)).mono fun q hq =>
          show ‖q.1‖ ≤ 3 from le_of_lt hq
      have hU : IsOpen ({q : ℂ × Circle | ‖q.1‖ < 3} ∩
          (fun q : ℂ × Circle => sgnR t * E.sideLevel h t q) ⁻¹' Ioi 2) :=
        hc.isOpen_inter_preimage hO3 isOpen_Ioi
      have hqd : q ∈ E.liftDom h t := ⟨h3, by linarith⟩
      have hlev : 1 < |E.sideLevel h t q| := by
        rw [← SplitCharts.abs_sgnR_mul t]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
        (isLocalDiffeomorphAt_coreMap_liftMap (hlin := hlin) (K := K) hqd hlev)
      exact eventuallyEq_of_mem (hU.mem_nhds ⟨h3, hgt⟩) fun q' hq' =>
        S.solMap_of_real (hq'.2 : sgnR t * E.sideLevel h t q' ∈ Ioi 2)

theorem solMap_collar {q : ℂ × Circle} (h1 : 5 / 2 ≤ ‖q.1‖) (h3 : ‖q.1‖ ≤ 3) :
    S.solMap q = coreMap K (E.hostMap h (planarCollarFormula 3 (sidePort (E.hostSide h) t)
      (((q.2⁻¹ : Circle) : ℂ), MoveSplitCappedSideModelFamily.collarDepth ‖q.1‖), E.liftFib h hlin q)) := by
  have hlev := E.three_lt_sideLevel_of_ge h t h1 h3
  rw [S.solMap_of_real (by linarith), SplitCharts.liftMap_of_gt _ t (by linarith)]
  unfold SplitCharts.liftH
  rw [sideData_point_collar _ t h1 (by linarith), hostChart_hostInv]
  rfl

end SideCap

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
end LocalSource

section HostSource
open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

section Cross

variable {Q : ConnectedClosedOrientedManifold.{u} 3} (E : ElementaryPresentation (Geometrization.carrier Q))
  {j : Fin E.toTorus.pairing.count} {b : Bool} (h : E.IsSplitSeam j b) (hlin : E.IsLinearSeam j)

theorem sideLevel_eq_of_le (t t' : Bool) {q : ℂ × Circle} (h2 : ‖q.1‖ ≤ 2) :
    E.sideLevel h t q = E.sideLevel h t' q := by
  rw [E.sideLevel_of_le h t h2, E.sideLevel_of_le h t' h2]

theorem sideLevel_eq_of_liftPt_eq {t t' : Bool} {q q' : ℂ × Circle} (hq : E.sideDom h t q)
    (hq' : E.sideDom h t' q') (he : E.liftPt h hlin t q = E.liftPt h hlin t' q') :
    E.sideLevel h t q = E.sideLevel h t' q' := by
  have he₀ := (E.splitCharts h hlin).he₀
  unfold liftPt at he
  by_cases h1 : ‖q.1‖ ≤ 3 / 2 <;> by_cases h1' : ‖q'.1‖ ≤ 3 / 2
  · simp only [h1, h1', ↓reduceIte] at he
    have hn : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → ‖(2 : ℝ) • z‖ ≤ 3 := fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    obtain ⟨e1, e2⟩ := E.solidPt_inj h (hn _ h1) (hn _ h1') he
    have hqq : q = q' := by
      refine Prod.ext (smul_right_injective ℂ (by norm_num : (2 : ℝ) ≠ 0) e1) ?_
      rw [← DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₀ q.2, e2, DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₀]
    subst hqq
    exact E.sideLevel_eq_of_le h t t' (by linarith)
  · simp only [h1, h1', ↓reduceIte] at he
    exact absurd he (E.solidPt_ne_hostPt h _ _ _ _)
  · simp only [h1, h1', ↓reduceIte] at he
    exact absurd he.symm (E.solidPt_ne_hostPt h _ _ _ _)
  · simp only [h1, h1', ↓reduceIte] at he
    push Not at h1 h1'
    obtain ⟨e1, -⟩ := E.hostPt_inj h (E.hostChart_point_mem_planarModel h hq h1.le)
      (E.hostChart_point_mem_planarModel h hq' h1'.le) he
    have e3 := congrArg (hostInv (E.hostSide h)) e1
    rw [hostInv_hostChart, hostInv_hostChart] at e3
    unfold sideLevel
    rw [e3]

theorem liftMap_cross {t t' : Bool} {q q' : ℂ × Circle} (hq : E.sideDom h t q)
    (hq' : E.sideDom h t' q')
    (he : (E.splitCharts h hlin).liftMap t q = (E.splitCharts h hlin).liftMap t' q') :
    E.sideLevel h t q = E.sideLevel h t' q' ∨ (‖q.1‖ = 3 ∧ ‖q'.1‖ = 3) := by
  have he₀ := (E.splitCharts h hlin).he₀
  rw [E.liftMap_eq_cutMap, E.liftMap_eq_cutMap] at he
  by_cases hi : E.toTorus.cutCarrier.model.IsInteriorPoint (E.liftPt h hlin t q)
  · exact Or.inl (E.sideLevel_eq_of_liftPt_eq h hlin hq hq'
      (E.toTorus.eq_of_cutMap_eq_of_interior hi he))
  by_cases hi' : E.toTorus.cutCarrier.model.IsInteriorPoint (E.liftPt h hlin t' q')
  · exact Or.inl (E.sideLevel_eq_of_liftPt_eq h hlin hq' hq
      (E.toTorus.eq_of_cutMap_eq_of_interior hi' he.symm)).symm
  rcases E.liftPt_radius h hlin hq hi with h1 | h1 <;>
    rcases E.liftPt_radius h hlin hq' hi' with h1' | h1'
  · left
    rw [E.liftPt_of_three_halves h hlin t h1, E.liftPt_of_three_halves h hlin t' h1'] at he
    have e := Prod.ext_iff.mp (E.toTorus.eq_of_cutMap_sideCollar_eq he)
    have e2 : q.2 ^ (E.splitCharts h hlin).e₀ = q'.2 ^ (E.splitCharts h hlin).e₀ := e.2
    have hqq : q = q' := by
      refine Prod.ext (eq_of_norm_eq_of_unitOf_eq (by rw [h1, h1']) e.1) ?_
      rw [← DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₀ q.2, e2, DifferentialGeometry.Analysis.circle_zpow_involution_of_sign he₀]
    subst hqq
    exact E.sideLevel_eq_of_le h t t' (by linarith)
  · rw [E.liftPt_of_three_halves h hlin t h1, E.liftPt_of_three h hlin t' h1'] at he
    exact absurd he (E.cutMap_seamSide_ne_portSide h t' _ _)
  · rw [E.liftPt_of_three h hlin t h1, E.liftPt_of_three_halves h hlin t' h1'] at he
    exact absurd he.symm (E.cutMap_seamSide_ne_portSide h t _ _)
  · exact Or.inr ⟨h1, h1'⟩

end Cross

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {E : ElementaryPresentation (Geometrization.carrier Q)}
  {j : Fin E.toTorus.pairing.count} {b : Bool} {h : E.IsSplitSeam j b} {hlin : E.IsLinearSeam j}
  {N : ClosedOrientedManifold.{u} 3}
  {K : SphericalCapping Q.toClosedOrientedManifold N (E.splitSeamTube j b h hlin)}

theorem one_lt_abs_sideLevel {t : Bool} {q : ℂ × Circle} (h2 : 2 < sgnR t * E.sideLevel h t q) :
    1 < |E.sideLevel h t q| := by
  rw [← SplitCharts.abs_sgnR_mul t]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem coreMap_liftMap_ne_cap {t : Bool} {q : ℂ × Circle} (hq : E.sideDom h t q)
    (hlev : 1 < |E.sideLevel h t q|) (c : (E.splitSeamTube j b h hlin).Boundary)
    (w : ClosedCell 3) : coreMap K ((E.splitCharts h hlin).liftMap t q) ≠ K.cap c w := by
  rw [coreMap_of_mem K (liftMap_mem_core hq hlev)]
  exact K.coreInclusion_ne_cap_of_forall_ne _ (fun c' z => liftMap_ne_boundarySphere hq hlev c' z)
    c w

theorem coreMap_liftMap_ne_tubeMap {t : Bool} {q : ℂ × Circle} (hq : E.sideDom h t q)
    (hlev : 1 < |E.sideLevel h t q|) {z : S2} {lv : ℝ} (h1 : 1 ≤ |lv|) (h3 : |lv| < 3)
    (hne : E.sideLevel h t q ≠ lv) :
    coreMap K ((E.splitCharts h hlin).liftMap t q) ≠
      coreMap K ((E.splitCharts h hlin).tubeMap (z, lv)) := by
  intro he
  exact liftMap_ne_tubeMap hq h3 hne (coreMap_injOn K (liftMap_mem_core hq hlev)
    ((E.splitCharts h hlin).tubeMap_mem_core (q := (z, lv)) h1 h3) he)

theorem abs_sgnR_mul_of_pos (t : Bool) {r : ℝ} (hr : 0 < r) : |sgnR t * r| = r := by
  rw [SplitCharts.abs_sgnR_mul, abs_of_pos hr]

namespace SideCap

variable {t : Bool} (S : E.SideCap h hlin K t)

theorem ball_cases {x : E3} (hx : ‖x‖ ≤ 2) :
    (∃ w, S.Φ x = K.cap ((), t) w) ∨ ∃ z : S2, 1 < ‖x‖ ∧
      S.Φ x = coreMap K ((E.splitCharts h hlin).tubeMap (z, sgnR t * ‖x‖)) := by
  by_cases h1 : ‖x‖ ≤ 1
  · exact Or.inl (S.cap_in x h1)
  · push Not at h1
    obtain ⟨z, hz⟩ := S.shell x h1.le (by linarith)
    exact Or.inr ⟨z, h1, hz⟩

theorem fakeMap_cases {q : ℂ × Circle} (h3 : ‖q.1‖ < 3) (h2 : sgnR t * E.sideLevel h t q ≤ 2) :
    (∃ w, S.fakeMap q = K.cap ((), t) w) ∨ ∃ z : S2, ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧
      S.fakeMap q = coreMap K ((E.splitCharts h hlin).tubeMap (z, sgnR t * r)) := by
  rcases S.ball_cases (S.norm_two_smul_le h3 h2) with hc | ⟨z, h1, hz⟩
  · exact Or.inl hc
  · exact Or.inr ⟨z, _, h1, S.norm_two_smul_le h3 h2, hz⟩

theorem fakeMap_ne_coreMap_liftMap {t' : Bool} {q q' : ℂ × Circle} (h3 : ‖q.1‖ < 3)
    (h2 : sgnR t * E.sideLevel h t q ≤ 2) (hq' : E.sideDom h t' q')
    (hlev : 1 < |E.sideLevel h t' q'|)
    (hne : ∀ r : ℝ, 1 < r → r ≤ 2 → E.sideLevel h t' q' ≠ sgnR t * r) :
    S.fakeMap q ≠ coreMap K ((E.splitCharts h hlin).liftMap t' q') := by
  rcases S.fakeMap_cases h3 h2 with ⟨w, hw⟩ | ⟨z, r, h1, hr2, hz⟩
  · rw [hw]
    exact (coreMap_liftMap_ne_cap hq' hlev _ w).symm
  · rw [hz]
    have habs := abs_sgnR_mul_of_pos t (show 0 < r by linarith)
    exact (coreMap_liftMap_ne_tubeMap hq' hlev (by rw [habs]; linarith) (by rw [habs]; linarith)
      (hne r h1 hr2)).symm

theorem fakeMap_inj {q q' : ℂ × Circle} (h3 : ‖q.1‖ < 3) (h2 : sgnR t * E.sideLevel h t q ≤ 2)
    (h3' : ‖q'.1‖ < 3) (h2' : sgnR t * E.sideLevel h t q' ≤ 2)
    (he : S.fakeMap q = S.fakeMap q') : q = q' := by
  have hb := S.norm_two_smul_le h3 h2
  have hb' := S.norm_two_smul_le h3' h2'
  have e1 := S.inj (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith)) he
  have e2 := smul_right_injective E3 (by norm_num : (2 : ℝ) ≠ 0) e1
  have e3 := S.G.symm.injective e2
  exact torusPD_injOn (show ‖q.1‖ < 4 by linarith) (show ‖q'.1‖ < 4 by linarith) e3

theorem solMap_cases {q : ℂ × Circle} (h3 : ‖q.1‖ ≤ 3) :
    (‖q.1‖ < 3 ∧ sgnR t * E.sideLevel h t q ≤ 2 ∧ S.solMap q = S.fakeMap q) ∨
      (E.sideDom h t q ∧ 2 < sgnR t * E.sideLevel h t q ∧
        S.solMap q = coreMap K ((E.splitCharts h hlin).liftMap t q)) := by
  by_cases hc : ‖q.1‖ < 3 ∧ sgnR t * E.sideLevel h t q ≤ 2
  · exact Or.inl ⟨hc.1, hc.2, S.solMap_of_fake hc.1 hc.2⟩
  · have h2 : 2 < sgnR t * E.sideLevel h t q := by
      by_cases h3' : ‖q.1‖ < 3
      · exact not_le.mp fun h2 => hc ⟨h3', h2⟩
      · have he : ‖q.1‖ = 3 := le_antisymm h3 (not_lt.mp h3')
        linarith [E.three_lt_sideLevel_of_ge h t (q := q) (by linarith) h3]
    exact Or.inr ⟨(E.sideDom_iff h).mpr ⟨h3, by linarith⟩, h2, S.solMap_of_real h2⟩

theorem solMap_injOn : InjOn S.solMap {q : ℂ × Circle | ‖q.1‖ ≤ 3} := by
  intro q hq q' hq' he
  have hss := sgnR_mul_self t
  rcases S.solMap_cases hq with ⟨h3, h2, e⟩ | ⟨hd, h2, e⟩ <;>
    rcases S.solMap_cases hq' with ⟨h3', h2', e'⟩ | ⟨hd', h2', e'⟩ <;> rw [e, e'] at he
  · exact S.fakeMap_inj h3 h2 h3' h2' he
  · refine absurd he (S.fakeMap_ne_coreMap_liftMap h3 h2 hd' (one_lt_abs_sideLevel h2')
      fun r _ hr hc => ?_)
    rw [hc, ← mul_assoc, hss, one_mul] at h2'
    linarith
  · refine absurd he.symm (S.fakeMap_ne_coreMap_liftMap h3' h2' hd (one_lt_abs_sideLevel h2)
      fun r _ hr hc => ?_)
    rw [hc, ← mul_assoc, hss, one_mul] at h2
    linarith
  · exact E.liftMap_injOn h hlin t hd hd' (coreMap_injOn K
      (liftMap_mem_core hd (one_lt_abs_sideLevel h2))
      (liftMap_mem_core hd' (one_lt_abs_sideLevel h2')) he)

end SideCap

theorem sgnR_false : sgnR false = -1 := rfl

theorem sgnR_true : sgnR true = 1 := rfl

theorem solMap_cross (S : E.SideCap h hlin K false) (S' : E.SideCap h hlin K true)
    {q q' : ℂ × Circle} (hq : ‖q.1‖ ≤ 3) (hq' : ‖q'.1‖ ≤ 3) (he : S.solMap q = S'.solMap q') :
    ‖q.1‖ = 3 ∧ ‖q'.1‖ = 3 := by
  rcases S.solMap_cases hq with ⟨h3, h2, e⟩ | ⟨hd, h2, e⟩ <;>
    rcases S'.solMap_cases hq' with ⟨h3', h2', e'⟩ | ⟨hd', h2', e'⟩ <;> rw [e, e'] at he
  · exfalso
    rcases S.fakeMap_cases h3 h2 with ⟨w, hw⟩ | ⟨z, r, h1, hr2, hz⟩ <;>
      rcases S'.fakeMap_cases h3' h2' with ⟨w', hw'⟩ | ⟨z', r', h1', hr2', hz'⟩
    · rw [hw, hw'] at he
      exact Set.disjoint_left.mp (K.cap_disjoint (show ((), false) ≠ ((), true) by simp))
        ⟨w, rfl⟩ ⟨w', he.symm⟩
    · rw [hw, hz'] at he
      exact (E.splitCharts h hlin).coreMap_tubeMap_ne_cap K (q := (z', sgnR true * r'))
        (by change 1 < |sgnR true * r'|; rw [abs_sgnR_mul_of_pos true (by linarith)]; exact h1')
        (by change |sgnR true * r'| < 3; rw [abs_sgnR_mul_of_pos true (by linarith)]; linarith)
        _ w he.symm
    · rw [hz, hw'] at he
      exact (E.splitCharts h hlin).coreMap_tubeMap_ne_cap K (q := (z, sgnR false * r))
        (by change 1 < |sgnR false * r|; rw [abs_sgnR_mul_of_pos false (by linarith)]; exact h1)
        (by change |sgnR false * r| < 3; rw [abs_sgnR_mul_of_pos false (by linarith)]; linarith)
        _ w' he
    · rw [hz, hz'] at he
      have hqq := (E.splitCharts h hlin).coreMap_tubeMap_inj K (q := (z, sgnR false * r))
        (q' := (z', sgnR true * r'))
        (by change 1 ≤ |sgnR false * r|; rw [abs_sgnR_mul_of_pos false (by linarith)]; linarith)
        (by change |sgnR false * r| < 3; rw [abs_sgnR_mul_of_pos false (by linarith)]; linarith)
        (by change 1 ≤ |sgnR true * r'|; rw [abs_sgnR_mul_of_pos true (by linarith)]; linarith)
        (by change |sgnR true * r'| < 3; rw [abs_sgnR_mul_of_pos true (by linarith)]; linarith) he
      have e2 := congrArg Prod.snd hqq
      simp only [sgnR_false, sgnR_true] at e2
      linarith
  · refine absurd he (S.fakeMap_ne_coreMap_liftMap h3 h2 hd' (one_lt_abs_sideLevel h2')
      fun r hr _ hc => ?_)
    rw [hc, sgnR_true, sgnR_false] at h2'
    linarith
  · refine absurd he.symm (S'.fakeMap_ne_coreMap_liftMap h3' h2' hd (one_lt_abs_sideLevel h2)
      fun r hr _ hc => ?_)
    rw [hc, sgnR_true, sgnR_false] at h2
    linarith
  · have hl := coreMap_injOn K (liftMap_mem_core hd (one_lt_abs_sideLevel h2))
      (liftMap_mem_core hd' (one_lt_abs_sideLevel h2')) he
    rcases E.liftMap_cross h hlin hd hd' hl with hlev | hb
    · rw [hlev, sgnR_false] at h2
      rw [sgnR_true] at h2'
      linarith
    · exact hb

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementaryPresentation
end HostSource
