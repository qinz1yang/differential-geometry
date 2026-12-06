/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamReadingWitness
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTube
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def halfTurnTranslation (n : ℤ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1.1 + n, (-1 : ℝ) ^ n * p.1.2), (-1 : ℝ) ^ n * (p.2 - 1 / 2) + 1 / 2)

theorem halfTurnTranslation_zero (p : (ℝ × ℝ) × ℝ) : halfTurnTranslation 0 p = p := by
  ext <;> simp [halfTurnTranslation]

theorem halfTurnTranslation_add (m n : ℤ) (p : (ℝ × ℝ) × ℝ) :
    halfTurnTranslation (m + n) p = halfTurnTranslation m (halfTurnTranslation n p) := by
  have hpow : (-1 : ℝ) ^ (m + n) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ n :=
    zpow_add₀ (by norm_num) _ _
  ext <;> simp only [halfTurnTranslation, Int.cast_add, hpow] <;> ring

theorem continuous_halfTurnTranslation (n : ℤ) : Continuous (halfTurnTranslation n) := by
  unfold halfTurnTranslation
  fun_prop

noncomputable def halfTurnTranslationHomeomorph (n : ℤ) :
    ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun := halfTurnTranslation n
  invFun := halfTurnTranslation (-n)
  left_inv p := by rw [← halfTurnTranslation_add, neg_add_cancel, halfTurnTranslation_zero]
  right_inv p := by rw [← halfTurnTranslation_add, add_neg_cancel, halfTurnTranslation_zero]
  continuous_toFun := continuous_halfTurnTranslation n
  continuous_invFun := continuous_halfTurnTranslation (-n)

def halfTurnSetoid : Setoid ((ℝ × ℝ) × ℝ) where
  r p q := ∃ n : ℤ, q = halfTurnTranslation n p
  iseqv := {
    refl := fun p => ⟨0, (halfTurnTranslation_zero p).symm⟩
    symm := by
      rintro p q ⟨n, rfl⟩
      exact ⟨-n, by rw [← halfTurnTranslation_add, neg_add_cancel, halfTurnTranslation_zero]⟩
    trans := by
      rintro p q z ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨n + m, (halfTurnTranslation_add n m p).symm⟩ }

abbrev halfTurnQuotient := Quotient halfTurnSetoid

def halfTurnProjection : ((ℝ × ℝ) × ℝ) → halfTurnQuotient := Quotient.mk halfTurnSetoid

theorem halfTurnProjection_eq_iff {p q : (ℝ × ℝ) × ℝ} :
    halfTurnProjection p = halfTurnProjection q ↔ ∃ n : ℤ, q = halfTurnTranslation n p :=
  Quotient.eq

theorem halfTurnProjection_translation (n : ℤ) (p : (ℝ × ℝ) × ℝ) :
    halfTurnProjection (halfTurnTranslation n p) = halfTurnProjection p :=
  (halfTurnProjection_eq_iff.mpr ⟨n, rfl⟩).symm

theorem continuous_halfTurnProjection : Continuous halfTurnProjection :=
  continuous_quotient_mk'

theorem surjective_halfTurnProjection : Function.Surjective halfTurnProjection :=
  Quotient.mk_surjective

theorem isOpenMap_halfTurnProjection : IsOpenMap halfTurnProjection := by
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := halfTurnSetoid)).isOpen_preimage.mp
  have heq : halfTurnProjection ⁻¹' (halfTurnProjection '' U) =
      ⋃ n : ℤ, halfTurnTranslation n '' U := by
    ext p
    constructor
    · rintro ⟨q, hq, heq⟩
      obtain ⟨n, rfl⟩ := halfTurnProjection_eq_iff.mp heq
      exact mem_iUnion.mpr ⟨n, q, hq, rfl⟩
    · rintro hp
      obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp hp
      exact ⟨q, hq, (halfTurnProjection_translation n q).symm⟩
  change IsOpen (halfTurnProjection ⁻¹' (halfTurnProjection '' U))
  rw [heq]
  exact isOpen_iUnion fun n => (halfTurnTranslationHomeomorph n).isOpenMap _ hU

theorem halfTurnProjection_injOn_slab (a : ℝ) :
    InjOn halfTurnProjection {p | p.1.1 ∈ Ioo (a - 1 / 4) (a + 1 / 4)} := by
  intro p hp q hq hpq
  obtain ⟨n, hn⟩ := halfTurnProjection_eq_iff.mp hpq
  have hx := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hn
  change q.1.1 = p.1.1 + (n : ℝ) at hx
  have hnlo : (-1 : ℝ) < n := by linarith [hp.1, hq.2, hp.2, hq.1]
  have hnhi : (n : ℝ) < 1 := by linarith [hp.1, hq.2, hp.2, hq.1]
  have hn0 : n = 0 := by
    have hlo : (-1 : ℤ) < n := by exact_mod_cast hnlo
    have hhi : n < 1 := by exact_mod_cast hnhi
    omega
  rw [hn0, halfTurnTranslation_zero] at hn
  exact hn.symm

theorem isLocalHomeomorph_halfTurnProjection : IsLocalHomeomorph halfTurnProjection := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro p
  let U : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 ∈ Ioo (p.1.1 - 1 / 4) (p.1.1 + 1 / 4)}
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
  refine ⟨U, hU.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_halfTurnProjection.comp continuous_subtype_val,
      injOn_iff_injective.mp (halfTurnProjection_injOn_slab p.1.1),
      isOpenMap_halfTurnProjection.comp hU.isOpenMap_subtype_val⟩

noncomputable def twistedStripMap (p : ℝ × ℝ) : halfTurnQuotient :=
  halfTurnProjection ((p.1, p.1 - 1 / 2), p.2)

theorem continuous_twistedStripMap : Continuous twistedStripMap :=
  continuous_halfTurnProjection.comp (by fun_prop)

theorem twistedStripMap_seam (t : ℝ) : twistedStripMap (0, t) = twistedStripMap (1, 1 - t) := by
  apply halfTurnProjection_eq_iff.mpr
  refine ⟨1, ?_⟩
  ext <;> norm_num [halfTurnTranslation]
  ring

theorem twistedStripMap_eq_iff {p q : ℝ × ℝ}
    (hp : p.1 ∈ Icc (-1 / 4 : ℝ) (5 / 4))
    (hq : q.1 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    twistedStripMap p = twistedStripMap q ↔ p = q ∨
      (p.1 = 0 ∧ q.1 = 1 ∧ q.2 = 1 - p.2) ∨
      (p.1 = 1 ∧ q.1 = 0 ∧ q.2 = 1 - p.2) := by
  constructor
  · intro heq
    obtain ⟨n, hn⟩ := halfTurnProjection_eq_iff.mp heq
    have hx := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hn
    have hy := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hn
    have hz := congrArg Prod.snd hn
    change q.1 = p.1 + (n : ℝ) at hx
    change q.1 - 1 / 2 = (-1 : ℝ) ^ n * (p.1 - 1 / 2) at hy
    change q.2 = (-1 : ℝ) ^ n * (p.2 - 1 / 2) + 1 / 2 at hz
    have hnlo : (-2 : ℤ) < n := by
      have hh : (-2 : ℝ) < n := by linarith [hp.1, hp.2, hq.1, hq.2]
      exact_mod_cast hh
    have hnhi : n < 2 := by
      have hh : (n : ℝ) < 2 := by linarith [hp.1, hp.2, hq.1, hq.2]
      exact_mod_cast hh
    interval_cases n
    · norm_num at hx hy hz
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · norm_num at hx hy hz
      exact Or.inl (Prod.ext hx.symm hz.symm)
    · norm_num at hx hy hz
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · rintro (rfl | ⟨hp, hq, hqt⟩ | ⟨hp, hq, hqt⟩)
    · rfl
    · apply halfTurnProjection_eq_iff.mpr
      refine ⟨1, ?_⟩
      ext <;> simp [halfTurnTranslation, hp, hq, hqt] <;> ring
    · apply halfTurnProjection_eq_iff.mpr
      refine ⟨-1, ?_⟩
      ext <;> simp [halfTurnTranslation, hp, hq, hqt] <;> ring

noncomputable def twistedSourceRect : Set (ℝ × ℝ) := Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (0 : ℝ) 1

theorem twistedStripMap_fiber_le_two (y : halfTurnQuotient) :
    (twistedSourceRect ∩ twistedStripMap ⁻¹' {y}).encard ≤ 2 := by
  by_cases h : (twistedSourceRect ∩ twistedStripMap ⁻¹' {y}).Nonempty
  · obtain ⟨p, hp⟩ := h
    have hsub : twistedSourceRect ∩ twistedStripMap ⁻¹' {y} ⊆ {p, (1 - p.1, 1 - p.2)} := by
      rintro q ⟨hq, hqy⟩
      rcases (twistedStripMap_eq_iff hp.1.1 hq.1).mp (hp.2.trans hqy.symm) with
        heq | ⟨hp0, hq1, hqt⟩ | ⟨hp1, hq0, hqt⟩
      · exact Or.inl heq.symm
      · exact Or.inr (Prod.ext (by simp [hp0, hq1]) hqt)
      · exact Or.inr (Prod.ext (by simp [hp1, hq0]) hqt)
    apply (Set.encard_le_encard hsub).trans
    by_cases heq : p = (1 - p.1, 1 - p.2)
    · have hpair : ({p, (1 - p.1, 1 - p.2)} : Set (ℝ × ℝ)) = {p} := by
        rw [← heq]
        exact Set.pair_eq_singleton p
      rw [hpair, Set.encard_singleton]
      norm_num
    · exact (Set.encard_pair heq).le
  · simp only [not_nonempty_iff_eq_empty] at h
    simp [h]

theorem twistedStripMap_injOn_slab (s : ℝ) :
    InjOn twistedStripMap (Prod.fst ⁻¹' Ioo (s - 1 / 4) (s + 1 / 4)) := by
  intro p hp q hq heq
  have h := halfTurnProjection_injOn_slab s hp hq heq
  have hx : p.1 = q.1 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h
  have ht : p.2 = q.2 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) h
  exact Prod.ext hx ht

theorem twistedStripMap_not_injOn : ¬ InjOn twistedStripMap twistedSourceRect := by
  intro hinj
  have h := hinj (x₁ := (0, 0)) (x₂ := (1, 1))
    (by norm_num [twistedSourceRect]) (by norm_num [twistedSourceRect])
    (by simpa using twistedStripMap_seam 0)
  exact (by norm_num : (0 : ℝ) ≠ 1) (congrArg Prod.fst h)

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem locallyFinite_halfTurnGraph :
    LocallyFinite (fun n : ℤ =>
      {p : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) | p.2 = halfTurnTranslation n p.1}) := by
  intro p
  let d : ℝ := p.2.1.1 - p.1.1.1
  obtain ⟨a, ha⟩ := exists_int_lt (d - 1)
  obtain ⟨b, hb⟩ := exists_int_gt (d + 1)
  let V : Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :=
    {q | q.2.1.1 - q.1.1.1 ∈ Ioo (d - 1) (d + 1)}
  have hV : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  refine ⟨V, hV.mem_nhds ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩,
    (finite_Icc a b).subset ?_⟩
  rintro n ⟨q, hq, hqV⟩
  have hx := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hq
  change q.2.1.1 = q.1.1.1 + (n : ℝ) at hx
  change d - 1 < q.2.1.1 - q.1.1.1 ∧ q.2.1.1 - q.1.1.1 < d + 1 at hqV
  constructor
  · have h : (a : ℝ) ≤ n := by linarith [hqV.1]
    exact_mod_cast h
  · have h : (n : ℝ) ≤ b := by linarith [hqV.2]
    exact_mod_cast h

instance : T2Space halfTurnQuotient := by
  apply (t2Space_iff_of_isOpenQuotientMap
    ⟨surjective_halfTurnProjection, continuous_halfTurnProjection,
      isOpenMap_halfTurnProjection⟩).mpr
  have heq : {p : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) |
      halfTurnProjection p.1 = halfTurnProjection p.2} =
      ⋃ n : ℤ, {p | p.2 = halfTurnTranslation n p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, halfTurnProjection_eq_iff]
  rw [heq]
  exact locallyFinite_halfTurnGraph.isClosed_iUnion fun n =>
    isClosed_eq continuous_snd ((continuous_halfTurnTranslation n).comp continuous_fst)

instance : SecondCountableTopology halfTurnQuotient :=
  TopologicalSpace.Quotient.secondCountableTopology isOpenMap_halfTurnProjection

noncomputable def halfTurnEuclideanProjection (p : EuclideanSpace ℝ (Fin 3)) :
    halfTurnQuotient := halfTurnProjection (spliceEmbedding.symm p)

theorem continuous_halfTurnEuclideanProjection : Continuous halfTurnEuclideanProjection :=
  continuous_halfTurnProjection.comp spliceEmbedding.symm.continuous

theorem surjective_halfTurnEuclideanProjection :
    Function.Surjective halfTurnEuclideanProjection :=
  surjective_halfTurnProjection.comp spliceEmbedding.symm.surjective

theorem isLocalHomeomorph_halfTurnEuclideanProjection :
    IsLocalHomeomorph halfTurnEuclideanProjection :=
  isLocalHomeomorph_halfTurnProjection.comp spliceEmbedding.symm.toHomeomorph.isLocalHomeomorph

noncomputable def halfTurnChart (p : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph halfTurnQuotient (EuclideanSpace ℝ (Fin 3)) :=
  isLocalHomeomorph_halfTurnEuclideanProjection.localInverseAt p

theorem halfTurnChart_symm (p : EuclideanSpace ℝ (Fin 3)) :
    ⇑(halfTurnChart p).symm = halfTurnEuclideanProjection :=
  isLocalHomeomorph_halfTurnEuclideanProjection.localInverseAt_symm p

noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) halfTurnQuotient where
  atlas := range halfTurnChart
  chartAt q := halfTurnChart (spliceEmbedding q.out)
  mem_chart_source q := by
    have h := isLocalHomeomorph_halfTurnEuclideanProjection.apply_self_mem_localInverseAt_source
      (x := spliceEmbedding q.out)
    simpa only [halfTurnChart, halfTurnEuclideanProjection,
      ContinuousLinearEquiv.symm_apply_apply, halfTurnProjection, Quotient.out_eq] using h
  chart_mem_atlas q := mem_range_self _

private noncomputable def halfTurnAffine (n : ℤ) :
    ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ((ℝ × ℝ) × ℝ) :=
  let x := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let y := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let z := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  ((x + AffineMap.const ℝ _ (n : ℝ)).prod (((-1 : ℝ) ^ n) • y)).prod
    (((-1 : ℝ) ^ n) • (z - AffineMap.const ℝ _ (1 / 2)) + AffineMap.const ℝ _ (1 / 2))

private theorem halfTurnAffine_apply (n : ℤ) (p : (ℝ × ℝ) × ℝ) :
    halfTurnAffine n p = halfTurnTranslation n p := rfl

private theorem halfTurn_change_isPiecewiseAffineOn
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hproj : ∀ p ∈ U, halfTurnEuclideanProjection p = halfTurnEuclideanProjection (f p)) :
    IsPiecewiseAffineOn f U := by
  apply isPiecewiseAffineOn_of_locally
  intro p hp
  obtain ⟨n, hn⟩ := halfTurnProjection_eq_iff.mp (hproj p hp)
  let d : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q => (spliceEmbedding.symm (f q)).1.1 - (spliceEmbedding.symm q).1.1
  have hd : ContinuousOn d U :=
    (spliceEmbedding.symm.continuous.comp_continuousOn hf).fst.fst.sub
      spliceEmbedding.symm.continuous.fst.fst.continuousOn
  have hdn : d p = n := by
    have h := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hn
    change (spliceEmbedding.symm (f p)).1.1 = (spliceEmbedding.symm p).1.1 + n at h
    dsimp [d]
    linarith
  let V := U ∩ d ⁻¹' Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
  have hV : IsOpen V := hd.isOpen_inter_preimage hU isOpen_Ioo
  have hpV : p ∈ V := ⟨hp, by change _ < d p ∧ d p < _; rw [hdn]; constructor <;> linarith⟩
  refine ⟨V, hV, hpV, ?_⟩
  let A := spliceEmbedding.toAffineEquiv.toAffineMap.comp
    ((halfTurnAffine n).comp spliceEmbedding.symm.toAffineEquiv.toAffineMap)
  apply (isPiecewiseAffineOn_of_affine A (hU.inter hV)).congr
  intro q hq
  obtain ⟨m, hm⟩ := halfTurnProjection_eq_iff.mp (hproj q hq.1)
  have hdm : d q = m := by
    have h := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hm
    change (spliceEmbedding.symm (f q)).1.1 = (spliceEmbedding.symm q).1.1 + m at h
    dsimp [d]
    linarith
  have hmn : m = n := by
    have hlt := hq.2.2
    change (n : ℝ) - 1 / 2 < d q ∧ d q < (n : ℝ) + 1 / 2 at hlt
    rw [hdm] at hlt
    have hlo : n - 1 < m := by
      have h : ((n - 1 : ℤ) : ℝ) < m := by push_cast; linarith [hlt.1]
      exact_mod_cast h
    have hhi : m < n + 1 := by
      have h : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hlt.2]
      exact_mod_cast h
    omega
  rw [hmn] at hm
  apply spliceEmbedding.symm.injective
  change spliceEmbedding.symm (f q) = spliceEmbedding.symm
    (spliceEmbedding (halfTurnAffine n (spliceEmbedding.symm q)))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, halfTurnAffine_apply] using hm

instance : HasGroupoid halfTurnQuotient (plGroupoid 3) where
  compatible := by
    rintro e e' ⟨p, rfl⟩ ⟨q, rfl⟩
    apply mem_plGroupoid_of_isPiecewiseAffineOn
    let k := (halfTurnChart p).symm.trans (halfTurnChart q)
    apply halfTurn_change_isPiecewiseAffineOn k.open_source k.continuousOn
    intro z hz
    change halfTurnEuclideanProjection z =
      halfTurnEuclideanProjection ((halfTurnChart q) ((halfTurnChart p).symm z))
    calc
      _ = (halfTurnChart p).symm z := congrFun (halfTurnChart_symm p).symm z
      _ = (halfTurnChart q).symm
          ((halfTurnChart q) ((halfTurnChart p).symm z)) :=
        ((halfTurnChart q).left_inv hz.2).symm
      _ = _ := congrFun (halfTurnChart_symm q) _

theorem isPL_halfTurnEuclideanProjection : IsPL 3 3 halfTurnEuclideanProjection := by
  intro p
  rw [ChartedSpace.liftPropAt_iff]
  refine ⟨continuous_halfTurnEuclideanProjection.continuousAt, ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) (halfTurnEuclideanProjection p)
  let U := halfTurnEuclideanProjection ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_halfTurnEuclideanProjection
  have hpU : p ∈ U := by
    change halfTurnEuclideanProjection p ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) (halfTurnEuclideanProjection p)).source
    exact mem_chart_source _ _
  have hesymm : ⇑e.symm = halfTurnEuclideanProjection := halfTurnChart_symm _
  have hpa : IsPiecewiseAffineOn (e ∘ halfTurnEuclideanProjection) U := by
    apply halfTurn_change_isPiecewiseAffineOn hU
      (e.continuousOn.comp continuous_halfTurnEuclideanProjection.continuousOn (fun _ h => h))
    intro q hq
    change halfTurnEuclideanProjection q = halfTurnEuclideanProjection
      (e (halfTurnEuclideanProjection q))
    calc
      _ = e.symm (e (halfTurnEuclideanProjection q)) := (e.left_inv hq).symm
      _ = _ := congrFun hesymm _
  have hpa' : IsPiecewiseAffineWithinAt (e ∘ halfTurnEuclideanProjection) (univ ∩ U) p := by
    simpa only [univ_inter] using hpa p hpU
  exact hpa'.of_inter_of_mem_nhds (hU.mem_nhds hpU)

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLBall_twistedSourceRect : IsPLBall 2 twistedSourceRect :=
  isPLBall_two_prod (isPLBall_Icc (by norm_num)) (isPLBall_Icc (by norm_num))

private noncomputable def twistedStripAffine : (ℝ × ℝ) →ᵃ[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((LinearMap.fst ℝ ℝ ℝ).toAffineMap.prod
    ((LinearMap.fst ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ _ (1 / 2))).prod
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap

theorem isPL_twistedStripMap : IsPL 2 3 (twistedStripMap ∘ ⇑seamWitnessPlane.symm) := by
  let A := spliceEmbedding.toAffineEquiv.toAffineMap.comp
    (twistedStripAffine.comp seamWitnessPlane.symm.toAffineEquiv.toAffineMap)
  have hpa := isPiecewiseAffineOn_of_affine A isOpen_univ
  have hpl : IsPL 2 3 A := fun x =>
    ⟨hpa.continuousOn x (mem_univ x), hpa x (mem_univ x)⟩
  have heq : halfTurnEuclideanProjection ∘ ⇑A =
      twistedStripMap ∘ ⇑seamWitnessPlane.symm := by
    funext x
    change halfTurnProjection (spliceEmbedding.symm
      (spliceEmbedding (twistedStripAffine (seamWitnessPlane.symm x)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [← heq]
  exact isPL_halfTurnEuclideanProjection.comp hpl

noncomputable def twistedStripCell : SingularTwoCell halfTurnQuotient where
  domain := ⇑seamWitnessPlane '' twistedSourceRect
  isPLBall_domain := isPLBall_twistedSourceRect.of_isPLHomeomorphOn
    (isPLHomeomorphOn_seamWitnessPlane isPLBall_twistedSourceRect.isPolyhedron)
  toFun := twistedStripMap ∘ ⇑seamWitnessPlane.symm
  isPLOn := by
    have hdom := isPolyhedron_image_seamWitnessPlane isPLBall_twistedSourceRect.isPolyhedron
    exact fun x _ => IsPLWithinAt.mono_of_isPolyhedron
      (isPL_twistedStripMap x) hdom (subset_univ _)

theorem twistedStripCell_fiber_le_two (y : halfTurnQuotient) :
    (twistedStripCell.domain ∩ ⇑twistedStripCell ⁻¹' {y}).encard ≤ 2 := by
  have hmaps : MapsTo (⇑seamWitnessPlane.symm)
      (twistedStripCell.domain ∩ ⇑twistedStripCell ⁻¹' {y})
      (twistedSourceRect ∩ twistedStripMap ⁻¹' {y}) := by
    rintro p ⟨hp, hpy⟩
    exact ⟨mem_image_seamWitnessPlane.mp hp, hpy⟩
  exact (Set.encard_le_encard_of_injOn hmaps seamWitnessPlane.symm.injective.injOn).trans
    (twistedStripMap_fiber_le_two y)

theorem twistedStripCell_locallyInjective :
    ∀ x ∈ twistedStripCell.domain,
      ∃ V ∈ 𝓝[twistedStripCell.domain] x, InjOn (⇑twistedStripCell) V := by
  intro x _
  let s := (seamWitnessPlane.symm x).1
  let V := (Prod.fst ∘ ⇑seamWitnessPlane.symm) ⁻¹' Ioo (s - 1 / 4) (s + 1 / 4)
  have hV : IsOpen V := isOpen_Ioo.preimage
    (continuous_fst.comp seamWitnessPlane.symm.continuous)
  have hxV : x ∈ V := by change s - 1 / 4 < s ∧ s < s + 1 / 4; constructor <;> linarith
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), ?_⟩
  intro p hp q hq heq
  apply seamWitnessPlane.symm.injective
  exact twistedStripMap_injOn_slab s hp hq heq

theorem twistedStripMap_doublePointSet :
    doublePointSet twistedStripMap twistedSourceRect =
      (fun t : ℝ => twistedStripMap (0, t)) '' Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro y ⟨p, hp, q, hq, hpq, hpy, hqy⟩
    rcases (twistedStripMap_eq_iff hp.1 hq.1).mp (hpy.trans hqy.symm) with
      heq | ⟨hp0, -, -⟩ | ⟨-, hq0, -⟩
    · exact (hpq heq).elim
    · refine ⟨p.2, hp.2, ?_⟩
      have hp' : p = (0, p.2) := Prod.ext hp0 rfl
      exact (congrArg twistedStripMap hp').symm.trans hpy
    · refine ⟨q.2, hq.2, ?_⟩
      have hq' : q = (0, q.2) := Prod.ext hq0 rfl
      exact (congrArg twistedStripMap hq').symm.trans hqy
  · rintro y ⟨t, ht, rfl⟩
    refine ⟨(0, t), ⟨by norm_num, ht⟩, (1, 1 - t),
      ⟨by norm_num, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_, rfl,
      (twistedStripMap_seam t).symm⟩
    intro heq
    exact (by norm_num : (0 : ℝ) ≠ 1) (congrArg Prod.fst heq)

theorem twistedStripCell_doublePointSet :
    doublePointSet (⇑twistedStripCell) twistedStripCell.domain =
      (fun t : ℝ => twistedStripMap (0, t)) '' Icc (0 : ℝ) 1 := by
  change doublePointSet (twistedStripMap ∘ ⇑seamWitnessPlane.symm)
    (⇑seamWitnessPlane '' twistedSourceRect) = _
  rw [doublePointSet_comp_of_bijOn (bijOn_seamWitnessPlaneSymm twistedSourceRect),
    twistedStripMap_doublePointSet]

theorem twistedStripCell_not_injOn : ¬ InjOn (⇑twistedStripCell) twistedStripCell.domain := by
  intro hinj
  apply twistedStripMap_not_injOn
  intro p hp q hq heq
  apply seamWitnessPlane.injective
  apply hinj (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  simpa only [twistedStripCell, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    using heq

theorem twistedStripCell_reversing_endpoints :
    twistedStripCell (seamWitnessPlane (0, 0)) = twistedStripCell (seamWitnessPlane (1, 1)) ∧
    twistedStripCell (seamWitnessPlane (0, 1)) = twistedStripCell (seamWitnessPlane (1, 0)) ∧
    twistedStripCell (seamWitnessPlane (0, 0)) ≠ twistedStripCell (seamWitnessPlane (0, 1)) := by
  simp only [twistedStripCell, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨by simpa using twistedStripMap_seam 0, by simpa using twistedStripMap_seam 1, ?_⟩
  intro heq
  have h := (twistedStripMap_eq_iff (by norm_num) (by norm_num)).mp heq
  norm_num at h

noncomputable def twistedSideLift : Set ((ℝ × ℝ) × ℝ) :=
  (univ ×ˢ Icc (-3 / 4 : ℝ) (3 / 4)) ×ˢ Icc (0 : ℝ) 1

noncomputable def twistedStripSide : Set halfTurnQuotient := halfTurnProjection '' twistedSideLift

private theorem halfTurnTranslation_mapsTo_side (n : ℤ) :
    MapsTo (halfTurnTranslation n) twistedSideLift twistedSideLift := by
  intro p hp
  have hs : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
    rw [neg_one_zpow_eq_ite]
    split_ifs <;> simp
  rcases hs with hs | hs
  · simpa only [twistedSideLift, halfTurnTranslation, hs, one_mul, sub_add_cancel,
      mem_prod, mem_univ, true_and] using And.intro hp.1.2 hp.2
  · change ⟨⟨p.1.1 + n, (-1 : ℝ) ^ n * p.1.2⟩,
      (-1 : ℝ) ^ n * (p.2 - 1 / 2) + 1 / 2⟩ ∈ twistedSideLift
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · change -3 / 4 ≤ (-1 : ℝ) ^ n * p.1.2 ∧ (-1 : ℝ) ^ n * p.1.2 ≤ 3 / 4
      rw [hs]
      constructor <;> linarith [hp.1.2.1, hp.1.2.2]
    · change 0 ≤ (-1 : ℝ) ^ n * (p.2 - 1 / 2) + 1 / 2 ∧
        (-1 : ℝ) ^ n * (p.2 - 1 / 2) + 1 / 2 ≤ 1
      rw [hs]
      constructor <;> linarith [hp.2.1, hp.2.2]

theorem halfTurnProjection_preimage_twistedStripSide :
    halfTurnProjection ⁻¹' twistedStripSide = twistedSideLift := by
  apply Subset.antisymm
  · rintro p ⟨q, hq, hpq⟩
    obtain ⟨n, rfl⟩ := halfTurnProjection_eq_iff.mp hpq
    exact halfTurnTranslation_mapsTo_side n hq
  · intro p hp
    exact mem_image_of_mem _ hp

theorem isClosed_twistedSideLift : IsClosed twistedSideLift :=
  (isClosed_univ.prod isClosed_Icc).prod isClosed_Icc

theorem isClosed_twistedStripSide : IsClosed twistedStripSide := by
  apply (isQuotientMap_quotient_mk' (s := halfTurnSetoid)).isClosed_preimage.mp
  change IsClosed (halfTurnProjection ⁻¹' twistedStripSide)
  rw [halfTurnProjection_preimage_twistedStripSide]
  exact isClosed_twistedSideLift

theorem halfTurnProjection_preimage_frontier_twistedStripSide :
    halfTurnProjection ⁻¹' frontier twistedStripSide = frontier twistedSideLift := by
  rw [isOpenMap_halfTurnProjection.preimage_frontier_eq_frontier_preimage
    continuous_halfTurnProjection, halfTurnProjection_preimage_twistedStripSide]

theorem frontier_twistedSourceRect :
    frontier twistedSourceRect =
      twistedSourceRect \ Ioo (-1 / 4 : ℝ) (5 / 4) ×ˢ Ioo (0 : ℝ) 1 := by
  rw [isPLBall_twistedSourceRect.isPolyhedron.isClosed.frontier_eq,
    twistedSourceRect, interior_prod_eq, interior_Icc, interior_Icc]

theorem twistedStripMap_mem_frontier_side_iff {p : ℝ × ℝ} (hp : p ∈ twistedSourceRect) :
    twistedStripMap p ∈ frontier twistedStripSide ↔ p ∈ frontier twistedSourceRect := by
  change ((p.1, p.1 - 1 / 2), p.2) ∈
    halfTurnProjection ⁻¹' frontier twistedStripSide ↔ _
  rw [halfTurnProjection_preimage_frontier_twistedStripSide,
    isClosed_twistedSideLift.frontier_eq, frontier_twistedSourceRect]
  have hmap : ((p.1, p.1 - 1 / 2), p.2) ∈ twistedSideLift :=
    ⟨⟨mem_univ _, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩, hp.2⟩
  rw [mem_sdiff, mem_sdiff, and_iff_right hmap, and_iff_right hp]
  apply not_congr
  simp only [twistedSideLift, interior_prod_eq, interior_univ, interior_Icc,
    mem_prod, mem_univ, true_and, mem_Ioo]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, ht⟩
    exact ⟨⟨by linarith, by linarith⟩, ht⟩
  · rintro ⟨⟨hlo, hhi⟩, ht⟩
    exact ⟨⟨by linarith, by linarith⟩, ht⟩

theorem twistedStripCell_mapsTo_side :
    MapsTo (⇑twistedStripCell) twistedStripCell.domain twistedStripSide := by
  intro x hx
  have hp := mem_image_seamWitnessPlane.mp hx
  refine ⟨(((seamWitnessPlane.symm x).1, (seamWitnessPlane.symm x).1 - 1 / 2),
    (seamWitnessPlane.symm x).2), ?_, rfl⟩
  exact ⟨⟨mem_univ _, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩, hp.2⟩

theorem frontier_twistedStripCell_domain :
    frontier twistedStripCell.domain = ⇑seamWitnessPlane '' frontier twistedSourceRect :=
  (seamWitnessPlane.toHomeomorph.image_frontier twistedSourceRect).symm

theorem twistedStripCell_preimage_frontier_side :
    twistedStripCell.domain ∩ ⇑twistedStripCell ⁻¹' frontier twistedStripSide =
      frontier twistedStripCell.domain := by
  rw [frontier_twistedStripCell_domain]
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    exact mem_image_seamWitnessPlane.mpr
      ((twistedStripMap_mem_frontier_side_iff (mem_image_seamWitnessPlane.mp hx)).mp hxb)
  · intro hx
    have hx' := mem_image_seamWitnessPlane.mp hx
    have hxD := isPLBall_twistedSourceRect.isPolyhedron.isClosed.frontier_subset hx'
    exact ⟨mem_image_seamWitnessPlane.mpr hxD,
      (twistedStripMap_mem_frontier_side_iff hxD).mpr hx'⟩

theorem twistedStripCell_image_inter_frontier_side :
    ⇑twistedStripCell '' twistedStripCell.domain ∩ frontier twistedStripSide =
      Set.range twistedStripCell.boundary := by
  rw [← image_inter_preimage, twistedStripCell_preimage_frontier_side]
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩,
    fun ⟨x, hxy⟩ => ⟨x, x.property, hxy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
