/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import DifferentialGeometry.Topology.PiecewiseLinear.AlternatingPathMatchings
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Connected.UnboundedComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.PLAnnulusEnds

@[expose] public section

section AnnularChainOpenCellCap

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E R X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace R] [TopologicalSpace X] [T2Space X]

theorem nonempty_homeomorph_of_cylinder_ends
    {U : Set X} {P : X} (c : (R × ℝ) ≃ₜ U)
    (a : Metric.sphere (0 : E) 1 ≃ₜ R) (hP : P ∉ U)
    (hlower : ∀ V : Set X, IsOpen V → P ∈ V →
      ∃ b : ℝ, ∀ z : R × ℝ, z.2 ≤ b → (c z : X) ∈ V)
    (hupper : ∀ b : ℝ,
      P ∉ closure ((fun z => (c z : X)) '' (univ ×ˢ Ici b))) :
    Nonempty (E ≃ₜ ↥(U ∪ {P})) := by
  classical
  let r : ({0}ᶜ : Set E) ≃ₜ (R × ℝ) :=
    (homeomorphUnitSphereProd E).trans (a.prodCongr Real.expOrderIso.toHomeomorph.symm)
  have hr (x : ({0}ᶜ : Set E)) : (r x).2 = Real.log ‖(x : E)‖ := by
    change Real.expOrderIso.symm ((homeomorphUnitSphereProd E x).2) = _
    rw [Real.log_of_pos (norm_pos_iff.mpr x.property)]
    congr 1
    apply Subtype.ext
    exact homeomorphUnitSphereProd_apply_snd_coe E x
  let F : E → X := fun x => if hx : x = 0 then P else c (r ⟨x, hx⟩)
  have hF₀ : F 0 = P := dite_eq_left rfl
  have hF (x : ({0}ᶜ : Set E)) : F x = c (r x) := by
    exact dite_eq_right (show (x : E) ≠ 0 from x.property)
  have hFU (x : E) : F x ∈ U ∪ {P} := by
    by_cases hx : x = 0
    · subst x
      exact Or.inr hF₀
    · apply Or.inl
      rw [hF ⟨x, hx⟩]
      exact (c (r ⟨x, hx⟩)).property
  let f : E → ↥(U ∪ {P}) := fun x => ⟨F x, hFU x⟩
  let j : U → ↥(U ∪ {P}) := Set.inclusion subset_union_left
  have hf (x : ({0}ᶜ : Set E)) : f x = j (c (r x)) := Subtype.ext (hF x)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have heq : F x = F y := congrArg Subtype.val hxy
    by_cases hx : x = 0
    · subst x
      by_contra hy
      have hy' : y ≠ 0 := Ne.symm hy
      have hyU : F y ∈ U := by
        rw [hF ⟨y, hy'⟩]
        exact (c (r ⟨y, hy'⟩)).property
      exact hP ((heq.symm.trans hF₀) ▸ hyU)
    · by_cases hy : y = 0
      · subst y
        have hxU : F x ∈ U := by
          rw [hF ⟨x, hx⟩]
          exact (c (r ⟨x, hx⟩)).property
        exact False.elim (hP ((heq.trans hF₀) ▸ hxU))
      · have hc : c (r ⟨x, hx⟩) = c (r ⟨y, hy⟩) := by
          apply Subtype.ext
          exact (hF ⟨x, hx⟩).symm.trans (heq.trans (hF ⟨y, hy⟩))
        exact congrArg Subtype.val (r.injective (c.injective hc))
  have hfsurj : Function.Surjective f := by
    intro y
    rcases y.property with hy | hy
    · refine ⟨(r.symm (c.symm ⟨y, hy⟩) : E), ?_⟩
      rw [hf, r.apply_symm_apply, c.apply_symm_apply]
    · refine ⟨0, Subtype.ext ?_⟩
      exact hF₀.trans (mem_singleton_iff.mp hy).symm
  let e : E ≃ ↥(U ∪ {P}) := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_def, hF₀]
      intro V hV
      obtain ⟨V', hV'V, hV'open, hPV'⟩ := mem_nhds_iff.mp hV
      obtain ⟨b, hb⟩ := hlower V' hV'open hPV'
      apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) (Real.exp_pos b))
      intro y hy
      by_cases hy₀ : y = 0
      · subst y
        exact hV'V (hF₀ ▸ hPV')
      · apply hV'V
        rw [hF ⟨y, hy₀⟩]
        apply hb
        rw [hr, Real.log_le_iff_le_exp (norm_pos_iff.mpr hy₀)]
        exact (by simpa only [Metric.mem_ball, dist_zero_right] using hy :
          ‖y‖ < Real.exp b).le
    · have hc : Continuous (F ∘ (Subtype.val : ({0}ᶜ : Set E) → E)) := by
        have heq : F ∘ (Subtype.val : ({0}ᶜ : Set E) → E) =
            fun z => (c (r z) : X) := funext hF
        rw [heq]
        exact continuous_subtype_val.comp (c.continuous.comp r.continuous)
      exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
        (hc.continuousAt (x := ⟨x, hx⟩))
  have hecont : Continuous e := hFcont.subtype_mk _
  have hjopen : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.inclusion subset_union_left, ?_⟩
    have hrange : range j = (Subtype.val : ↥(U ∪ {P}) → X) ⁻¹' {P}ᶜ := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩ hy
        exact hP (mem_singleton_iff.mp hy ▸ z.property)
      · intro hy
        have hyU : (y : X) ∈ U := y.property.resolve_right hy
        exact ⟨⟨y, hyU⟩, rfl⟩
    rw [hrange]
    exact isOpen_compl_singleton.preimage continuous_subtype_val
  have hinv (y : U) : e.symm (j y) = (r.symm (c.symm y) : E) := by
    apply e.symm_apply_eq.mpr
    symm
    change f _ = j y
    rw [hf, r.apply_symm_apply, c.apply_symm_apply]
  have hinv₀ : e.symm (f 0) = 0 := e.symm_apply_apply 0
  have hinvcont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : (y : X) = P
    · have hy₀ : y = f 0 := Subtype.ext (hy.trans hF₀.symm)
      subst y
      rw [ContinuousAt, hinv₀, Metric.tendsto_nhds]
      intro ε hε
      let V : Set X := (closure ((fun z => (c z : X)) '' (univ ×ˢ Ici (Real.log ε))))ᶜ
      have hV : V ∈ 𝓝 P := isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds
        (hupper (Real.log ε))
      have hpre : (Subtype.val : ↥(U ∪ {P}) → X) ⁻¹' V ∈ 𝓝 (f 0) := by
        apply continuous_subtype_val.continuousAt
        simpa only [f, Subtype.coe_mk, hF₀] using hV
      filter_upwards [hpre] with y hyV
      rw [dist_zero_right]
      by_contra hn
      have hxnorm : ε ≤ ‖e.symm y‖ := not_lt.mp hn
      have hx : e.symm y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hε.trans_le hxnorm))
      have hheight : Real.log ε ≤ (r ⟨e.symm y, hx⟩).2 := by
        rw [hr, Real.log_le_log_iff hε (norm_pos_iff.mpr hx)]
        exact hxnorm
      apply hyV
      apply subset_closure
      refine ⟨r ⟨e.symm y, hx⟩, ⟨mem_univ _, hheight⟩, ?_⟩
      have h := congrArg Subtype.val (e.apply_symm_apply y)
      exact (hF ⟨e.symm y, hx⟩).symm.trans h
    · have hyU : (y : X) ∈ U := y.property.resolve_right hy
      have hc : Continuous (e.symm ∘ j) := by
        have heq : e.symm ∘ j = fun z => (r.symm (c.symm z) : E) := funext hinv
        rw [heq]
        exact continuous_subtype_val.comp (r.symm.continuous.comp c.symm.continuous)
      exact hjopen.continuousAt_iff.mp (hc.continuousAt (x := ⟨y, hyU⟩))
  exact ⟨⟨e, hecont, hinvcont⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end AnnularChainOpenCellCap

section AnnularChainOpenCellCylinder

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {R X : Type*} [TopologicalSpace R] [TopologicalSpace X]

private noncomputable def annulusChartValue {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i) (i : ℤ) (p : R × unitInterval) : X :=
  e i p

private noncomputable def annulusCylinderMap {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i) (p : R × ℝ) : X :=
  annulusChartValue e ⌊p.2⌋ (p.1, ⟨Int.fract p.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private theorem annulusCylinderMap_shift {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (i : ℤ) (x : R) (s : unitInterval) :
    annulusCylinderMap e (x, (i : ℝ) + s) = e i (x, s) := by
  by_cases hs : s = 1
  · subst s
    have hf : ⌊(i : ℝ) + 1⌋ = i + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have ht : Int.fract ((i : ℝ) + 1) = 0 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.fract_intCast]
    dsimp only [annulusCylinderMap]
    simp only [Set.Icc.coe_one]
    rw [hf]
    simp only [ht]
    exact (hseam i x).symm
  · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by
      intro heq
      exact hs (Subtype.ext heq))
    have hf : ⌊(i : ℝ) + s⌋ = i := Int.floor_eq_iff.mpr ⟨by
      linarith [s.property.1], by linarith⟩
    have ht : Int.fract ((i : ℝ) + s) = s := by rw [Int.fract, hf]; ring
    dsimp only [annulusCylinderMap]
    rw [hf]
    simp only [ht, Subtype.coe_eta, annulusChartValue]

private theorem annulusCylinderMap_continuous {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0)) :
    Continuous (annulusCylinderMap e) := by
  let T : ℤ → Set (R × ℝ) := fun i => Prod.snd ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1)
  have hlocal₀ : LocallyFinite (fun i : ℤ => Icc (i : ℝ) ((i : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.mpr tendsto_id))
  have hlocal : LocallyFinite T := hlocal₀.preimage_continuous continuous_snd
  have hcover : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⌊p.2⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine hlocal.continuous hcover (fun _ => isClosed_Icc.preimage continuous_snd) ?_
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  let c : T i → R × unitInterval := fun p =>
    (p.1.1, ⟨p.1.2 - i, by constructor <;> linarith [p.property.1, p.property.2]⟩)
  have hc : Continuous c :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_snd.comp continuous_subtype_val).sub continuous_const).subtype_mk _)
  have heq : (fun p : T i => annulusCylinderMap e p) = fun p => (e i (c p) : X) := by
    funext p
    have h := annulusCylinderMap_shift e hseam i p.1.1 (c p).2
    have ht : (i : ℝ) + ((c p).2 : ℝ) = p.1.2 := by dsimp [c]; ring
    simpa only [ht, annulusChartValue] using h
  change Continuous (fun p : T i => annulusCylinderMap e p)
  rw [heq]
  exact continuous_subtype_val.comp ((e i).continuous.comp hc)

private theorem annulus_chart_collision {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (hinter : ∀ i, A i ∩ A (i + 1) = range (fun x => (e i (x, 1) : X)))
    (hdisj : ∀ i j, 2 ≤ |i - j| → Disjoint (A i) (A j))
    {i j : ℤ} {p q : R × unitInterval} (heq : (e i p : X) = e j q) :
    p.1 = q.1 ∧ (i : ℝ) + p.2 = (j : ℝ) + q.2 := by
  have hnear : |i - j| < 2 := by
    by_contra hn
    exact Set.disjoint_left.mp (hdisj i j (not_lt.mp hn)) (e i p).property
      (heq ▸ (e j q).property)
  have hstep {i : ℤ} {p q : R × unitInterval}
      (h : (e i p : X) = e (i + 1) q) : p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    have hm : (e i p : X) ∈ A i ∩ A (i + 1) :=
      ⟨(e i p).property, h ▸ (e (i + 1) q).property⟩
    rw [hinter] at hm
    obtain ⟨r, hr⟩ := hm
    have hp : p = (r, 1) := (e i).injective (Subtype.ext hr.symm)
    have hq : q = (r, 0) := (e (i + 1)).injective
      (Subtype.ext ((h.symm.trans hr.symm).trans (hseam i r)))
    simp [hp, hq]
  have htrich : i = j ∨ j = i + 1 ∨ i = j + 1 := by
    rw [abs_lt] at hnear
    omega
  rcases htrich with rfl | rfl | rfl
  · have hpq := (e i).injective (Subtype.ext heq)
    exact ⟨congrArg Prod.fst hpq, congrArg (fun p : R × unitInterval => (i : ℝ) + p.2) hpq⟩
  · obtain ⟨hpq, hp, hq⟩ := hstep heq
    simp only [hp, hq, Int.cast_add, Int.cast_one, Set.Icc.coe_one,
      Set.Icc.coe_zero, add_zero]
    exact ⟨hpq, trivial⟩
  · obtain ⟨hqp, hq, hp⟩ := hstep heq.symm
    simp only [hp, hq, Int.cast_add, Int.cast_one, Set.Icc.coe_one,
      Set.Icc.coe_zero, add_zero]
    exact ⟨hqp.symm, trivial⟩

theorem exists_annulus_chain_cylinder_homeomorph [CompactSpace R] [T2Space X]
    {A : ℤ → Set X} (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (hinter : ∀ i, A i ∩ A (i + 1) = range (fun x => (e i (x, 1) : X)))
    (hdisj : ∀ i j, 2 ≤ |i - j| → Disjoint (A i) (A j))
    (hlocal : LocallyFinite (fun i =>
      (Subtype.val : (⋃ j, A j) → X) ⁻¹' A i)) :
    ∃ c : (R × ℝ) ≃ₜ (⋃ i, A i),
      ∀ (i : ℤ) (x : R) (s : unitInterval),
        (c (x, (i : ℝ) + s) : X) = e i (x, s) := by
  let f : R × ℝ → (⋃ i, A i) := fun p =>
    ⟨annulusCylinderMap e p, mem_iUnion.mpr ⟨⌊p.2⌋, (e _ _).property⟩⟩
  have hf : Continuous f := (annulusCylinderMap_continuous e hseam).subtype_mk _
  have hfshift (i : ℤ) (x : R) (s : unitInterval) :
      (f (x, (i : ℝ) + s) : X) = e i (x, s) :=
    annulusCylinderMap_shift e hseam i x s
  have hfinj : Function.Injective f := by
    intro p q hpq
    have hpq' : annulusCylinderMap e p = annulusCylinderMap e q :=
      congrArg Subtype.val hpq
    dsimp only [annulusCylinderMap, annulusChartValue] at hpq'
    have h := annulus_chart_collision e hseam hinter hdisj hpq'
    apply Prod.ext
    · exact h.1
    · have heqp : (⌊p.2⌋ : ℝ) + Int.fract p.2 = p.2 := by rw [Int.fract]; ring
      have heqq : (⌊q.2⌋ : ℝ) + Int.fract q.2 = q.2 := by rw [Int.fract]; ring
      exact heqp.symm.trans (h.2.trans heqq)
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
    obtain ⟨⟨x, s⟩, hs⟩ := (e i).surjective ⟨y, hi⟩
    refine ⟨(x, (i : ℝ) + s), Subtype.ext ?_⟩
    exact (hfshift i x s).trans (congrArg Subtype.val hs)
  let T : ℤ → Set (R × ℝ) := fun i => Prod.snd ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1)
  have hTcompact (i : ℤ) : IsCompact (T i) := by
    let shift : R × unitInterval → R × ℝ := fun p => (p.1, (i : ℝ) + p.2)
    have hcont : Continuous shift := continuous_fst.prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
    have hT : shift '' univ = T i := by
      ext p
      constructor
      · rintro ⟨⟨x, s⟩, _, rfl⟩
        constructor <;> dsimp [shift] <;> linarith [s.property.1, s.property.2]
      · intro hp
        refine ⟨(p.1, ⟨p.2 - i, by
          constructor <;> linarith [hp.1, hp.2]⟩), mem_univ _, ?_⟩
        apply Prod.ext
        · rfl
        · dsimp [shift]
          ring
    exact hT ▸ isCompact_univ.image hcont
  have hfT (i : ℤ) : f '' T i ⊆ (Subtype.val : (⋃ j, A j) → X) ⁻¹' A i := by
    rintro y ⟨p, hp, rfl⟩
    let s : unitInterval := ⟨p.2 - i, by
      constructor <;> linarith [hp.1, hp.2]⟩
    have hp' : p = (p.1, (i : ℝ) + s) := by
      apply Prod.ext
      · rfl
      · dsimp [s]
        ring
    change (f p : X) ∈ A i
    rw [hp', hfshift]
    exact (e i (p.1, s)).property
  have hfclosed : IsClosedMap f := by
    intro D hD
    have hl : LocallyFinite (fun i => f '' (D ∩ T i)) := hlocal.subset fun i =>
      (image_mono inter_subset_right).trans (hfT i)
    have hcl : IsClosed (⋃ i, f '' (D ∩ T i)) := hl.isClosed_iUnion fun i =>
      ((hTcompact i).inter_left hD).image hf |>.isClosed
    have heq : (⋃ i, f '' (D ∩ T i)) = f '' D := by
      apply Subset.antisymm
      · exact iUnion_subset fun i => image_mono inter_subset_left
      · rintro y ⟨p, hp, rfl⟩
        exact mem_iUnion.mpr ⟨⌊p.2⌋, p, ⟨hp, Int.floor_le _,
          (Int.lt_floor_add_one _).le⟩, rfl⟩
    exact heq ▸ hcl
  let c := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).toHomeomorphOfContinuousClosed hf hfclosed
  exact ⟨c, hfshift⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end AnnularChainOpenCellCylinder

section AnnularSideParity

namespace Bool

theorem alternating_eq_ite_mod_two {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n → s (i + 1) = !s i) {i : ℕ} (hi : i < n) :
    s i = if i % 2 = 0 then s 0 else !s 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hstep i hi, ih (by omega)]
    by_cases h : i % 2 = 0
    · have hnext : (i + 1) % 2 ≠ 0 := by omega
      simp [h, hnext]
    · have hnext : (i + 1) % 2 = 0 := by omega
      simp [h, hnext]

theorem alternating_eq_iff_mod_two_eq {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n → s (i + 1) = !s i) {i j : ℕ}
    (hi : i < n) (hj : j < n) : s i = s j ↔ i % 2 = j % 2 := by
  rw [alternating_eq_ite_mod_two hstep hi, alternating_eq_ite_mod_two hstep hj]
  by_cases hpar : i % 2 = j % 2
  · simp only [hpar]
  have hcases : (i % 2 = 0 ∧ j % 2 ≠ 0) ∨ (i % 2 ≠ 0 ∧ j % 2 = 0) := by omega
  rcases hcases with ⟨hi₀, hj₀⟩ | ⟨hi₀, hj₀⟩
  · rw [ite_eq_left hi₀, ite_eq_right hj₀]
    exact iff_of_false (not_ne_self (s 0)).symm hpar
  · rw [ite_eq_right hi₀, ite_eq_left hj₀]
    exact iff_of_false (not_ne_self (s 0)) hpar

end Bool

namespace Fin

theorem alternatingNeighbor_lower_index {n : ℕ} (c : Fin 2) (i : Fin n)
    (hi : alternatingNeighbor c i ≠ i) :
    min i.val (alternatingNeighbor c i).val < n - 1 ∧
      min i.val (alternatingNeighbor c i).val % 2 = c.val := by
  have hj := (alternatingNeighbor c i).isLt
  have h := (alternatingNeighbor_eq_and_ne_iff c i (alternatingNeighbor c i)).mp
    ⟨rfl, hi.symm⟩
  rcases h with ⟨hpar, hsucc⟩ | ⟨hpar, hsucc⟩
  · rw [min_eq_left (by omega)]
    exact ⟨by omega, hpar⟩
  · rw [min_eq_right (by omega)]
    exact ⟨by omega, hpar⟩

theorem alternatingNeighbor_sides_eq {n : ℕ} {s : ℕ → Bool}
    (hstep : ∀ i, i + 1 < n - 1 → s (i + 1) = !s i)
    (c : Fin 2) (i j : Fin n) (hi : alternatingNeighbor c i ≠ i)
    (hj : alternatingNeighbor c j ≠ j) :
    s (min i.val (alternatingNeighbor c i).val) =
      s (min j.val (alternatingNeighbor c j).val) := by
  have hi' := alternatingNeighbor_lower_index c i hi
  have hj' := alternatingNeighbor_lower_index c j hj
  exact (Bool.alternating_eq_iff_mod_two_eq hstep hi'.1 hj'.1).mpr (hi'.2.trans hj'.2.symm)

end Fin

namespace Set

theorem same_side_of_local_alternation {X : Type*} {A B : Set X} {O : ℕ → Set X}
    {n : ℕ} (hdis : Disjoint A B) (hne : ∀ i, i < n → (O i).Nonempty)
    (hside : ∀ i, i < n → O i ⊆ A ∨ O i ⊆ B)
    (hstep : ∀ i, i + 1 < n →
      (O i ⊆ A ∧ O (i + 1) ⊆ B) ∨ (O i ⊆ B ∧ O (i + 1) ⊆ A))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hpar : i % 2 = j % 2) :
    (O i ⊆ A ∧ O j ⊆ A) ∨ (O i ⊆ B ∧ O j ⊆ B) := by
  classical
  let s (k : ℕ) : Bool := decide (O k ⊆ A)
  have hnot (k : ℕ) (hk : k < n) (hkB : O k ⊆ B) : ¬ O k ⊆ A := by
    intro hkA
    obtain ⟨x, hx⟩ := hne k hk
    exact disjoint_left.mp hdis (hkA hx) (hkB hx)
  have hnext (k : ℕ) (hk : k + 1 < n) : s (k + 1) = !s k := by
    rcases hstep k hk with ⟨hkA, hkB⟩ | ⟨hkB, hkA⟩
    · simp [s, hkA, hnot (k + 1) hk hkB]
    · simp [s, hkA, hnot k (by omega) hkB]
  have heq := (Bool.alternating_eq_iff_mod_two_eq hnext hi hj).mpr hpar
  by_cases hiA : O i ⊆ A
  · have hjA : O j ⊆ A := by
      have hs : s j = true := heq.symm.trans (by simp [s, hiA])
      simpa [s] using hs
    exact Or.inl ⟨hiA, hjA⟩
  · have hjA : ¬ O j ⊆ A := by
      have hs : s j = false := heq.symm.trans (by simp [s, hiA])
      simpa [s] using hs
    exact Or.inr ⟨(hside i hi).resolve_left hiA, (hside j hj).resolve_left hjA⟩

theorem same_side_alternatingNeighbor {X : Type*} {A B : Set X} {O : ℕ → Set X}
    {n : ℕ} (hdis : Disjoint A B) (hne : ∀ i, i < n - 1 → (O i).Nonempty)
    (hside : ∀ i, i < n - 1 → O i ⊆ A ∨ O i ⊆ B)
    (hstep : ∀ i, i + 1 < n - 1 →
      (O i ⊆ A ∧ O (i + 1) ⊆ B) ∨ (O i ⊆ B ∧ O (i + 1) ⊆ A))
    (c : Fin 2) (i j : Fin n) (hi : Fin.alternatingNeighbor c i ≠ i)
    (hj : Fin.alternatingNeighbor c j ≠ j) :
    (O (min i.val (Fin.alternatingNeighbor c i).val) ⊆ A ∧
        O (min j.val (Fin.alternatingNeighbor c j).val) ⊆ A) ∨
      (O (min i.val (Fin.alternatingNeighbor c i).val) ⊆ B ∧
        O (min j.val (Fin.alternatingNeighbor c j).val) ⊆ B) := by
  have hi' := Fin.alternatingNeighbor_lower_index c i hi
  have hj' := Fin.alternatingNeighbor_lower_index c j hj
  exact same_side_of_local_alternation hdis hne hside hstep hi'.1 hj'.1
    (hi'.2.trans hj'.2.symm)

end Set

end AnnularSideParity

section AnnulusCollar

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_lateral_annulus_homeomorph_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {W₀ W₁ : Set (E × ℝ)} {ρ₀ ρ₁ : (E × ℝ) × ℝ → E × ℝ}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hW₁A : W₁ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hdis₀ : Disjoint W₀ ((r '' stdSimplexBoundary 2) ×ˢ {b}))
    (hdis₁ : Disjoint W₁ ((r '' stdSimplexBoundary 2) ×ˢ {b})) :
    ∃ F : E × ℝ → E × ℝ,
      IsPLHomeomorphOn F ((r '' stdSimplexBoundary 2) ×ˢ Icc a b)
        ((r '' stdSimplexBoundary 2) ×ˢ Icc a b) ∧
      EqOn F id ((r '' stdSimplexBoundary 2) ×ˢ {a}) ∧
      F '' ((r '' stdSimplexBoundary 2) ×ˢ {b}) = (r '' stdSimplexBoundary 2) ×ˢ {b} ∧
      ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  classical
  let J := r '' stdSimplexBoundary 2
  let A := J ×ˢ Icc a b
  let D₀ := P ×ˢ {a}
  let D₁ := P ×ˢ {b}
  let J₀ := J ×ˢ {a}
  let J₁ := J ×ˢ {b}
  let S := P ×ˢ {a, b} ∪ A
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hJ : IsPLSphere 1 J := hr.isPLSphere_image_stdSimplexBoundary
  have hJP : J ⊆ P := (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have hS : IsPLSphere 2 S := hr.isPLSphere_prism_boundary hab
  have hA : IsPolyhedron A := hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hAS : A ⊆ S := subset_union_right
  have hr₀ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hr₁ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const b)
  have hb₀ : ((fun x : E => (x, a)) ∘ r) '' stdSimplexBoundary 2 = J₀ := by
    rw [image_comp, ← prod_singleton]
  have hD₀ : IsPLBall 2 D₀ := ⟨_, hr₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨_, hr₁⟩
  have hD₀S : D₀ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inl hz.2⟩
  have hD₁S : D₁ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inr hz.2⟩
  have hcap {W : Set (E × ℝ)} {ρ : (E × ℝ) × ℝ → E × ℝ}
      (hρ : IsPLHomeomorphOn ρ (J₀ ×ˢ Icc c d) W)
      (hzero : ∀ z ∈ J₀, ρ (z, c) = z) (hWA : W ⊆ A)
      (hdis : Disjoint W J₁) :
      IsPolyhedron W ∧ W ∩ D₀ = J₀ ∧ IsPLBall 2 (D₀ ∪ W) ∧
        Disjoint (D₀ ∪ W) D₁ := by
    have hW : IsPolyhedron W := by
      rw [← hρ.image_eq]
      exact (((hJ.isPolyhedron.prod (isHPolytope_singleton a).isPolyhedron).prod
        isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
          hρ.isPiecewiseAffineOn hρ.bijOn.injOn)
    have hWD : W ∩ D₀ = J₀ := by
      apply Subset.antisymm
      · exact fun z hz => ⟨(hWA hz.1).1, hz.2.2⟩
      · intro z hz
        exact ⟨hzero z hz ▸ hρ.bijOn.mapsTo ⟨hz, le_rfl, hcd.le⟩, hJP hz.1, hz.2⟩
    obtain ⟨q, hq, -, -⟩ := hr₀.exists_isPLHomeomorphOn_union_collar hcd
      (by rwa [hb₀]) (by simpa only [hb₀] using hzero) (by rwa [hb₀])
    refine ⟨hW, hWD, ⟨q, hq⟩, disjoint_left.mpr ?_⟩
    intro z hz hz₁
    rcases hz with hz | hz
    · exact hab.ne (hz.2.symm.trans hz₁.2)
    · exact disjoint_left.mp hdis hz ⟨(hWA hz).1, hz₁.2⟩
  obtain ⟨hW₀, hmeet₀, hcap₀, hcapdis₀⟩ := hcap hρ₀ hzero₀ hW₀A hdis₀
  obtain ⟨hW₁, hmeet₁, hcap₁, hcapdis₁⟩ := hcap hρ₁ hzero₁ hW₁A hdis₁
  let g := ρ₁ ∘ Function.invFunOn ρ₀ (J₀ ×ˢ Icc c d)
  have hg : IsPLHomeomorphOn g W₀ W₁ := hρ₀.symm.trans hρ₁
  have hgfix : EqOn g id J₀ := by
    intro z hz
    have hi := hρ₀.bijOn.invOn_invFunOn.1 (show (z, c) ∈ J₀ ×ˢ Icc c d from
      ⟨hz, le_rfl, hcd.le⟩)
    rw [hzero₀ z hz] at hi
    change ρ₁ (Function.invFunOn ρ₀ (J₀ ×ˢ Icc c d) z) = z
    rw [hi, hzero₁ z hz]
  have hsurj : SurjOn id (D₀ ∩ W₀) (D₀ ∩ W₁) := by
    intro z hz
    have hzJ := hmeet₁.subset ⟨hz.2, hz.1⟩
    exact ⟨z, ⟨hz.1, (hmeet₀.symm.subset hzJ).1⟩, rfl⟩
  obtain ⟨G, hG, hGbase, hGside⟩ := exists_isPLHomeomorphOn_union hD₀.isPolyhedron hW₀
    hD₀.isPolyhedron.isPLHomeomorphOn_id hg
    (fun z hz => (hgfix (hmeet₀.subset ⟨hz.2, hz.1⟩)).symm) hsurj
  have hcap₀S := union_subset hD₀S (hW₀A.trans hAS)
  have hcap₁S := union_subset hD₀S (hW₁A.trans hAS)
  obtain ⟨F, hF, hFG, hFD₁⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    hS hS hcap₀ hcap₀S hD₁ hD₁S hcapdis₀ hD₁ hD₁S hcapdis₁ hG hcap₁S
  have hFbase : EqOn F id D₀ :=
    (hFG.mono subset_union_left).trans hGbase
  have hFD₀ : F '' D₀ = D₀ := hFbase.image_eq.trans (image_id _)
  have hdiff : S \ (D₀ ∪ D₁) = J ×ˢ Ioo a b := by
    ext z
    constructor
    · rintro ⟨hz | hz, hn⟩
      · rcases hz with ⟨hzP, hza | hzb⟩
        · exact (hn (Or.inl ⟨hzP, hza⟩)).elim
        · exact (hn (Or.inr ⟨hzP, hzb⟩)).elim
      · exact ⟨hz.1, lt_of_le_of_ne hz.2.1
          (fun h => hn (Or.inl ⟨hJP hz.1, h.symm⟩)),
          lt_of_le_of_ne hz.2.2 (fun h => hn (Or.inr ⟨hJP hz.1, h⟩))⟩
    · intro hz
      refine ⟨Or.inr ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, ?_⟩
      rintro (hz₀ | hz₁)
      · exact hz.2.1.ne' hz₀.2
      · exact hz.2.2.ne hz₁.2
  have hcl : closure (S \ (D₀ ∪ D₁)) = A := by
    rw [hdiff, closure_prod_eq, hJ.isPolyhedron.isClosed.closure_eq, closure_Ioo hab.ne]
  have hFA : F '' A = A := by
    have hC := image_closure_of_isCompact (hcl.symm ▸ hA.isCompact)
      (hF.isPiecewiseAffineOn.continuousOn.mono (hcl ▸ hAS))
    rw [hcl, hF.bijOn.injOn.image_sdiff_subset (union_subset hD₀S hD₁S),
      hF.image_eq, image_union, hFD₀, hFD₁, hcl] at hC
    exact hC
  have htop : A ∩ D₁ = J₁ := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1, hz.2.2⟩
    · intro hz
      exact ⟨⟨hz.1, hz.2.symm ▸ ⟨hab.le, le_rfl⟩⟩, hJP hz.1, hz.2⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · simpa only [hFA] using hF.restrict hA hAS
  · apply hFbase.mono
    intro z hz
    exact ⟨hJP hz.1, hz.2⟩
  · change F '' J₁ = J₁
    rw [← htop, hF.bijOn.injOn.image_inter hAS hD₁S, hFA, hFD₁]
  · intro z hz t ht
    have hzt : (z, t) ∈ J₀ ×ˢ Icc c d := ⟨hz, ht⟩
    have hw := hρ₀.bijOn.mapsTo hzt
    rw [hFG (Or.inr hw), hGside hw]
    exact congrArg ρ₁ (hρ₀.bijOn.invOn_invFunOn.1 hzt)

theorem exists_annulus_homeomorph_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} {ρ₀ ρ₁ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ A) (hW₁A : W₁ ⊆ A)
    (hdis₀ : Disjoint W₀ (φ '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hdis₁ : Disjoint W₁ (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ F : E → E, IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {1})) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  by_cases hcd : c < d
  · let V := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
    let B₀ := stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}
    let B₁ := stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}
    let τ := Function.invFunOn φ V
    have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
      simpa only [simplexBoundary_stdVertices_space] using
        (isPLSphere_simplexBoundary_std 1).isPolyhedron
    have hB₀ : IsPolyhedron B₀ := hbd.prod (isHPolytope_singleton _).isPolyhedron
    have hB₀V : B₀ ⊆ V := fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
    have hB₁V : B₁ ⊆ V := fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    have hbase := hφ.restrict hB₀ hB₀V
    have hJpoly := hB₀.image_of_isPiecewiseAffineOn hbase.isPiecewiseAffineOn hbase.bijOn.injOn
    have hpull {W : Set E} {ρ : E × ℝ → E}
        (hρ : IsPLHomeomorphOn ρ ((φ '' B₀) ×ˢ Icc c d) W)
        (hzero : ∀ z ∈ φ '' B₀, ρ (z, c) = z) (hWA : W ⊆ A)
        (hdis : Disjoint W (φ '' B₁)) :
        IsPLHomeomorphOn (τ ∘ ρ ∘ Prod.map φ id) (B₀ ×ˢ Icc c d) (τ '' W) ∧
        (∀ z ∈ B₀, (τ ∘ ρ ∘ Prod.map φ id) (z, c) = z) ∧
        τ '' W ⊆ V ∧ Disjoint (τ '' W) B₁ := by
      have hW : IsPolyhedron W := by
        rw [← hρ.image_eq]
        exact (hJpoly.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
          hρ.isPiecewiseAffineOn hρ.bijOn.injOn
      refine ⟨((hbase.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ).trans
        (hφ.symm.restrict hW hWA), ?_, ?_, ?_⟩
      · intro z hz
        change τ (ρ (φ z, c)) = z
        rw [hzero (φ z) (mem_image_of_mem φ hz)]
        exact hφ.bijOn.invOn_invFunOn.1 (hB₀V hz)
      · rintro _ ⟨z, hz, rfl⟩
        exact hφ.symm.bijOn.mapsTo (hWA hz)
      · apply disjoint_left.mpr
        rintro z ⟨w, hw, hwz⟩ hz
        have hback : φ z = w := hwz ▸ hφ.bijOn.invOn_invFunOn.2 (hWA hw)
        exact disjoint_left.mp hdis hw ⟨z, hz, hback⟩
    obtain ⟨hψ₀, hψ₀zero, hψ₀V, hψ₀dis⟩ := hpull hρ₀ hzero₀ hW₀A hdis₀
    obtain ⟨hψ₁, hψ₁zero, hψ₁V, hψ₁dis⟩ := hpull hρ₁ hzero₁ hW₁A hdis₁
    have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
    obtain ⟨H, hH, hHbase, hHtop, hHmatch⟩ :=
      exists_lateral_annulus_homeomorph_matching_rim_collars hid (by norm_num : (0 : ℝ) < 1) hcd
        (by simpa only [image_id] using hψ₀) (by simpa only [image_id] using hψ₁)
        (by simpa only [image_id] using hψ₀zero) (by simpa only [image_id] using hψ₁zero)
        (by simpa only [image_id] using hψ₀V) (by simpa only [image_id] using hψ₁V)
        (by simpa only [image_id] using hψ₀dis) (by simpa only [image_id] using hψ₁dis)
    simp only [image_id] at hH hHbase hHtop hHmatch
    refine ⟨φ ∘ H ∘ τ, (hφ.symm.trans hH).trans hφ, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      change φ (H (τ (φ z))) = φ z
      rw [show τ (φ z) = z from hφ.bijOn.invOn_invFunOn.1 (hB₀V hz), hHbase hz]
      rfl
    · have hback : τ '' (φ '' B₁) = B₁ := by
        rw [image_image]
        exact (image_congr fun z hz => hφ.bijOn.invOn_invFunOn.1 (hB₁V hz)).trans (image_id _)
      change (φ ∘ H ∘ τ) '' (φ '' B₁) = φ '' B₁
      rw [image_comp, image_comp, hback, hHtop]
    · rintro _ ⟨z, hz, rfl⟩ t ht
      change φ (H (τ (ρ₀ (φ z, t)))) = ρ₁ (φ z, t)
      have hm := hHmatch z hz t ht
      change H (τ (ρ₀ (φ z, t))) = τ (ρ₁ (φ z, t)) at hm
      rw [hm]
      exact hφ.bijOn.invOn_invFunOn.2 (hW₁A (hρ₁.bijOn.mapsTo
        ⟨mem_image_of_mem φ hz, ht⟩))
  · have hle : d ≤ c := le_of_not_gt hcd
    have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
      simpa only [simplexBoundary_stdVertices_space] using
        (isPLSphere_simplexBoundary_std 1).isPolyhedron
    have hV : IsPolyhedron (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
      hbd.prod isHPolytope_Icc.isPolyhedron
    have hA : IsPolyhedron A := by
      rw [← hφ.image_eq]
      exact hV.image_of_isPiecewiseAffineOn hφ.isPiecewiseAffineOn hφ.bijOn.injOn
    refine ⟨id, hA.isPLHomeomorphOn_id, ?_, ?_, ?_⟩
    · intro x _
      rfl
    · rw [image_id]
    · intro z hz t ht
      have htc : t = c := le_antisymm (ht.2.trans hle) ht.1
      subst t
      rw [hzero₀ z hz]
      exact (hzero₁ z hz).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end AnnulusCollar

section AnnulusLocalConnectivity

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_open_connected_inter_of_locallyConnectedSpace {M : Type*}
    [TopologicalSpace M] {B O : Set M} [LocallyConnectedSpace B]
    (hO : IsOpen O) {x : M} (hxB : x ∈ B) (hxO : x ∈ O) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsConnected (B ∩ V) := by
  let x' : B := ⟨x, hxB⟩
  have hpre : (Subtype.val : B → M) ⁻¹' O ∈ 𝓝 x' :=
    (hO.preimage continuous_subtype_val).mem_nhds hxO
  obtain ⟨W, hWO, hW, hxW, hWconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x' _ hpre
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.mp hW
  have hxV : x ∈ V := show x' ∈ (Subtype.val : B → M) ⁻¹' V from hVW.symm ▸ hxW
  have himage : (Subtype.val : B → M) '' W = B ∩ (V ∩ O) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzV : z ∈ (Subtype.val : B → M) ⁻¹' V := hVW.symm ▸ hz
      exact ⟨z.2, hzV, hWO hz⟩
    · rintro ⟨hyB, hyV, -⟩
      exact ⟨⟨y, hyB⟩, hVW ▸ hyV, rfl⟩
  refine ⟨V ∩ O, hV.inter hO, ⟨hxV, hxO⟩, inter_subset_right, ?_⟩
  rw [← himage]
  exact hWconn.image Subtype.val continuous_subtype_val.continuousOn

end DifferentialGeometry.Topology.PiecewiseLinear

end AnnulusLocalConnectivity

section AnnulusTripleExterior

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_exterior_pair_of_annuli (h267 : UnboundedComplementFrontierOfThreeSurfaces) (M : Fin 3 → Set E3)
    {J₀ J₁ : Set E3} (hM : ∀ i, IsPLAnnulusWithEnds (M i) J₀ J₁)
    (hmeet : ∀ i j, i ≠ j → M i ∩ M j = J₀ ∪ J₁) :
    ∃ x, x ∉ ⋃ i, M i ∧ ¬ Bornology.IsBounded (connectedComponentIn (⋃ i, M i)ᶜ x) ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        frontier (connectedComponentIn (⋃ i, M i)ᶜ x) = M i ∪ M j ∧
        ∀ y ∈ M k \ (J₀ ∪ J₁),
          Bornology.IsBounded (connectedComponentIn (M i ∪ M j)ᶜ y) := by
  choose K hKfin hK hKconn hspace hboundary using fun i => (hM i).exists_complex
  have hcompact : IsCompact (⋃ i, M i) := isCompact_iUnion fun i => by
    let _ : Finite (K i).faces := (hKfin i).to_subtype
    exact (hspace i) ▸ (isPolyhedron_space (K i)).isCompact
  obtain ⟨x, hx, hunbounded⟩ :=
    DifferentialGeometry.Topology.IsCompact.exists_not_isBounded_connectedComponentIn_compl
      hcompact (by rw [← Module.finrank_eq_rank']; simp)
  have hboundaryNe : (boundaryComplex 2 (K 0)).space.Nonempty := by
    rw [hboundary]
    obtain ⟨Q, ρ, hQ, -, h₀, -⟩ := hM 0
    rw [h₀]
    exact ((hQ.nonempty.prod (singleton_nonempty (0 : ℝ))).image ρ).mono subset_union_left
  have hdis (i j : Fin 3) (hij : i ≠ j) :
      Disjoint ((K i).space \ (boundaryComplex 2 (K i)).space)
        ((K j).space \ (boundaryComplex 2 (K j)).space) := by
    rw [hspace, hspace, hboundary, hboundary]
    exact disjoint_left.mpr fun _ hi hj => hi.2 ((hmeet i j hij).subset ⟨hi.1, hj.1⟩)
  have hunion : (⋃ i, (K i).space) = ⋃ i, M i := iUnion_congr hspace
  obtain ⟨i, j, k, hij, hik, hjk, hfront, hbounded⟩ :=
    h267 K hKfin hK hKconn (fun i j => (hboundary i).trans (hboundary j).symm)
      hboundaryNe hdis x (hunion ▸ hx) (hunion ▸ hunbounded)
  refine ⟨x, hx, hunbounded, i, j, k, hij, hik, hjk, ?_, ?_⟩
  · simpa only [hunion, hspace] using hfront
  · simpa only [hspace, hboundary] using hbounded

theorem IsPLAnnulusWithEnds.exists_exterior_complementary_annulus
    {C B₀ B₁ J₀ J₁ : Set E3} (hC : IsPLAnnulusWithEnds C J₀ J₁)
    (h267 : UnboundedComplementFrontierOfThreeSurfaces) (hB₀ : IsPLAnnulusWithEnds B₀ J₀ J₁)
    (hB₁ : IsPLAnnulusWithEnds B₁ J₀ J₁)
    (hC₀ : C ∩ B₀ = J₀ ∪ J₁) (hC₁ : C ∩ B₁ = J₀ ∪ J₁)
    (h₀₁ : B₀ ∩ B₁ = J₀ ∪ J₁) :
    let M : Fin 3 → Set E3 := ![C, B₀, B₁]
    ∃ (B : Set E3) (x : E3) (i j k : Fin 3),
      (B = B₀ ∨ B = B₁) ∧ (B = M i ∨ B = M j) ∧
      x ∉ ⋃ l, M l ∧ ¬ Bornology.IsBounded (connectedComponentIn (⋃ l, M l)ᶜ x) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      frontier (connectedComponentIn (⋃ l, M l)ᶜ x) = M i ∪ M j ∧
      ∀ y ∈ M k \ (J₀ ∪ J₁),
        Bornology.IsBounded (connectedComponentIn (M i ∪ M j)ᶜ y) := by
  dsimp only
  let M : Fin 3 → Set E3 := ![C, B₀, B₁]
  have hM (i : Fin 3) : IsPLAnnulusWithEnds (M i) J₀ J₁ := by
    fin_cases i
    · exact hC
    · exact hB₀
    · exact hB₁
  have hmeet (i j : Fin 3) (hij : i ≠ j) : M i ∩ M j = J₀ ∪ J₁ := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hC₀
      | exact hC₁
      | exact h₀₁
      | exact (inter_comm _ _).trans hC₀
      | exact (inter_comm _ _).trans hC₁
      | exact (inter_comm _ _).trans h₀₁
  obtain ⟨x, hx, hunbounded, i, j, k, hij, hik, hjk, hfront, hbounded⟩ :=
    exists_exterior_pair_of_annuli h267 M hM hmeet
  have hchoice : ∃ B : Set E3, (B = B₀ ∨ B = B₁) ∧ (B = M i ∨ B = M j) := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
      refine ⟨M j, ?_, Or.inr rfl⟩
      fin_cases j <;> simp_all [M]
    · refine ⟨M i, ?_, Or.inl rfl⟩
      fin_cases i <;> simp_all [M]
  obtain ⟨B, hB, hBfront⟩ := hchoice
  exact ⟨B, x, i, j, k, hB, hBfront, hx, hunbounded, hij, hik, hjk, hfront, hbounded⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end AnnulusTripleExterior
