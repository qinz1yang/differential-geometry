/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
import DifferentialGeometry.Topology.PiecewiseLinear.Pasting
import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryOfBall
import DifferentialGeometry.Analysis.Calculus.Interpolation.LipschitzSelection
import Mathlib.Topology.Algebra.AffineSubspace
import Mathlib.Topology.MetricSpace.Contracting

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPiecewiseAffineWithinAt.affine_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {s : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f s x) (A : F →ᵃ[ℝ] G) :
    IsPiecewiseAffineWithinAt (A ∘ f) s x := by
  obtain ⟨ι, hι, C, B, hC, hCx⟩ := hf
  refine ⟨ι, hι, C, fun i => A.comp (B i), fun i => ⟨(hC i).1, (hC i).2.1, ?_⟩, hCx⟩
  intro y hy
  change A (f y) = A (B i y)
  rw [(hC i).2.2 hy]

theorem IsPiecewiseAffineOn.affine_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (A : F →ᵃ[ℝ] G) : IsPiecewiseAffineOn (A ∘ f) s :=
  fun x hx => (hf x hx).affine_comp A

theorem IsPiecewiseAffineWithinAt.prod_mk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : E → G} {s : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f s x) (hg : IsPiecewiseAffineWithinAt g s x) :
    IsPiecewiseAffineWithinAt (fun y => (f y, g y)) s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, B, hD, hDx⟩ := hg
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ D p.2, fun p => (A p.1).prod (B p.2),
    fun p => ⟨(hC p.1).1.inter (hD p.2).1, inter_subset_left.trans (hC p.1).2.1, ?_⟩, ?_⟩
  · intro y hy
    exact Prod.ext ((hC p.1).2.2 hy.1) ((hD p.2).2.2 hy.2)
  · have heq : (⋃ p : ι × κ, C p.1 ∩ D p.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
      ext y
      simp
    rw [heq]
    exact Filter.inter_mem hCx hDx

theorem IsPiecewiseAffineOn.prod_mk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : E → G} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x => (f x, g x)) s :=
  fun x hx => (hf x hx).prod_mk (hg x hx)

theorem IsPiecewiseAffineOn.add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x => f x + g x) s :=
  (hf.prod_mk hg).affine_comp ((LinearMap.fst ℝ F F + LinearMap.snd ℝ F F).toAffineMap)

theorem IsHPolytope.inter_affine_le [FiniteDimensional ℝ E] {C : Set E} (hC : IsHPolytope C)
    (A : E →ᵃ[ℝ] ℝ) (r : ℝ) : IsHPolytope (C ∩ {x | A x ≤ r}) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  have := hι
  refine ⟨hCc.inter_right (isClosed_le A.continuous_of_finiteDimensional continuous_const),
    Unit ⊕ ι, inferInstance, Sum.elim (fun _ => A.linear) l,
    Sum.elim (fun _ => r - A 0) c, ?_⟩
  ext x
  have hAx : A x = A.linear x + A 0 := by simpa using A.map_vadd 0 x
  simp only [mem_inter_iff, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_const]
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨by rw [hAx] at h₁; linarith, h₀⟩
  · rintro ⟨h₁, h₀⟩
    exact ⟨h₀, by rw [hAx]; linarith⟩

theorem isPiecewiseAffineOn_max :
    IsPiecewiseAffineOn (fun p : ℝ × ℝ => max p.1 p.2) univ := by
  intro p _
  obtain ⟨Q, hQ, _, hQp⟩ := exists_isHPolytope_subset_mem_nhds (x := p) (U := univ) Filter.univ_mem
  let A : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap
  refine ⟨Bool, inferInstance,
    (fun b => if b then Q ∩ {z | (-A) z ≤ 0} else Q ∩ {z | A z ≤ 0}),
    (fun b => if b then (LinearMap.fst ℝ ℝ ℝ).toAffineMap else (LinearMap.snd ℝ ℝ ℝ).toAffineMap),
    ?_, ?_⟩
  · intro b
    cases b with
    | false =>
      refine ⟨hQ.inter_affine_le A 0, subset_univ _, ?_⟩
      rintro z ⟨_, hz⟩
      change z.1 - z.2 ≤ 0 at hz
      exact max_eq_right (by linarith)
    | true =>
      refine ⟨hQ.inter_affine_le (-A) 0, subset_univ _, ?_⟩
      rintro z ⟨_, hz⟩
      change -(z.1 - z.2) ≤ 0 at hz
      exact max_eq_left (by linarith)
  · apply mem_nhdsWithin_of_mem_nhds
    apply Filter.mem_of_superset hQp
    intro z hz
    rcases le_total z.1 z.2 with h | h
    · exact mem_iUnion.mpr ⟨false, hz, show A z ≤ 0 by change z.1 - z.2 ≤ 0; linarith⟩
    · exact mem_iUnion.mpr ⟨true, hz, show (-A) z ≤ 0 by change -(z.1 - z.2) ≤ 0; linarith⟩

theorem IsPiecewiseAffineOn.max [FiniteDimensional ℝ E] {f g : E → ℝ} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x => max (f x) (g x)) s := by
  have h := isPiecewiseAffineOn_max.comp (hf.prod_mk hg)
  rw [preimage_univ, inter_univ] at h
  exact h.congr fun _ _ => rfl

theorem IsPiecewiseAffineOn.min [FiniteDimensional ℝ E] {f g : E → ℝ} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x => min (f x) (g x)) s := by
  have h := ((hf.affine_comp (-AffineMap.id ℝ ℝ)).max (hg.affine_comp (-AffineMap.id ℝ
    ℝ))).affine_comp
    (-AffineMap.id ℝ ℝ)
  change IsPiecewiseAffineOn (fun x => -Max.max (-f x) (-g x)) s at h
  refine h.congr fun x _ => ?_
  change Min.min (f x) (g x) = -Max.max (-f x) (-g x)
  rcases le_total (f x) (g x) with hle | hle
  · rw [min_eq_left hle, max_eq_left (neg_le_neg hle), neg_neg]
  · rw [min_eq_right hle, max_eq_right (neg_le_neg hle), neg_neg]

theorem IsPiecewiseAffineOn.abs [FiniteDimensional ℝ E] {f : E → ℝ} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) : IsPiecewiseAffineOn (fun x => |f x|) s := by
  have h := hf.max (hf.affine_comp (-AffineMap.id ℝ ℝ))
  change IsPiecewiseAffineOn (fun x => Max.max (f x) (-f x)) s at h
  refine h.congr fun x _ => ?_
  change |f x| = Max.max (f x) (-f x)
  rcases le_total 0 (f x) with hle | hle
  · rw [abs_of_nonneg hle, max_eq_left (by linarith)]
  · rw [abs_of_nonpos hle, max_eq_right (by linarith)]

theorem isPiecewiseAffineOn_norm_pi {ι : Type*} [Fintype ι] :
    IsPiecewiseAffineOn (fun p : ι → ℝ => ‖p‖) univ := by
  classical
  have hs : ∀ s : Finset ι,
      IsPiecewiseAffineOn (fun p : ι → ℝ => (((s.sup fun i => (‖p i‖₊ : NNReal)) : NNReal) : ℝ))
        univ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ι → ℝ) (0 : ℝ)) isOpen_univ
    | @insert i s hi ih =>
      have hcoord : IsPiecewiseAffineOn (fun p : ι → ℝ => p i) univ :=
        isPiecewiseAffineOn_of_affine
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).toLinearMap.toAffineMap
            isOpen_univ
      have h := hcoord.abs.max ih
      refine h.congr fun p _ => ?_
      simp only [Finset.sup_insert, NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
  exact (hs Finset.univ).congr fun p _ => Pi.norm_def p

theorem exists_piecewiseAffine_lipschitz_cutoff_at [FiniteDimensional ℝ E] {p : E} {U : Set E}
    (hU : U ∈ 𝓝 p) :
    ∃ (φ : E → ℝ) (k : NNReal), IsPiecewiseAffineOn φ univ ∧ LipschitzWith k φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ φ ⁻¹' {1} ∈ 𝓝 p ∧ EqOn φ (fun _ => 0) Uᶜ := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let L := (Module.finBasis ℝ E).equivFunL
  let S : ℝ := ‖L.symm.toContinuousLinearMap‖ + 1
  have hS : 0 < S := by dsimp [S]; positivity
  let r : ℝ := ε / (3 * S)
  have hr : 0 < r := div_pos hε (by positivity)
  let ψ : E → ℝ := fun x => ‖L (x - p)‖
  have hψpl : IsPiecewiseAffineOn ψ univ := by
    have hB : IsPiecewiseAffineOn (fun x => L (x - p)) univ :=
      isPiecewiseAffineOn_of_affine
        (L.toLinearMap.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E p)) isOpen_univ
    have h := isPiecewiseAffineOn_norm_pi.comp hB
    rw [preimage_univ, inter_univ] at h
    exact h.congr fun _ _ => rfl
  have hψlip : LipschitzWith ‖L.toContinuousLinearMap‖₊ ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have heq : L (x - p) - L (y - p) = L (x - y) := by
      rw [← map_sub]
      congr 1
      abel
    calc dist (ψ x) (ψ y) ≤ ‖L (x - p) - L (y - p)‖ := dist_norm_norm_le _ _
      _ = ‖L (x - y)‖ := by rw [heq]
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖x - y‖ := L.toContinuousLinearMap.le_opNorm _
      _ = _ := by rw [dist_eq_norm]; rfl
  have hbound : ∀ x, ‖x - p‖ ≤ S * ψ x := by
    intro x
    have h := L.symm.toContinuousLinearMap.le_opNorm (L (x - p))
    change ‖L.symm (L (x - p))‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ψ x at h
    rw [L.symm_apply_apply] at h
    have hψpos : 0 ≤ ψ x := norm_nonneg _
    dsimp [S]
    nlinarith
  let g : E → ℝ := fun x => 2 - ψ x / r
  have hgpl : IsPiecewiseAffineOn g univ := by
    have h := hψpl.affine_comp (AffineMap.const ℝ ℝ 2 - r⁻¹ • AffineMap.id ℝ ℝ)
    refine h.congr fun x _ => ?_
    change 2 - ψ x / r = 2 - r⁻¹ * ψ x
    ring
  let k : NNReal := ⟨‖L.toContinuousLinearMap‖ / r, by positivity⟩
  have hglip : LipschitzWith k g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hψlip.dist_le_mul x y
    simp only [dist_eq_norm, Real.norm_eq_abs, coe_nnnorm] at h
    change |(2 - ψ x / r) - (2 - ψ y / r)| ≤ (‖L.toContinuousLinearMap‖ / r) * dist x y
    calc
      |(2 - ψ x / r) - (2 - ψ y / r)| = |ψ x - ψ y| / r := by
        rw [show (2 - ψ x / r) - (2 - ψ y / r) = -(ψ x - ψ y) / r by ring,
          abs_div, abs_neg, abs_of_pos hr]
      _ ≤ (‖L.toContinuousLinearMap‖ * ‖x - y‖) / r := div_le_div_of_nonneg_right h hr.le
      _ = (‖L.toContinuousLinearMap‖ / r) * dist x y := by rw [dist_eq_norm]; ring
  let φ : E → ℝ := fun x => min 1 (max 0 (g x))
  have hφpl : IsPiecewiseAffineOn φ univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (1 : ℝ)) isOpen_univ).min
      ((isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (0 : ℝ)) isOpen_univ).max hgpl)
  have hφlip : LipschitzWith (max 0 (max 0 k)) φ :=
    (LipschitzWith.const 1).min ((LipschitzWith.const 0).max hglip)
  refine ⟨φ, max 0 (max 0 k), hφpl, hφlip, fun x => ⟨?_, min_le_left _ _⟩, ?_, ?_⟩
  · exact le_min (by norm_num) (le_max_left _ _)
  · have hneigh : {x | ψ x < r} ∈ 𝓝 p :=
      (isOpen_lt hψlip.continuous continuous_const).mem_nhds
        (by change ‖L (p - p)‖ < r; simpa using hr)
    apply Filter.mem_of_superset hneigh
    intro x hx
    change min 1 (max 0 (2 - ψ x / r)) = 1
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    have hdiv : ψ x / r < 1 := (div_lt_one hr).mpr hx
    linarith
  · intro x hx
    have hlarge : 2 * r ≤ ψ x := by
      by_contra h
      have hψlt : ψ x < 2 * r := lt_of_not_ge h
      apply hx
      apply hball
      change dist x p < ε
      rw [dist_eq_norm]
      calc ‖x - p‖ ≤ S * ψ x := hbound x
        _ < S * (2 * r) := mul_lt_mul_of_pos_left hψlt hS
        _ < ε := by dsimp [r]; field_simp; nlinarith
    change min 1 (max 0 (2 - ψ x / r)) = 0
    have hg : 2 - ψ x / r ≤ 0 := by
      have hdiv : 2 ≤ ψ x / r := (le_div_iff₀ hr).mpr hlarge
      linarith
    rw [max_eq_left hg, min_eq_right (by norm_num)]

theorem exists_piecewiseAffine_lipschitz_cutoff [FiniteDimensional ℝ E] {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (φ : E → ℝ) (k : NNReal), IsPiecewiseAffineOn φ univ ∧ LipschitzWith k φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ EqOn φ (fun _ => 1) C ∧ EqOn φ (fun _ => 0) Uᶜ := by
  classical
  choose f k hf hk hb hn hz using fun p : C =>
    exists_piecewiseAffine_lipschitz_cutoff_at (hU.mem_nhds (hCU p.property))
  have hcover : C ⊆ ⋃ p : C, interior (f p ⁻¹' {1}) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hn ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : C => interior (f p ⁻¹' {1}))
    (fun _ => isOpen_interior) hcover
  have hfinite : ∀ s : Finset C, ∃ (g : E → ℝ) (kg : NNReal),
      IsPiecewiseAffineOn g univ ∧ LipschitzWith kg g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        EqOn g (fun _ => 0) Uᶜ ∧ ∀ i ∈ s, ∀ x, f i x ≤ g x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, 0,
        isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (0 : ℝ)) isOpen_univ,
        LipschitzWith.const 0, fun _ => ⟨le_refl _, by norm_num⟩, fun _ _ => rfl, ?_⟩
      simp
    | @insert i s hi ih =>
      obtain ⟨g, kg, hgpl, hglip, hgb, hgz, hgdom⟩ := ih
      refine ⟨fun x => max (f i x) (g x), max (k i) kg, (hf i).max hgpl, (hk i).max hglip,
        fun x => ⟨le_trans (hb i x).1 (le_max_left _ _), max_le (hb i x).2 (hgb x).2⟩, ?_, ?_⟩
      · intro x hx
        change max (f i x) (g x) = 0
        rw [hz i hx, hgz hx, max_self]
      · intro j hj x
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_max_left _ _
        · exact le_trans (hgdom j hj x) (le_max_right _ _)
  obtain ⟨g, kg, hgpl, hglip, hgb, hgz, hgdom⟩ := hfinite t
  refine ⟨g, kg, hgpl, hglip, hgb, ?_, hgz⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hit, hix⟩ := mem_iUnion.mp hi
  have hfx : x ∈ f i ⁻¹' {1} := interior_subset hix
  change f i x = 1 at hfx
  apply le_antisymm (hgb x).2
  rw [← hfx]
  exact hgdom i hit x

theorem isPLHomeomorphOn_id_add_of_lipschitz [FiniteDimensional ℝ E] {f : E → E} {k : NNReal}
    (hf : IsPiecewiseAffineOn f univ) (hlip : LipschitzWith k f) (hk : k < 1) :
    IsPLHomeomorphOn (fun x => x + f x) univ univ := by
  have hcon : ∀ y : E, ContractingWith k (fun x => y - f x) := by
    intro y
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    have heq : (y - f x) - (y - f z) = -(f x - f z) := by abel
    rw [dist_eq_norm, heq, norm_neg]
    simpa only [dist_eq_norm] using hlip.dist_le_mul x z
  have hbij : Function.Bijective (fun x => x + f x) := by
    constructor
    · intro x y hxy
      change x + f x = y + f y at hxy
      apply (hcon (x + f x)).fixedPoint_unique'
      · change x + f x - f x = x
        abel
      · change x + f x - f y = y
        rw [hxy]
        abel
    · intro y
      let x := ContractingWith.fixedPoint (fun z => y - f z) (hcon y)
      refine ⟨x, ?_⟩
      exact eq_sub_iff_add_eq.mp (hcon y).fixedPoint_isFixedPt.symm
  let g := Equiv.ofBijective (fun x => x + f x) hbij
  have hkpos : (0 : ℝ) < 1 - k := sub_pos.mpr hk
  have hginv : LipschitzWith (⟨1 / (1 - k), by positivity⟩ : NNReal) g.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hy : g.symm y + f (g.symm y) = y := g.apply_symm_apply y
    have hz : g.symm z + f (g.symm z) = z := g.apply_symm_apply z
    have heq : g.symm y - g.symm z = (y - z) - (f (g.symm y) - f (g.symm z)) := by
      calc g.symm y - g.symm z =
          ((g.symm y + f (g.symm y)) - (g.symm z + f (g.symm z))) -
            (f (g.symm y) - f (g.symm z)) := by abel
        _ = (y - z) - (f (g.symm y) - f (g.symm z)) := by rw [hy, hz]
    have htriangle := norm_sub_le (y - z) (f (g.symm y) - f (g.symm z))
    rw [← heq] at htriangle
    have hfbound := hlip.dist_le_mul (g.symm y) (g.symm z)
    simp only [dist_eq_norm] at hfbound ⊢
    change ‖g.symm y - g.symm z‖ ≤ 1 / (1 - (k : ℝ)) * ‖y - z‖
    calc ‖g.symm y - g.symm z‖ ≤ ‖y - z‖ / (1 - k) := (le_div_iff₀ hkpos).mpr (by nlinarith)
      _ = 1 / (1 - (k : ℝ)) * ‖y - z‖ := by ring
  let e : E ≃ₜ E :=
    { toEquiv := g
      continuous_toFun := continuous_id.add hlip.continuous
      continuous_invFun := hginv.continuous }
  have hpl : IsPiecewiseAffineOn (fun x => x + f x) univ :=
    (isPiecewiseAffineOn_id isOpen_univ).add hf
  have hplinv : IsPiecewiseAffineOn e.symm univ :=
    IsPiecewiseAffineOn.symm (e := e.toOpenPartialHomeomorph) hpl
  have hbijSet : BijOn (fun x => x + f x) univ univ := by
    refine ⟨mapsTo_univ _ _, fun x _ y _ hxy => hbij.1 hxy, fun y _ => ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 y
    exact ⟨x, mem_univ _, hx⟩
  refine ⟨hbijSet, hpl, hplinv.congr fun y hy => ?_⟩
  apply hbij.1
  exact (hbijSet.invOn_invFunOn.2 hy).trans (g.apply_symm_apply y).symm

theorem interior_eq_empty_of_affineSubspace_ne_top (s : AffineSubspace ℝ E) (hs : s ≠ ⊤) :
    interior (s : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxs : x ∈ s := interior_subset hx
  have hcont : ContinuousAt (fun v : E => v + x) (0 : E) := by fun_prop
  have hpre : (fun v : E => v + x) ⁻¹' (s : Set E) ∈ 𝓝 (0 : E) :=
    hcont.preimage_mem_nhds
      (by simpa only [zero_add] using mem_interior_iff_mem_nhds.mp hx)
  have hdir : (s.direction : Set E) ∈ 𝓝 (0 : E) := by
    apply Filter.mem_of_superset hpre
    intro v hv
    change v ∈ s.direction
    have hmem := AffineSubspace.vsub_mem_direction hv hxs
    simpa only [vsub_eq_sub, add_sub_cancel_right] using hmem
  exact hs ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxs⟩).mp
    (s.direction.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.mpr hdir⟩))

theorem exists_mem_ball_notMem_affineSubspaces [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (s : ι → AffineSubspace ℝ E) (hs : ∀ i, s i ≠ ⊤) {x : E} {ε : ℝ} (hε : 0 < ε) :
    ∃ y : E, dist y x < ε ∧ ∀ i, y ∉ s i := by
  classical
  have hclosed : ∀ i, IsClosed (s i : Set E) := fun i =>
    ((s i).isClosed_direction_iff).mp ((s i).direction.closed_of_finiteDimensional)
  have hint : interior (⋃ i, (s i : Set E)) = ∅ :=
    interior_iUnion_eq_empty_of_finite hclosed fun i =>
      interior_eq_empty_of_affineSubspace_ne_top (s i) (hs i)
  by_contra h
  have hsub : ball x ε ⊆ ⋃ i, (s i : Set E) := by
    intro y hy
    by_contra hyS
    apply h
    exact ⟨y, hy, fun i hi => hyS (mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hx : x ∈ interior (⋃ i, (s i : Set E)) :=
    interior_maximal hsub isOpen_ball (mem_ball_self hε)
  rw [hint] at hx
  exact hx

theorem isPLHomeomorphOn_add_const [FiniteDimensional ℝ E] (a : E) :
    IsPLHomeomorphOn (fun x => x + a) univ univ := by
  have hbij : BijOn (fun x : E => x + a) univ univ :=
    ⟨mapsTo_univ _ _, fun _ _ _ _ h => add_right_cancel h,
      fun y _ => ⟨y - a, mem_univ _, sub_add_cancel _ _⟩⟩
  refine ⟨hbij, ?_, ?_⟩
  · exact isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E + AffineMap.const ℝ E a) isOpen_univ
  · have hpl : IsPiecewiseAffineOn (fun y : E => y - a) univ :=
      isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E - AffineMap.const ℝ E a) isOpen_univ
    refine hpl.congr fun y hy => ?_
    exact eq_sub_iff_add_eq.mpr (hbij.invOn_invFunOn.2 hy)

open Classical in
theorem exists_small_translation_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ < ε ∧ IsPLHomeomorphOn (fun x => x + a) univ univ ∧
      ∀ s ∈ K.faces, ∀ t ∈ L.faces,
        ((fun x => x + a) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
          vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
  let I := {p : K.faces × L.faces //
    vectorSpan ℝ (p.1.val : Set E) ⊔ vectorSpan ℝ (p.2.val : Set E) ≠ ⊤}
  let B : I → AffineSubspace ℝ E := fun p =>
    AffineSubspace.mk' (p.val.2.val.centroid ℝ id - p.val.1.val.centroid ℝ id)
      (vectorSpan ℝ (p.val.1.val : Set E) ⊔ vectorSpan ℝ (p.val.2.val : Set E))
  have hB : ∀ p, B p ≠ ⊤ := by
    intro p h
    apply p.property
    have hdir := congrArg AffineSubspace.direction h
    simpa only [B, AffineSubspace.direction_mk', AffineSubspace.direction_top] using hdir
  obtain ⟨a, ha, havoid⟩ := exists_mem_ball_notMem_affineSubspaces B hB (x := 0) hε
  refine ⟨a, by simpa only [dist_zero_right] using ha, isPLHomeomorphOn_add_const a, ?_⟩
  intro s hs t ht hinter
  by_contra hdir
  let p : I := ⟨(⟨s, hs⟩, ⟨t, ht⟩), hdir⟩
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hinter
  have hsC : s.centroid ℝ id ∈ affineSpan ℝ (s : Set E) :=
    convexHull_subset_affineSpan _ (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))
  have htC : t.centroid ℝ id ∈ affineSpan ℝ (t : Set E) :=
    convexHull_subset_affineSpan _ (t.centroid_mem_convexHull (L.nonempty_of_mem_faces ht))
  have hxdir : x - s.centroid ℝ id ∈ vectorSpan ℝ (s : Set E) := by
    simpa only [vsub_eq_sub, direction_affineSpan] using
      AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hx) hsC
  have hydir : x + a - t.centroid ℝ id ∈ vectorSpan ℝ (t : Set E) := by
    simpa only [vsub_eq_sub, direction_affineSpan] using
      AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy) htC
  apply havoid p
  change a ∈ AffineSubspace.mk' (t.centroid ℝ id - s.centroid ℝ id)
    (vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E))
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  have heq : a - (t.centroid ℝ id - s.centroid ℝ id) =
      (x + a - t.centroid ℝ id) - (x - s.centroid ℝ id) := by abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right hydir) (Submodule.mem_sup_left hxdir)

open Classical in
theorem exists_small_homeomorph_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : E) (h : E → E), ‖a‖ < ε ∧ IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ EqOn h (fun x => x + a) K.space ∧
      ∀ s ∈ K.faces, ∀ t ∈ L.faces,
        (h '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
          vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
  obtain ⟨φ, k, hφpl, hφlip, hφb, hφK, hφU⟩ :=
    exists_piecewiseAffine_lipschitz_cutoff (isPolyhedron_space K).isCompact hU hKU
  obtain ⟨δ, hδ, hkδ⟩ := exists_pos_mul_lt (a := (1 : ℝ)) zero_lt_one (k : ℝ)
  obtain ⟨a, ha, _, htrans⟩ := exists_small_translation_transverse_faces K L (lt_min hε hδ)
  have haε : ‖a‖ < ε := lt_of_lt_of_le ha (min_le_left _ _)
  have haδ : ‖a‖ < δ := lt_of_lt_of_le ha (min_le_right _ _)
  let f : E → E := fun x => φ x • a
  have hfpl : IsPiecewiseAffineOn f univ :=
    hφpl.affine_comp (LinearMap.toSpanSingleton ℝ E a).toAffineMap
  have hflip : LipschitzWith (k * ‖a‖₊) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    change ‖φ x • a - φ y • a‖ ≤ (↑(k * ‖a‖₊) : ℝ) * dist x y
    rw [← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm]
    have h := hφlip.dist_le_mul x y
    rw [dist_eq_norm] at h
    calc ‖φ x - φ y‖ * ‖a‖ ≤ ((k : ℝ) * dist x y) * ‖a‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = (k : ℝ) * ‖a‖ * dist x y := by ring
  have hsmall : k * ‖a‖₊ < 1 := by
    change (k : ℝ) * ‖a‖ < 1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left haδ.le k.coe_nonneg) hkδ
  let h : E → E := fun x => x + f x
  have heq : EqOn h (fun x => x + a) K.space := by
    intro x hx
    change x + φ x • a = x + a
    rw [hφK hx, one_smul]
  refine ⟨a, h, haε, isPLHomeomorphOn_id_add_of_lipschitz hfpl hflip hsmall, ?_, ?_, heq, ?_⟩
  · intro x
    change dist (x + φ x • a) x < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφb x).1]
    exact lt_of_le_of_lt (by nlinarith [(hφb x).2, norm_nonneg a]) haε
  · intro x hx
    change x + φ x • a = x
    rw [hφU hx, zero_smul, add_zero]
  · intro s hs t ht hinter
    apply htrans s hs t ht
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hinter
    refine ⟨h x, ⟨x, hx, (heq (K.convexHull_subset_space hs hx)).symm⟩, hy⟩

open Classical in
theorem card_add_finrank_sup_le_of_subset_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) {s t u : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ L.faces) (hu : AffineIndependent ℝ ((↑) : u → E)) (hune : u.Nonempty)
    (a : E) (hsub : (u : Set E) ⊆ (fun x => x + a) '' convexHull ℝ (s : Set E) ∩
      convexHull ℝ (t : Set E)) :
    u.card + Module.finrank ℝ (vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) : Submodule ℝ E)
      + 1 ≤
      s.card + t.card := by
  have hspan : vectorSpan ℝ (u : Set E) ≤
      vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.mp hz
    obtain ⟨⟨x', hx', hxx'⟩, hxt⟩ := hsub hx
    obtain ⟨⟨y', hy', hyy'⟩, hyt⟩ := hsub hy
    constructor
    · have hmem := AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hx') (convexHull_subset_affineSpan _ hy')
      rw [direction_affineSpan] at hmem
      change x - y ∈ vectorSpan ℝ (s : Set E)
      rw [← hxx', ← hyy']
      simpa only [vsub_eq_sub, add_sub_add_right_eq_sub] using hmem
    · change x -ᵥ y ∈ vectorSpan ℝ (t : Set E)
      simpa only [direction_affineSpan] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hxt) (convexHull_subset_affineSpan _ hyt)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  have hmono := Submodule.finrank_mono hspan
  obtain ⟨sv, hsv⟩ := K.nonempty_of_mem_faces hs
  obtain ⟨tv, htv⟩ := L.nonempty_of_mem_faces ht
  obtain ⟨uv, huv⟩ := hune
  have : Nonempty s := ⟨⟨sv, hsv⟩⟩
  have : Nonempty t := ⟨⟨tv, htv⟩⟩
  have : Nonempty u := ⟨⟨uv, huv⟩⟩
  have hrange : ∀ v : Finset E, Set.range ((↑) : v → E) = (v : Set E) := by
    intro v
    ext x
    simp
  have hscard : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    have h := (K.indep hs).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) + 1 = Fintype.card s at h
    rw [hrange s] at h
    simpa only [Fintype.card_coe] using h
  have htcard : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) + 1 = t.card := by
    have h := (L.indep ht).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 = Fintype.card t at h
    rw [hrange t] at h
    simpa only [Fintype.card_coe] using h
  have hucard : Module.finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 = u.card := by
    have h := hu.finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : u → E))) + 1 = Fintype.card u at h
    rw [hrange u] at h
    simpa only [Fintype.card_coe] using h
  omega

open Classical in
theorem card_add_finrank_le_of_subset_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) {s t u : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ L.faces) (hu : AffineIndependent ℝ ((↑) : u → E)) (hune : u.Nonempty)
    (a : E) (hsub : (u : Set E) ⊆ (fun x => x + a) '' convexHull ℝ (s : Set E) ∩
      convexHull ℝ (t : Set E))
    (htrans : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    u.card + Module.finrank ℝ E + 1 ≤ s.card + t.card := by
  have h := card_add_finrank_sup_le_of_subset_faces K L hs ht hu hune a hsub
  rwa [htrans, finrank_top] at h

open Classical in
theorem exists_triangulation_inter_add_const [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] (a : E) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = (fun x => x + a) '' K.space ∩ L.space ∧
      ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
        convexHull ℝ (u : Set E) ⊆
          (fun x => x + a) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  let C : K.faces × L.faces → Set E := fun p =>
    (fun x => x + a) '' convexHull ℝ (p.1.val : Set E) ∩ convexHull ℝ (p.2.val : Set E)
  have hC : ∀ p, IsHPolytope (C p) := by
    intro p
    have h := (isHPolytope_convexHull_of_affineIndependent p.1.val (K.indep
      p.1.property)).image_affineEquiv
      (AffineEquiv.constVAdd ℝ E a)
    have heq : (⇑(AffineEquiv.constVAdd ℝ E a) : E → E) = fun x => x + a := by
      funext x
      change a + x = x + a
      exact add_comm _ _
    rw [heq] at h
    exact h.inter (isHPolytope_convexHull_of_affineIndependent p.2.val (L.indep p.2.property))
  obtain ⟨G, hfin, hspace, hcover⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  have hspace' : G.space = (fun x => x + a) '' K.space ∩ L.space := by
    rw [hspace]
    ext x
    constructor
    · intro hx
      obtain ⟨p, ⟨y, hy, rfl⟩, hyt⟩ := mem_iUnion.mp hx
      exact ⟨⟨y, K.convexHull_subset_space p.1.property hy, rfl⟩,
        L.convexHull_subset_space p.2.property hyt⟩
    · rintro ⟨⟨y, hy, rfl⟩, hxL⟩
      obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp hy
      obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
      exact mem_iUnion.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), ⟨y, hys, rfl⟩, hxt⟩
  refine ⟨G, hfin, hspace', fun u hu => ?_⟩
  have huc : u.centroid ℝ id ∈ openSimplex u := centroid_mem_openSimplex (G.nonempty_of_mem_faces
    hu)
  have hucG : u.centroid ℝ id ∈ G.space :=
    G.convexHull_subset_space hu (openSimplex_subset_convexHull u huc)
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hspace ▸ hucG)
  rw [hcover p] at hp
  obtain ⟨v, ⟨hv, hvC⟩, hcv⟩ := mem_iUnion₂.mp hp
  have huv : u ⊆ v := face_subset_of_mem_openSimplex_of_mem_convexHull G hu hv huc hcv
  have huC : convexHull ℝ (u : Set E) ⊆ C p :=
    (convexHull_mono (Finset.coe_subset.mpr huv)).trans hvC
  exact ⟨p.1.val, p.1.property, p.2.val, p.2.property, huC⟩

open Classical in
theorem exists_triangulation_inter [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧ G.space = K.space ∩ L.space ∧
      ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
        convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  simpa only [add_zero, Set.image_id'] using exists_triangulation_inter_add_const K L (0 : E)

open Classical in
theorem exists_triangulation_inter_of_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] (a : E)
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      ((fun x => x + a) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = (fun x => x + a) '' K.space ∩ L.space ∧
      ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
        convexHull ℝ (u : Set E) ⊆
          (fun x => x + a) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ∧
        u.card + Module.finrank ℝ E + 1 ≤ s.card + t.card := by
  obtain ⟨G, hfin, hspace, hcarrier⟩ := exists_triangulation_inter_add_const K L a
  refine ⟨G, hfin, hspace, fun u hu => ?_⟩
  obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
  obtain ⟨x, hx⟩ := G.nonempty_of_mem_faces hu
  have hinter := hsub (subset_convexHull ℝ _ hx)
  exact ⟨s, hs, t, ht, hsub, card_add_finrank_le_of_subset_transverse_faces K L hs ht
    (G.indep hu) (G.nonempty_of_mem_faces hu) a ((subset_convexHull ℝ _).trans hsub)
    (htrans s hs t ht ⟨x, hinter⟩)⟩

open Classical in
theorem exists_small_homeomorph_inter_dimension_le [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] {m n : ℕ}
    (hK : ∀ s ∈ K.faces, s.card ≤ m + 1) (hL : ∀ t ∈ L.faces, t.card ≤ n + 1)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E → E) (G : Geometry.SimplicialComplex ℝ E), IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ G.faces.Finite ∧
      G.space = h '' K.space ∩ L.space ∧
      ∀ u ∈ G.faces, u.card + Module.finrank ℝ E + 1 ≤ m + n + 2 := by
  obtain ⟨a, h, _, hpl, hclose, hout, heq, htrans⟩ :=
    exists_small_homeomorph_transverse_faces K L hU hKU hε
  have htrans' : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      ((fun x => x + a) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    intro s hs t ht hinter
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := hinter
    exact htrans s hs t ht ⟨x + a, ⟨x, hx, heq (K.convexHull_subset_space hs hx)⟩, hz⟩
  obtain ⟨G, hfin, hspace, hdim⟩ := exists_triangulation_inter_of_transverse_faces K L a htrans'
  have himage : h '' K.space = (fun x => x + a) '' K.space := by
    apply image_congr
    exact heq
  refine ⟨h, G, hpl, hclose, hout, hfin, ?_, fun u hu => ?_⟩
  · rw [himage]
    exact hspace
  · obtain ⟨s, hs, t, ht, _, hcard⟩ := hdim u hu
    have hsbound := hK s hs
    have htbound := hL t ht
    omega

theorem isPLBall_zero_iff [FiniteDimensional ℝ E] {P : Set E} :
    IsPLBall 0 P ↔ ∃ p, P = {p} := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (fun _ => 1), ?_⟩
    have himage : f '' Convexity.StdSimplex.coordinateSet ℝ (Fin 1) = P := hf.bijOn.image_eq
    have hsimplex : Convexity.StdSimplex.coordinateSet ℝ (Fin 1) = {fun _ => 1} := by
      ext x
      simp only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq, mem_singleton_iff,
        Fin.forall_fin_one, Fin.sum_univ_one, funext_iff]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx.symm ▸ zero_le_one, hx⟩⟩
    rw [← himage, hsimplex, image_singleton]
  · rintro ⟨p, rfl⟩
    classical
    have : Subsingleton ({p} : Finset E) :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.property).trans
        (Finset.mem_singleton.mp b.property).symm)⟩
    have h := isPLBall_convexHull_of_affineIndependent ({p} : Finset E)
      (affineIndependent_of_subsingleton ℝ _) (n := 0) (by simp)
    simpa only [Finset.coe_singleton, convexHull_singleton] using h

theorem stdSimplexBoundary_one_eq_pair :
    stdSimplexBoundary 1 = {(![1, 0] : Fin 2 → ℝ), (![0, 1] : Fin 2 → ℝ)} := by
  have hleft : (![1, 0] : Fin 2 → ℝ) ∈ stdSimplexBoundary 1 := by
    change (![1, 0] : Fin 2 → ℝ) ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 2) ∧ ∃ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 0
    refine ⟨⟨fun i => ?_, ?_⟩, 1, by norm_num⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hright : (![0, 1] : Fin 2 → ℝ) ∈ stdSimplexBoundary 1 := by
    change (![0, 1] : Fin 2 → ℝ) ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 2) ∧ ∃ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i = 0
    refine ⟨⟨fun i => ?_, ?_⟩, 0, by norm_num⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  ext x
  constructor
  · rintro ⟨⟨_, hsum⟩, i, hi⟩
    rw [Fin.sum_univ_two] at hsum
    fin_cases i
    · change x 0 = 0 at hi
      apply mem_insert_of_mem
      apply mem_singleton_iff.mpr
      funext j
      fin_cases j
      · simpa using hi
      · change x 1 = 1
        linarith
    · change x 1 = 0 at hi
      apply mem_insert_iff.mpr
      left
      funext j
      fin_cases j
      · change x 0 = 1
        linarith
      · simpa using hi
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact hleft
    · rw [mem_singleton_iff] at hx
      exact hx ▸ hright

theorem isPLSphere_zero_iff [FiniteDimensional ℝ E] {P : Set E} :
    IsPLSphere 0 P ↔ ∃ a b, a ≠ b ∧ P = {a, b} := by
  constructor
  · rintro ⟨f, hf⟩
    have hleft : (![1, 0] : Fin 2 → ℝ) ∈ stdSimplexBoundary 1 := by
      rw [stdSimplexBoundary_one_eq_pair]
      exact mem_insert _ _
    have hright : (![0, 1] : Fin 2 → ℝ) ∈ stdSimplexBoundary 1 := by
      rw [stdSimplexBoundary_one_eq_pair]
      exact mem_insert_of_mem _ (mem_singleton _)
    refine ⟨f ![1, 0], f ![0, 1], ?_, ?_⟩
    · intro h
      have hvec := hf.bijOn.injOn hleft hright h
      have hzero := congrFun hvec 0
      norm_num at hzero
    · rw [← hf.bijOn.image_eq, stdSimplexBoundary_one_eq_pair, image_pair]
  · rintro ⟨a, b, hab, rfl⟩
    classical
    have hrange : Set.range (![a, b] : Fin 2 → E) = (({a, b} : Finset E) : Set E) := by
      ext x
      simp [or_comm]
    have hi := (affineIndependent_of_ne ℝ hab).range
    change AffineIndependent ℝ ((↑) : Set.range (![a, b] : Fin 2 → E) → E) at hi
    rw [hrange] at hi
    have h := isPLSphere_biUnion_erase ({a, b} : Finset E) hi (n := 0) (by simp [hab])
    simpa [hab, hab.symm, Set.pair_comm] using h

open Classical in
theorem geometricLink_space_eq_coface_vertices_of_card_le (K : Geometry.SimplicialComplex ℝ E)
    (s : Finset E) (hK : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1) :
    (SimplicialComplex.geometricLink K s).space = {w | w ∉ s ∧ insert w s ∈ K.faces} := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := (SimplicialComplex.geometricLink K s).mem_space_iff.mp hx
    obtain ⟨htne, hdis, hunion⟩ := (mem_geometricLink_faces_iff K).mp ht
    have hcard := hK (s ∪ t) hunion Finset.subset_union_left
    rw [Finset.card_union_of_disjoint hdis] at hcard
    have htcard : t.card = 1 := by
      have hpos := Finset.card_pos.mpr htne
      omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp htcard
    rw [Finset.coe_singleton, convexHull_singleton] at hxt
    have hxw : x = w := hxt
    subst x
    refine ⟨fun hw => Finset.disjoint_left.mp hdis hw (Finset.mem_singleton_self w), ?_⟩
    simpa only [Finset.union_singleton] using hunion
  · rintro ⟨hxs, hface⟩
    have ht : ({x} : Finset E) ∈ (SimplicialComplex.geometricLink K s).faces := by
      refine (mem_geometricLink_faces_iff K).mpr ⟨Finset.singleton_nonempty x, ?_, ?_⟩
      · exact Finset.disjoint_left.mpr fun y hy hyx => hxs (Finset.mem_singleton.mp hyx ▸ hy)
      · simpa only [Finset.union_singleton] using hface
    exact (SimplicialComplex.geometricLink K s).convexHull_subset_space ht (by simp)

open Classical in
theorem geometricLink_space_eq_neighbors_of_card_le (G : Geometry.SimplicialComplex ℝ E)
    (hG : ∀ s ∈ G.faces, s.card ≤ 2) (v : E) :
    (SimplicialComplex.geometricLink G {v}).space = {w | w ≠ v ∧ {v, w} ∈ G.faces} := by
  have hbound : ∀ u ∈ G.faces, ({v} : Finset E) ⊆ u → u.card ≤ ({v} : Finset E).card + 1 := by
    intro u hu _
    simpa only [Finset.card_singleton] using hG u hu
  rw [geometricLink_space_eq_coface_vertices_of_card_le G {v} hbound]
  ext w
  change (w ∉ ({v} : Finset E) ∧ insert w {v} ∈ G.faces) ↔ w ≠ v ∧ {v, w} ∈ G.faces
  simp only [Finset.mem_singleton, Finset.pair_comm]

open Classical in
theorem isCombinatorialManifoldWithBoundary_one_iff [FiniteDimensional ℝ E]
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] :
    IsCombinatorialManifoldWithBoundary 1 G ↔ (∀ s ∈ G.faces, s.card ≤ 2) ∧
      ∀ v, {v} ∈ G.faces →
        (∃ a, {w | w ≠ v ∧ {v, w} ∈ G.faces} = {a}) ∨
        ∃ a b, a ≠ b ∧ {w | w ≠ v ∧ {v, w} ∈ G.faces} = {a, b} := by
  constructor
  · intro hG
    have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := fun s hs => hG.card_le G hs
    refine ⟨hcard, fun v hv => ?_⟩
    have hlink : IsPLSphere 0 (SimplicialComplex.geometricLink G {v}).space ∨
        IsPLBall 0 (SimplicialComplex.geometricLink G {v}).space := hG v hv
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard v] at hlink
    exact hlink.symm.imp isPLBall_zero_iff.mp isPLSphere_zero_iff.mp
  · rintro ⟨hcard, hneighbors⟩ v hv
    change IsPLSphere 0 (SimplicialComplex.geometricLink G {v}).space ∨
      IsPLBall 0 (SimplicialComplex.geometricLink G {v}).space
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard v]
    exact ((hneighbors v hv).imp isPLBall_zero_iff.mpr isPLSphere_zero_iff.mpr).symm

open Classical in
theorem exists_weights_zero_of_mem_vectorSpan {s : Finset E} {d : E}
    (hd : d ∈ vectorSpan ℝ (s : Set E)) :
    ∃ c : E → ℝ, ∑ v ∈ s, c v = 0 ∧ ∑ v ∈ s, c v • v = d := by
  have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext x; simp
  rw [← hrange] at hd
  obtain ⟨t, w, hw, hwd⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).mp hd
  rw [Finset.weightedVSub_eq_linear_combination t hw] at hwd
  let c : E → ℝ := fun v => if hv : v ∈ s then if (⟨v, hv⟩ : s) ∈ t then w ⟨v, hv⟩ else 0 else 0
  have hc : ∀ v : s, c v = if v ∈ t then w v else 0 := by
    intro v
    simp only [c, dite_eq_left v.property, Subtype.coe_eta]
  refine ⟨c, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort s c]
    simp only [hc, Finset.sum_ite_mem, Finset.univ_inter]
    exact hw
  · rw [← Finset.sum_coe_sort s (fun v => c v • v)]
    simp only [hc, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact hwd.symm

theorem eventually_mem_openSimplex_of_mem_vectorSpan {s : Finset E} {x d : E}
    (hx : x ∈ openSimplex s) (hd : d ∈ vectorSpan ℝ (s : Set E)) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ openSimplex s := by
  classical
  obtain ⟨α, hαpos, hαsum, hαx⟩ := hx
  obtain ⟨β, hβsum, hβd⟩ := exists_weights_zero_of_mem_vectorSpan hd
  have hopen : IsOpen (⋂ v : s, {t : ℝ | 0 < α v + t * β v}) :=
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)
  have hzero : (0 : ℝ) ∈ ⋂ v : s, {t : ℝ | 0 < α v + t * β v} := by
    apply mem_iInter.mpr
    intro v
    simpa using hαpos v v.property
  apply Filter.mem_of_superset (hopen.mem_nhds hzero)
  intro t ht
  refine ⟨fun v => α v + t * β v, fun v hv => mem_iInter.mp ht ⟨v, hv⟩, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hαsum, hβsum, mul_zero, add_zero]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hαx, hβd]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.codimension_one_cofaces [FiniteDimensional ℝ E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = n + 1) :
    (∃ a, {w | w ∉ s ∧ insert w s ∈ K.faces} = {a}) ∨
      ∃ a b, a ≠ b ∧ {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b} := by
  have hlink := hK.isPLSphere_or_isPLBall_geometricLink K hs hcard le_rfl
  rw [Nat.sub_self] at hlink
  have hbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hcard]
    exact hK.card_le K hu
  rw [geometricLink_space_eq_coface_vertices_of_card_le K s hbound] at hlink
  exact hlink.symm.imp isPLBall_zero_iff.mp isPLSphere_zero_iff.mp

open Classical in
theorem IsCombinatorialManifoldWithBoundary.codimension_one_cofaces_of_notMem_boundary
  [FiniteDimensional ℝ E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = n + 1) (hsB : s ∉ (boundaryComplex (n + 1) K).faces) :
    ∃ a b, a ≠ b ∧ {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b} := by
  have hlink := hK.isPLSphere_or_isPLBall_geometricLink K hs hcard le_rfl
  rw [Nat.sub_self] at hlink
  have hsphere : IsPLSphere 0 (SimplicialComplex.geometricLink K s).space := by
    rcases hlink with h | h
    · exact h
    · apply False.elim
      apply hsB
      apply (hK.mem_boundaryComplex_faces_iff K).mpr
      refine ⟨hs, hcard.le, ?_⟩
      simpa only [hcard, Nat.sub_self] using h
  have hbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hcard]
    exact hK.card_le K hu
  rw [geometricLink_space_eq_coface_vertices_of_card_le K s hbound] at hsphere
  exact isPLSphere_zero_iff.mp hsphere

open Classical in
theorem eventually_mem_openSimplex_insert_of_mem_vectorSpan {s : Finset E} {x d w : E}
    (hx : x ∈ openSimplex s) (hd : d ∈ vectorSpan ℝ (s : Set E)) (hw : w ∉ s) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → x + t • (w - x + d) ∈ openSimplex (insert w s) := by
  obtain ⟨α, hαpos, hαsum, hαx⟩ := hx
  obtain ⟨β, hβsum, hβd⟩ := exists_weights_zero_of_mem_vectorSpan hd
  have hopen : IsOpen (⋂ v : s, {t : ℝ | 0 < α v + t * (β v - α v)}) :=
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)
  have hzero : (0 : ℝ) ∈ ⋂ v : s, {t : ℝ | 0 < α v + t * (β v - α v)} := by
    apply mem_iInter.mpr
    intro v
    simpa using hαpos v v.property
  apply Filter.mem_of_superset (hopen.mem_nhds hzero)
  intro t ht htpos
  let c : E → ℝ := fun v => if v = w then t else α v + t * (β v - α v)
  have hcw : c w = t := ite_eq_left rfl
  have hcs : ∀ v ∈ s, c v = α v + t * (β v - α v) :=
    fun v hv => ite_eq_right (ne_of_mem_of_not_mem hv hw)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [hcw]
      exact htpos
    · rw [hcs v hv]
      exact mem_iInter.mp ht ⟨v, hv⟩
  · rw [Finset.sum_insert hw, hcw, Finset.sum_congr rfl hcs, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hαsum, hβsum]
    ring
  · rw [Finset.sum_insert hw, hcw,
      Finset.sum_congr rfl (fun v hv => by rw [hcs v hv])]
    simp_rw [add_smul, mul_smul, sub_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, hαx, hβd]
    module

open Classical in
theorem exists_direction_into_simplex_of_transverse_submodule {s : Finset E} {x w : E}
    (hx : x ∈ openSimplex s) (hw : w ∉ affineSpan ℝ (s : Set E)) (V : Submodule ℝ E)
    (htrans : vectorSpan ℝ (s : Set E) ⊔ V = ⊤) :
    ∃ d ∈ V, d ≠ 0 ∧ w - x - d ∈ vectorSpan ℝ (s : Set E) ∧
      ∀ᶠ t : ℝ in 𝓝 0, 0 < t → x + t • d ∈ openSimplex (insert w s) := by
  have hmem : w - x ∈ vectorSpan ℝ (s : Set E) ⊔ V := htrans ▸ Submodule.mem_top
  obtain ⟨u, hu, d, hd, hud⟩ := Submodule.mem_sup.mp hmem
  have hdne : d ≠ 0 := by
    intro hd0
    rw [hd0, add_zero] at hud
    have hdir : w - x ∈ (affineSpan ℝ (s : Set E)).direction := by
      rw [direction_affineSpan, ← hud]
      exact hu
    have hxp : x ∈ affineSpan ℝ (s : Set E) :=
      convexHull_subset_affineSpan _ (openSimplex_subset_convexHull s hx)
    have hwspan := AffineSubspace.vadd_mem_of_mem_direction hdir hxp
    apply hw
    simpa only [vadd_eq_add, sub_add_cancel] using hwspan
  have hws : w ∉ s := fun h => hw (mem_affineSpan ℝ (Finset.mem_coe.mpr h))
  have heq : w - x + -u = d := by rw [← hud]; abel
  have hray := eventually_mem_openSimplex_insert_of_mem_vectorSpan hx
    (Submodule.neg_mem _ hu) hws
  rw [heq] at hray
  have hproj : w - x - d ∈ vectorSpan ℝ (s : Set E) := by
    rw [← hud, add_sub_cancel_right]
    exact hu
  exact ⟨d, hd, hdne, hproj, hray⟩

open Classical in
theorem exists_ray_into_transverse_face {s t : Finset E} {x w a : E}
    (hx : x ∈ openSimplex s) (hy : x + a ∈ openSimplex t)
    (hw : w ∉ affineSpan ℝ (s : Set E))
    (htrans : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    ∃ d, d ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • d ∈ openSimplex (insert w s) ∧ x + a + r • d ∈ openSimplex t := by
  obtain ⟨d, hd, hdne, _, hs⟩ :=
    exists_direction_into_simplex_of_transverse_submodule hx hw (vectorSpan ℝ (t : Set E)) htrans
  have ht := eventually_mem_openSimplex_of_mem_vectorSpan hy hd
  refine ⟨d, hdne, ?_⟩
  filter_upwards [hs, ht] with r hrs hrt
  exact fun hr => ⟨hrs hr, hrt⟩

open Classical in
theorem exists_ray_mem_geometricLink_space_of_eventually (G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] {x d : E} (hx : {x} ∈ G.faces) (hd : d ≠ 0)
    (hG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • d ∈ G.space) :
    ∃ c : ℝ, 0 < c ∧ x + c • d ∈ (SimplicialComplex.geometricLink G {x}).space := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hG
  let y := x + (ε / 2) • d
  have hy : y ≠ x := by
    intro h
    have hzero : (ε / 2) • d = 0 := by
      have heq : x + (ε / 2) • d = x + 0 := h.trans (add_zero x).symm
      exact add_left_cancel heq
    exact hd ((smul_eq_zero.mp hzero).resolve_left (by positivity))
  have hseg : ∀ t : ℝ, 0 < t → t ≤ 1 → x + t • (y - x) ∈ G.space := by
    intro t ht ht1
    have hpos : 0 < t * (ε / 2) := mul_pos ht (by positivity)
    have hlt : t * (ε / 2) < ε := by nlinarith
    have hmem : t * (ε / 2) ∈ ball (0 : ℝ) ε := by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos] using hlt
    have h := hball hmem hpos
    have heq : x + t • (y - x) = x + (t * (ε / 2)) • d := by
      dsimp [y]
      rw [add_sub_cancel_left, smul_smul]
    rwa [heq]
  obtain ⟨c, hc, hclink⟩ := exists_ray_mem_geometricLink_space G hx hseg hy
  refine ⟨c * (ε / 2), mul_pos hc (by positivity), ?_⟩
  simpa only [y, add_sub_cancel_left, smul_smul] using hclink

open Classical in
theorem exists_neighbor_on_ray_of_eventually (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hcard : ∀ s ∈ G.faces, s.card ≤ 2) {x d : E} (hx : {x} ∈ G.faces) (hd : d ≠ 0)
    (hG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • d ∈ G.space) :
    ∃ c : ℝ, 0 < c ∧ x + c • d ≠ x ∧ {x, x + c • d} ∈ G.faces := by
  obtain ⟨c, hc, hclink⟩ := exists_ray_mem_geometricLink_space_of_eventually G hx hd hG
  rw [geometricLink_space_eq_neighbors_of_card_le G hcard x] at hclink
  exact ⟨c, hc, hclink⟩

open Classical in
theorem exists_pos_smul_sub_eq_of_mem_transverse_cone {s : Finset E} {x w y z : E}
    (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ ((insert w s : Finset E) : Set E))
    (hz : z ∈ convexHull ℝ ((insert w s : Finset E) : Set E)) (hyx : y ≠ x) (hzx : z ≠ x)
    (V : Submodule ℝ E) (hyV : y - x ∈ V) (hzV : z - x ∈ V)
    (hdis : Disjoint (vectorSpan ℝ (s : Set E)) V) :
    ∃ c : ℝ, 0 < c ∧ y - x = c • (z - x) := by
  have hnot : ∀ q, q - x ∈ V → q ≠ x → q ∉ convexHull ℝ (s : Set E) := by
    intro q hqV hqx hq
    have hdir : q - x ∈ vectorSpan ℝ (s : Set E) := by
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hq) (convexHull_subset_affineSpan _ hx)
    exact hqx (sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ hdir hqV))
  have hw : w ∉ s := by
    intro hws
    rw [Finset.insert_eq_of_mem hws] at hy
    exact hnot y hyV hyx hy
  have hcombo : ∀ q ∈ convexHull ℝ ((insert w s : Finset E) : Set E), q - x ∈ V → q ≠ x →
      ∃ p ∈ convexHull ℝ (s : Set E), ∃ c : ℝ, 0 < c ∧
        q - x = c • (w - x) + (1 - c) • (p - x) := by
    intro q hq hqV hqx
    rcases exists_combo_of_mem_convexHull_insert hw hq with rfl | ⟨p, hp, c, hc, hc1, hqc⟩
    · exact ⟨x, hx, 1, one_pos, by simp⟩
    · have hclt : c < 1 := lt_of_le_of_ne hc1 (by
        intro hcEq
        rw [hcEq, one_smul, add_sub_cancel] at hqc
        exact hnot q hqV hqx (hqc ▸ hp))
      refine ⟨p, hp, 1 - c, by linarith, ?_⟩
      rw [hqc]
      module
  obtain ⟨p, hp, α, hα, hyp⟩ := hcombo y hy hyV hyx
  obtain ⟨q, hq, β, hβ, hzq⟩ := hcombo z hz hzV hzx
  have hpdir : p - x ∈ vectorSpan ℝ (s : Set E) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hp) (convexHull_subset_affineSpan _ hx)
  have hqdir : q - x ∈ vectorSpan ℝ (s : Set E) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hq) (convexHull_subset_affineSpan _ hx)
  have heq : β • (y - x) - α • (z - x) =
      (β * (1 - α)) • (p - x) - (α * (1 - β)) • (q - x) := by
    rw [hyp, hzq]
    module
  have hdir : β • (y - x) - α • (z - x) ∈ vectorSpan ℝ (s : Set E) := by
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hpdir) (Submodule.smul_mem _ _ hqdir)
  have hV : β • (y - x) - α • (z - x) ∈ V :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hyV) (Submodule.smul_mem _ _ hzV)
  have hzero : β • (y - x) = α • (z - x) :=
    sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ hdir hV)
  refine ⟨α / β, div_pos hα hβ, ?_⟩
  calc y - x = β⁻¹ • (β • (y - x)) := by rw [smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    _ = β⁻¹ • (α • (z - x)) := by rw [hzero]
    _ = (α / β) • (z - x) := by rw [smul_smul, div_eq_inv_mul]

open Classical in
theorem notMem_affineSpan_of_affineIndependent_insert {s : Finset E} {w : E} (hw : w ∉ s)
    (hs : AffineIndependent ℝ ((↑) : ↥(insert w s : Finset E) → E)) :
    w ∉ affineSpan ℝ (s : Set E) := by
  let I : Set ↥(insert w s : Finset E) := {v | (v : E) ∈ s}
  have himage : ((↑) : ↥(insert w s : Finset E) → E) '' I = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      exact ⟨⟨y, Finset.mem_insert_of_mem hy⟩, hy, rfl⟩
  have hiff := hs.mem_affineSpan_iff (⟨w, Finset.mem_insert_self _ _⟩ : ↥(insert w s : Finset E)) I
  rw [himage] at hiff
  exact fun h => hw (hiff.mp h)

open Classical in
theorem exists_neighbor_mem_convexHull_of_eventually (K G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E))
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card) {x d : E}
    (hx : {x} ∈ G.faces) (hd : d ≠ 0)
    (hray : ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • d ∈ G.space ∧ x + r • d ∈ openSimplex s) :
    ∃ y, y ≠ x ∧ {x, y} ∈ G.faces ∧ y ∈ convexHull ℝ (s : Set E) := by
  have hrayG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • d ∈ G.space := by
    filter_upwards [hray] with r hr
    exact fun hpos => (hr hpos).1
  obtain ⟨c, hc, hyx, hyface⟩ := exists_neighbor_on_ray_of_eventually G hcard hx hd hrayG
  obtain ⟨u, hu, hsub⟩ := hcarrier _ hyface
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hray
  let r : ℝ := min (ε / 2) (c / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrc : r ≤ c := le_trans (min_le_right _ _) (by linarith)
  have hmem : r ∈ ball (0 : ℝ) ε := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr] using hrε
  have hqs : x + r • d ∈ openSimplex s := (hball hmem hr).2
  have hqedge : x + r • d ∈ convexHull ℝ (({x, x + c • d} : Finset E) : Set E) := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image]
    refine ⟨r / c, ⟨div_nonneg hr.le hc.le, (div_le_one hc).mpr hrc⟩, ?_⟩
    change (1 - r / c) • x + (r / c) • (x + c • d) = x + r • d
    rw [← add_smul_sub_eq_combo, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hqs (hsub hqedge)
  have hueq : u = s := (Finset.eq_of_subset_of_card_le hsu (hmax u hu hsu)).symm
  refine ⟨x + c • d, hyx, hyface, ?_⟩
  rw [← hueq]
  exact hsub (subset_convexHull ℝ _ (by simp))

open Classical in
theorem existsUnique_neighbor_mem_transverse_coface (K L G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x w : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hw : w ∉ s) (hws : insert w s ∈ K.faces)
    (htrans : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))) :
    ∃! y, y ≠ x ∧ {x, y} ∈ G.faces ∧
      y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
  have hwspan := notMem_affineSpan_of_affineIndependent_insert hw (K.indep hws)
  have hxt0 : x + 0 ∈ openSimplex t := by simpa only [add_zero] using hxt
  obtain ⟨d, hd, hray⟩ := exists_ray_into_transverse_face hx hxt0 hwspan htrans.sup_eq_top
  have hcoface : ∀ u ∈ K.faces, insert w s ⊆ u → u.card ≤ (insert w s).card := by
    intro u hu hsub
    rw [Finset.card_insert_of_notMem hw]
    exact hsbound u hu (Finset.subset_insert _ _ |>.trans hsub)
  have hrayG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • d ∈ G.space ∧ x + r • d ∈ openSimplex (insert w s) := by
    filter_upwards [hray] with r hr hpos
    have h := hr hpos
    have hLt : x + r • d ∈ openSimplex t := by simpa only [add_zero] using h.2
    refine ⟨?_, h.1⟩
    rw [hspace]
    exact ⟨K.convexHull_subset_space hws (openSimplex_subset_convexHull _ h.1),
      L.convexHull_subset_space ht (openSimplex_subset_convexHull _ hLt)⟩
  have hcarrierK : ∀ u ∈ G.faces, ∃ v ∈ K.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) := by
    intro u hu
    obtain ⟨v, hv, z, _, hsub⟩ := hcarrier u hu
    exact ⟨v, hv, fun q hq => (hsub hq).1⟩
  obtain ⟨y, hyx, hyface, hyws⟩ := exists_neighbor_mem_convexHull_of_eventually K G hcard
    hcarrierK hws hcoface hxG hd hrayG
  have hdir : ∀ q, {x, q} ∈ G.faces → q - x ∈ vectorSpan ℝ (t : Set E) := by
    intro q hq
    obtain ⟨u, _, v, hv, hsub⟩ := hcarrier _ hq
    have hxv : x ∈ convexHull ℝ (v : Set E) := (hsub (subset_convexHull ℝ _ (by simp))).2
    have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxv
    have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
    have hqv : q ∈ convexHull ℝ (v : Set E) := (hsub (subset_convexHull ℝ _ (by simp))).2
    rw [hvt] at hqv
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hqv)
      (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
  refine ⟨y, ⟨hyx, hyface, hyws⟩, ?_⟩
  rintro z ⟨hzx, hzface, hzws⟩
  obtain ⟨c, hc, heq⟩ := exists_pos_smul_sub_eq_of_mem_transverse_cone
    (openSimplex_subset_convexHull _ hx) hzws hyws hzx hyx (vectorSpan ℝ (t : Set E))
    (hdir z hzface) (hdir y hyface) htrans.disjoint
  have hylink : y ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hyx, hyface⟩
  have hzlink : z ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hzx, hzface⟩
  apply isRadiallyInjective_geometricLink G y hylink z hzlink c hc
  calc
    z = x + (z - x) := by abel
    _ = x + c • (y - x) := by rw [heq]

open Classical in
theorem existsUnique_transverse_coface_of_neighbor (K L G : Geometry.SimplicialComplex ℝ E)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x y : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hyx : y ≠ x)
    (hyface : {x, y} ∈ G.faces)
    (htrans : Disjoint (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))) :
    ∃! w, w ∉ s ∧ insert w s ∈ K.faces ∧
      y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
  obtain ⟨u, hu, v, hv, hsub⟩ := hcarrier _ hyface
  have hxuv := hsub (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
  have hyuv := hsub (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
  have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxuv.2
  have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
  have hyt : y ∈ convexHull ℝ (t : Set E) := hvt ▸ hyuv.2
  have hyV : y - x ∈ vectorSpan ℝ (t : Set E) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hyt)
      (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
  have hynot : y ∉ convexHull ℝ (s : Set E) := by
    intro hys
    have hyS : y - x ∈ vectorSpan ℝ (s : Set E) := by
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hys)
        (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hx))
    exact hyx (sub_eq_zero.mp (Submodule.disjoint_def.mp htrans _ hyS hyV))
  have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxuv.1
  have hlt : s.card < u.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsu, fun h => hynot (h.symm ▸ hyuv.1)⟩)
  have hbound := hsbound u hu hsu
  have hcard : s.card + 1 = u.card := by omega
  obtain ⟨w, hw, hwu⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsu, hcard⟩
  have hws : insert w s ∈ K.faces := hwu.symm ▸ hu
  have hyw : y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := hwu.symm ▸ hyuv.1
  refine ⟨w, ⟨hw, hws, hyw⟩, ?_⟩
  rintro z ⟨_, hzs, hyz⟩
  by_contra hzw
  have hinter : (insert z s ∩ insert w s : Finset E) = s := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqs, hqw | hqs⟩
      · exact (hzw hqw).elim
      · exact hqs
      · exact hqs
      · exact hqs
    · exact fun hqs => ⟨Or.inr hqs, Or.inr hqs⟩
  have hys := K.inter_subset_convexHull hzs hws ⟨hyz, hyw⟩
  rw [← Finset.coe_inter, hinter] at hys
  exact hynot hys

open Classical in
theorem neighbors_eq_pair_of_transverse_cofaces
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2) (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E)))
    {a b : E} (hab : a ≠ b) (habset : {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b}) :
    ∃ y z, y ≠ z ∧ {q | q ≠ x ∧ {x, q} ∈ G.faces} = {y, z} := by
  have hforward := fun w hw hws => existsUnique_neighbor_mem_transverse_coface K L G
    hcard hspace hcarrier ht hsbound htmax hx hxt hxG (w := w) hw hws htrans
  have hreverse := fun y hyx hyface => existsUnique_transverse_coface_of_neighbor K L G
    hcarrier hs ht hsbound htmax hx hxt (y := y) hyx hyface htrans.disjoint
  have hac : a ∉ s ∧ insert a s ∈ K.faces := by
    change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [habset]
    exact Set.mem_insert a _
  have hbc : b ∉ s ∧ insert b s ∈ K.faces := by
    change b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [habset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
  obtain ⟨y, hy, hyuniq⟩ := hforward a hac.1 hac.2
  obtain ⟨z, hz, hzuniq⟩ := hforward b hbc.1 hbc.2
  have hyz : y ≠ z := by
    intro heq
    obtain ⟨w, _, hwuniq⟩ := hreverse y hy.1 hy.2.1
    have hya := hwuniq a ⟨hac.1, hac.2, hy.2.2⟩
    have hyb := hwuniq b ⟨hbc.1, hbc.2, heq.symm ▸ hz.2.2⟩
    exact hab (hya.trans hyb.symm)
  refine ⟨y, z, hyz, ?_⟩
  ext q
  change (q ≠ x ∧ {x, q} ∈ G.faces) ↔ q = y ∨ q = z
  constructor
  · rintro ⟨hqx, hqface⟩
    obtain ⟨w, hw, _⟩ := hreverse q hqx hqface
    have hwm : w ∈ {v | v ∉ s ∧ insert v s ∈ K.faces} := ⟨hw.1, hw.2.1⟩
    rw [habset] at hwm
    rcases hwm with rfl | hwb
    · exact Or.inl (hyuniq q ⟨hqx, hqface, hw.2.2⟩)
    · have hwb' : w = b := hwb
      subst w
      exact Or.inr (hzuniq q ⟨hqx, hqface, hw.2.2⟩)
  · rintro (rfl | rfl)
    · exact ⟨hy.1, hy.2.1⟩
    · exact ⟨hz.1, hz.2.1⟩

open Classical in
theorem neighbors_singleton_or_pair_of_transverse_codimension_one [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2) (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card = n + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))) :
    (∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
      ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hscard]
    exact hK.card_le K hu
  have hforward := fun w hw hws => existsUnique_neighbor_mem_transverse_coface K L G
    hcard hspace hcarrier ht hsbound htmax hx hxt hxG (w := w) hw hws htrans
  have hreverse := fun y hyx hyface => existsUnique_transverse_coface_of_neighbor K L G
    hcarrier hs ht hsbound htmax hx hxt (y := y) hyx hyface htrans.disjoint
  rcases hK.codimension_one_cofaces K hs hscard with ⟨a, ha⟩ | ⟨a, b, hab, habset⟩
  · have hac : a ∉ s ∧ insert a s ∈ K.faces := by
      change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
      rw [ha]
      exact Set.mem_singleton a
    obtain ⟨y, hy, huniq⟩ := hforward a hac.1 hac.2
    left
    refine ⟨y, ?_⟩
    ext z
    change (z ≠ x ∧ {x, z} ∈ G.faces) ↔ z = y
    constructor
    · rintro ⟨hzx, hzface⟩
      obtain ⟨w, hw, _⟩ := hreverse z hzx hzface
      have hwa : w = a := by
        have hwm : w ∈ {v | v ∉ s ∧ insert v s ∈ K.faces} := ⟨hw.1, hw.2.1⟩
        rw [ha] at hwm
        exact hwm
      subst w
      exact huniq z ⟨hzx, hzface, hw.2.2⟩
    · rintro rfl
      exact ⟨hy.1, hy.2.1⟩
  · exact Or.inr (neighbors_eq_pair_of_transverse_cofaces K L G hcard hspace hcarrier
      hs ht hsbound htmax hx hxt hxG htrans hab habset)

open Classical in
theorem neighbors_eq_pair_of_direction (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2) {x d : E} (hx : {x} ∈ G.faces) (hd : d ≠ 0)
    (hpos : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • d ∈ G.space)
    (hneg : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • (-d) ∈ G.space)
    (hdir : ∀ q, {x, q} ∈ G.faces → ∃ c : ℝ, c • d = q - x) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  obtain ⟨a, ha, hyx, hyface⟩ := exists_neighbor_on_ray_of_eventually G hcard hx hd hpos
  obtain ⟨b, hb, hzx, hzface⟩ := exists_neighbor_on_ray_of_eventually G hcard hx (neg_ne_zero.mpr
    hd) hneg
  let y := x + a • d
  let z := x + b • (-d)
  have hyz : y ≠ z := by
    intro heq
    have hsmul : a • d = b • (-d) := add_left_cancel heq
    rw [smul_neg] at hsmul
    have hzero : (a + b) • d = 0 := by rw [add_smul, hsmul, neg_add_cancel]
    have hab := (smul_eq_zero.mp hzero).resolve_right hd
    linarith
  have hlink : ∀ q, q ≠ x → {x, q} ∈ G.faces →
      q ∈ (SimplicialComplex.geometricLink G {x}).space := by
    intro q hqx hqface
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hqx, hqface⟩
  refine ⟨y, z, hyz, ?_⟩
  ext q
  change (q ≠ x ∧ {x, q} ∈ G.faces) ↔ q = y ∨ q = z
  constructor
  · rintro ⟨hqx, hqface⟩
    obtain ⟨c, hc⟩ := hdir q hqface
    have hcne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      exact hqx (sub_eq_zero.mp hc.symm)
    rcases lt_or_gt_of_ne hcne with hcneg | hcpos
    · right
      apply isRadiallyInjective_geometricLink G z (hlink z hzx hzface) q (hlink q hqx hqface)
        (-c / b) (div_pos (neg_pos.mpr hcneg) hb)
      change q = x + (-c / b) • (x + b • (-d) - x)
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb.ne', neg_smul_neg, hc,
        add_sub_cancel]
    · left
      apply isRadiallyInjective_geometricLink G y (hlink y hyx hyface) q (hlink q hqx hqface)
        (c / a) (div_pos hcpos ha)
      change q = x + (c / a) • (x + a • d - x)
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ha.ne', hc, add_sub_cancel]
  · rintro (rfl | rfl)
    · exact ⟨hyx, hyface⟩
    · exact ⟨hzx, hzface⟩

open Classical in
theorem neighbors_eq_pair_of_finrank_inter_eq_one (K L G : Geometry.SimplicialComplex ℝ E)
    [Finite G.faces] (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hdim : Module.finrank ℝ
      (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 1) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  let V : Submodule ℝ E := vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E)
  obtain ⟨B⟩ := (finrank_eq_one_iff (K := ℝ) (V := V) (Fin 1)).mp hdim
  let d : E := B 0
  have hdV : d ∈ V := (B 0).property
  have hd : d ≠ 0 := fun h => B.ne_zero 0 (Subtype.ext h)
  have hmultiple : ∀ q ∈ V, ∃ c : ℝ, c • d = q := by
    intro q hq
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (B 0) (B.ne_zero 0)).mp hdim ⟨q, hq⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hray : ∀ q ∈ V, ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • q ∈ G.space := by
    intro q hq
    have hrs := eventually_mem_openSimplex_of_mem_vectorSpan hx hq.1
    have hrt := eventually_mem_openSimplex_of_mem_vectorSpan hxt hq.2
    filter_upwards [hrs, hrt] with r hrs hrt
    intro _
    rw [hspace]
    exact ⟨K.convexHull_subset_space hs (openSimplex_subset_convexHull _ hrs),
      L.convexHull_subset_space ht (openSimplex_subset_convexHull _ hrt)⟩
  have hdir : ∀ q, {x, q} ∈ G.faces → q - x ∈ V := by
    intro q hq
    obtain ⟨u, hu, v, hv, hsub⟩ := hcarrier _ hq
    have hxuv := hsub (subset_convexHull ℝ _ (show x ∈ (({x, q} : Finset E) : Set E) by simp))
    have hquv := hsub (subset_convexHull ℝ _ (show q ∈ (({x, q} : Finset E) : Set E) by simp))
    have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxuv.1
    have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxuv.2
    have hus : u = s := (Finset.eq_of_subset_of_card_le hsu (hsmax u hu hsu)).symm
    have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
    rw [hus, hvt] at hquv
    constructor
    · change q - x ∈ vectorSpan ℝ (s : Set E)
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hquv.1)
        (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hx))
    · change q - x ∈ vectorSpan ℝ (t : Set E)
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hquv.2)
        (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
  exact neighbors_eq_pair_of_direction G hcard hxG hd (hray d hdV)
    (hray (-d) (V.neg_mem hdV)) (fun q hq => hmultiple (q - x) (hdir q hq))

open Classical in
theorem neighbors_singleton_or_pair_of_transverse_face [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hdimE : Module.finrank ℝ E = m + n + 1) (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) {x : E}
    (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    (∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
      ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hfaceRank : ∀ (P : Geometry.SimplicialComplex ℝ E) (u : Finset E), u ∈ P.faces →
      Module.finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 = u.card := by
    intro P u hu
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_faces hu
    have : Nonempty u := ⟨⟨v, hv⟩⟩
    have hrange : Set.range ((↑) : u → E) = (u : Set E) := by ext q; simp
    have h := (P.indep hu).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : u → E))) + 1 = Fintype.card u at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hsRank := hfaceRank K s hs
  have htRank := hfaceRank L t ht
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  rw [hst] at hdim
  have hdim' : Module.finrank ℝ E +
      Module.finrank ℝ (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) =
        Module.finrank ℝ (vectorSpan ℝ (s : Set E)) +
          Module.finrank ℝ (vectorSpan ℝ (t : Set E)) := by simpa using hdim
  have hsbound := hK.card_le K hs
  have htbound := hL.card_le L ht
  have hcases : (s.card = m + 1 ∧ t.card = n + 2) ∨
      (s.card = m + 2 ∧ t.card = n + 1) ∨ (s.card = m + 2 ∧ t.card = n + 2) := by omega
  rcases hcases with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    have hcompl : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    exact neighbors_singleton_or_pair_of_transverse_codimension_one K L G hK hcard hspace
      hcarrier hs ht hsc htmax hxs hxt hxG hcompl
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    have hcompl : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have hspace' : G.space = L.space ∩ K.space := hspace.trans (Set.inter_comm _ _)
    have hcarrier' : ∀ u ∈ G.faces, ∃ v ∈ L.faces, ∃ z ∈ K.faces,
        convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E) := by
      intro u hu
      obtain ⟨v, hv, z, hz, hsub⟩ := hcarrier u hu
      exact ⟨z, hz, v, hv, fun q hq => (hsub hq).symm⟩
    exact neighbors_singleton_or_pair_of_transverse_codimension_one L K G hL hcard hspace'
      hcarrier' ht hs htc hsmax hxt hxs hxG hcompl.symm
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 1 := by omega
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    exact Or.inr (neighbors_eq_pair_of_finrank_inter_eq_one K L G hcard hspace hcarrier
      hs ht hsmax htmax hxs hxt hxG hinf)

open Classical in
theorem neighbors_eq_pair_of_transverse_face [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hdimE : Module.finrank ℝ E = m + n + 1) (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) {x : E}
    (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤)
    (hxK : x ∉ (boundaryComplex (m + 1) K).space) (hxL : x ∉ (boundaryComplex (n + 1) L).space) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hfaceRank : ∀ (P : Geometry.SimplicialComplex ℝ E) (u : Finset E), u ∈ P.faces →
      Module.finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 = u.card := by
    intro P u hu
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_faces hu
    have : Nonempty u := ⟨⟨v, hv⟩⟩
    have hrange : Set.range ((↑) : u → E) = (u : Set E) := by ext q; simp
    have h := (P.indep hu).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : u → E))) + 1 = Fintype.card u at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hsRank := hfaceRank K s hs
  have htRank := hfaceRank L t ht
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  rw [hst] at hdim
  have hdim' : Module.finrank ℝ E +
      Module.finrank ℝ (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) =
        Module.finrank ℝ (vectorSpan ℝ (s : Set E)) +
          Module.finrank ℝ (vectorSpan ℝ (t : Set E)) := by simpa using hdim
  have hsbound := hK.card_le K hs
  have htbound := hL.card_le L ht
  have hcases : (s.card = m + 1 ∧ t.card = n + 2) ∨
      (s.card = m + 2 ∧ t.card = n + 1) ∨ (s.card = m + 2 ∧ t.card = n + 2) := by omega
  rcases hcases with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    have hcompl : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    have hsB : s ∉ (boundaryComplex (m + 1) K).faces := fun h =>
      hxK ((boundaryComplex (m + 1) K).convexHull_subset_space h (openSimplex_subset_convexHull s
        hxs))
    obtain ⟨a, b, hab, hcofaces⟩ := hK.codimension_one_cofaces_of_notMem_boundary K hs hsc hsB
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    exact neighbors_eq_pair_of_transverse_cofaces K L G hcard hspace hcarrier hs ht hsmax htmax
      hxs hxt hxG hcompl hab hcofaces
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    have hcompl : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have hspace' : G.space = L.space ∩ K.space := hspace.trans (Set.inter_comm _ _)
    have hcarrier' : ∀ u ∈ G.faces, ∃ v ∈ L.faces, ∃ z ∈ K.faces,
        convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E) := by
      intro u hu
      obtain ⟨v, hv, z, hz, hsub⟩ := hcarrier u hu
      exact ⟨z, hz, v, hv, fun q hq => (hsub hq).symm⟩
    have htB : t ∉ (boundaryComplex (n + 1) L).faces := fun h =>
      hxL ((boundaryComplex (n + 1) L).convexHull_subset_space h (openSimplex_subset_convexHull t
        hxt))
    obtain ⟨a, b, hab, hcofaces⟩ := hL.codimension_one_cofaces_of_notMem_boundary L ht htc htB
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card + 1 := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    exact neighbors_eq_pair_of_transverse_cofaces L K G hcard hspace' hcarrier' ht hs htmax hsmax
      hxt hxs hxG hcompl.symm hab hcofaces
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 1 := by omega
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    exact (neighbors_eq_pair_of_finrank_inter_eq_one K L G hcard hspace hcarrier
      hs ht hsmax htmax hxs hxt hxG hinf)

open Classical in
theorem isCombinatorialManifoldWithBoundary_inter_of_transverse_faces [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hdimE : Module.finrank ℝ E = m + n + 1) (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    IsCombinatorialManifoldWithBoundary 1 G := by
  have hcard : ∀ u ∈ G.faces, u.card ≤ 2 := by
    intro u hu
    obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
    have hune := G.nonempty_of_mem_faces hu
    obtain ⟨p, hp⟩ := hune
    have hpst := hsub (subset_convexHull ℝ _ hp)
    have hst := htrans s hs t ht ⟨p, hpst⟩
    have hsub' : (u : Set E) ⊆ (fun x : E => x + 0) '' convexHull ℝ (s : Set E) ∩
        convexHull ℝ (t : Set E) := by
      simpa only [add_zero, Set.image_id'] using (subset_convexHull ℝ (u : Set E)).trans hsub
    have hbound := card_add_finrank_le_of_subset_transverse_faces K L hs ht (G.indep hu)
      (G.nonempty_of_mem_faces hu) 0 hsub' hst
    have hsbound := hK.card_le K hs
    have htbound := hL.card_le L ht
    omega
  apply (isCombinatorialManifoldWithBoundary_one_iff G).mpr
  refine ⟨hcard, fun x hxG => ?_⟩
  have hxspace : x ∈ G.space := G.subset_space hxG (Finset.mem_singleton_self _)
  rw [hspace] at hxspace
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxspace.1
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openSimplex L hxspace.2
  have hst := htrans s hs t ht ⟨x, openSimplex_subset_convexHull _ hxs,
    openSimplex_subset_convexHull _ hxt⟩
  exact neighbors_singleton_or_pair_of_transverse_face K L G hK hL hdimE hcard hspace
    hcarrier hs ht hxs hxt hxG hst

open Classical in
theorem exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hdimE : Module.finrank ℝ E = m + n + 1)
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧ G.space = K.space ∩ L.space ∧
      IsCombinatorialManifoldWithBoundary 1 G := by
  have htrans' : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      ((fun x : E => x + 0) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    simpa only [add_zero, Set.image_id'] using htrans
  obtain ⟨G, hGfin, hGspace, hGfaces⟩ := exists_triangulation_inter_of_transverse_faces K L 0
    htrans'
  have : Finite G.faces := hGfin.to_subtype
  have hspace : G.space = K.space ∩ L.space := by
    simpa only [add_zero, Set.image_id'] using hGspace
  refine ⟨G, hGfin, hspace, ?_⟩
  apply isCombinatorialManifoldWithBoundary_inter_of_transverse_faces K L G hK hL hdimE hspace
    (htrans := htrans)
  intro u hu
  obtain ⟨s, hs, t, ht, hsub, _⟩ := hGfaces u hu
  exact ⟨s, hs, t, ht, by simpa only [add_zero, Set.image_id'] using hsub⟩

theorem simplicialMap_eqOn_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] F) :
    EqOn (simplicialMap K A) A K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K A hs hxs,
    ← affineMap_apply_sum_smul A (sum_weights hxs), sum_weights_smul hxs]

noncomputable def affineImage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (A : E ≃ᵃ[ℝ] F) : Geometry.SimplicialComplex ℝ F := by
  classical
  refine simplicialImage K A.toAffineMap (fun s hs =>
    affineIndependent_image_of_injOn_convexHull A.toAffineMap (K.indep hs) A.injective.injOn) ?_
  intro x hx y hy hxy
  apply A.injective
  exact ((simplicialMap_eqOn_affine K A.toAffineMap) hx).symm.trans
    (hxy.trans ((simplicialMap_eqOn_affine K A.toAffineMap) hy))

open Classical in
theorem mem_affineImage_faces_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (A : E ≃ᵃ[ℝ] F) {t : Finset F} :
    t ∈ (affineImage K A).faces ↔ ∃ s ∈ K.faces, t = s.image A := Iff.rfl

theorem affineImage_faces_finite {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : E ≃ᵃ[ℝ] F) :
    (affineImage K A).faces.Finite := by
  classical
  exact simplicialImage_faces_finite _ _ _ _

theorem affineImage_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (A : E ≃ᵃ[ℝ] F) :
    (affineImage K A).space = A '' K.space := by
  classical
  exact (simplicialImage_space K A.toAffineMap _ _).trans
    (image_congr (simplicialMap_eqOn_affine K A.toAffineMap))

theorem isPLHomeomorphOn_affineImage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (A : E ≃ᵃ[ℝ] F) : IsPLHomeomorphOn A K.space (affineImage K A).space := by
  classical
  unfold affineImage
  exact (isPLHomeomorphOn_simplicialImage _ _ _ _).congr
    (simplicialMap_eqOn_affine K A.toAffineMap).symm

open Classical in
theorem exists_small_homeomorph_transverse_affineImage [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : E) (h : E → E), ‖a‖ < ε ∧ IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      (affineImage K (AffineEquiv.constVAdd ℝ E a)).space = h '' K.space ∧
      ∀ s ∈ (affineImage K (AffineEquiv.constVAdd ℝ E a)).faces, ∀ t ∈ L.faces,
        (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
          vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
  obtain ⟨a, h, ha, hh, hclose, hfix, heq, htrans⟩ :=
    exists_small_homeomorph_transverse_faces K L hU hKU hε
  let A := AffineEquiv.constVAdd ℝ E a
  have hA : (A : E → E) = fun x => x + a := by
    funext x
    change a + x = x + a
    exact add_comm _ _
  have hKA : (affineImage K A).space = h '' K.space := by
    rw [affineImage_space, hA]
    exact image_congr heq.symm
  refine ⟨a, h, ha, hh, hclose, hfix, hKA, ?_⟩
  have hspan : ∀ s : Finset E, vectorSpan ℝ ((s.image A : Finset E) : Set E) =
      vectorSpan ℝ (s : Set E) := by
    intro s
    rw [Finset.coe_image]
    change vectorSpan ℝ (A.toAffineMap '' (s : Set E)) = vectorSpan ℝ (s : Set E)
    rw [← A.toAffineMap.map_vectorSpan]
    change Submodule.map (LinearMap.id : E →ₗ[ℝ] E) (vectorSpan ℝ (s : Set E)) =
      vectorSpan ℝ (s : Set E)
    exact Submodule.map_id _
  intro s hs t ht hinter
  obtain ⟨u, hu, rfl⟩ := (mem_affineImage_faces_iff K A).mp hs
  rw [hspan]
  apply htrans u hu t ht
  have hhull : convexHull ℝ ((u.image A : Finset E) : Set E) =
      h '' convexHull ℝ (u : Set E) := by
    rw [Finset.coe_image]
    change convexHull ℝ (A.toAffineMap '' (u : Set E)) = h '' convexHull ℝ (u : Set E)
    rw [← A.toAffineMap.image_convexHull]
    apply image_congr
    intro x hx
    change A x = h x
    rw [hA]
    exact (heq (K.convexHull_subset_space hu hx)).symm
  rwa [hhull] at hinter

open Classical in
theorem exists_small_homeomorph_inter_isCombinatorialManifoldWithBoundary [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L)
    (hdimE : Module.finrank ℝ E = m + n + 1) {U : Set E}
    (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E → E) (G : Geometry.SimplicialComplex ℝ E),
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
        G.faces.Finite ∧ G.space = h '' K.space ∩ L.space ∧
          IsCombinatorialManifoldWithBoundary 1 G := by
  obtain ⟨a, h, _, hh, hclose, hfix, hKA, htrans⟩ :=
    exists_small_homeomorph_transverse_affineImage K L hU hKU hε
  let A := AffineEquiv.constVAdd ℝ E a
  let K' := affineImage K A
  have : Finite K'.faces := (affineImage_faces_finite K A).to_subtype
  have hK' : IsCombinatorialManifoldWithBoundary (m + 1) K' :=
    hK.of_isPLHomeomorphOn (isPLHomeomorphOn_affineImage K A)
  obtain ⟨G, hGfin, hGspace, hGman⟩ :=
    exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces K' L hK' hL hdimE htrans
  rw [hKA] at hGspace
  exact ⟨h, G, hh, hclose, hfix, hGfin, hGspace, hGman⟩

theorem isPLHomeomorphOn_shear [FiniteDimensional ℝ E] (ℓ : E →ₗ[ℝ] ℝ) {v : E}
    (hv : ℓ v = 0) {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineOn φ univ) :
    IsPLHomeomorphOn (fun x => x + φ (ℓ x) • v) univ univ := by
  have hℓ : IsPiecewiseAffineOn ℓ univ :=
    isPiecewiseAffineOn_of_affine ℓ.toAffineMap isOpen_univ
  have hcomp : IsPiecewiseAffineOn (fun x => φ (ℓ x)) univ := by
    change IsPiecewiseAffineOn (φ ∘ ℓ) univ
    simpa only [preimage_univ, inter_self] using hφ.comp hℓ
  have hpl : ∀ w : E, IsPiecewiseAffineOn (fun x => x + φ (ℓ x) • w) univ := by
    intro w
    exact (isPiecewiseAffineOn_id isOpen_univ).add
      (hcomp.affine_comp (LinearMap.toSpanSingleton ℝ E w).toAffineMap)
  let f : E → E := fun x => x + φ (ℓ x) • v
  let g : E → E := fun x => x + φ (ℓ x) • (-v)
  have hleft : Function.LeftInverse g f := by
    intro x
    change x + φ (ℓ x) • v + φ (ℓ (x + φ (ℓ x) • v)) • (-v) = x
    rw [map_add, map_smul, hv, smul_eq_mul, mul_zero, add_zero, smul_neg, add_neg_cancel_right]
  have hright : Function.RightInverse g f := by
    intro x
    change x + φ (ℓ x) • (-v) + φ (ℓ (x + φ (ℓ x) • (-v))) • v = x
    rw [map_add, map_smul, map_neg, hv, neg_zero, smul_eq_mul, mul_zero, add_zero, smul_neg]
    abel
  have hbij : BijOn f univ univ :=
    ⟨mapsTo_univ _ _, fun _ _ _ _ h => hleft.injective h,
      fun y _ => ⟨g y, mem_univ _, hright y⟩⟩
  refine ⟨hbij, hpl v, (hpl (-v)).congr fun y hy => ?_⟩
  exact hleft.injective ((hbij.invOn_invFunOn.2 hy).trans (hright y).symm)

open Classical in
theorem exists_isPLHomeomorphOn_straighten_rays_sub_mem [FiniteDimensional ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {u v : E} (hu : 0 < ℓ u) (hv : ℓ v < 0) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ EqOn h id (LinearMap.ker ℓ : Set E) ∧
      (∀ r : ℝ, 0 ≤ r → h (r • u) = r • u) ∧
      (∀ r : ℝ, 0 ≤ r → h (r • v) = (r * (ℓ v / ℓ u)) • u) ∧
      (∀ x y, ℓ x = 0 → h (x + y) = x + h y) ∧
      (∀ W : Submodule ℝ E, u ∈ W → v ∈ W → h '' (W : Set E) = (W : Set E)) ∧
      ∀ W : Submodule ℝ E, u ∈ W → v ∈ W → ∀ x, h x - x ∈ W := by
  let w : E := (ℓ u)⁻¹ • u - (ℓ v)⁻¹ • v
  have hw : ℓ w = 0 := by
    dsimp [w]
    rw [map_sub, map_smul, map_smul]
    change (ℓ u)⁻¹ * ℓ u - (ℓ v)⁻¹ * ℓ v = 0
    rw [inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne, sub_self]
  have hmin : IsPiecewiseAffineOn (fun r : ℝ => min r 0) univ :=
    (isPiecewiseAffineOn_id isOpen_univ).min
      (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ ℝ 0) isOpen_univ)
  let h : E → E := fun x => x + min (ℓ x) 0 • w
  have hh : IsPLHomeomorphOn h univ univ := isPLHomeomorphOn_shear ℓ hw hmin
  refine ⟨h, hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : ℓ x = 0 := hx
    change x + min (ℓ x) 0 • w = x
    rw [hx0, min_self, zero_smul, add_zero]
  · intro r hr
    change r • u + min (ℓ (r • u)) 0 • w = r • u
    rw [map_smul]
    change r • u + min (r * ℓ u) 0 • w = r • u
    rw [min_eq_right (mul_nonneg hr hu.le), zero_smul, add_zero]
  · intro r hr
    change r • v + min (ℓ (r • v)) 0 • w = (r * (ℓ v / ℓ u)) • u
    rw [map_smul]
    change r • v + min (r * ℓ v) 0 • w = (r * (ℓ v / ℓ u)) • u
    rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos hr hv.le)]
    dsimp [w]
    simp only [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hv.ne, mul_one, div_eq_mul_inv]
    abel
  · intro x y hx
    change x + y + min (ℓ (x + y)) 0 • w = x + (y + min (ℓ y) 0 • w)
    rw [map_add, hx, zero_add, add_assoc]
  · intro W huW hvW
    have hwW : w ∈ W := W.sub_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact W.add_mem hx (W.smul_mem _ hwW)
    · intro y hy
      obtain ⟨x, _, hxy⟩ := hh.bijOn.surjOn (mem_univ y)
      have hxW : x ∈ W := by
        have hy' : x + min (ℓ x) 0 • w ∈ W := by
          change x + min (ℓ x) 0 • w = y at hxy
          rw [hxy]
          exact hy
        exact (W.add_mem_iff_left (W.smul_mem (min (ℓ x) 0) hwW)).mp hy'
      exact ⟨x, hxW, hxy⟩
  · intro W huW hvW x
    have hwW : w ∈ W := W.sub_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)
    change (x + min (ℓ x) 0 • w) - x ∈ W
    simpa only [add_sub_cancel_left] using W.smul_mem (min (ℓ x) 0) hwW

open Classical in
theorem exists_isPLHomeomorphOn_straighten_rays [FiniteDimensional ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {u v : E} (hu : 0 < ℓ u) (hv : ℓ v < 0) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ EqOn h id (LinearMap.ker ℓ : Set E) ∧
      (∀ r : ℝ, 0 ≤ r → h (r • u) = r • u) ∧
      (∀ r : ℝ, 0 ≤ r → h (r • v) = (r * (ℓ v / ℓ u)) • u) ∧
      (∀ x y, ℓ x = 0 → h (x + y) = x + h y) ∧
      ∀ W : Submodule ℝ E, u ∈ W → v ∈ W → h '' (W : Set E) = (W : Set E) := by
  obtain ⟨h, hh, hfix, hru, hrv, hadd, hsubspace, -⟩ :=
    exists_isPLHomeomorphOn_straighten_rays_sub_mem ℓ hu hv
  exact ⟨h, hh, hfix, hru, hrv, hadd, hsubspace⟩

theorem exists_linearMap_eq_one_neg_of_disjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S T : Submodule ℝ V} (hdis : Disjoint S T) {u v : V} (huT : u ∈ T) (hvT : v ∈ T)
    (hu : u ≠ 0) (hv : v ≠ 0) (hnot : ∀ c : ℝ, 0 < c → v ≠ c • u) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, S ≤ LinearMap.ker ℓ ∧ ℓ u = 1 ∧ ℓ v < 0 := by
  classical
  have huS : u ∉ S := fun hus => hu (Submodule.disjoint_def.mp hdis _ hus huT)
  obtain ⟨f, hf, hfu⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℝ] ℝ) huS 1
  have hfS : S ≤ LinearMap.ker f := by
    intro x hx
    have h := congrArg (fun L : S →ₗ[ℝ] ℝ => L ⟨x, hx⟩) hf
    change f x = 0 at h
    exact h
  let P : Submodule ℝ V := S ⊔ Submodule.span ℝ {u}
  by_cases hvP : v ∈ P
  · obtain ⟨s, hs, w, hw, hswv⟩ := Submodule.mem_sup.mp hvP
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hsT : s ∈ T := by
      have heq : s = v - c • u := by rw [← hswv]; abel
      rw [heq]
      exact T.sub_mem hvT (T.smul_mem _ huT)
    have hs0 := Submodule.disjoint_def.mp hdis _ hs hsT
    rw [hs0, zero_add] at hswv
    have hcne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hswv
      exact hv hswv.symm
    have hcle : c ≤ 0 := le_of_not_gt fun hc => hnot c hc hswv.symm
    refine ⟨f, hfS, hfu, ?_⟩
    rw [← hswv, map_smul, hfu]
    change c * 1 < 0
    simpa only [mul_one] using lt_of_le_of_ne hcle hcne
  · obtain ⟨g, hg, hgv⟩ := LinearMap.exists_extend_of_notMem (f.domRestrict P) hvP (-1)
    have hgP : ∀ x ∈ P, g x = f x := by
      intro x hx
      exact congrArg (fun L : P →ₗ[ℝ] ℝ => L ⟨x, hx⟩) hg
    refine ⟨g, ?_, ?_, by rw [hgv]; norm_num⟩
    · intro x hx
      have hfx : f x = 0 := hfS hx
      change g x = 0
      rw [hgP x (Submodule.mem_sup_left hx), hfx]
    · rw [hgP u (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))), hfu]

open Classical in
theorem exists_isPLHomeomorphOn_straighten_two_halfSpaces_sub_mem [FiniteDimensional ℝ E]
    {S T : Submodule ℝ E} (hdis : Disjoint S T) {u v : E} (huT : u ∈ T) (hvT : v ∈ T)
    (hu : u ≠ 0) (hv : v ≠ 0) (hnot : ∀ c : ℝ, 0 < c → v ≠ c • u) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ EqOn h id (S : Set E) ∧
      h '' (T : Set E) = (T : Set E) ∧
      h '' ({x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • u} ∪
        {x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • v}) =
          (S ⊔ Submodule.span ℝ {u} : Submodule ℝ E) ∧ ∀ x, h x - x ∈ T := by
  obtain ⟨ℓ, hℓS, hℓu, hℓv⟩ := exists_linearMap_eq_one_neg_of_disjoint hdis huT hvT hu hv hnot
  have hℓupos : 0 < ℓ u := by rw [hℓu]; norm_num
  obtain ⟨h, hh, hfix, hru, hrv, hadd, hsubspace, hsub⟩ :=
    exists_isPLHomeomorphOn_straighten_rays_sub_mem ℓ hℓupos hℓv
  have huform : ∀ s ∈ S, ∀ r : ℝ, 0 ≤ r → h (s + r • u) = s + r • u := by
    intro s hs r hr
    rw [hadd s (r • u) (hℓS hs), hru r hr]
  have hvform : ∀ s ∈ S, ∀ r : ℝ, 0 ≤ r → h (s + r • v) = s + (r * ℓ v) • u := by
    intro s hs r hr
    rw [hadd s (r • v) (hℓS hs), hrv r hr, hℓu, div_one]
  refine ⟨h, hh, hfix.mono hℓS, hsubspace T huT hvT, ?_, hsub T huT hvT⟩
  have huP : u ∈ S ⊔ Submodule.span ℝ {u} :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨s, hs, r, hr, rfl⟩ | ⟨s, hs, r, hr, rfl⟩
    · rw [huform s hs r hr]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hs) (Submodule.smul_mem _ _ huP)
    · rw [hvform s hs r hr]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hs) (Submodule.smul_mem _ _ huP)
  · intro x hx
    obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    by_cases hr : 0 ≤ r
    · exact ⟨s + r • u, Or.inl ⟨s, hs, r, hr, rfl⟩, (huform s hs r hr).trans hsw⟩
    · have hrc : 0 ≤ r / ℓ v := div_nonneg_of_nonpos (le_of_not_ge hr) hℓv.le
      refine ⟨s + (r / ℓ v) • v, Or.inr ⟨s, hs, r / ℓ v, hrc, rfl⟩, ?_⟩
      rw [hvform s hs _ hrc, div_mul_cancel₀ _ hℓv.ne]
      exact hsw

open Classical in
theorem exists_isPLHomeomorphOn_straighten_two_halfSpaces [FiniteDimensional ℝ E]
    {S T : Submodule ℝ E} (hdis : Disjoint S T) {u v : E} (huT : u ∈ T) (hvT : v ∈ T)
    (hu : u ≠ 0) (hv : v ≠ 0) (hnot : ∀ c : ℝ, 0 < c → v ≠ c • u) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ EqOn h id (S : Set E) ∧
      h '' (T : Set E) = (T : Set E) ∧
      h '' ({x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • u} ∪
        {x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • v}) =
          (S ⊔ Submodule.span ℝ {u} : Submodule ℝ E) := by
  obtain ⟨h, hh, hfix, hT, hfold, -⟩ :=
    exists_isPLHomeomorphOn_straighten_two_halfSpaces_sub_mem hdis huT hvT hu hv hnot
  exact ⟨h, hh, hfix, hT, hfold⟩

theorem eventually_mem_halfSpaces_iff_exists_pos_smul_mem [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (ℓ : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) {x : E}
    (hx : ∀ i, ℓ i x ≤ b i) :
    ∀ᶠ y in 𝓝 x, (∀ i, ℓ i y ≤ b i) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ i, ℓ i (x + r • (y - x)) ≤ b i := by
  have hopen : IsOpen (⋂ i : {j // ℓ j x < b j}, {y | ℓ i.val y < b i.val}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (ℓ i.val).continuous_of_finiteDimensional
      continuous_const
  have hxin : x ∈ ⋂ i : {j // ℓ j x < b j}, {y | ℓ i.val y < b i.val} :=
    mem_iInter.mpr fun i => i.property
  apply Filter.mem_of_superset (hopen.mem_nhds hxin)
  intro y hy
  constructor
  · intro hyall
    exact ⟨1, one_pos, by simpa only [one_smul, add_sub_cancel] using hyall⟩
  · rintro ⟨r, hr, hmem⟩ i
    rcases lt_or_eq_of_le (hx i) with hi | hi
    · exact (mem_iInter.mp hy ⟨i, hi⟩).le
    · have hbound := hmem i
      rw [map_add, map_smul, map_sub, hi] at hbound
      change b i + r * (ℓ i y - b i) ≤ b i at hbound
      nlinarith

theorem IsHPolytope.eventually_mem_iff_exists_pos_smul_mem [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsHPolytope P) {x : E} (hx : x ∈ P) :
    ∀ᶠ y in 𝓝 x, y ∈ P ↔ ∃ r : ℝ, 0 < r ∧ x + r • (y - x) ∈ P := by
  obtain ⟨_, ι, hι, ℓ, b, rfl⟩ := hP
  have := hι
  exact eventually_mem_halfSpaces_iff_exists_pos_smul_mem ℓ b hx

theorem exists_pos_smul_mem_convexHull_iff_mem_vectorSpan {s : Finset E} {x d : E}
    (hx : x ∈ openSimplex s) :
    (∃ r : ℝ, 0 < r ∧ x + r • d ∈ convexHull ℝ (s : Set E)) ↔
      d ∈ vectorSpan ℝ (s : Set E) := by
  constructor
  · rintro ⟨r, hr, hmem⟩
    have hdir : r • d ∈ vectorSpan ℝ (s : Set E) := by
      simpa only [direction_affineSpan, vsub_eq_sub, add_sub_cancel_left] using
        AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hmem)
          (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hx))
    have h := Submodule.smul_mem _ r⁻¹ hdir
    simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h
  · intro hd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (eventually_mem_openSimplex_of_mem_vectorSpan hx hd)
    have hpos : 0 < ε / 2 := by positivity
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
      linarith
    exact ⟨ε / 2, hpos, openSimplex_subset_convexHull _ (hball hmem)⟩

theorem eventually_mem_convexHull_iff_sub_mem_vectorSpan [FiniteDimensional ℝ E]
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E} (hx : x ∈ openSimplex s) :
    ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ (s : Set E) ↔ y - x ∈ vectorSpan ℝ (s : Set E) := by
  have hlocal := (isHPolytope_convexHull_of_affineIndependent s
    hs).eventually_mem_iff_exists_pos_smul_mem
    (openSimplex_subset_convexHull _ hx)
  filter_upwards [hlocal] with y hy
  exact hy.trans (exists_pos_smul_mem_convexHull_iff_mem_vectorSpan hx)

open Classical in
theorem exists_pos_smul_mem_convexHull_insert_iff {s : Finset E} {x w d : E}
    (hx : x ∈ openSimplex s) (hw : w ∉ s) :
    (∃ r : ℝ, 0 < r ∧ x + r • d ∈ convexHull ℝ ((insert w s : Finset E) : Set E)) ↔
      ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ t : ℝ, 0 ≤ t ∧ d = z + t • (w - x) := by
  constructor
  · rintro ⟨r, hr, hmem⟩
    rcases exists_combo_of_mem_convexHull_insert hw hmem with hq | ⟨p, hp, c, hc, hc1, hq⟩
    · refine ⟨0, Submodule.zero_mem _, r⁻¹, (inv_pos.mpr hr).le, ?_⟩
      have hrd : r • d = w - x := by rw [← hq, add_sub_cancel_left]
      rw [zero_add, ← hrd, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · have hpdir : p - x ∈ vectorSpan ℝ (s : Set E) := by
        simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (convexHull_subset_affineSpan _ hp)
          (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hx))
      have hrd : r • d = c • (p - x) + (1 - c) • (w - x) := by
        calc
          r • d = (x + r • d) - x := by abel
          _ = (w + c • (p - w)) - x := by rw [hq]
          _ = c • (p - x) + (1 - c) • (w - x) := by module
      refine ⟨(c / r) • (p - x), Submodule.smul_mem _ _ hpdir,
        (1 - c) / r, div_nonneg (sub_nonneg.mpr hc1) hr.le, ?_⟩
      calc
        d = r⁻¹ • (r • d) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        _ = (c / r) • (p - x) + ((1 - c) / r) • (w - x) := by
          rw [hrd]
          simp only [smul_add, smul_smul, div_eq_inv_mul]
  · rintro ⟨z, hz, t, ht, hd⟩
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · have hdz : d = z := by rw [← ht0, zero_smul, add_zero] at hd; exact hd
      obtain ⟨r, hr, hmem⟩ := (exists_pos_smul_mem_convexHull_iff_mem_vectorSpan hx).mpr (hdz ▸ hz)
      refine ⟨r, hr, convexHull_mono ?_ hmem⟩
      exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
    · have hray := eventually_mem_openSimplex_insert_of_mem_vectorSpan hx
        (Submodule.smul_mem _ t⁻¹ hz) hw
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hray
      have hpos : 0 < ε / 2 := by positivity
      have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
        simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
        linarith
      have hq := openSimplex_subset_convexHull _ (hball hmem hpos)
      have hd' : d = t • (w - x + t⁻¹ • z) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul, add_comm]
        exact hd
      refine ⟨(ε / 2) / t, div_pos hpos htpos, ?_⟩
      rw [hd', smul_smul, div_mul_cancel₀ _ htpos.ne']
      exact hq

open Classical in
theorem eventually_mem_convexHull_insert_iff [FiniteDimensional ℝ E] {s : Finset E} {w x : E}
    (hs : AffineIndependent ℝ ((↑) : ↥(insert w s : Finset E) → E))
    (hx : x ∈ openSimplex s) (hw : w ∉ s) :
    ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) ↔
      ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ t : ℝ, 0 ≤ t ∧ y - x = z + t • (w - x) := by
  have hxmem : x ∈ convexHull ℝ ((insert w s : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      (openSimplex_subset_convexHull _ hx)
  have hlocal := (isHPolytope_convexHull_of_affineIndependent (insert w s)
    hs).eventually_mem_iff_exists_pos_smul_mem hxmem
  filter_upwards [hlocal] with y hy
  exact hy.trans (exists_pos_smul_mem_convexHull_insert_iff hx hw)

theorem eventually_mem_space_iff_mem_coface (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex s) :
    ∀ᶠ y in 𝓝 x, y ∈ K.space ↔
      ∃ u ∈ K.faces, s ⊆ u ∧ y ∈ convexHull ℝ (u : Set E) := by
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (closedStar_mem_nhdsWithin K
    x)
  filter_upwards [hU] with y hy
  constructor
  · intro hyK
    have hstar := hUsub ⟨hy, hyK⟩
    obtain ⟨u, ⟨hu, hxu⟩, hyu⟩ := mem_iUnion₂.mp hstar
    exact ⟨u, hu, face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxu, hyu⟩
  · rintro ⟨u, hu, _, hyu⟩
    exact K.convexHull_subset_space hu hyu

theorem eventually_mem_space_iff_sub_mem_vectorSpan [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card) {x : E} (hx : x ∈ openSimplex s) :
    ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y - x ∈ vectorSpan ℝ (s : Set E) := by
  filter_upwards [eventually_mem_space_iff_mem_coface K hs hx,
    eventually_mem_convexHull_iff_sub_mem_vectorSpan (K.indep hs) hx] with y hcoface hsimplex
  constructor
  · intro hy
    obtain ⟨u, hu, hsu, hyu⟩ := hcoface.mp hy
    have hus : u = s := (Finset.eq_of_subset_of_card_le hsu (hmax u hu hsu)).symm
    exact hsimplex.mp (hus ▸ hyu)
  · intro hy
    exact K.convexHull_subset_space hs (hsimplex.mpr hy)

open Classical in
theorem eventually_mem_space_iff_mem_codimension_one_cone [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (hcoface : ∃ w, w ∉ s ∧ insert w s ∈ K.faces) {x : E} (hx : x ∈ openSimplex s) :
    ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ ∃ w, w ∉ s ∧ insert w s ∈ K.faces ∧
      ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ r : ℝ, 0 ≤ r ∧ y - x = z + r • (w - x) := by
  let A : Set E := {w | w ∉ s ∧ insert w s ∈ K.faces}
  have hAfin : A.Finite := by
    apply ((Set.toFinite K.faces).biUnion fun u _ => u.finite_toSet).subset
    intro w hw
    exact mem_biUnion hw.2 (Finset.mem_insert_self _ _)
  have : Finite A := hAfin.to_subtype
  have hall : ∀ᶠ y in 𝓝 x, ∀ w : A,
      y ∈ convexHull ℝ ((insert (w : E) s : Finset E) : Set E) ↔
        ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ r : ℝ, 0 ≤ r ∧ y - x = z + r • ((w : E) - x) :=
    Filter.eventually_all.mpr fun w => eventually_mem_convexHull_insert_iff
      (K.indep w.property.2) hx w.property.1
  filter_upwards [eventually_mem_space_iff_mem_coface K hs hx,
    eventually_mem_convexHull_iff_sub_mem_vectorSpan (K.indep hs) hx, hall] with y hlocal hbase hall
  constructor
  · intro hy
    obtain ⟨u, hu, hsu, hyu⟩ := hlocal.mp hy
    by_cases hus : u = s
    · obtain ⟨w, hw, hws⟩ := hcoface
      refine ⟨w, hw, hws, y - x, hbase.mp (hus ▸ hyu), 0, le_rfl, ?_⟩
      rw [zero_smul, add_zero]
    · have hlt : s.card < u.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsu, Ne.symm hus⟩)
      have hubound := hbound u hu hsu
      have hcard : s.card + 1 = u.card := by omega
      obtain ⟨w, hw, hwu⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsu, hcard⟩
      have hws : insert w s ∈ K.faces := hwu.symm ▸ hu
      exact ⟨w, hw, hws, (hall ⟨w, hw, hws⟩).mp (hwu.symm ▸ hyu)⟩
  · rintro ⟨w, hw, hws, hcone⟩
    exact K.convexHull_subset_space hws ((hall ⟨w, hw, hws⟩).mpr hcone)

theorem not_pos_smul_of_eventually_mem_distinct_openSimplex (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ≠ t) {x u v : E}
    (hu : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • u ∈ openSimplex s)
    (hv : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • v ∈ openSimplex t) :
    ∀ c : ℝ, 0 < c → v ≠ c • u := by
  intro c hc heq
  have htend : Filter.Tendsto (fun r : ℝ => r / c) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using (continuous_id.div_const c).tendsto 0
  have hfalse : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → False := by
    filter_upwards [hu, htend.eventually hv] with r hru hrv hr
    have hvt := hrv (div_pos hr hc)
    rw [heq, smul_smul, div_mul_cancel₀ _ hc.ne'] at hvt
    exact hst (face_eq_of_mem_openSimplex K hs ht (hru hr) hvt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hfalse
  have hpos : 0 < ε / 2 := by positivity
  have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
    linarith
  exact hball hmem hpos

theorem halfSpace_eq_of_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) {u v : V} (huv : u - v ∈ S) :
    {x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • u} =
      {x | ∃ s ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = s + r • v} := by
  ext x
  constructor
  · rintro ⟨s, hs, r, hr, rfl⟩
    refine ⟨s + r • (u - v), S.add_mem hs (S.smul_mem _ huv), r, hr, ?_⟩
    module
  · rintro ⟨s, hs, r, hr, rfl⟩
    refine ⟨s - r • (u - v), S.sub_mem hs (S.smul_mem _ huv), r, hr, ?_⟩
    module

open Classical in
theorem exists_isPLHomeomorphOn_linearize_coface_pair_sub_mem [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hbound : ∀ t ∈ K.faces, s ⊆ t → t.card ≤ s.card + 1) {x a b : E}
    (hx : x ∈ openSimplex s) (hab : a ≠ b)
    (hpair : {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b}) (T : Submodule ℝ E)
    (hcompl : IsCompl (vectorSpan ℝ (s : Set E)) T) :
    ∃ (u : E) (h : E → E), u ∈ T ∧ u ≠ 0 ∧ IsPLHomeomorphOn h univ univ ∧ h x = 0 ∧
      (∀ y, y - x ∈ T ↔ h y ∈ T) ∧
      (∀ᶠ y in 𝓝 x, y ∈ K.space ↔ h y ∈ vectorSpan ℝ (s : Set E) ⊔ Submodule.span ℝ {u}) ∧
      ∀ y, h y - (y - x) ∈ T := by
  have ha : a ∉ s ∧ insert a s ∈ K.faces := by
    change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [hpair]
    exact Set.mem_insert a _
  have hb : b ∉ s ∧ insert b s ∈ K.faces := by
    change b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
    rw [hpair]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
  obtain ⟨u, huT, hu, hau, hru⟩ := exists_direction_into_simplex_of_transverse_submodule hx
    (notMem_affineSpan_of_affineIndependent_insert ha.1 (K.indep ha.2)) T hcompl.sup_eq_top
  obtain ⟨v, hvT, hv, hbv, hrv⟩ := exists_direction_into_simplex_of_transverse_submodule hx
    (notMem_affineSpan_of_affineIndependent_insert hb.1 (K.indep hb.2)) T hcompl.sup_eq_top
  have hfaces : insert a s ≠ insert b s := by
    intro heq
    have hamem : a ∈ insert b s := heq ▸ Finset.mem_insert_self a s
    rcases Finset.mem_insert.mp hamem with heq | has
    · exact hab heq
    · exact ha.1 has
  have hnot := not_pos_smul_of_eventually_mem_distinct_openSimplex K ha.2 hb.2 hfaces hru hrv
  obtain ⟨F, hF, hfix, hFT, hFcone, hFdiff⟩ :=
    exists_isPLHomeomorphOn_straighten_two_halfSpaces_sub_mem
    hcompl.disjoint huT hvT hu hv hnot
  let C : E → Set E := fun d =>
    {q | ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ r : ℝ, 0 ≤ r ∧ q = z + r • d}
  have hCa : C (a - x) = C u := halfSpace_eq_of_sub_mem _ hau
  have hCb : C (b - x) = C v := halfSpace_eq_of_sub_mem _ hbv
  have hlocal : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y - x ∈ C u ∪ C v := by
    filter_upwards [eventually_mem_space_iff_mem_codimension_one_cone K hs hbound ⟨a, ha⟩ hx]
      with y hy
    constructor
    · intro hyK
      obtain ⟨w, hws, hwface, hcone⟩ := hy.mp hyK
      have hwm : w ∈ {z | z ∉ s ∧ insert z s ∈ K.faces} := ⟨hws, hwface⟩
      rw [hpair] at hwm
      rcases hwm with rfl | hwb
      · exact Or.inl (hCa ▸ hcone)
      · have hwb' : w = b := hwb
        subst w
        exact Or.inr (hCb ▸ hcone)
    · intro hyC
      apply hy.mpr
      rcases hyC with hyu | hyv
      · refine ⟨a, ha.1, ha.2, ?_⟩
        change y - x ∈ C (a - x)
        rwa [hCa]
      · refine ⟨b, hb.1, hb.2, ?_⟩
        change y - x ∈ C (b - x)
        rwa [hCb]
  have hFinj : Function.Injective F := fun p q hpq => hF.bijOn.injOn (mem_univ p) (mem_univ q) hpq
  have hmem : ∀ (P : Set E) (y : E), F y ∈ F '' P ↔ y ∈ P := by
    intro P y
    constructor
    · rintro ⟨z, hz, heq⟩
      exact hFinj heq ▸ hz
    · exact fun hy => ⟨y, hy, rfl⟩
  let h : E → E := fun y => F (y - x)
  have hh : IsPLHomeomorphOn h univ univ := by
    have hcomp := (isPLHomeomorphOn_add_const (-x)).trans hF
    apply hcomp.congr
    intro y _
    change F (y - x) = F (y + -x)
    rw [sub_eq_add_neg]
  refine ⟨u, h, huT, hu, hh, ?_, ?_, ?_, fun y => hFdiff (y - x)⟩
  · change F (x - x) = 0
    rw [sub_self]
    exact hfix (Submodule.zero_mem _)
  · intro y
    change y - x ∈ T ↔ F (y - x) ∈ T
    have hm := hmem (T : Set E) (y - x)
    rw [hFT] at hm
    exact hm.symm
  · filter_upwards [hlocal] with y hy
    change (y ∈ K.space) ↔ F (y - x) ∈ vectorSpan ℝ (s : Set E) ⊔ Submodule.span ℝ {u}
    have hFcone' : F '' (C u ∪ C v) =
        (vectorSpan ℝ (s : Set E) ⊔ Submodule.span ℝ {u} : Submodule ℝ E) := hFcone
    have hm := hmem (C u ∪ C v) (y - x)
    rw [hFcone'] at hm
    exact hy.trans hm.symm

open Classical in
theorem exists_isPLHomeomorphOn_linearize_coface_pair [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hbound : ∀ t ∈ K.faces, s ⊆ t → t.card ≤ s.card + 1) {x a b : E}
    (hx : x ∈ openSimplex s) (hab : a ≠ b)
    (hpair : {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b}) (T : Submodule ℝ E)
    (hcompl : IsCompl (vectorSpan ℝ (s : Set E)) T) :
    ∃ (u : E) (h : E → E), u ∈ T ∧ u ≠ 0 ∧ IsPLHomeomorphOn h univ univ ∧ h x = 0 ∧
      (∀ y, y - x ∈ T ↔ h y ∈ T) ∧
      ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ h y ∈ vectorSpan ℝ (s : Set E) ⊔ Submodule.span ℝ {u} := by
  obtain ⟨u, h, huT, hu, hh, hhx, hT, hlocal, -⟩ :=
    exists_isPLHomeomorphOn_linearize_coface_pair_sub_mem K hs hbound hx hab hpair T hcompl
  exact ⟨u, h, huT, hu, hh, hhx, hT, hlocal⟩

open Classical in
theorem exists_isPLHomeomorphOn_linearize_codimension_one [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = n + 1) {x : E} (hx : x ∈ openSimplex s) (T : Submodule ℝ E)
    (hcompl : IsCompl (vectorSpan ℝ (s : Set E)) T) :
    ∃ (u : E) (h : E → E), u ∈ T ∧ u ≠ 0 ∧ IsPLHomeomorphOn h univ univ ∧ h x = 0 ∧
      (∀ y, y - x ∈ T ↔ h y ∈ T) ∧
      ((∀ᶠ y in 𝓝 x, y ∈ K.space ↔ h y ∈ vectorSpan ℝ (s : Set E) ⊔ Submodule.span ℝ {u}) ∨
        ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ ∃ z ∈ vectorSpan ℝ (s : Set E),
          ∃ r : ℝ, 0 ≤ r ∧ h y = z + r • u) := by
  have hbound : ∀ t ∈ K.faces, s ⊆ t → t.card ≤ s.card + 1 := by
    intro t ht _
    rw [hcard]
    exact hK.card_le K ht
  rcases hK.codimension_one_cofaces K hs hcard with ⟨a, ha⟩ | ⟨a, b, hab, habset⟩
  · have hac : a ∉ s ∧ insert a s ∈ K.faces := by
      change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
      rw [ha]
      exact Set.mem_singleton a
    obtain ⟨u, huT, hu, hau, _⟩ := exists_direction_into_simplex_of_transverse_submodule hx
      (notMem_affineSpan_of_affineIndependent_insert hac.1 (K.indep hac.2)) T hcompl.sup_eq_top
    let C : E → Set E := fun d =>
      {q | ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ r : ℝ, 0 ≤ r ∧ q = z + r • d}
    have hCa : C (a - x) = C u := halfSpace_eq_of_sub_mem _ hau
    have hh : IsPLHomeomorphOn (fun y : E => y - x) univ univ := by
      simpa only [sub_eq_add_neg] using isPLHomeomorphOn_add_const (-x)
    refine ⟨u, fun y => y - x, huT, hu, hh, sub_self x, fun _ => Iff.rfl, Or.inr ?_⟩
    filter_upwards [eventually_mem_space_iff_mem_codimension_one_cone K hs hbound ⟨a, hac⟩ hx]
      with y hy
    change (y ∈ K.space) ↔ y - x ∈ C u
    rw [← hCa]
    constructor
    · intro hyK
      obtain ⟨w, hw, hwface, hcone⟩ := hy.mp hyK
      have hwm : w ∈ {z | z ∉ s ∧ insert z s ∈ K.faces} := ⟨hw, hwface⟩
      rw [ha] at hwm
      have hwa : w = a := hwm
      subst w
      exact hcone
    · intro hcone
      exact hy.mpr ⟨a, hac.1, hac.2, hcone⟩
  · obtain ⟨u, h, huT, hu, hh, hhx, hT, hlocal⟩ :=
      exists_isPLHomeomorphOn_linearize_coface_pair K hs hbound hx hab habset T hcompl
    exact ⟨u, h, huT, hu, hh, hhx, hT, Or.inl hlocal⟩

theorem exists_linearMap_eq_one_halfSpace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) {u : V} (hu : u ∉ S) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, S ≤ LinearMap.ker ℓ ∧ ℓ u = 1 ∧
      ∀ x, (∃ z ∈ S, ∃ r : ℝ, 0 ≤ r ∧ x = z + r • u) ↔
        x ∈ S ⊔ Submodule.span ℝ {u} ∧ 0 ≤ ℓ x := by
  obtain ⟨ℓ, hℓ, hℓu⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℝ] ℝ) hu 1
  have hker : S ≤ LinearMap.ker ℓ := by
    intro x hx
    exact congrArg (fun L : S →ₗ[ℝ] ℝ => L ⟨x, hx⟩) hℓ
  have heval : ∀ z ∈ S, ∀ r : ℝ, ℓ (z + r • u) = r := by
    intro z hz r
    have hz0 : ℓ z = 0 := hker hz
    rw [map_add, map_smul, hz0, hℓu, smul_eq_mul, mul_one, zero_add]
  refine ⟨ℓ, hker, hℓu, fun x => ?_⟩
  constructor
  · rintro ⟨z, hz, r, hr, rfl⟩
    refine ⟨Submodule.add_mem _ (Submodule.mem_sup_left hz)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton
        u)))), ?_⟩
    rw [heval z hz r]
    exact hr
  · rintro ⟨hx, hpos⟩
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hr : 0 ≤ r := by rwa [← hzw, heval z hz r] at hpos
    exact ⟨z, hz, r, hr, hzw.symm⟩

def HasPLCrossingAt (A B : Set E) (x : E) : Prop :=
  ∃ (U V : Set E) (h : E → E) (P Q : Submodule ℝ E) (α β : E →ₗ[ℝ] ℝ),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
      Module.finrank ℝ P = 2 ∧ Module.finrank ℝ Q = 2 ∧
      Module.finrank ℝ (P ⊓ Q : Submodule ℝ E) = 1 ∧ P ⊔ Q = ⊤ ∧
      (α = 0 ∨ ∃ u ∈ P ⊓ Q, α u ≠ 0) ∧ (β = 0 ∨ ∃ u ∈ P ⊓ Q, β u ≠ 0) ∧
      (α = 0 ∨ β = 0) ∧ ∀ᶠ y in 𝓝 x,
        (y ∈ A ↔ h y ∈ P ∧ 0 ≤ α (h y)) ∧ (y ∈ B ↔ h y ∈ Q ∧ 0 ≤ β (h y))

theorem HasPLCrossingAt.symm {A B : Set E} {x : E} (hAB : HasPLCrossingAt A B x) :
    HasPLCrossingAt B A x := by
  obtain ⟨U, V, h, P, Q, α, β, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, hα, hβ, hzero, hlocal⟩ := hAB
  refine ⟨U, V, h, Q, P, β, α, hU, hV, hxU, hh, hhx, hQ, hP, ?_, ?_, ?_, ?_, hzero.symm, ?_⟩
  · exact (congrArg (fun R : Submodule ℝ E => Module.finrank ℝ R) (inf_comm Q P)).trans hI
  · simpa only [sup_comm] using hsup
  · simpa only [inf_comm] using hβ
  · simpa only [inf_comm] using hα
  · filter_upwards [hlocal] with y hy
    exact hy.symm

open Classical in
theorem hasPLCrossingAt_of_codimension_one [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 3) {x : E} (hxs : x ∈ openSimplex s)
    (hxt : x ∈ openSimplex t)
    (hcompl : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))) :
    HasPLCrossingAt K.space L.space x := by
  let S := vectorSpan ℝ (s : Set E)
  let T := vectorSpan ℝ (t : Set E)
  have hSdim : Module.finrank ℝ S = 1 := by
    have h := (K.indep hs).finrank_vectorSpan (show Fintype.card s = 1 + 1 by
      simpa only [Fintype.card_coe] using hsc)
    have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext y; simp
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) = 1 at h
    rwa [hrange] at h
  have hTdim : Module.finrank ℝ T = 2 := by
    have h := (L.indep ht).finrank_vectorSpan (show Fintype.card t = 2 + 1 by
      simpa only [Fintype.card_coe] using htc)
    have hrange : Set.range ((↑) : t → E) = (t : Set E) := by ext y; simp
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) = 2 at h
    rwa [hrange] at h
  have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
    intro u hu _
    rw [htc]
    exact hL.card_le L hu
  obtain ⟨u, h, huT, hu, hh, hhx, hT, hmodel⟩ :=
    exists_isPLHomeomorphOn_linearize_codimension_one K hK hs hsc hxs T hcompl
  have huS : u ∉ S := fun h => hu (Submodule.disjoint_def.mp hcompl.disjoint _ h huT)
  let P : Submodule ℝ E := S ⊔ Submodule.span ℝ {u}
  have huP : u ∈ P := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
  have hspan1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E)) = 1 := finrank_span_singleton hu
  have hI0 : Module.finrank ℝ (S ⊓ Submodule.span ℝ {u} : Submodule ℝ E) = 0 :=
    Submodule.finrank_eq_zero.mpr (disjoint_iff.mp (Submodule.disjoint_span_singleton_of_notMem
      huS))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℝ {u})
  have hPdim : Module.finrank ℝ P = 2 := by
    change Module.finrank ℝ P + Module.finrank ℝ (S ⊓ Submodule.span ℝ {u} : Submodule ℝ E) =
      Module.finrank ℝ S + Module.finrank ℝ (Submodule.span ℝ ({u} : Set E)) at hdim
    omega
  have hPQT : P ⊔ T = ⊤ := by
    apply top_unique
    rw [← hcompl.sup_eq_top]
    exact sup_le_sup le_sup_left le_rfl
  have hdimPT := Submodule.finrank_sup_add_finrank_inf_eq P T
  rw [hPQT] at hdimPT
  have hIdim : Module.finrank ℝ (P ⊓ T : Submodule ℝ E) = 1 := by
    have hdim' : Module.finrank ℝ E + Module.finrank ℝ (P ⊓ T : Submodule ℝ E) =
        Module.finrank ℝ P + Module.finrank ℝ T := by simpa using hdimPT
    omega
  have hLmodel : ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ h y ∈ T := by
    filter_upwards [eventually_mem_space_iff_sub_mem_vectorSpan L ht htmax hxt] with y hy
    exact hy.trans (hT y)
  rcases hmodel with hfull | hhalf
  · refine ⟨univ, univ, h, P, T, 0, 0, isOpen_univ, isOpen_univ, mem_univ x,
      hh, hhx, hPdim, hTdim, hIdim, hPQT, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    filter_upwards [hfull, hLmodel] with y hyK hyL
    constructor
    · simpa only [LinearMap.zero_apply, le_refl, and_true] using hyK
    · simpa only [LinearMap.zero_apply, le_refl, and_true] using hyL
  · obtain ⟨ℓ, _, hℓu, hℓmodel⟩ := exists_linearMap_eq_one_halfSpace S huS
    have hℓne : ℓ u ≠ 0 := by rw [hℓu]; norm_num
    refine ⟨univ, univ, h, P, T, ℓ, 0, isOpen_univ, isOpen_univ, mem_univ x,
      hh, hhx, hPdim, hTdim, hIdim, hPQT, Or.inr ⟨u, ⟨huP, huT⟩, hℓne⟩,
        Or.inl rfl, Or.inr rfl, ?_⟩
    filter_upwards [hhalf, hLmodel] with y hyK hyL
    constructor
    · exact hyK.trans (hℓmodel (h y))
    · simpa only [LinearMap.zero_apply, le_refl, and_true] using hyL

open Classical in
theorem hasPLCrossingAt_of_transverse_face [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    {x : E} (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t)
    (hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    HasPLCrossingAt K.space L.space x := by
  have hfaceRank : ∀ (P : Geometry.SimplicialComplex ℝ E) (u : Finset E), u ∈ P.faces →
      Module.finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 = u.card := by
    intro P u hu
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_faces hu
    have : Nonempty u := ⟨⟨v, hv⟩⟩
    have hrange : Set.range ((↑) : u → E) = (u : Set E) := by ext y; simp
    have h := (P.indep hu).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : u → E))) + 1 = Fintype.card u at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hsRank := hfaceRank K s hs
  have htRank := hfaceRank L t ht
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  rw [hst] at hdim
  have hdim' : Module.finrank ℝ E +
      Module.finrank ℝ (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) =
        Module.finrank ℝ (vectorSpan ℝ (s : Set E)) +
          Module.finrank ℝ (vectorSpan ℝ (t : Set E)) := by simpa using hdim
  have hsbound := hK.card_le K hs
  have htbound := hL.card_le L ht
  have hcases : (s.card = 2 ∧ t.card = 3) ∨ (s.card = 3 ∧ t.card = 2) ∨
      (s.card = 3 ∧ t.card = 3) := by omega
  rcases hcases with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    exact hasPLCrossingAt_of_codimension_one K L hK hL hdimE hs ht hsc htc hxs hxt
      (IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst)
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    exact (hasPLCrossingAt_of_codimension_one L K hL hK hdimE ht hs htc hsc hxt hxs
      (IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst).symm).symm
  · have hSdim : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = 2 := by omega
    have hTdim : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) = 2 := by omega
    have hIdim : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 1 := by omega
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    have hh : IsPLHomeomorphOn (fun y : E => y - x) univ univ := by
      simpa only [sub_eq_add_neg] using isPLHomeomorphOn_add_const (-x)
    refine ⟨univ, univ, fun y => y - x, vectorSpan ℝ (s : Set E), vectorSpan ℝ (t : Set E),
      0, 0, isOpen_univ, isOpen_univ, mem_univ x, hh, sub_self x, hSdim, hTdim, hIdim, hst,
        Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    filter_upwards [eventually_mem_space_iff_sub_mem_vectorSpan K hs hsmax hxs,
      eventually_mem_space_iff_sub_mem_vectorSpan L ht htmax hxt] with y hyK hyL
    constructor
    · simpa only [LinearMap.zero_apply, le_refl, and_true] using hyK
    · simpa only [LinearMap.zero_apply, le_refl, and_true] using hyL

open Classical in
theorem hasPLCrossingAt_of_transverse_faces [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3)
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤)
    {x : E} (hx : x ∈ K.space ∩ L.space) : HasPLCrossingAt K.space L.space x := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx.1
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openSimplex L hx.2
  have hst := htrans s hs t ht ⟨x, openSimplex_subset_convexHull _ hxs,
    openSimplex_subset_convexHull _ hxt⟩
  exact hasPLCrossingAt_of_transverse_face K L hK hL hdimE hs ht hxs hxt hst

open Classical in
theorem exists_small_homeomorph_generalPosition [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E → E) (G : Geometry.SimplicialComplex ℝ E),
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
        G.faces.Finite ∧ G.space = h '' K.space ∩ L.space ∧
          IsCombinatorialManifoldWithBoundary 1 G ∧
          ∀ x ∈ h '' K.space ∩ L.space, HasPLCrossingAt (h '' K.space) L.space x := by
  obtain ⟨a, h, _, hh, hclose, hfix, hKA, htrans⟩ :=
    exists_small_homeomorph_transverse_affineImage K L hU hKU hε
  let A := AffineEquiv.constVAdd ℝ E a
  let K' := affineImage K A
  have : Finite K'.faces := (affineImage_faces_finite K A).to_subtype
  have hK' : IsCombinatorialManifoldWithBoundary 2 K' :=
    hK.of_isPLHomeomorphOn (isPLHomeomorphOn_affineImage K A)
  obtain ⟨G, hGfin, hGspace, hGman⟩ :=
    exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces K' L hK' hL hdimE htrans
  rw [hKA] at hGspace
  refine ⟨h, G, hh, hclose, hfix, hGfin, hGspace, hGman, ?_⟩
  intro x hx
  have hx' : x ∈ K'.space ∩ L.space := by rw [hKA]; exact hx
  have hcross := hasPLCrossingAt_of_transverse_faces K' L hK' hL hdimE htrans hx'
  rwa [hKA] at hcross

open Classical in
theorem exists_continuousLinearMap_injOn [FiniteDimensional ℝ E] {A : Set E}
    (hA : A.Finite) (ℓ₀ : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, dist ℓ ℓ₀ < ε ∧ Set.InjOn ℓ A := by
  have : Finite A := hA.to_subtype
  let I := {p : A × A // p.1 ≠ p.2}
  let B : I → AffineSubspace ℝ (E →L[ℝ] ℝ) := fun i =>
    (LinearMap.ker ((ContinuousLinearMap.apply ℝ ℝ
      ((i.1.1 : E) - (i.1.2 : E))).toLinearMap)).toAffineSubspace
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i hi
    have hd : (i.1.1 : E) - (i.1.2 : E) ≠ 0 := fun h =>
      i.2 (Subtype.ext (sub_eq_zero.mp h))
    obtain ⟨f, _, hf⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule ℝ E) →ₗ[ℝ] ℝ) (by simpa using hd) 1
    have hmem : LinearMap.toContinuousLinearMap f ∈ B i := by rw [hi]; trivial
    change f ((i.1.1 : E) - (i.1.2 : E)) = 0 at hmem
    rw [hf] at hmem
    exact one_ne_zero hmem
  obtain ⟨ℓ, hclose, havoid⟩ := exists_mem_ball_notMem_affineSubspaces B hB hε
  refine ⟨ℓ, hclose, fun x hx y hy hxy => ?_⟩
  by_contra hne
  let i : I := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩
  apply havoid i
  change ℓ (x - y) = 0
  rw [map_sub, hxy, sub_self]

theorem add_smul_sub_mem_openSimplex {s : Finset E} {x y : E}
    (hx : x ∈ openSimplex s) (hy : y ∈ convexHull ℝ (s : Set E))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : x + r • (y - x) ∈ openSimplex s := by
  obtain ⟨α, hαpos, hαsum, hαx⟩ := hx
  obtain ⟨β, hβpos, hβsum, hβy⟩ := mem_convexHull_iff_exists_weights.mp hy
  refine ⟨fun v => (1 - r) * α v + r * β v, fun v hv => ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr1) (hαpos v hv))
      (mul_nonneg hr (hβpos v hv))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hαsum, hβsum]
    ring
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hαx, hβy]
    simp only [sub_smul, one_smul, smul_sub]
    abel

open Classical in
theorem exists_affineIndependent_openSimplex_superset [FiniteDimensional ℝ E]
    (n : ℕ) (hn : Module.finrank ℝ E = n) {C : Set E} (hC : Bornology.IsBounded C) :
    ∃ T : Finset E, AffineIndependent ℝ ((↑) : T → E) ∧ T.card = n + 1 ∧
      C ⊆ openSimplex T := by
  obtain ⟨S, hS, hScard, h0, _, hnhds⟩ := exists_openSimplex_nhds n hn (0 : E) Filter.univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨R, hR⟩ := hC.subset_ball (0 : E)
  let a : ℝ := 2 * (|R| + 1) / r
  have ha : 0 < a := by dsimp [a]; positivity
  let A : E →ᵃ[ℝ] E := a • AffineMap.id ℝ E
  have hA : ∀ x, A x = a • x := fun _ => rfl
  have hAinj : Function.Injective A := fun _ _ h => smul_right_injective E ha.ne' h
  refine ⟨S.image A, affineIndependent_image_of_injOn_convexHull A hS hAinj.injOn, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hAinj, hScard]
  · intro y hy
    have hyR : ‖y‖ < |R| + 1 := by
      have hy' : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hR hy
      linarith [le_abs_self R]
    have hnorm : ‖(2 : ℝ) • (a⁻¹ • y)‖ < r := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      have haeq : a * r = 2 * (|R| + 1) := by dsimp [a]; exact div_mul_cancel₀ _ hr.ne'
      apply (mul_lt_mul_iff_right₀ ha).mp
      calc a * (2 * (a⁻¹ * ‖y‖)) = 2 * ‖y‖ := by field_simp
        _ < 2 * (|R| + 1) := by linarith
        _ = a * r := haeq.symm
    have hz : a⁻¹ • y ∈ openSimplex S := by
      have h := add_smul_sub_mem_openSimplex h0
        (hball (by simpa only [Metric.mem_ball, dist_zero_right] using hnorm))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      simpa only [sub_zero, zero_add, smul_smul, show (1 : ℝ) / 2 * (2 * a⁻¹) = a⁻¹ by ring] using h
    obtain ⟨w, hwpos, hwsum, hwy⟩ := hz
    rw [mem_openSimplex_image_iff hAinj.injOn]
    refine ⟨w, hwpos, hwsum, ?_⟩
    rw [← affineMap_apply_sum_smul_comp A (fun v => v) hwsum, hwy, hA, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul]

theorem sup_ker_eq_top_of_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) (ℓ : V →ₗ[ℝ] ℝ) {w : V} (hw : w ∈ S) (hℓw : ℓ w ≠ 0) :
    S ⊔ LinearMap.ker ℓ = ⊤ := by
  apply top_unique
  intro z _
  refine Submodule.mem_sup.mpr ⟨(ℓ z / ℓ w) • w, S.smul_mem _ hw,
    z - (ℓ z / ℓ w) • w, ?_, by abel⟩
  change ℓ (z - (ℓ z / ℓ w) • w) = 0
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓw, sub_self]

open Classical in
theorem exists_affineIndependent_openSimplex_superset_of_subset_fiber [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n + 1) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {r : ℝ} {C : Set E} (hC : Bornology.IsBounded C) (hCr : C ⊆ {x | ℓ x = r}) :
    ∃ T : Finset E, AffineIndependent ℝ ((↑) : T → E) ∧ T.card = n + 1 ∧
      C ⊆ openSimplex T ∧ convexHull ℝ (T : Set E) ⊆ {x | ℓ x = r} ∧
        vectorSpan ℝ (T : Set E) = LinearMap.ker ℓ := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hℓ
  rw [LinearMap.zero_apply] at hx₀
  let v : E := (ℓ x₀)⁻¹ • x₀
  have hv : ℓ v = 1 := by dsimp [v]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀]
  have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr fun c =>
    ⟨c • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩
  have hdim : Module.finrank ℝ (LinearMap.ker ℓ) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, hn] at h
    omega
  let π : E →ₗ[ℝ] LinearMap.ker ℓ :=
    { toFun := fun x => ⟨x - ℓ x • v, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change x + y - ℓ (x + y) • v = (x - ℓ x • v) + (y - ℓ y • v)
        rw [map_add, add_smul]
        abel
      map_smul' := fun c x => by
        apply Subtype.ext
        change c • x - ℓ (c • x) • v = c • (x - ℓ x • v)
        simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, v, mul_assoc] }
  obtain ⟨S, hS, hScard, hCS⟩ := exists_affineIndependent_openSimplex_superset n hdim
    ((LinearMap.toContinuousLinearMap π).lipschitzWith.isBounded_image hC)
  let A : LinearMap.ker ℓ →ᵃ[ℝ] E :=
    (LinearMap.ker ℓ).subtype.toAffineMap + AffineMap.const ℝ (LinearMap.ker ℓ) (r • v)
  have hA : ∀ w, A w = (w : E) + r • v := fun _ => rfl
  have hAinj : Function.Injective A := fun _ _ h => Subtype.ext (add_right_cancel h)
  let T : Finset E := S.image A
  have hT : AffineIndependent ℝ ((↑) : T → E) :=
    affineIndependent_image_of_injOn_convexHull A hS hAinj.injOn
  have hTcard : T.card = n + 1 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hAinj, hScard]
  have hTlevel : ∀ w ∈ T, ℓ w = r := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    rw [hA, map_add, map_smul, hv, smul_eq_mul, mul_one,
      show ℓ (z : E) = 0 from z.2, zero_add]
  have hspan : vectorSpan ℝ (T : Set E) ≤ LinearMap.ker ℓ := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, z, hz, rfl⟩
    change ℓ (y - z) = 0
    rw [map_sub, hTlevel y hy, hTlevel z hz, sub_self]
  refine ⟨T, hT, hTcard, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hwpos, hwsum, hwx⟩ := hCS ⟨x, hx, rfl⟩
    rw [mem_openSimplex_image_iff hAinj.injOn]
    refine ⟨w, hwpos, hwsum, ?_⟩
    rw [← affineMap_apply_sum_smul_comp A (fun z => z) hwsum, hwx, hA]
    change x - ℓ x • v + r • v = x
    rw [hCr hx, sub_add_cancel]
  · intro x hx
    obtain ⟨w, _, hwsum, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
    change ℓ x = r
    rw [← hwx, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    calc ∑ y ∈ T, w y * ℓ y = ∑ y ∈ T, w y * r :=
        Finset.sum_congr rfl fun y hy => by rw [hTlevel y hy]
      _ = r := by rw [← Finset.sum_mul, hwsum, one_mul]
  · apply Submodule.eq_of_le_of_finrank_eq hspan
    have h := hT.finrank_vectorSpan (show Fintype.card T = n + 1 by
      simpa only [Fintype.card_coe] using hTcard)
    have hrangeT : Set.range ((↑) : T → E) = (T : Set E) := by ext x; simp
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → E))) = n at h
    rw [hrangeT] at h
    exact h.trans hdim.symm

theorem HasPLCrossingAt.congr {A B A' B' : Set E} {x : E} (hAB : HasPLCrossingAt A B x)
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ A') (hB : ∀ᶠ y in 𝓝 x, y ∈ B ↔ y ∈ B') :
    HasPLCrossingAt A' B' x := by
  obtain ⟨U, V, h, P, Q, α, β, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, hα, hβ, hzero, hlocal⟩ := hAB
  refine ⟨U, V, h, P, Q, α, β, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, hα, hβ, hzero, ?_⟩
  filter_upwards [hlocal, hA, hB] with y hy hyA hyB
  exact ⟨hyA.symm.trans hy.1, hyB.symm.trans hy.2⟩

theorem vectorSpan_sup_ker_eq_top_of_mem_fiber (K : Geometry.SimplicialComplex ℝ E)
    (ℓ : E →ₗ[ℝ] ℝ) {r : ℝ} (hr : ∀ v, {v} ∈ K.faces → ℓ v ≠ r)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxr : ℓ x = r) : vectorSpan ℝ (s : Set E) ⊔ LinearMap.ker ℓ = ⊤ := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvface := K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hd : x - v ∈ vectorSpan ℝ (s : Set E) := by
    have h := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hx)
      (subset_affineSpan ℝ (s : Set E) hv)
    simpa only [direction_affineSpan, vsub_eq_sub] using h
  refine sup_ker_eq_top_of_apply_ne_zero _ ℓ hd ?_
  rw [map_sub, hxr]
  exact sub_ne_zero.mpr (Ne.symm (hr v hvface))

open Classical in
theorem exists_simplex_containing_fiber [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 1) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    ∃ T : Finset E, AffineIndependent ℝ ((↑) : T → E) ∧ T.card = n + 1 ∧
      K.space ∩ convexHull ℝ (T : Set E) = K.space ∩ {x | ℓ x = r} ∧
      K.space ∩ {x | ℓ x = r} ⊆ openSimplex T ∧
      convexHull ℝ (T : Set E) ⊆ {x | ℓ x = r} ∧
      vectorSpan ℝ (T : Set E) = LinearMap.ker ℓ := by
  have hcompact : IsCompact (K.space ∩ {x | ℓ x = r}) :=
    (isPolyhedron_space K).isCompact.inter_right
      (isClosed_eq ℓ.continuous_of_finiteDimensional continuous_const)
  obtain ⟨T, hT, hTcard, hKT, hTlevel, hspan⟩ :=
    exists_affineIndependent_openSimplex_superset_of_subset_fiber hdimE ℓ hℓ hcompact.isBounded
      inter_subset_right
  have hspace : K.space ∩ convexHull ℝ (T : Set E) = K.space ∩ {x | ℓ x = r} :=
    Set.Subset.antisymm (fun _ hx => ⟨hx.1, hTlevel hx.2⟩)
      (fun _ hx => ⟨hx.1, openSimplex_subset_convexHull _ (hKT hx)⟩)
  exact ⟨T, hT, hTcard, hspace, hKT, hTlevel, hspan⟩

open Classical in
theorem exists_simplex_transverse_fiber [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 1) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {r : ℝ} (hr : ∀ v, {v} ∈ K.faces → ℓ v ≠ r) :
    ∃ (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)), T.card = n + 1 ∧
      K.space ∩ convexHull ℝ (T : Set E) = K.space ∩ {x | ℓ x = r} ∧
      K.space ∩ {x | ℓ x = r} ⊆ openSimplex T ∧
      vectorSpan ℝ (T : Set E) = LinearMap.ker ℓ ∧
      ∀ s ∈ K.faces, ∀ t ∈ (simplexComplex T hT).faces,
        (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
          vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
  obtain ⟨T, hT, hTcard, hspace, hKT, hTlevel, hspan⟩ :=
    exists_simplex_containing_fiber K hdimE ℓ hℓ r
  refine ⟨T, hT, hTcard, hspace, hKT, hspan, ?_⟩
  intro s hs t ht ⟨x, hxs, hxt⟩
  have hxT : x ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr ht.2) hxt
  have hxr : ℓ x = r := hTlevel hxT
  have hxopen := hKT ⟨K.convexHull_subset_space hs hxs, hxr⟩
  have hTne : T.Nonempty := nonempty_of_mem_openSimplex hxopen
  have hTt := face_subset_of_mem_openSimplex_of_mem_convexHull (simplexComplex T hT)
    ⟨hTne, Finset.Subset.refl T⟩ ht hxopen hxt
  have htT : t = T := Finset.Subset.antisymm ht.2 hTt
  rw [htT, hspan]
  exact vectorSpan_sup_ker_eq_top_of_mem_fiber K ℓ hr hs hxs hxr

open Classical in
theorem exists_isCombinatorialManifoldWithBoundary_fiber [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {r : ℝ} (hr : ∀ v, {v} ∈ K.faces → ℓ v ≠ r) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ IsCombinatorialManifoldWithBoundary 1 G := by
  obtain ⟨T, hT, hTcard, hspace, _, _, htrans⟩ :=
    exists_simplex_transverse_fiber K (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ hr
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have hLball : IsPLBall (n + 1) L.space := by
    rw [hLspace]
    exact isPLBall_convexHull_of_affineIndependent _ hT hTcard
  obtain ⟨G, hGfin, hGspace, hGman⟩ :=
    exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces K L hK
      hLball.isCombinatorialManifoldWithBoundary (show Module.finrank ℝ E = 1 + n + 1 by omega)
        htrans
  rw [hLspace, hspace] at hGspace
  exact ⟨G, hGfin, hGspace, hGman⟩

open Classical in
theorem exists_generalPosition_fiber [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ} (hr : ∀ v, {v} ∈ K.faces → ℓ v ≠ r) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
      ∀ x ∈ K.space ∩ {y | ℓ y = r}, HasPLCrossingAt K.space {y | ℓ y = r} x := by
  obtain ⟨T, hT, hTcard, hspace, hKT, hspan, htrans⟩ :=
    exists_simplex_transverse_fiber K hdimE ℓ hℓ hr
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have hLball : IsPLBall 2 L.space := by
    rw [hLspace]
    exact isPLBall_convexHull_of_affineIndependent _ hT hTcard
  have hL := hLball.isCombinatorialManifoldWithBoundary
  have hKL : K.space ∩ L.space = K.space ∩ {x | ℓ x = r} := by rw [hLspace, hspace]
  obtain ⟨G, hGfin, hGspace, hGman⟩ :=
    exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces K L hK hL hdimE htrans
  refine ⟨G, hGfin, hGspace.trans hKL, hGman, ?_⟩
  intro x hx
  have hxKL : x ∈ K.space ∩ L.space := by rw [hKL]; exact hx
  have hcross := hasPLCrossingAt_of_transverse_faces K L hK hL hdimE htrans hxKL
  apply hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [eventually_mem_convexHull_iff_sub_mem_vectorSpan hT (hKT hx)] with y hy
  rw [hLspace]
  refine hy.trans ?_
  rw [hspan]
  change ℓ (y - x) = 0 ↔ ℓ y = r
  rw [map_sub, hx.2, sub_eq_zero]

open Classical in
theorem isCombinatorialManifold_one_iff [FiniteDimensional ℝ E]
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] :
    IsCombinatorialManifold 1 G ↔ (∀ s ∈ G.faces, s.card ≤ 2) ∧
      ∀ v, {v} ∈ G.faces → ∃ a b, a ≠ b ∧ {w | w ≠ v ∧ {v, w} ∈ G.faces} = {a, b} := by
  constructor
  · intro hG
    have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := fun s hs => hG.card_le G hs
    refine ⟨hcard, fun v hv => ?_⟩
    have hlink : IsPLSphere 0 (SimplicialComplex.geometricLink G {v}).space := hG v hv
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard v] at hlink
    exact isPLSphere_zero_iff.mp hlink
  · rintro ⟨hcard, hneighbors⟩ v hv
    change IsPLSphere 0 (SimplicialComplex.geometricLink G {v}).space
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard v]
    exact isPLSphere_zero_iff.mpr (hneighbors v hv)

open Classical in
theorem IsCombinatorialManifold.codimension_one_cofaces [FiniteDimensional ℝ E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 1) K) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = n + 1) :
    ∃ a b, a ≠ b ∧ {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b} := by
  apply hK.isCombinatorialManifoldWithBoundary.codimension_one_cofaces_of_notMem_boundary K hs hcard
  rw [hK.boundaryComplex_faces_eq_empty K]
  exact Set.notMem_empty s

open Classical in
theorem neighbors_eq_pair_of_transverse_codimension_one [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] {n : ℕ}
    (hK : IsCombinatorialManifold (n + 1) K)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2) (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card = n + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x : E}
    (hx : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hscard]
    exact hK.card_le K hu
  obtain ⟨a, b, hab, habset⟩ := hK.codimension_one_cofaces K hs hscard
  exact neighbors_eq_pair_of_transverse_cofaces K L G hcard hspace hcarrier
    hs ht hsbound htmax hx hxt hxG htrans hab habset

open Classical in
theorem neighbors_eq_pair_of_transverse_maximal_face [FiniteDimensional ℝ E]
    (K L G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] {m n : ℕ}
    (hK : IsCombinatorialManifold (m + 1) K) (hdimE : Module.finrank ℝ E = m + n + 1)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2) (hspace : G.space = K.space ∩ L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (htcard : t.card = n + 2)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x : E}
    (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have : Nonempty s := ⟨⟨v, hv⟩⟩
  have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext y; simp
  have hsRank := (K.indep hs).finrank_vectorSpan_add_one
  change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) + 1 = Fintype.card s at hsRank
  rw [hrange] at hsRank
  have hsRank' : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    simpa only [Fintype.card_coe] using hsRank
  have htRank := (L.indep ht).finrank_vectorSpan (show Fintype.card t = (n + 1) + 1 by
    simpa only [Fintype.card_coe] using htcard)
  have hranget : Set.range ((↑) : t → E) = (t : Set E) := by ext y; simp
  change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) = n + 1 at htRank
  rw [hranget] at htRank
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  rw [hst] at hdim
  have hdim' : Module.finrank ℝ E +
      Module.finrank ℝ (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) =
        Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + n + 1 := by
    simpa only [finrank_top, htRank, add_assoc] using hdim
  have hsbound := hK.card_le K hs
  have hcases : s.card = m + 1 ∨ s.card = m + 2 := by omega
  rcases hcases with hsc | hsc
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 0 := by omega
    exact neighbors_eq_pair_of_transverse_codimension_one K L G hK hcard hspace hcarrier
      hs ht hsc htmax hxs hxt hxG (IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst)
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) : Submodule ℝ E) = 1 := by omega
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    exact neighbors_eq_pair_of_finrank_inter_eq_one K L G hcard hspace hcarrier
      hs ht hsmax htmax hxs hxt hxG hinf

open Classical in
theorem exists_isCombinatorialManifold_fiber [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    {n : ℕ} (hdimE : Module.finrank ℝ E = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {r : ℝ} (hr : ∀ v, {v} ∈ K.faces → ℓ v ≠ r) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ IsCombinatorialManifold 1 G := by
  obtain ⟨T, hT, hTcard, hspace, hKT, _, htrans⟩ :=
    exists_simplex_transverse_fiber K (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ hr
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht : T ∈ L.faces := ⟨hTne, Finset.Subset.refl T⟩
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have htrans' : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      ((fun x : E => x + 0) '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    simpa only [add_zero, Set.image_id'] using htrans
  obtain ⟨G, hGfin, hGspace, hGfaces⟩ := exists_triangulation_inter_of_transverse_faces K L 0
    htrans'
  have : Finite G.faces := hGfin.to_subtype
  have hGKL : G.space = K.space ∩ L.space := by
    simpa only [add_zero, Set.image_id'] using hGspace
  have hGlevel : G.space = K.space ∩ {x | ℓ x = r} := by rw [hGKL, hLspace, hspace]
  have hcard : ∀ u ∈ G.faces, u.card ≤ 2 := by
    intro u hu
    obtain ⟨s, hs, t, ht', _, hdim⟩ := hGfaces u hu
    have hscard := hK.card_le K hs
    have htcard : t.card ≤ T.card := Finset.card_le_card ht'.2
    omega
  have hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩ convexHull ℝ (z : Set E) := by
    intro u hu
    obtain ⟨s, hs, t, ht', hsub, _⟩ := hGfaces u hu
    exact ⟨s, hs, t, ht', by simpa only [add_zero, Set.image_id'] using hsub⟩
  refine ⟨G, hGfin, hGlevel, (isCombinatorialManifold_one_iff G).mpr ⟨hcard, ?_⟩⟩
  intro x hxG
  have hxspace : x ∈ G.space := G.subset_space hxG (Finset.mem_singleton_self x)
  have hxlevel : x ∈ K.space ∩ {x | ℓ x = r} := by rwa [← hGlevel]
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxlevel.1
  have hxt := hKT hxlevel
  have htmax : ∀ u ∈ L.faces, T ⊆ u → u.card ≤ T.card := fun _ hu _ => Finset.card_le_card hu.2
  have hst := htrans s hs T ht ⟨x, openSimplex_subset_convexHull _ hxs,
    openSimplex_subset_convexHull _ hxt⟩
  exact neighbors_eq_pair_of_transverse_maximal_face K L G hK
    (show Module.finrank ℝ E = 1 + n + 1 by omega) hcard hGKL hcarrier
    hs ht hTcard htmax hxs hxt hxG hst

open Classical in
theorem exists_continuousLinearMap_ne_zero_injOn [FiniteDimensional ℝ E] [Nontrivial E]
    {A : Set E} (hA : A.Finite) (ℓ₀ : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, dist ℓ ℓ₀ < ε ∧ ℓ ≠ 0 ∧ Set.InjOn ℓ A := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hclose, hinj⟩ := exists_continuousLinearMap_injOn ((hA.insert v).insert 0) ℓ₀ hε
  refine ⟨ℓ, hclose, ?_, hinj.mono (by intro x hx; exact Or.inr (Or.inr hx))⟩
  intro hzero
  apply hv
  apply hinj (show v ∈ insert 0 (insert v A) by simp) (Set.mem_insert 0 _)
  rw [hzero]
  rfl

open Classical in
theorem exists_generalPosition_height [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ₀ : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, dist ℓ ℓ₀ < ε ∧ ℓ ≠ 0 ∧ Set.InjOn ℓ K.vertices ∧
      (ℓ '' K.vertices).Finite ∧ ∀ r ∉ ℓ '' K.vertices,
        ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
          G.space = K.space ∩ {x | ℓ x = r} ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
          ∀ x ∈ K.space ∩ {y | ℓ y = r}, HasPLCrossingAt K.space {y | ℓ y = r} x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  obtain ⟨ℓ, hclose, hℓ, hinj⟩ := exists_continuousLinearMap_ne_zero_injOn hvertices ℓ₀ hε
  refine ⟨ℓ, hclose, hℓ, hinj, hvertices.image ℓ, fun r hr => ?_⟩
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact DFunLike.congr_fun hz x
  exact exists_generalPosition_fiber K hK hdimE ℓ.toLinearMap hℓlin
    (fun v hv hvr => hr ⟨v, hv, hvr⟩)

open Classical in
theorem exists_generalPosition_height_of_isCombinatorialManifold [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ₀ : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, dist ℓ ℓ₀ < ε ∧ ℓ ≠ 0 ∧ Set.InjOn ℓ K.vertices ∧
      (ℓ '' K.vertices).Finite ∧ ∀ r ∉ ℓ '' K.vertices,
        ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
          G.space = K.space ∩ {x | ℓ x = r} ∧ IsCombinatorialManifold 1 G ∧
          ∀ x ∈ K.space ∩ {y | ℓ y = r}, HasPLCrossingAt K.space {y | ℓ y = r} x := by
  obtain ⟨ℓ, hclose, hℓ, hinj, hfin, hlevels⟩ :=
    exists_generalPosition_height K hK.isCombinatorialManifoldWithBoundary hdimE ℓ₀ hε
  refine ⟨ℓ, hclose, hℓ, hinj, hfin, fun r hr => ?_⟩
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact DFunLike.congr_fun hz x
  obtain ⟨G, hGfin, hGspace, hGman⟩ := exists_isCombinatorialManifold_fiber K hK hdimE
    ℓ.toLinearMap hℓlin (fun v hv hvr => hr ⟨v, hv, hvr⟩)
  obtain ⟨_, _, _, _, hcross⟩ := hlevels r hr
  exact ⟨G, hGfin, hGspace, hGman, hcross⟩

theorem vectorSpan_sup_ker_eq_top_of_injOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Finset V} (ℓ : V →ₗ[ℝ] ℝ) (hℓ : Set.InjOn ℓ (s : Set V)) (hs : 1 < s.card) :
    vectorSpan ℝ (s : Set V) ⊔ LinearMap.ker ℓ = ⊤ := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hs
  apply sup_ker_eq_top_of_apply_ne_zero _ ℓ
    (show v - w ∈ vectorSpan ℝ (s : Set V) from vsub_mem_vectorSpan ℝ hv hw)
  rw [map_sub]
  exact sub_ne_zero.mpr fun h => hvw (hℓ hv hw h)

open Classical in
theorem exists_triangulation_fiber_of_injOn_vertices [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {m n : ℕ}
    (hK : ∀ s ∈ K.faces, s.card ≤ m + 2) (hdimE : Module.finrank ℝ E = n + 1)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : Set.InjOn ℓ K.vertices) (r : ℝ) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ (∀ u ∈ G.faces, u.card ≤ m + 1) ∧
      ∀ u ∈ G.faces, ∃ s ∈ K.faces, convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨T, hT, hTcard, hspace, _, _, hspan⟩ := exists_simplex_containing_fiber K hdimE ℓ hℓ r
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht : T ∈ L.faces := ⟨hTne, Finset.Subset.refl T⟩
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  obtain ⟨G, hGfin, hGspace, hcarrier⟩ := exists_triangulation_inter K L
  have hGlevel : G.space = K.space ∩ {x | ℓ x = r} := by rw [hGspace, hLspace, hspace]
  refine ⟨G, hGfin, hGlevel, ?_, ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht', hsub⟩ := hcarrier u hu
    have hus : (u : Set E) ⊆ convexHull ℝ (s : Set E) :=
      (subset_convexHull ℝ _).trans (hsub.trans inter_subset_left)
    by_cases hs1 : s.card ≤ 1
    · have hsc : s.card = 1 := by have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs); omega
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hsc
      have hu1 : u.card ≤ 1 := by
        have hup : u ⊆ {p} := by
          intro v hv
          have h := hus hv
          simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff,
            Finset.mem_singleton] using h
        simpa only [Finset.card_singleton] using Finset.card_le_card hup
      omega
    · have htrans : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (T : Set E) = ⊤ := by
        rw [hspan]
        apply vectorSpan_sup_ker_eq_top_of_injOn ℓ (hinj.mono ?_) (by omega)
        intro v hv
        exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have huT : (u : Set E) ⊆ convexHull ℝ (T : Set E) :=
        ((subset_convexHull ℝ _).trans (hsub.trans inter_subset_right)).trans
          (convexHull_mono (Finset.coe_subset.mpr ht'.2))
      have hsub' : (u : Set E) ⊆ (fun x : E => x + 0) '' convexHull ℝ (s : Set E) ∩
          convexHull ℝ (T : Set E) := by
        simpa only [add_zero, Set.image_id'] using Set.subset_inter hus huT
      have hbound := card_add_finrank_le_of_subset_transverse_faces K L hs ht
        (G.indep hu) (G.nonempty_of_mem_faces hu) 0 hsub' htrans
      have hsbound := hK s hs
      omega
  · intro u hu
    obtain ⟨s, hs, t, ht', hsub⟩ := hcarrier u hu
    exact ⟨s, hs, hsub.trans inter_subset_left⟩

theorem one_lt_card_of_mem_openSimplex_of_notMem_vertices
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ openSimplex s) (hxv : x ∉ K.vertices) : 1 < s.card := by
  by_contra h
  have hspos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hsc : s.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsc
  have hxv' : x = v := by
    have h := openSimplex_subset_convexHull _ hx
    simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using h
  subst x
  exact hxv hs

theorem vectorSpan_sup_ker_eq_top_of_mem_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (hinj : Set.InjOn ℓ K.vertices)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex s) (hxv : x ∉ K.vertices) :
    vectorSpan ℝ (s : Set E) ⊔ LinearMap.ker ℓ = ⊤ := by
  apply vectorSpan_sup_ker_eq_top_of_injOn ℓ (hinj.mono ?_)
    (one_lt_card_of_mem_openSimplex_of_notMem_vertices K hs hx hxv)
  intro v hv
  exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

open Classical in
theorem exists_triangulation_fiber_of_isCombinatorialManifold [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    {n : ℕ} (hdimE : Module.finrank ℝ E = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : Set.InjOn ℓ K.vertices) (r : ℝ) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ (∀ u ∈ G.faces, u.card ≤ 2) ∧
      ∀ x, {x} ∈ G.faces → x ∉ K.vertices →
        ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  obtain ⟨G, hGfin, hGlevel, hcard, hGcarrier⟩ := exists_triangulation_fiber_of_injOn_vertices K
    (fun s hs => hK.card_le K hs) (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ hinj r
  have : Finite G.faces := hGfin.to_subtype
  obtain ⟨T, hT, hTcard, hspace, hKT, _, hspan⟩ :=
    exists_simplex_containing_fiber K (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ r
  let L := simplexComplex T hT
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht : T ∈ L.faces := ⟨hTne, Finset.Subset.refl T⟩
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have hGKL : G.space = K.space ∩ L.space := by rw [hLspace, hspace, hGlevel]
  have hcarrier : ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
    intro u hu
    obtain ⟨s, hs, hsub⟩ := hGcarrier u hu
    refine ⟨s, hs, T, ht, fun y hy => ⟨hsub hy, ?_⟩⟩
    have hyG := G.convexHull_subset_space hu hy
    rw [hGlevel] at hyG
    exact openSimplex_subset_convexHull _ (hKT hyG)
  refine ⟨G, hGfin, hGlevel, hcard, fun x hxG hxv => ?_⟩
  have hxlevel : x ∈ K.space ∩ {x | ℓ x = r} := by
    rw [← hGlevel]
    exact G.subset_space hxG (Finset.mem_singleton_self x)
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxlevel.1
  have hxt := hKT hxlevel
  have htmax : ∀ u ∈ L.faces, T ⊆ u → u.card ≤ T.card := fun _ hu _ => Finset.card_le_card hu.2
  have hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (T : Set E) = ⊤ := by
    rw [hspan]
    exact vectorSpan_sup_ker_eq_top_of_mem_openSimplex K ℓ hinj hs hxs hxv
  exact neighbors_eq_pair_of_transverse_maximal_face K L G hK
    (show Module.finrank ℝ E = 1 + n + 1 by omega) hcard hGKL hcarrier
    hs ht hTcard htmax hxs hxt hxG hst

open Classical in
theorem hasPLCrossingAt_fiber_of_notMem_vertices [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : Set.InjOn ℓ K.vertices) {r : ℝ} {x : E}
    (hx : x ∈ K.space ∩ {y | ℓ y = r}) (hxv : x ∉ K.vertices) :
    HasPLCrossingAt K.space {y | ℓ y = r} x := by
  obtain ⟨T, hT, hTcard, _, hKT, _, hspan⟩ := exists_simplex_containing_fiber K hdimE ℓ hℓ r
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht : T ∈ L.faces := ⟨hTne, Finset.Subset.refl T⟩
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  have hLball : IsPLBall 2 L.space := by
    rw [hLspace]
    exact isPLBall_convexHull_of_affineIndependent _ hT hTcard
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx.1
  have hxt := hKT hx
  have hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (T : Set E) = ⊤ := by
    rw [hspan]
    exact vectorSpan_sup_ker_eq_top_of_mem_openSimplex K ℓ hinj hs hxs hxv
  have hcross := hasPLCrossingAt_of_transverse_face K L hK
    hLball.isCombinatorialManifoldWithBoundary
    hdimE hs ht hxs hxt hst
  apply hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [eventually_mem_convexHull_iff_sub_mem_vectorSpan hT hxt] with y hy
  rw [hLspace]
  refine hy.trans ?_
  rw [hspan]
  change ℓ (y - x) = 0 ↔ ℓ y = r
  rw [map_sub, hx.2, sub_eq_zero]

open Classical in
theorem exists_generalPosition_height_fibers [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ₀ : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, dist ℓ ℓ₀ < ε ∧ ℓ ≠ 0 ∧ Set.InjOn ℓ K.vertices ∧
      (ℓ '' K.vertices).Finite ∧ (∀ r, (K.vertices ∩ {x | ℓ x = r}).Subsingleton) ∧
      ∀ r, ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
        G.space = K.space ∩ {x | ℓ x = r} ∧ (∀ u ∈ G.faces, u.card ≤ 2) ∧
        (∀ x, {x} ∈ G.faces → x ∉ K.vertices →
          ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b}) ∧
        (r ∉ ℓ '' K.vertices → IsCombinatorialManifold 1 G) ∧
        ∀ x ∈ K.space ∩ {y | ℓ y = r}, x ∉ K.vertices →
          HasPLCrossingAt K.space {y | ℓ y = r} x := by
  obtain ⟨ℓ, hclose, hℓ, hinj, hfin, _⟩ :=
    exists_generalPosition_height_of_isCombinatorialManifold K hK hdimE ℓ₀ hε
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact DFunLike.congr_fun hz x
  refine ⟨ℓ, hclose, hℓ, hinj, hfin, ?_, fun r => ?_⟩
  · intro r x hx y hy
    exact hinj hx.1 hy.1 (hx.2.trans hy.2.symm)
  · obtain ⟨G, hGfin, hGspace, hcard, hneighbors⟩ :=
      exists_triangulation_fiber_of_isCombinatorialManifold K hK hdimE ℓ.toLinearMap hℓlin hinj r
    change G.space = K.space ∩ {x | ℓ x = r} at hGspace
    have : Finite G.faces := hGfin.to_subtype
    refine ⟨G, hGfin, hGspace, hcard, hneighbors, ?_, ?_⟩
    · intro hr
      apply (isCombinatorialManifold_one_iff G).mpr
      refine ⟨hcard, fun x hxG => hneighbors x hxG ?_⟩
      intro hxv
      have hxlevel : x ∈ K.space ∩ {x | ℓ x = r} := by
        rw [← hGspace]
        exact G.subset_space hxG (Finset.mem_singleton_self x)
      exact hr ⟨x, hxv, hxlevel.2⟩
    · intro x hx hxv
      exact hasPLCrossingAt_fiber_of_notMem_vertices K hK.isCombinatorialManifoldWithBoundary
        hdimE ℓ.toLinearMap hℓlin hinj hx hxv

theorem dist_simplicialMap_le_of_dist_vertices_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E)
    {φ ψ : E → F} {ε : ℝ} (h : ∀ v ∈ K.vertices, dist (φ v) (ψ v) ≤ ε)
    {x : E} (hx : x ∈ K.space) : dist (simplicialMap K φ x) (simplicialMap K ψ x) ≤ ε := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsum : ∑ v ∈ s, weights s x v • (φ v - ψ v) ∈ closedBall (0 : F) ε :=
    (convex_closedBall (0 : F) ε).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
      fun v hv => by
        have hvK := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)
        simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using h v hvK
  rw [simplicialMap_eq_of_mem K φ hs hxs, simplicialMap_eq_of_mem K ψ hs hxs, dist_eq_norm]
  simpa only [Metric.mem_closedBall, dist_zero_right, smul_sub, Finset.sum_sub_distrib] using hsum

theorem dist_simplicialMap_lt_of_dist_vertices_lt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E)
    {φ ψ : E → F} {ε : ℝ} (h : ∀ v ∈ K.vertices, dist (φ v) (ψ v) < ε)
    {x : E} (hx : x ∈ K.space) : dist (simplicialMap K φ x) (simplicialMap K ψ x) < ε := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsum : ∑ v ∈ s, weights s x v • (φ v - ψ v) ∈ ball (0 : F) ε :=
    (convex_ball (0 : F) ε).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
      fun v hv => by
        have hvK := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)
        simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using h v hvK
  rw [simplicialMap_eq_of_mem K φ hs hxs, simplicialMap_eq_of_mem K ψ hs hxs, dist_eq_norm]
  simpa only [Metric.mem_ball, dist_zero_right, smul_sub, Finset.sum_sub_distrib] using hsum

theorem simplicialMap_eqOn_of_eqOn_vertices {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) {φ ψ : E → F} (h : EqOn φ ψ K.vertices) :
    EqOn (simplicialMap K φ) (simplicialMap K ψ) K.space := by
  intro x hx
  apply dist_le_zero.mp
  exact dist_simplicialMap_le_of_dist_vertices_le K
    (fun v hv => by rw [h hv, dist_self]) hx

theorem simplicialMap_eqOn_of_faces_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces) (φ : E → F) :
    EqOn (simplicialMap K φ) (simplicialMap L φ) L.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K φ (hLK hs) hxs, simplicialMap_eq_of_mem L φ hs hxs]

theorem simplicialMap_eqOn_subcomplex_of_eqOn_vertices {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K L : Geometry.SimplicialComplex ℝ E)
    (hLK : L.faces ⊆ K.faces) {φ ψ : E → F} (h : EqOn φ ψ L.vertices) :
    EqOn (simplicialMap K φ) (simplicialMap K ψ) L.space :=
  (simplicialMap_eqOn_of_faces_subset K L hLK φ).trans
    ((simplicialMap_eqOn_of_eqOn_vertices L h).trans (simplicialMap_eqOn_of_faces_subset K L hLK
      ψ).symm)

open Classical in
theorem convexHull_insert_inter_affineSubspace {s : Finset E} {p : E}
    (A : AffineSubspace ℝ E) (hs : (s : Set E) ⊆ A) (hp : p ∉ A) :
    convexHull ℝ ((insert p s : Finset E) : Set E) ∩ (A : Set E) = convexHull ℝ (s : Set E) := by
  have hsA : convexHull ℝ (s : Set E) ⊆ A := convexHull_min hs A.convex
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxA⟩
    have hps : p ∉ s := fun h => hp (hs h)
    rcases exists_combo_of_mem_convexHull_insert hps hx with rfl | ⟨z, hz, c, _, _, hxc⟩
    · exact False.elim (hp hxA)
    by_cases hc : c = 1
    · rw [hc, one_smul, add_sub_cancel] at hxc
      rwa [hxc]
    · have hzA := hsA hz
      have hdir : x - z ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hzA
      have heq : x - z = (1 - c) • (p - z) := by
        rw [hxc]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      have hpd := A.direction.smul_mem (1 - c)⁻¹ hdir
      rw [heq, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hc)), one_smul] at hpd
      exact False.elim (hp ((AffineSubspace.vsub_right_mem_direction_iff_mem hzA p).mp hpd))
  · intro x hx
    exact ⟨convexHull_mono (by intro y hy; exact Finset.mem_insert_of_mem hy) hx, hsA hx⟩

open Classical in
theorem convexHull_insert_inter_eq_of_notMem_affineSpan {s t : Finset E} {p : E}
    (hp : p ∉ affineSpan ℝ ((s : Set E) ∪ (t : Set E))) :
    convexHull ℝ ((insert p s : Finset E) : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  let A := affineSpan ℝ ((s : Set E) ∪ (t : Set E))
  have hsA : (s : Set E) ⊆ A := fun x hx => subset_affineSpan ℝ _ (Or.inl hx)
  have htA : convexHull ℝ (t : Set E) ⊆ A :=
    convexHull_min (fun x hx => subset_affineSpan ℝ _ (Or.inr hx)) A.convex
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨(convexHull_insert_inter_affineSubspace A hsA hp).subset ⟨hx.1, htA hx.2⟩, hx.2⟩
  · intro x hx
    exact ⟨convexHull_mono (by intro y hy; exact Finset.mem_insert_of_mem hy) hx.1, hx.2⟩

open Classical in
theorem exists_affineSubspace_insert_transverse_or_inter_eq [FiniteDimensional ℝ E] (s t : Finset
  E) :
    ∃ A : AffineSubspace ℝ E, A ≠ ⊤ ∧ ∀ p ∉ A,
      vectorSpan ℝ ((insert p s : Finset E) : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ ∨
        convexHull ℝ ((insert p s : Finset E) : Set E) ∩ convexHull ℝ (t : Set E) =
          convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  let S := vectorSpan ℝ (s : Set E)
  let T := vectorSpan ℝ (t : Set E)
  have hgrow : ∀ p, S ⊔ T ≤ vectorSpan ℝ ((insert p s : Finset E) : Set E) ⊔ T := fun p =>
    sup_le_sup (vectorSpan_mono ℝ (by intro x hx; exact Finset.mem_insert_of_mem hx)) le_rfl
  have hbot : (⊥ : AffineSubspace ℝ E) ≠ ⊤ := by
    intro h
    have hz : (0 : E) ∈ (⊥ : AffineSubspace ℝ E) := by rw [h]; trivial
    exact hz
  by_cases hST : S ⊔ T = ⊤
  · refine ⟨⊥, hbot, fun p _ => Or.inl (top_unique ?_)⟩
    rw [← hST]
    exact hgrow p
  let U := affineSpan ℝ ((s : Set E) ∪ (t : Set E))
  by_cases hU : U ≠ ⊤
  · exact ⟨U, hU, fun _ hp => Or.inr (convexHull_insert_inter_eq_of_notMem_affineSpan hp)⟩
  have hUtop : U = ⊤ := not_ne_iff.mp hU
  have hsne : s.Nonempty := by
    by_contra hs
    have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hdir := congrArg AffineSubspace.direction hUtop
    apply hST
    simpa only [U, S, T, hs0, Finset.coe_empty, Set.empty_union, direction_affineSpan,
      vectorSpan_empty, bot_sup_eq, AffineSubspace.direction_top] using hdir
  have htne : t.Nonempty := by
    by_contra ht
    have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    have hdir := congrArg AffineSubspace.direction hUtop
    apply hST
    simpa only [U, S, T, ht0, Finset.coe_empty, Set.union_empty, direction_affineSpan,
      vectorSpan_empty, sup_bot_eq, AffineSubspace.direction_top] using hdir
  obtain ⟨a, ha⟩ := hsne
  obtain ⟨b, hb⟩ := htne
  have hdir : (S ⊔ T) ⊔ Submodule.span ℝ {b - a} = ⊤ := by
    have h := congrArg AffineSubspace.direction hUtop
    dsimp [U] at h
    rw [AffineSubspace.span_union, AffineSubspace.direction_sup
      (subset_affineSpan ℝ (s : Set E) ha) (subset_affineSpan ℝ (t : Set E) hb),
      direction_affineSpan, direction_affineSpan, AffineSubspace.direction_top] at h
    exact h
  have hba : b - a ∉ S ⊔ T := by
    intro h
    have hsub : Submodule.span ℝ {b - a} ≤ S ⊔ T := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr h)
    rw [sup_eq_left.mpr hsub] at hdir
    exact hST hdir
  let A := AffineSubspace.mk' a (S ⊔ T)
  have hA : A ≠ ⊤ := by
    intro h
    have h' := congrArg AffineSubspace.direction h
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h'
    exact hST h'
  refine ⟨A, hA, fun p hp => Or.inl ?_⟩
  have hpa : p - a ∉ S ⊔ T := by
    intro h
    apply hp
    exact AffineSubspace.mem_mk'.mpr h
  have htop : (S ⊔ T) ⊔ Submodule.span ℝ {p - a} = ⊤ :=
    (Submodule.sup_span_singleton_eq_top_iff hpa).mpr
      ((Submodule.sup_span_singleton_eq_top_iff hba).mp hdir)
  apply top_unique
  rw [← htop]
  refine sup_le (hgrow p) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ
    (show p ∈ ((insert p s : Finset E) : Set E) from Finset.mem_insert_self p s)
    (show a ∈ ((insert p s : Finset E) : Set E) from Finset.mem_insert_of_mem ha))

open Classical in
theorem exists_affineSubspace_insert_transverse [FiniteDimensional ℝ E] (s t : Finset E)
    (htrans : (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
      vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    ∃ A : AffineSubspace ℝ E, A ≠ ⊤ ∧ ∀ p ∉ A,
      (convexHull ℝ ((insert p s : Finset E) : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ ((insert p s : Finset E) : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
  obtain ⟨A, hA, hgood⟩ := exists_affineSubspace_insert_transverse_or_inter_eq s t
  refine ⟨A, hA, fun p hp hinter => ?_⟩
  rcases hgood p hp with htop | heq
  · exact htop
  · rw [heq] at hinter
    apply top_unique
    rw [← htrans hinter]
    exact sup_le_sup (vectorSpan_mono ℝ (by intro x hx; exact Finset.mem_insert_of_mem hx)) le_rfl

open Classical in
theorem affineIndependent_insert_of_notMem_affineSpan {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {p : E} (hp : p ∉ affineSpan ℝ (s : Set E)) :
    AffineIndependent ℝ ((↑) : ↥(insert p s : Finset E) → E) := by
  apply (affineIndependent_insert_iff (fun h => hp (subset_affineSpan ℝ _ h)) hs).mpr
  rintro ⟨w, hw, hwp⟩
  apply hp
  have hmem := affineCombination_mem_affineSpan_image hw
    (s' := (s : Set E)) (fun v hv hnot => False.elim (hnot hv)) (id : E → E)
  rw [Finset.affineCombination_eq_linear_combination s id w hw] at hmem
  simpa only [id_eq, Set.image_id', hwp] using hmem

open Classical in
theorem exists_small_point_affineIndependent_insert_transverse_or_inter_eq [FiniteDimensional ℝ E]
    {ι κ : Type*} [Finite ι] [Finite κ] (s : ι → Finset E) (t : κ → Finset E)
    (hs : ∀ i, AffineIndependent ℝ ((↑) : s i → E))
    (hcard : ∀ i, (s i).card ≤ Module.finrank ℝ E)
    (p₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E, dist p p₀ < ε ∧
      (∀ i, p ∉ affineSpan ℝ (s i : Set E) ∧
        AffineIndependent ℝ ((↑) : ↥(insert p (s i) : Finset E) → E)) ∧
      ∀ i j, vectorSpan ℝ ((insert p (s i) : Finset E) : Set E) ⊔ vectorSpan ℝ (t j : Set E) = ⊤ ∨
        convexHull ℝ ((insert p (s i) : Finset E) : Set E) ∩ convexHull ℝ (t j : Set E) =
          convexHull ℝ (s i : Set E) ∩ convexHull ℝ (t j : Set E) := by
  have hspan : ∀ i, affineSpan ℝ (s i : Set E) ≠ ⊤ := by
    intro i htop
    have hrange : Set.range ((↑) : s i → E) = (s i : Set E) := by ext x; simp
    have htop' : affineSpan ℝ (Set.range ((↑) : s i → E)) = ⊤ := by rwa [hrange]
    have h := (hs i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop'
    simp only [Fintype.card_coe] at h
    have hi := hcard i
    omega
  choose B hB hgood using fun q : ι × κ => exists_affineSubspace_insert_transverse_or_inter_eq
    (s q.1) (t q.2)
  let A : ι ⊕ (ι × κ) → AffineSubspace ℝ E := Sum.elim (fun i => affineSpan ℝ (s i : Set E)) B
  have hA : ∀ q, A q ≠ ⊤ := by
    rintro (i | q)
    · exact hspan i
    · exact hB q
  obtain ⟨p, hp, havoid⟩ := exists_mem_ball_notMem_affineSubspaces A hA hε
  exact ⟨p, hp, fun i => ⟨havoid (Sum.inl i),
      affineIndependent_insert_of_notMem_affineSpan (hs i) (havoid (Sum.inl i))⟩,
    fun i j => hgood (i, j) p (havoid (Sum.inr (i, j)))⟩

open Classical in
theorem exists_small_point_affineIndependent_insert_transverse [FiniteDimensional ℝ E]
    {ι κ : Type*} [Finite ι] [Finite κ] (s : ι → Finset E) (t : κ → Finset E)
    (hs : ∀ i, AffineIndependent ℝ ((↑) : s i → E))
    (hcard : ∀ i, (s i).card ≤ Module.finrank ℝ E)
    (htrans : ∀ i j, (convexHull ℝ (s i : Set E) ∩ convexHull ℝ (t j : Set E)).Nonempty →
      vectorSpan ℝ (s i : Set E) ⊔ vectorSpan ℝ (t j : Set E) = ⊤)
    (p₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E, dist p p₀ < ε ∧
      (∀ i, p ∉ affineSpan ℝ (s i : Set E) ∧
        AffineIndependent ℝ ((↑) : ↥(insert p (s i) : Finset E) → E)) ∧
      ∀ i j, (convexHull ℝ ((insert p (s i) : Finset E) : Set E) ∩
        convexHull ℝ (t j : Set E)).Nonempty →
          vectorSpan ℝ ((insert p (s i) : Finset E) : Set E) ⊔ vectorSpan ℝ (t j : Set E) = ⊤ := by
  obtain ⟨p, hp, hind, hgood⟩ := exists_small_point_affineIndependent_insert_transverse_or_inter_eq
    s t hs hcard p₀ hε
  refine ⟨p, hp, hind, fun i j hinter => ?_⟩
  rcases hgood i j with htop | heq
  · exact htop
  · rw [heq] at hinter
    apply top_unique
    rw [← htrans i j hinter]
    exact sup_le_sup (vectorSpan_mono ℝ (by intro x hx; exact Finset.mem_insert_of_mem hx)) le_rfl

open Classical in
theorem affineIndependent_image_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (φ : ι → V) :
    AffineIndependent ℝ (fun v : s => φ v) ↔
      Set.InjOn φ (s : Set ι) ∧ AffineIndependent ℝ ((↑) : s.image φ → V) := by
  have hrange : Set.range (fun v : s => φ v) = (s.image φ : Set V) := by
    ext y
    simp
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · exact congrArg Subtype.val (h.injective
        (show (fun v : s => φ v) ⟨x, hx⟩ = (fun v : s => φ v) ⟨y, hy⟩ from hxy))
    · change AffineIndependent ℝ ((↑) : ↥(s.image φ : Set V) → V)
      rw [← hrange]
      exact h.range
  · rintro ⟨hinj, h⟩
    apply AffineIndependent.of_set_of_injective
    · rw [hrange]
      exact h
    · intro x y hxy
      exact Subtype.ext (hinj x.property y.property hxy)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
open Classical in
theorem image_update_insert {ι : Type*} (s : Finset ι) (φ : ι → E) {v : ι}
    (hv : v ∉ s) (p : E) :
    (insert v s).image (Function.update φ v p) = insert p (s.image φ) := by
  rw [Finset.image_insert]
  have hsame : s.image (Function.update φ v p) = s.image φ :=
    Finset.image_congr fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hv) p φ
  simp only [Function.update_self, hsame]

open Classical in
theorem affineIndependent_update_insert {ι : Type*} {s : Finset ι} {φ : ι → E} {v : ι}
    (hv : v ∉ s) (hs : AffineIndependent ℝ (fun x : s => φ x)) {p : E}
    (hp : p ∉ affineSpan ℝ (s.image φ : Set E)) :
    AffineIndependent ℝ (fun x : (insert v s : Finset ι) => Function.update φ v p x) := by
  have hold := (affineIndependent_image_iff s φ).mp hs
  have hneq : ∀ x ∈ s, p ≠ φ x := fun x hx h =>
    hp (h ▸ subset_affineSpan ℝ _ (Finset.mem_image_of_mem φ hx))
  apply (affineIndependent_image_iff (insert v s) (Function.update φ v p)).mpr
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxv : x = v
    · by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · rw [hxv, Function.update_self, Function.update_of_ne hyv] at hxy
        exact False.elim (hneq y ((Finset.mem_insert.mp hy).resolve_left hyv) hxy)
    · by_cases hyv : y = v
      · rw [hyv, Function.update_self, Function.update_of_ne hxv] at hxy
        exact False.elim (hneq x ((Finset.mem_insert.mp hx).resolve_left hxv) hxy.symm)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at hxy
        exact hold.1 ((Finset.mem_insert.mp hx).resolve_left hxv)
          ((Finset.mem_insert.mp hy).resolve_left hyv) hxy
  · rw [image_update_insert s φ hv p]
    exact affineIndependent_insert_of_notMem_affineSpan hold.2 hp

open Classical in
theorem exists_small_vertexMap_transverse_off_fixed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1)
    (φ₀ : E → F) (A : Set E)
    (hfixed : ∀ s ∈ K.faces, (s : Set E) ⊆ A → AffineIndependent ℝ (fun v : s => φ₀ v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → F, EqOn φ φ₀ A ∧ (∀ x, dist (φ x) (φ₀ x) < ε) ∧
      ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
        ∀ t ∈ L.faces, vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ ∨
          convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F) ⊆
            convexHull ℝ (φ₀ '' ((s : Set E) ∩ A)) := by
  let good (φ : E → F) (s : Finset E) : Prop :=
    AffineIndependent ℝ (fun v : s => φ v) ∧
      ∀ t ∈ L.faces, vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ ∨
        convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F) ⊆
          convexHull ℝ (φ₀ '' ((s : Set E) ∩ A))
  have hgood_empty : ∀ φ, good φ ∅ := by
    intro φ
    refine ⟨affineIndependent_of_subsingleton ℝ _, ?_⟩
    intro t _
    right
    simp only [Finset.image_empty, Finset.coe_empty, convexHull_empty, Set.empty_inter,
      empty_subset]
  have build : ∀ U : Finset E, (U : Set E) ⊆ Aᶜ →
      ∃ φ : E → F, EqOn φ φ₀ (U : Set E)ᶜ ∧ (∀ x, dist (φ x) (φ₀ x) < ε) ∧
        ∀ s ∈ K.faces, (s : Set E) ⊆ A ∪ (U : Set E) → good φ s := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨φ₀, fun _ _ => rfl, fun x => ?_, ?_⟩
      · simpa only [dist_self] using hε
      · intro s hs hsub
        have hsA : (s : Set E) ⊆ A := by simpa only [Finset.coe_empty, Set.union_empty] using hsub
        refine ⟨hfixed s hs hsA, fun t _ => Or.inr ?_⟩
        apply inter_subset_left.trans
        apply convexHull_mono
        rintro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨x, ⟨hx, hsA hx⟩, rfl⟩
    | @insert v U hv ih =>
      intro hUA
      have hUA' : (U : Set E) ⊆ Aᶜ := fun x hx => hUA (Finset.mem_insert_of_mem hx)
      obtain ⟨φ, hfix, hclose, hgood⟩ := ih hUA'
      let I := {s : Finset E // s ∈ K.faces ∧ v ∈ s ∧
        (s.erase v : Set E) ⊆ A ∪ (U : Set E)}
      have : Finite I := ((Set.toFinite K.faces).subset (fun _ hs => hs.1)).to_subtype
      have hold : ∀ s : I, good φ (s.val.erase v) := by
        intro s
        by_cases hne : (s.val.erase v).Nonempty
        · exact hgood _ (K.down_closed s.property.1 (Finset.erase_subset v s.val) hne)
            s.property.2.2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          exact hgood_empty φ
      let S (s : I) := (s.val.erase v).image φ
      have hS : ∀ s, AffineIndependent ℝ ((↑) : S s → F) := fun s =>
        ((affineIndependent_image_iff _ φ).mp (hold s).1).2
      have hScard : ∀ s, (S s).card ≤ Module.finrank ℝ F := by
        intro s
        calc
          (S s).card ≤ (s.val.erase v).card := Finset.card_image_le
          _ = s.val.card - 1 := Finset.card_erase_of_mem s.property.2.1
          _ ≤ Module.finrank ℝ F := Nat.sub_le_iff_le_add.mpr (hcard s.val s.property.1)
      obtain ⟨p, hp, hpS, hptrans⟩ :=
        exists_small_point_affineIndependent_insert_transverse_or_inter_eq
        S (fun t : L.faces => t.val) hS hScard (φ₀ v) hε
      let ψ := Function.update φ v p
      have hsame : ∀ x ≠ v, ψ x = φ x := fun x hx => Function.update_of_ne hx p φ
      have hψv : ψ v = p := Function.update_self v p φ
      refine ⟨ψ, ?_, ?_, ?_⟩
      · intro x hx
        have hxu : x ∉ U := fun h => hx (Finset.mem_insert_of_mem h)
        have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self v U)
        exact (hsame x hxv).trans (hfix hxu)
      · intro x
        by_cases hxv : x = v
        · rw [hxv, hψv]
          exact hp
        · rw [hsame x hxv]
          exact hclose x
      · intro s hs hsub
        by_cases hvs : v ∈ s
        · have herase : (s.erase v : Set E) ⊆ A ∪ (U : Set E) := by
            intro x hx
            rcases hsub (Finset.mem_of_mem_erase hx) with hxA | hxU
            · exact Or.inl hxA
            · exact Or.inr ((Finset.mem_insert.mp hxU).resolve_left (Finset.ne_of_mem_erase hx))
          let i : I := ⟨s, hs, hvs, herase⟩
          have himage : s.image ψ = insert p (S i) := by
            simpa only [Finset.insert_erase hvs] using
              image_update_insert (s.erase v) φ (Finset.notMem_erase v s) p
          refine ⟨?_, ?_⟩
          · have hind := affineIndependent_update_insert (s := s.erase v) (φ := φ)
              (Finset.notMem_erase v s) (hold i).1 (hpS i).1
            rw [Finset.insert_erase hvs] at hind
            exact hind
          · intro t ht
            rw [himage]
            rcases hptrans i ⟨t, ht⟩ with htop | heq
            · exact Or.inl htop
            · rcases (hold i).2 t ht with htop | hsub
              · left
                apply top_unique
                rw [← htop]
                exact sup_le_sup (vectorSpan_mono ℝ (by
                  intro x hx
                  exact Finset.mem_insert_of_mem hx)) le_rfl
              · right
                rw [heq]
                apply hsub.trans
                apply convexHull_mono
                exact image_mono (inter_subset_inter_left A (by
                  intro x hx
                  exact Finset.mem_of_mem_erase hx))
        · have hsub' : (s : Set E) ⊆ A ∪ (U : Set E) := by
            intro x hx
            rcases hsub hx with hxA | hxU
            · exact Or.inl hxA
            · exact Or.inr ((Finset.mem_insert.mp hxU).resolve_left (ne_of_mem_of_not_mem hx hvs))
          have hEq : EqOn ψ φ (s : Set E) := fun x hx => hsame x (ne_of_mem_of_not_mem hx hvs)
          have hfamily : (fun x : s => ψ x) = (fun x : s => φ x) := funext fun x => hEq x.property
          have himage : s.image ψ = s.image φ := Finset.image_congr hEq
          have hprev := hgood s hs hsub'
          refine ⟨?_, ?_⟩
          · change AffineIndependent ℝ (fun x : s => ψ x)
            rw [hfamily]
            exact hprev.1
          · intro t ht
            rw [himage]
            exact hprev.2 t ht
  have hV : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let U := hV.toFinset.filter (fun x => x ∉ A)
  have hUA : (U : Set E) ⊆ Aᶜ := fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨φ, hfix, hclose, hgood⟩ := build U hUA
  refine ⟨φ, fun x hx => hfix (fun hxU => hUA hxU hx), hclose, ?_⟩
  intro s hs
  apply hgood s hs
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  · refine Or.inr (Finset.mem_filter.mpr ⟨?_, hxA⟩)
    apply hV.mem_toFinset.mpr
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

open Classical in
theorem exists_small_vertexMap_transverse_relative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1)
    (φ₀ : E → F) (A : Set E)
    (hfixed : ∀ s ∈ K.faces, (s : Set E) ⊆ A →
      AffineIndependent ℝ (fun v : s => φ₀ v) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → F, EqOn φ φ₀ A ∧ (∀ x, dist (φ x) (φ₀ x) < ε) ∧
      ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
  obtain ⟨φ, hfix, hclose, hgood⟩ := exists_small_vertexMap_transverse_off_fixed K L hcard φ₀ A
    (fun s hs hsA => (hfixed s hs hsA).1) hε
  refine ⟨φ, hfix, hclose, fun s hs => ⟨(hgood s hs).1, fun t ht hinter => ?_⟩⟩
  rcases (hgood s hs).2 t ht with htop | hsub
  · exact htop
  · obtain ⟨x, hxs, hxt⟩ := hinter
    let r := s.filter (fun v => v ∈ A)
    have hrimage : (r.image φ₀ : Set F) = φ₀ '' ((s : Set E) ∩ A) := by
      simp only [r, Finset.coe_image, Finset.coe_filter]
      rfl
    have hxr : x ∈ convexHull ℝ (r.image φ₀ : Set F) := by
      rw [hrimage]
      exact hsub ⟨hxs, hxt⟩
    have hrne : r.Nonempty := by
      by_contra h
      have hr0 := Finset.not_nonempty_iff_eq_empty.mp h
      simp only [hr0, Finset.image_empty, Finset.coe_empty, convexHull_empty, notMem_empty] at hxr
    have hrs : r ⊆ s := Finset.filter_subset _ _
    have hr : r ∈ K.faces := K.down_closed hs hrs hrne
    have hrA : (r : Set E) ⊆ A := fun _ hv => (Finset.mem_filter.mp hv).2
    have htrans := (hfixed r hr hrA).2 t ht ⟨x, hxr, hxt⟩
    have hrφ : (r.image φ₀ : Set F) ⊆ (s.image φ : Set F) := by
      rintro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨v, hrs hv, hfix (hrA hv)⟩
    apply top_unique
    rw [← htrans]
    exact sup_le_sup (vectorSpan_mono ℝ hrφ) le_rfl

theorem injOn_simplicialMap_convexHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) :
    InjOn (simplicialMap K φ) (convexHull ℝ (s : Set E)) := by
  intro x hx y hy hxy
  have hsum : ∑ v : s, weights s x v = ∑ v : s, weights s y v := by
    rw [Finset.sum_coe_sort, Finset.sum_coe_sort, sum_weights hx, sum_weights hy]
  have hsumφ : ∑ v : s, weights s x v • φ v = ∑ v : s, weights s y v • φ v := by
    rw [Finset.sum_coe_sort s (fun v => weights s x v • φ v),
      Finset.sum_coe_sort s (fun v => weights s y v • φ v)]
    rwa [simplicialMap_eq_of_mem K φ hs hx, simplicialMap_eq_of_mem K φ hs hy] at hxy
  have hweights := hφ.eq_of_sum_eq_sum hsum hsumφ
  calc x = ∑ v ∈ s, weights s x v • v := (sum_weights_smul hx).symm
    _ = ∑ v ∈ s, weights s y v • v := Finset.sum_congr rfl fun v hv => by
      rw [hweights ⟨v, hv⟩ (Finset.mem_univ _)]
    _ = y := sum_weights_smul hy

open Classical in
theorem exists_small_simplicialMap_transverse_relative [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1)
    (φ₀ : E → F) (A : Set E)
    (hfixed : ∀ s ∈ K.faces, (s : Set E) ⊆ A →
      AffineIndependent ℝ (fun v : s => φ₀ v) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → F, EqOn φ φ₀ A ∧ IsPiecewiseAffineOn (simplicialMap K φ) K.space ∧
      (∀ x ∈ K.space, dist (simplicialMap K φ x) (simplicialMap K φ₀ x) < ε) ∧
      (∀ B : Geometry.SimplicialComplex ℝ E, B.faces ⊆ K.faces → B.vertices ⊆ A →
        EqOn (simplicialMap K φ) (simplicialMap K φ₀) B.space) ∧
      ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
        InjOn (simplicialMap K φ) (convexHull ℝ (s : Set E)) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
  obtain ⟨φ, hfix, hclose, hgood⟩ :=
    exists_small_vertexMap_transverse_relative K L hcard φ₀ A hfixed hε
  refine ⟨φ, hfix, isPiecewiseAffineOn_simplicialMap K φ,
    fun _ hx => dist_simplicialMap_lt_of_dist_vertices_lt K (fun v _ => hclose v) hx, ?_, ?_⟩
  · intro B hBK hBA
    exact simplicialMap_eqOn_subcomplex_of_eqOn_vertices K B hBK (hfix.mono hBA)
  · intro s hs
    exact ⟨(hgood s hs).1, injOn_simplicialMap_convexHull K φ hs (hgood s hs).1, (hgood s hs).2⟩

open Classical in
theorem exists_small_simplicialMap_transverse_on_subcomplex [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces)
    (hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1)
    (φ₀ : E → F)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ₀ v) ∧
      ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ B.faces ⊆ K'.faces ∧
        IsPiecewiseAffineOn (simplicialMap K' φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap K' φ x) (simplicialMap K φ₀ x) < ε) ∧
        EqOn (simplicialMap K' φ) (simplicialMap K φ₀) B.space ∧
        ∀ s ∈ K'.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
          InjOn (simplicialMap K' φ) (convexHull ℝ (s : Set E)) ∧
          ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
  have : Finite B.faces := ((Set.toFinite K.faces).subset hBK).to_subtype
  let hc := centroid_mem_openSimplex_of_mem_faces K
  let K' := relDerived hBK (IsSubdivision.refl B) hc
  have hK' : IsSubdivision K' K := relDerived_isSubdivision hBK (IsSubdivision.refl B) hc
  have hfinite : K'.faces.Finite := relDerived_faces_finite hBK (IsSubdivision.refl B) hc
  have : Finite K'.faces := hfinite.to_subtype
  have hB' : B.faces ⊆ K'.faces := faces_subset_relDerived hBK (IsSubdivision.refl B) hc
  have hcard' : ∀ s ∈ K'.faces, s.card ≤ Module.finrank ℝ F + 1 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hK'.exists_face_subset hs
    exact ((K'.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans (hcard t
        ht)
  let f := simplicialMap K φ₀
  have hvertex : EqOn f φ₀ B.vertices := fun v hv => simplicialMap_vertex K φ₀ (hBK hv)
  have hfixed : ∀ s ∈ K'.faces, (s : Set E) ⊆ B.vertices →
      AffineIndependent ℝ (fun v : s => f v) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image f : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
          vectorSpan ℝ (s.image f : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
    intro s hs hsub
    have hsB := mem_faces_of_mem_relDerived_of_forall_singleton_mem hBK (IsSubdivision.refl B)
      hc hs (fun v hv => hsub hv)
    have heq : (fun v : s => f v) = (fun v : s => φ₀ v) := funext fun v => hvertex (hsub v.property)
    have himage : s.image f = s.image φ₀ := Finset.image_congr (hvertex.mono hsub)
    rw [heq, himage]
    exact hB s hsB
  obtain ⟨φ, _, hpl, hclose, hfix, hgood⟩ :=
    exists_small_simplicialMap_transverse_relative K' L hcard' f B.vertices hfixed hε
  have hreinterp : EqOn (simplicialMap K' f) f K'.space := by
    apply simplicialMap_eq_of_forall_affineOn
    intro s hs
    obtain ⟨t, ht, hst⟩ := hK'.exists_face_subset hs
    obtain ⟨A, hA⟩ := exists_affineMap_eqOn_simplicialMap K φ₀ ht
    exact ⟨A, hA.mono hst⟩
  refine ⟨K', φ, hK', hfinite, hB', ?_, ?_, ?_, hgood⟩
  · rwa [hK'.space_eq] at hpl
  · intro x hx
    have hx' : x ∈ K'.space := hK'.space_eq.symm ▸ hx
    have h := hclose x hx'
    rwa [hreinterp hx'] at h
  · refine (hfix B hB' Subset.rfl).trans (hreinterp.mono ?_)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    exact K'.convexHull_subset_space (hB' hs) hxs

open Classical in
theorem exists_triangulation_preimage_simplicialMap [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F) :
    ∃ G : Geometry.SimplicialComplex ℝ E,
      G.faces.Finite ∧ G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space ∧
        ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
          convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
            simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F) := by
  choose A hA using fun s : K.faces => exists_affineMap_eqOn_simplicialMap K φ s.property
  let C (q : K.faces × L.faces) :=
    convexHull ℝ (q.1.val : Set E) ∩ A q.1 ⁻¹' convexHull ℝ (q.2.val : Set F)
  have hC : ∀ q, IsHPolytope (C q) := fun q =>
    (isHPolytope_convexHull_of_affineIndependent q.1.val (K.indep q.1.property)).inter_preimage
      (isHPolytope_convexHull_of_affineIndependent q.2.val (L.indep q.2.property)) (A q.1)
  obtain ⟨G, hfinite, hspace, hcover⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  have hCeq : ∀ q, C q = convexHull ℝ (q.1.val : Set E) ∩
      simplicialMap K φ ⁻¹' convexHull ℝ (q.2.val : Set F) := by
    intro q
    ext x
    constructor <;> rintro ⟨hx, hy⟩
    · exact ⟨hx, by rwa [mem_preimage, hA q.1 hx]⟩
    · exact ⟨hx, by rwa [mem_preimage, hA q.1 hx] at hy⟩
  have hspace' : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space := by
    rw [hspace]
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      rw [hCeq q] at hq
      exact ⟨K.convexHull_subset_space q.1.property hq.1,
        L.convexHull_subset_space q.2.property hq.2⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
      obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp hy
      apply mem_iUnion.mpr
      refine ⟨(⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
      rw [hCeq]
      exact ⟨hxs, hyt⟩
  refine ⟨G, hfinite, hspace', fun u hu => ?_⟩
  have huc := centroid_mem_openSimplex (G.nonempty_of_mem_faces hu)
  have hucG : u.centroid ℝ id ∈ G.space :=
    G.convexHull_subset_space hu (openSimplex_subset_convexHull u huc)
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hspace ▸ hucG)
  rw [hcover q] at hq
  obtain ⟨w, ⟨hw, hwC⟩, hcw⟩ := mem_iUnion₂.mp hq
  have huw := face_subset_of_mem_openSimplex_of_mem_convexHull G hu hw huc hcw
  refine ⟨q.1.val, q.1.property, q.2.val, q.2.property, ?_⟩
  rw [← hCeq q]
  exact (convexHull_mono (Finset.coe_subset.mpr huw)).trans hwC

open Classical in
theorem card_add_finrank_le_of_preimage_transverse_faces [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (φ : E → F) {s u : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hu : AffineIndependent ℝ ((↑) : u → E)) (hune : u.Nonempty)
    (hφ : AffineIndependent ℝ (fun v : s => φ v))
    (hsub : (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
      simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F))
    (htrans : vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    u.card + Module.finrank ℝ F + 1 ≤ s.card + t.card := by
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn_simplicialMap K φ hs
  have his : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    apply injOn_simplicialMap_convexHull K φ hs hφ hx hy
    rw [hA hx, hA hy]
    exact hxy
  have hus : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_min (fun x hx => (hsub hx).1) (convex_convexHull ℝ _)
  have huA := affineIndependent_image_of_injOn_convexHull A hu (his.mono hus)
  have hiu : InjOn A (u : Set E) := his.mono (fun x hx => (hsub hx).1)
  have hφdata := (affineIndependent_image_iff s φ).mp hφ
  let P := simplexComplex (s.image φ) hφdata.2
  have hP : s.image φ ∈ P.faces := ⟨(K.nonempty_of_mem_faces hs).image φ, Finset.Subset.refl _⟩
  have hsubA : (u.image A : Set F) ⊆ (fun x : F => x + 0) ''
      convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxA : A x ∈ convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F) := by
      rw [← hA (hsub hx).1]
      exact ⟨simplicialMap_mem_convexHull_image K φ hs (hsub hx).1, (hsub hx).2⟩
    simpa only [add_zero, Set.image_id'] using hxA
  have hbound := card_add_finrank_le_of_subset_transverse_faces P L hP ht huA
    (hune.image A) 0 hsubA htrans
  rwa [Finset.card_image_of_injOn hiu, Finset.card_image_of_injOn hφdata.1] at hbound

open Classical in
theorem exists_triangulation_preimage_of_transverse_faces [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (φ : E → F)
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    ∃ G : Geometry.SimplicialComplex ℝ E,
      G.faces.Finite ∧ G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space ∧
        ∀ u ∈ G.faces, ∃ s ∈ K.faces, ∃ t ∈ L.faces,
          convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
            simplicialMap K φ ⁻¹' convexHull ℝ (t : Set F) ∧
          u.card + Module.finrank ℝ F + 1 ≤ s.card + t.card := by
  obtain ⟨G, hfinite, hspace, hcarrier⟩ := exists_triangulation_preimage_simplicialMap K L φ
  refine ⟨G, hfinite, hspace, fun u hu => ?_⟩
  obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
  have hune := G.nonempty_of_mem_faces hu
  obtain ⟨x, hx⟩ := hune
  have hxs := hsub (subset_convexHull ℝ _ hx)
  have hinter : (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty :=
    ⟨simplicialMap K φ x, simplicialMap_mem_convexHull_image K φ hs hxs.1, hxs.2⟩
  exact ⟨s, hs, t, ht, hsub, card_add_finrank_le_of_preimage_transverse_faces K L φ hs ht
    (G.indep hu) (G.nonempty_of_mem_faces hu) (hind s hs)
    ((subset_convexHull ℝ _).trans hsub) (htrans s hs t ht hinter)⟩

open Classical in
theorem exists_small_simplicialMap_preimage_graph_relative [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces)
    (hKcard : ∀ s ∈ K.faces, s.card ≤ 3) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hdim : Module.finrank ℝ F = 3) (φ₀ : E → F)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ₀ v) ∧
      ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F) (G : Geometry.SimplicialComplex ℝ E),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ B.faces ⊆ K'.faces ∧
        IsPiecewiseAffineOn (simplicialMap K' φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap K' φ x) (simplicialMap K φ₀ x) < ε) ∧
        EqOn (simplicialMap K' φ) (simplicialMap K φ₀) B.space ∧
        (∀ s ∈ K'.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
          InjOn (simplicialMap K' φ) (convexHull ℝ (s : Set E)) ∧
          ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) ∧
        G.faces.Finite ∧ G.space = K.space ∩ simplicialMap K' φ ⁻¹' L.space ∧
        (∀ u ∈ G.faces, u.card ≤ 2) ∧
        ∀ u ∈ G.faces, ∃ s ∈ K'.faces, ∃ t ∈ L.faces,
          convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
            simplicialMap K' φ ⁻¹' convexHull ℝ (t : Set F) := by
  have hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1 := by
    intro s hs
    rw [hdim]
    exact (hKcard s hs).trans (by norm_num)
  obtain ⟨K', φ, hK', hfinite, hB', hpl, hclose, hfix, hgood⟩ :=
    exists_small_simplicialMap_transverse_on_subcomplex K B L hBK hcard φ₀ hB hε
  have : Finite K'.faces := hfinite.to_subtype
  obtain ⟨G, hGfinite, hGspace, hcarrier⟩ := exists_triangulation_preimage_of_transverse_faces
    K' L φ (fun s hs => (hgood s hs).1) (fun s hs => (hgood s hs).2.2)
  rw [hK'.space_eq] at hGspace
  refine ⟨K', φ, G, hK', hfinite, hB', hpl, hclose, hfix, hgood, hGfinite, hGspace, ?_, ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht, _, hbound⟩ := hcarrier u hu
    obtain ⟨v, hv, hsv⟩ := hK'.exists_face_subset hs
    have hsbound := ((K'.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hsv.trans (convexHull_subset_affineSpan _)))).trans (hKcard v
        hv)
    have htbound := hLcard t ht
    omega
  · intro u hu
    obtain ⟨s, hs, t, ht, hsub, _⟩ := hcarrier u hu
    exact ⟨s, hs, t, ht, hsub⟩

open Classical in
theorem image_openSimplex_simplicialMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces)
    (hφ : InjOn φ (s : Set E)) :
    simplicialMap K φ '' openSimplex s = openSimplex (s.image φ) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hxs := openSimplex_subset_convexHull s hx
    apply (mem_openSimplex_image_iff hφ).mpr
    exact ⟨weights s x, (mem_openSimplex_self_iff (K.indep hs) hxs).mp hx,
      sum_weights hxs, (simplicialMap_eq_of_mem K φ hs hxs).symm⟩
  · intro y hy
    obtain ⟨w, hwpos, hwsum, hwy⟩ := (mem_openSimplex_image_iff hφ).mp hy
    let x := ∑ v ∈ s, w v • v
    have hx : x ∈ openSimplex s := ⟨w, hwpos, hwsum, rfl⟩
    have hxs := openSimplex_subset_convexHull s hx
    refine ⟨x, hx, ?_⟩
    rw [simplicialMap_eq_of_mem K φ hs hxs, ← hwy]
    exact Finset.sum_congr rfl fun v hv => by
      rw [weights_eq (K.indep hs) hxs hwsum rfl v hv]

open Classical in
theorem exists_affineMap_leftInverse_simplicialMap {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) :
    ∃ B : F →ᵃ[ℝ] E, ∀ x ∈ convexHull ℝ (s : Set E), B (simplicialMap K φ x) = x := by
  have hφdata := (affineIndependent_image_iff s φ).mp hφ
  obtain ⟨B, hB⟩ := exists_affineMap_eqOn hφdata.2 (Function.invFunOn φ (s : Set E))
  have hBφ : ∀ v ∈ s, B (φ v) = v := by
    intro v hv
    rw [hB (φ v) (Finset.mem_image_of_mem φ hv)]
    exact hφdata.1.leftInvOn_invFunOn hv
  refine ⟨B, fun x hx => ?_⟩
  rw [simplicialMap_eq_of_mem K φ hs hx, affineMap_apply_sum_smul_comp B φ (sum_weights hx)]
  calc ∑ v ∈ s, weights s x v • B (φ v) = ∑ v ∈ s, weights s x v • v :=
      Finset.sum_congr rfl fun v hv => by rw [hBφ v hv]
    _ = x := sum_weights_smul hx

open Classical in
theorem exists_ray_preimage_openSimplex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {d : F} (hd : d ≠ 0)
    (hray : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → simplicialMap K φ x + r • d ∈ openSimplex (s.image φ)) :
    ∃ e : E, e ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • e ∈ openSimplex s ∧ simplicialMap K φ (x + r • e) = simplicialMap K φ x + r • d := by
  obtain ⟨B, hB⟩ := exists_affineMap_leftInverse_simplicialMap K φ hs hφ
  have hBmap : ∀ r : ℝ, B (simplicialMap K φ x + r • d) = x + r • B.linear d := by
    intro r
    rw [add_comm (simplicialMap K φ x)]
    change B ((r • d) +ᵥ simplicialMap K φ x) = x + r • B.linear d
    rw [B.map_vadd, B.linear.map_smul, hB x hx]
    exact add_comm _ _
  have hresult : ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • B.linear d ∈ openSimplex s ∧
        simplicialMap K φ (x + r • B.linear d) = simplicialMap K φ x + r • d := by
    filter_upwards [hray] with r hr hpos
    have hy := hr hpos
    rw [← image_openSimplex_simplicialMap K φ hs ((affineIndependent_image_iff s φ).mp hφ).1] at hy
    obtain ⟨z, hz, hfz⟩ := hy
    have hz' : z = x + r • B.linear d := by
      rw [← hB z (openSimplex_subset_convexHull s hz), hfz, hBmap]
    rw [← hz']
    exact ⟨hz, hfz⟩
  refine ⟨B.linear d, ?_, hresult⟩
  intro he
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hresult
  have hr : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have h := (hball hr (half_pos hε)).2
  rw [he, smul_zero, add_zero] at h
  have hzero := congrArg (fun z => z - simplicialMap K φ x) h
  simp only [sub_self, add_sub_cancel_left] at hzero
  exact (smul_ne_zero (half_pos hε).ne' hd) hzero.symm

open Classical in
theorem existsUnique_neighbor_mem_preimage_transverse_coface {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (φ : E → F)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card) {x w : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hw : w ∉ s) (hws : insert w s ∈ K.faces)
    (hφ : AffineIndependent ℝ (fun v : (insert w s : Finset E) => φ v))
    (htrans : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    ∃! y, y ≠ x ∧ {x, y} ∈ G.faces ∧ y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
  have hφdata := (affineIndependent_image_iff (insert w s) φ).mp hφ
  have hφs : InjOn φ (s : Set E) := hφdata.1.mono (fun _ hv => Finset.mem_insert_of_mem hv)
  have hφw : φ w ∉ s.image φ := by
    rintro h
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp h
    have hvw := hφdata.1 (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self w s) heq
    exact hw (hvw ▸ hv)
  have hφind : AffineIndependent ℝ ((↑) : ↥(insert (φ w) (s.image φ) : Finset F) → F) := by
    rw [← Finset.image_insert]
    exact hφdata.2
  have hwspan := notMem_affineSpan_of_affineIndependent_insert hφw hφind
  have hxφ : simplicialMap K φ x ∈ openSimplex (s.image φ) := by
    rw [← image_openSimplex_simplicialMap K φ hs hφs]
    exact ⟨x, hx, rfl⟩
  have hxt0 : simplicialMap K φ x + 0 ∈ openSimplex t := by simpa only [add_zero] using hxt
  obtain ⟨d, hd, hray⟩ := exists_ray_into_transverse_face hxφ hxt0 hwspan htrans.sup_eq_top
  have hxws : x ∈ convexHull ℝ ((insert w s : Finset E) : Set E) :=
    convexHull_mono (fun _ hv => Finset.mem_insert_of_mem hv) (openSimplex_subset_convexHull s hx)
  obtain ⟨e, he, hraye⟩ := exists_ray_preimage_openSimplex K φ hws hφ hxws hd (by
    filter_upwards [hray] with r hr hpos
    simpa only [Finset.image_insert] using (hr hpos).1)
  have hcoface : ∀ u ∈ K.faces, insert w s ⊆ u → u.card ≤ (insert w s).card := by
    intro u hu hsub
    rw [Finset.card_insert_of_notMem hw]
    exact hsbound u hu ((Finset.subset_insert w s).trans hsub)
  have hrayG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • e ∈ G.space ∧ x + r • e ∈ openSimplex (insert w s) := by
    filter_upwards [hray, hraye] with r hr hre hpos
    refine ⟨?_, (hre hpos).1⟩
    rw [hspace]
    refine ⟨K.convexHull_subset_space hws (openSimplex_subset_convexHull _ (hre hpos).1), ?_⟩
    change simplicialMap K φ (x + r • e) ∈ L.space
    rw [(hre hpos).2]
    apply L.convexHull_subset_space ht
    apply openSimplex_subset_convexHull t
    simpa only [add_zero] using (hr hpos).2
  have hcarrierK : ∀ u ∈ G.faces, ∃ v ∈ K.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) := by
    intro u hu
    obtain ⟨v, hv, z, _, hsub⟩ := hcarrier u hu
    exact ⟨v, hv, fun q hq => (hsub hq).1⟩
  obtain ⟨y, hyx, hyface, hyws⟩ := exists_neighbor_mem_convexHull_of_eventually K G hcard
    hcarrierK hws hcoface hxG he hrayG
  have hdir : ∀ q, {x, q} ∈ G.faces →
      simplicialMap K φ q - simplicialMap K φ x ∈ vectorSpan ℝ (t : Set F) := by
    intro q hq
    obtain ⟨u, _, v, hv, hsub⟩ := hcarrier _ hq
    have hxv : simplicialMap K φ x ∈ convexHull ℝ (v : Set F) :=
      (hsub (subset_convexHull ℝ _ (by simp))).2
    have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxv
    have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
    have hqv : simplicialMap K φ q ∈ convexHull ℝ (v : Set F) :=
      (hsub (subset_convexHull ℝ _ (by simp))).2
    rw [hvt] at hqv
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hqv)
      (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
  obtain ⟨B, hB⟩ := exists_affineMap_leftInverse_simplicialMap K φ hws hφ
  have hBdir : ∀ q ∈ convexHull ℝ ((insert w s : Finset E) : Set E),
      B.linear (simplicialMap K φ q - simplicialMap K φ x) = q - x := by
    intro q hq
    change B.linear (simplicialMap K φ q -ᵥ simplicialMap K φ x) = q - x
    rw [B.linearMap_vsub, hB q hq, hB x hxws, vsub_eq_sub]
  have hinj := injOn_simplicialMap_convexHull K φ hws hφ
  have hmem : ∀ q ∈ convexHull ℝ ((insert w s : Finset E) : Set E),
      simplicialMap K φ q ∈ convexHull ℝ ((insert (φ w) (s.image φ) : Finset F) : Set F) := by
    intro q hq
    rw [← Finset.image_insert]
    exact simplicialMap_mem_convexHull_image K φ hws hq
  refine ⟨y, ⟨hyx, hyface, hyws⟩, ?_⟩
  rintro z ⟨hzx, hzface, hzws⟩
  obtain ⟨c, hc, hcy⟩ := exists_pos_smul_sub_eq_of_mem_transverse_cone
    (openSimplex_subset_convexHull _ hxφ) (hmem z hzws) (hmem y hyws)
    (fun h => hzx (hinj hzws hxws h)) (fun h => hyx (hinj hyws hxws h))
    (vectorSpan ℝ (t : Set F)) (hdir z hzface) (hdir y hyface) htrans.disjoint
  have heq := congrArg B.linear hcy
  rw [map_smul, hBdir z hzws, hBdir y hyws] at heq
  have hylink : y ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hyx, hyface⟩
  have hzlink : z ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hzx, hzface⟩
  apply isRadiallyInjective_geometricLink G y hylink z hzlink c hc
  calc z = x + (z - x) := by abel
    _ = x + c • (y - x) := by rw [heq]

open Classical in
theorem existsUnique_preimage_transverse_coface_of_neighbor {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) (φ : E → F)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x y : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t)
    (hyx : y ≠ x) (hyface : {x, y} ∈ G.faces)
    (htrans : Disjoint (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    ∃! w, w ∉ s ∧ insert w s ∈ K.faces ∧
      y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
  obtain ⟨u, hu, v, hv, hsub⟩ := hcarrier _ hyface
  have hxuv := hsub (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
  have hyuv := hsub (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
  have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxuv.2
  have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
  have hyt : simplicialMap K φ y ∈ convexHull ℝ (t : Set F) := hvt ▸ hyuv.2
  have hyV : simplicialMap K φ y - simplicialMap K φ x ∈ vectorSpan ℝ (t : Set F) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ hyt)
      (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
  have hynot : y ∉ convexHull ℝ (s : Set E) := by
    intro hys
    have hxs := openSimplex_subset_convexHull s hx
    have hyS : simplicialMap K φ y - simplicialMap K φ x ∈ vectorSpan ℝ (s.image φ : Set F) := by
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ (simplicialMap_mem_convexHull_image K φ hs hys))
        (convexHull_subset_affineSpan _ (simplicialMap_mem_convexHull_image K φ hs hxs))
    exact hyx (injOn_simplicialMap_convexHull K φ hs hφ hys hxs
      (sub_eq_zero.mp (Submodule.disjoint_def.mp htrans _ hyS hyV)))
  have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxuv.1
  have hlt : s.card < u.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsu, fun h => hynot (h.symm ▸ hyuv.1)⟩)
  have hbound := hsbound u hu hsu
  have hcard : s.card + 1 = u.card := by omega
  obtain ⟨w, hw, hwu⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsu, hcard⟩
  have hws : insert w s ∈ K.faces := hwu.symm ▸ hu
  have hyw : y ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := hwu.symm ▸ hyuv.1
  refine ⟨w, ⟨hw, hws, hyw⟩, ?_⟩
  rintro z ⟨_, hzs, hyz⟩
  by_contra hzw
  have hinter : (insert z s ∩ insert w s : Finset E) = s := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqs, hqw | hqs⟩
      · exact (hzw hqw).elim
      · exact hqs
      · exact hqs
      · exact hqs
    · exact fun hqs => ⟨Or.inr hqs, Or.inr hqs⟩
  have hys := K.inter_subset_convexHull hzs hws ⟨hyz, hyw⟩
  rw [← Finset.coe_inter, hinter] at hys
  exact hynot hys

open Classical in
theorem exists_bijOn_cofaces_preimage_neighbors {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (φ : E → F)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hind : ∀ u ∈ K.faces, s ⊆ u → AffineIndependent ℝ (fun v : u => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    ∃ f : E → E, BijOn f {w | w ∉ s ∧ insert w s ∈ K.faces} {y | y ≠ x ∧ {x, y} ∈ G.faces} ∧
      ∀ w, w ∉ s → insert w s ∈ K.faces → f w ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
  have hforward := fun w hw hws => existsUnique_neighbor_mem_preimage_transverse_coface K L G φ
    hcard hspace hcarrier hs ht hsbound htmax hx hxt hxG hw hws
    (hind _ hws (Finset.subset_insert w s)) htrans
  have hreverse := fun y hyx hyface => existsUnique_preimage_transverse_coface_of_neighbor K L G φ
    hcarrier hs ht hsbound htmax (hind s hs (Finset.Subset.refl s)) hx hxt
    (y := y) hyx hyface htrans.disjoint
  let W := {w | w ∉ s ∧ insert w s ∈ K.faces}
  choose q hq huniq using fun w : W => hforward w.val w.property.1 w.property.2
  let f : E → E := fun w => if hw : w ∈ W then q ⟨w, hw⟩ else x
  have hf : ∀ w ∈ W, f w ≠ x ∧ {x, f w} ∈ G.faces ∧
      f w ∈ convexHull ℝ ((insert w s : Finset E) : Set E) := by
    intro w hw
    simpa only [f, dite_eq_left hw] using hq ⟨w, hw⟩
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun w hw hws => (hf w ⟨hw, hws⟩).2.2⟩
  · intro w hw
    exact ⟨(hf w hw).1, (hf w hw).2.1⟩
  · intro a ha b hb hab
    obtain ⟨w, _, hwuniq⟩ := hreverse (f a) (hf a ha).1 (hf a ha).2.1
    have haw := hwuniq a ⟨ha.1, ha.2, (hf a ha).2.2⟩
    have hbw := hwuniq b ⟨hb.1, hb.2, hab.symm ▸ (hf b hb).2.2⟩
    exact haw.trans hbw.symm
  · intro y hy
    obtain ⟨w, hw, _⟩ := hreverse y hy.1 hy.2
    have hwW : w ∈ W := ⟨hw.1, hw.2.1⟩
    refine ⟨w, hwW, ?_⟩
    rw [show f w = q ⟨w, hwW⟩ by simp only [f, dite_eq_left hwW]]
    exact (huniq ⟨w, hwW⟩ y ⟨hy.1, hy.2, hw.2.2⟩).symm

open Classical in
theorem neighbors_singleton_or_pair_of_preimage_transverse_codimension_one [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] (φ : E → F) {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card = n + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hind : ∀ u ∈ K.faces, s ⊆ u → AffineIndependent ℝ (fun v : u => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    (∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
      ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hscard]
    exact hK.card_le K hu
  obtain ⟨f, hf, _⟩ := exists_bijOn_cofaces_preimage_neighbors K L G φ hcard hspace hcarrier
    hs ht hsbound htmax hind hx hxt hxG htrans
  have himage := hf.image_eq
  rcases hK.codimension_one_cofaces K hs hscard with ⟨a, ha⟩ | ⟨a, b, hab, habset⟩
  · rw [ha, Set.image_singleton] at himage
    exact Or.inl ⟨f a, himage.symm⟩
  · have hac : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by rw [habset]; exact Set.mem_insert a _
    have hbc : b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by
      rw [habset]
      exact Or.inr rfl
    have hneq : f a ≠ f b := fun h => hab (hf.injOn hac hbc h)
    rw [habset, Set.image_pair] at himage
    exact Or.inr ⟨f a, f b, hneq, himage.symm⟩

open Classical in
theorem neighbors_eq_pair_of_preimage_transverse_codimension_one [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] (φ : E → F) {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card = n + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hind : ∀ u ∈ K.faces, s ⊆ u → AffineIndependent ℝ (fun v : u => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hxint : x ∉ (boundaryComplex (n + 1) K).space)
    (htrans : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hscard]
    exact hK.card_le K hu
  have hlink := hK.isPLSphere_or_isPLBall_geometricLink K hs hscard le_rfl
  rw [Nat.sub_self] at hlink
  have hlinkSphere : IsPLSphere 0 (SimplicialComplex.geometricLink K s).space := by
    rcases hlink with hS | hB
    · exact hS
    · apply False.elim
      apply hxint
      have hsB : s ∈ (boundaryComplex (n + 1) K).faces :=
        mem_boundaryComplex_faces_of_isPLBall (n + 1) K hs (by omega)
          (by simpa only [hscard, Nat.sub_self] using hB)
      exact (boundaryComplex (n + 1) K).convexHull_subset_space hsB (openSimplex_subset_convexHull
        s hx)
  rw [geometricLink_space_eq_coface_vertices_of_card_le K s hsbound] at hlinkSphere
  obtain ⟨a, b, hab, habset⟩ := isPLSphere_zero_iff.mp hlinkSphere
  obtain ⟨f, hf, _⟩ := exists_bijOn_cofaces_preimage_neighbors K L G φ hcard hspace hcarrier
    hs ht hsbound htmax hind hx hxt hxG htrans
  have hac : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by rw [habset]; exact Set.mem_insert a _
  have hbc : b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by rw [habset]; exact Or.inr rfl
  have hneq : f a ≠ f b := fun h => hab (hf.injOn hac hbc h)
  have himage := hf.image_eq
  rw [habset, Set.image_pair] at himage
  exact ⟨f a, f b, hneq, himage.symm⟩

open Classical in
theorem neighbors_singleton_of_preimage_transverse_boundary_face [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite G.faces] (φ : E → F) {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card = n + 1)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hind : ∀ u ∈ K.faces, s ⊆ u → AffineIndependent ℝ (fun v : u => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hxB : x ∈ (boundaryComplex (n + 1) K).space)
    (htrans : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))) :
    ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a} := by
  have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
    intro u hu _
    rw [hscard]
    exact hK.card_le K hu
  have hsB : s ∈ (boundaryComplex (n + 1) K).faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset (n + 1) K) hs hnot hx hxB
  have hlink := ((hK.mem_boundaryComplex_faces_iff K).mp hsB).2.2
  rw [hscard, Nat.sub_self, geometricLink_space_eq_coface_vertices_of_card_le K s hsbound] at hlink
  obtain ⟨a, ha⟩ := isPLBall_zero_iff.mp hlink
  obtain ⟨f, hf, _⟩ := exists_bijOn_cofaces_preimage_neighbors K L G φ hcard hspace hcarrier
    hs ht hsbound htmax hind hx hxt hxG htrans
  have himage := hf.image_eq
  rw [ha, Set.image_singleton] at himage
  exact ⟨f a, himage.symm⟩

open Classical in
theorem preimage_openSimplex_of_affine_leftInverse {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces)
    (hφ : InjOn φ (s : Set E)) (B : F →ᵃ[ℝ] E)
    (hB : ∀ x ∈ convexHull ℝ (s : Set E), B (simplicialMap K φ x) = x)
    {y : F} (hy : y ∈ openSimplex (s.image φ)) :
    B y ∈ openSimplex s ∧ simplicialMap K φ (B y) = y := by
  rw [← image_openSimplex_simplicialMap K φ hs hφ] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hB x (openSimplex_subset_convexHull s hx)]
  exact ⟨hx, rfl⟩

open Classical in
theorem neighbors_eq_pair_of_preimage_finrank_inter_eq_one {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (φ : E → F)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hdim : Module.finrank ℝ
      (vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F) : Submodule ℝ F) = 1) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  let V : Submodule ℝ F := vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F)
  obtain ⟨b⟩ := (finrank_eq_one_iff (K := ℝ) (V := V) (Fin 1)).mp hdim
  let d : F := b 0
  have hdV : d ∈ V := (b 0).property
  have hd : d ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  obtain ⟨B, hB⟩ := exists_affineMap_leftInverse_simplicialMap K φ hs hφ
  let e := B.linear d
  have hxφ : simplicialMap K φ x ∈ openSimplex (s.image φ) := by
    rw [← image_openSimplex_simplicialMap K φ hs ((affineIndependent_image_iff s φ).mp hφ).1]
    exact ⟨x, hx, rfl⟩
  have hBmap : ∀ r : ℝ, B (simplicialMap K φ x + r • d) = x + r • e := by
    intro r
    rw [add_comm (simplicialMap K φ x)]
    change B ((r • d) +ᵥ simplicialMap K φ x) = x + r • e
    rw [B.map_vadd, B.linear.map_smul, hB x (openSimplex_subset_convexHull s hx)]
    exact add_comm _ _
  have hmodel : ∀ᶠ r : ℝ in 𝓝 0, x + r • e ∈ G.space ∧
      simplicialMap K φ (x + r • e) = simplicialMap K φ x + r • d := by
    filter_upwards [eventually_mem_openSimplex_of_mem_vectorSpan hxφ hdV.1,
      eventually_mem_openSimplex_of_mem_vectorSpan hxt hdV.2] with r hrs hrt
    have hp := preimage_openSimplex_of_affine_leftInverse K φ hs
      ((affineIndependent_image_iff s φ).mp hφ).1 B hB hrs
    rw [hBmap] at hp
    refine ⟨?_, hp.2⟩
    rw [hspace]
    refine ⟨K.convexHull_subset_space hs (openSimplex_subset_convexHull s hp.1), ?_⟩
    change simplicialMap K φ (x + r • e) ∈ L.space
    rw [hp.2]
    exact L.convexHull_subset_space ht (openSimplex_subset_convexHull t hrt)
  have he : e ≠ 0 := by
    intro he0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmodel
    have hr : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have h := (hball hr).2
    rw [he0, smul_zero, add_zero] at h
    have hzero := congrArg (fun z => z - simplicialMap K φ x) h
    simp only [sub_self, add_sub_cancel_left] at hzero
    exact (smul_ne_zero (half_pos hε).ne' hd) hzero.symm
  apply neighbors_eq_pair_of_direction G hcard hxG he
  · filter_upwards [hmodel] with r hr _
    exact hr.1
  · have hn : Filter.Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    filter_upwards [hn.eventually hmodel] with r hr _
    simpa only [neg_smul, smul_neg] using hr.1
  · intro q hq
    obtain ⟨u, hu, v, hv, hsub⟩ := hcarrier _ hq
    have hxuv := hsub (subset_convexHull ℝ _ (show x ∈ (({x, q} : Finset E) : Set E) by simp))
    have hquv := hsub (subset_convexHull ℝ _ (show q ∈ (({x, q} : Finset E) : Set E) by simp))
    have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxuv.1
    have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxuv.2
    have hus : u = s := (Finset.eq_of_subset_of_card_le hsu (hsmax u hu hsu)).symm
    have hvt : v = t := (Finset.eq_of_subset_of_card_le htv (htmax v hv htv)).symm
    rw [hus, hvt] at hquv
    have hdir : simplicialMap K φ q - simplicialMap K φ x ∈ V := by
      constructor
      · change simplicialMap K φ q - simplicialMap K φ x ∈ vectorSpan ℝ (s.image φ : Set F)
        simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (convexHull_subset_affineSpan _ (simplicialMap_mem_convexHull_image K φ hs hquv.1))
          (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxφ))
      · change simplicialMap K φ q - simplicialMap K φ x ∈ vectorSpan ℝ (t : Set F)
        simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (convexHull_subset_affineSpan _ hquv.2)
          (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxt))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (b 0) (b.ne_zero 0)).mp hdim
      ⟨simplicialMap K φ q - simplicialMap K φ x, hdir⟩
    have hc' : c • d = simplicialMap K φ q - simplicialMap K φ x := congrArg Subtype.val hc
    have h := congrArg B.linear hc'
    rw [map_smul] at h
    change c • e = B.linear (simplicialMap K φ q -ᵥ simplicialMap K φ x) at h
    rw [B.linearMap_vsub, hB q hquv.1, hB x (openSimplex_subset_convexHull s hx), vsub_eq_sub] at h
    exact ⟨c, h⟩

open Classical in
theorem exists_neighbor_mem_preimage_convexHull_of_eventually {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (f : E → F) (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hcarrier : ∀ u ∈ G.faces, ∃ t ∈ L.faces,
      MapsTo f (convexHull ℝ (u : Set E)) (convexHull ℝ (t : Set F)))
    {s : Finset F} (hs : s ∈ L.faces)
    (hmax : ∀ u ∈ L.faces, s ⊆ u → u.card ≤ s.card) {x d : E}
    (hx : {x} ∈ G.faces) (hd : d ≠ 0)
    (hray : ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      x + r • d ∈ G.space ∧ f (x + r • d) ∈ openSimplex s) :
    ∃ y, y ≠ x ∧ {x, y} ∈ G.faces ∧ f y ∈ convexHull ℝ (s : Set F) := by
  have hrayG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • d ∈ G.space := by
    filter_upwards [hray] with r hr
    exact fun hpos => (hr hpos).1
  obtain ⟨c, hc, hyx, hyface⟩ := exists_neighbor_on_ray_of_eventually G hcard hx hd hrayG
  obtain ⟨u, hu, hsub⟩ := hcarrier _ hyface
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hray
  let r : ℝ := min (ε / 2) (c / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrc : r ≤ c := le_trans (min_le_right _ _) (by linarith)
  have hmem : r ∈ ball (0 : ℝ) ε := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr] using hrε
  have hqs : f (x + r • d) ∈ openSimplex s := (hball hmem hr).2
  have hqedge : x + r • d ∈ convexHull ℝ (({x, x + c • d} : Finset E) : Set E) := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image]
    refine ⟨r / c, ⟨div_nonneg hr.le hc.le, (div_le_one hc).mpr hrc⟩, ?_⟩
    change (1 - r / c) • x + (r / c) • (x + c • d) = x + r • d
    rw [← add_smul_sub_eq_combo, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull L hs hu hqs (hsub hqedge)
  have hueq : u = s := (Finset.eq_of_subset_of_card_le hsu (hmax u hu hsu)).symm
  refine ⟨x + c • d, hyx, hyface, ?_⟩
  rw [← hueq]
  exact hsub (subset_convexHull ℝ _ (by simp))

open Classical in
theorem existsUnique_neighbor_mem_preimage_target_coface {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (φ : E → F)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (htbound : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card + 1)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x : E} {w : F}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (hw : w ∉ t) (hwt : insert w t ∈ L.faces)
    (htrans : IsCompl (vectorSpan ℝ (t : Set F)) (vectorSpan ℝ (s.image φ : Set F))) :
    ∃! y, y ≠ x ∧ {x, y} ∈ G.faces ∧
      simplicialMap K φ y ∈ convexHull ℝ ((insert w t : Finset F) : Set F) := by
  have hxφ : simplicialMap K φ x ∈ openSimplex (s.image φ) := by
    rw [← image_openSimplex_simplicialMap K φ hs ((affineIndependent_image_iff s φ).mp hφ).1]
    exact ⟨x, hx, rfl⟩
  have hxφ0 : simplicialMap K φ x + 0 ∈ openSimplex (s.image φ) := by
    simpa only [add_zero] using hxφ
  have hwspan := notMem_affineSpan_of_affineIndependent_insert hw (L.indep hwt)
  obtain ⟨d, hd, hray⟩ := exists_ray_into_transverse_face hxt hxφ0 hwspan htrans.sup_eq_top
  obtain ⟨e, he, hraye⟩ := exists_ray_preimage_openSimplex K φ hs hφ
    (openSimplex_subset_convexHull s hx) hd (by
      filter_upwards [hray] with r hr hpos
      simpa only [add_zero] using (hr hpos).2)
  have hcoface : ∀ u ∈ L.faces, insert w t ⊆ u → u.card ≤ (insert w t).card := by
    intro u hu hsub
    rw [Finset.card_insert_of_notMem hw]
    exact htbound u hu ((Finset.subset_insert w t).trans hsub)
  have hrayG : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → x + r • e ∈ G.space ∧
      simplicialMap K φ (x + r • e) ∈ openSimplex (insert w t) := by
    filter_upwards [hray, hraye] with r hr hre hpos
    have htarget : simplicialMap K φ (x + r • e) ∈ openSimplex (insert w t) := by
      rw [(hre hpos).2]
      exact (hr hpos).1
    refine ⟨?_, htarget⟩
    rw [hspace]
    exact ⟨K.convexHull_subset_space hs (openSimplex_subset_convexHull s (hre hpos).1),
      L.convexHull_subset_space hwt (openSimplex_subset_convexHull _ htarget)⟩
  have hcarrierL : ∀ u ∈ G.faces, ∃ v ∈ L.faces,
      MapsTo (simplicialMap K φ) (convexHull ℝ (u : Set E)) (convexHull ℝ (v : Set F)) := by
    intro u hu
    obtain ⟨v, _, z, hz, hsub⟩ := hcarrier u hu
    exact ⟨z, hz, fun q hq => (hsub hq).2⟩
  obtain ⟨y, hyx, hyface, hywt⟩ := exists_neighbor_mem_preimage_convexHull_of_eventually L G
    (simplicialMap K φ) hcard hcarrierL hwt hcoface hxG he hrayG
  have hmem : ∀ q, {x, q} ∈ G.faces → q ∈ convexHull ℝ (s : Set E) := by
    intro q hq
    obtain ⟨u, hu, v, _, hsub⟩ := hcarrier _ hq
    have hxu := (hsub (subset_convexHull ℝ _ (show x ∈ (({x, q} : Finset E) : Set E) by simp))).1
    have hqu := (hsub (subset_convexHull ℝ _ (show q ∈ (({x, q} : Finset E) : Set E) by simp))).1
    have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxu
    have hus : u = s := (Finset.eq_of_subset_of_card_le hsu (hsmax u hu hsu)).symm
    exact hus ▸ hqu
  have hdir : ∀ q, {x, q} ∈ G.faces →
      simplicialMap K φ q - simplicialMap K φ x ∈ vectorSpan ℝ (s.image φ : Set F) := by
    intro q hq
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ (simplicialMap_mem_convexHull_image K φ hs (hmem q hq)))
      (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull _ hxφ))
  obtain ⟨B, hB⟩ := exists_affineMap_leftInverse_simplicialMap K φ hs hφ
  have hBdir : ∀ q, {x, q} ∈ G.faces →
      B.linear (simplicialMap K φ q - simplicialMap K φ x) = q - x := by
    intro q hq
    change B.linear (simplicialMap K φ q -ᵥ simplicialMap K φ x) = q - x
    rw [B.linearMap_vsub, hB q (hmem q hq), hB x (openSimplex_subset_convexHull s hx), vsub_eq_sub]
  have hinj := injOn_simplicialMap_convexHull K φ hs hφ
  refine ⟨y, ⟨hyx, hyface, hywt⟩, ?_⟩
  rintro z ⟨hzx, hzface, hzwt⟩
  obtain ⟨c, hc, hcy⟩ := exists_pos_smul_sub_eq_of_mem_transverse_cone
    (openSimplex_subset_convexHull t hxt) hzwt hywt
    (fun h => hzx (hinj (hmem z hzface) (openSimplex_subset_convexHull s hx) h))
    (fun h => hyx (hinj (hmem y hyface) (openSimplex_subset_convexHull s hx) h))
    (vectorSpan ℝ (s.image φ : Set F)) (hdir z hzface) (hdir y hyface) htrans.disjoint
  have heq := congrArg B.linear hcy
  rw [map_smul, hBdir z hzface, hBdir y hyface] at heq
  have hylink : y ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hyx, hyface⟩
  have hzlink : z ∈ (SimplicialComplex.geometricLink G {x}).space := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard x]
    exact ⟨hzx, hzface⟩
  apply isRadiallyInjective_geometricLink G y hylink z hzlink c hc
  calc z = x + (z - x) := by abel
    _ = x + c • (y - x) := by rw [heq]

open Classical in
theorem existsUnique_preimage_target_coface_of_neighbor {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) (φ : E → F)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (htbound : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card + 1)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x y : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t)
    (hyx : y ≠ x) (hyface : {x, y} ∈ G.faces)
    (htrans : Disjoint (vectorSpan ℝ (t : Set F)) (vectorSpan ℝ (s.image φ : Set F))) :
    ∃! w, w ∉ t ∧ insert w t ∈ L.faces ∧
      simplicialMap K φ y ∈ convexHull ℝ ((insert w t : Finset F) : Set F) := by
  obtain ⟨u, hu, v, hv, hsub⟩ := hcarrier _ hyface
  have hxuv := hsub (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
  have hyuv := hsub (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
  have hsu := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hu hx hxuv.1
  have hus : u = s := (Finset.eq_of_subset_of_card_le hsu (hsmax u hu hsu)).symm
  have hys : y ∈ convexHull ℝ (s : Set E) := hus ▸ hyuv.1
  have hyV : simplicialMap K φ y - simplicialMap K φ x ∈ vectorSpan ℝ (s.image φ : Set F) := by
    simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ (simplicialMap_mem_convexHull_image K φ hs hys))
      (convexHull_subset_affineSpan _
        (simplicialMap_mem_convexHull_image K φ hs (openSimplex_subset_convexHull s hx)))
  have hynot : simplicialMap K φ y ∉ convexHull ℝ (t : Set F) := by
    intro hyt
    have hyT : simplicialMap K φ y - simplicialMap K φ x ∈ vectorSpan ℝ (t : Set F) := by
      simpa only [direction_affineSpan, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hyt)
        (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull t hxt))
    apply hyx
    apply injOn_simplicialMap_convexHull K φ hs hφ hys (openSimplex_subset_convexHull s hx)
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp htrans _ hyT hyV)
  have htv := face_subset_of_mem_openSimplex_of_mem_convexHull L ht hv hxt hxuv.2
  have hlt : t.card < v.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨htv, fun h => hynot (h.symm ▸ hyuv.2)⟩)
  have hbound := htbound v hv htv
  have hcard : t.card + 1 = v.card := by omega
  obtain ⟨w, hw, hwv⟩ := Finset.exists_eq_insert_iff.mpr ⟨htv, hcard⟩
  have hwt : insert w t ∈ L.faces := hwv.symm ▸ hv
  have hyw : simplicialMap K φ y ∈ convexHull ℝ ((insert w t : Finset F) : Set F) := hwv.symm ▸
    hyuv.2
  refine ⟨w, ⟨hw, hwt, hyw⟩, ?_⟩
  rintro z ⟨_, hzt, hyz⟩
  by_contra hzw
  have hinter : (insert z t ∩ insert w t : Finset F) = t := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqt, hqw | hqt⟩
      · exact (hzw hqw).elim
      · exact hqt
      · exact hqt
      · exact hqt
    · exact fun hqt => ⟨Or.inr hqt, Or.inr hqt⟩
  have hyt := L.inter_subset_convexHull hzt hwt ⟨hyz, hyw⟩
  rw [← Finset.coe_inter, hinter] at hyt
  exact hynot hyt

open Classical in
theorem exists_bijOn_target_cofaces_preimage_neighbors {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (φ : E → F)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (htbound : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card + 1)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (t : Set F)) (vectorSpan ℝ (s.image φ : Set F))) :
    ∃ f : F → E, BijOn f {w | w ∉ t ∧ insert w t ∈ L.faces} {y | y ≠ x ∧ {x, y} ∈ G.faces} ∧
      ∀ w, w ∉ t → insert w t ∈ L.faces →
        simplicialMap K φ (f w) ∈ convexHull ℝ ((insert w t : Finset F) : Set F) := by
  have hforward := fun w hw hwt => existsUnique_neighbor_mem_preimage_target_coface K L G φ
    hcard hspace hcarrier hs hsmax htbound hφ hx hxt hxG (w := w) hw hwt htrans
  have hreverse := fun y hyx hyface => existsUnique_preimage_target_coface_of_neighbor K L G φ
    hcarrier hs ht hsmax htbound hφ hx hxt (y := y) hyx hyface htrans.disjoint
  let W := {w | w ∉ t ∧ insert w t ∈ L.faces}
  choose q hq huniq using fun w : W => hforward w.val w.property.1 w.property.2
  let f : F → E := fun w => if hw : w ∈ W then q ⟨w, hw⟩ else x
  have hf : ∀ w ∈ W, f w ≠ x ∧ {x, f w} ∈ G.faces ∧
      simplicialMap K φ (f w) ∈ convexHull ℝ ((insert w t : Finset F) : Set F) := by
    intro w hw
    simpa only [f, dite_eq_left hw] using hq ⟨w, hw⟩
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun w hw hwt => (hf w ⟨hw, hwt⟩).2.2⟩
  · intro w hw
    exact ⟨(hf w hw).1, (hf w hw).2.1⟩
  · intro a ha b hb hab
    obtain ⟨w, _, hwuniq⟩ := hreverse (f a) (hf a ha).1 (hf a ha).2.1
    have haw := hwuniq a ⟨ha.1, ha.2, (hf a ha).2.2⟩
    have hbw := hwuniq b ⟨hb.1, hb.2, hab.symm ▸ (hf b hb).2.2⟩
    exact haw.trans hbw.symm
  · intro y hy
    obtain ⟨w, hw, _⟩ := hreverse y hy.1 hy.2
    have hwW : w ∈ W := ⟨hw.1, hw.2.1⟩
    refine ⟨w, hwW, ?_⟩
    rw [show f w = q ⟨w, hwW⟩ by simp only [f, dite_eq_left hwW]]
    exact (huniq ⟨w, hwW⟩ y ⟨hy.1, hy.2, hw.2.2⟩).symm

open Classical in
theorem neighbors_eq_pair_of_preimage_target_codimension_one {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite L.faces] [Finite G.faces] (φ : E → F) {n : ℕ}
    (hL : IsCombinatorialManifold (n + 1) L)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    {s : Finset E} {t : Finset F} (hs : s ∈ K.faces) (ht : t ∈ L.faces) (htcard : t.card = n + 1)
    (hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card)
    (hφ : AffineIndependent ℝ (fun v : s => φ v)) {x : E}
    (hx : x ∈ openSimplex s) (hxt : simplicialMap K φ x ∈ openSimplex t) (hxG : {x} ∈ G.faces)
    (htrans : IsCompl (vectorSpan ℝ (t : Set F)) (vectorSpan ℝ (s.image φ : Set F))) :
    ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b} := by
  have htbound : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card + 1 := by
    intro u hu _
    rw [htcard]
    exact hL.card_le L hu
  obtain ⟨a, b, hab, habset⟩ := hL.codimension_one_cofaces L ht htcard
  obtain ⟨f, hf, _⟩ := exists_bijOn_target_cofaces_preimage_neighbors K L G φ hcard hspace hcarrier
    hs ht hsmax htbound hφ hx hxt hxG htrans
  have hac : a ∈ {w | w ∉ t ∧ insert w t ∈ L.faces} := by rw [habset]; exact Set.mem_insert a _
  have hbc : b ∈ {w | w ∉ t ∧ insert w t ∈ L.faces} := by rw [habset]; exact Or.inr rfl
  have hneq : f a ≠ f b := fun h => hab (hf.injOn hac hbc h)
  have himage := hf.image_eq
  rw [habset, Set.image_pair] at himage
  exact ⟨f a, f b, hneq, himage.symm⟩

open Classical in
theorem neighbors_singleton_or_pair_of_preimage_transverse_faces [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdimF : Module.finrank ℝ F = m + n + 1)
    (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {x : E} (hxG : {x} ∈ G.faces) :
    (x ∈ (boundaryComplex (m + 1) K).space ∧
      ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
    (x ∉ (boundaryComplex (m + 1) K).space ∧
      ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b}) := by
  have hxspace : x ∈ G.space := G.subset_space hxG (Finset.mem_singleton_self _)
  rw [hspace] at hxspace
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxspace.1
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openSimplex L hxspace.2
  have hst := htrans s hs t ht ⟨simplicialMap K φ x,
    simplicialMap_mem_convexHull_image K φ hs (openSimplex_subset_convexHull s hxs),
    openSimplex_subset_convexHull t hxt⟩
  have hsRank : Module.finrank ℝ (vectorSpan ℝ (s.image φ : Set F)) + 1 = s.card := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have : Nonempty s := ⟨⟨v, hv⟩⟩
    have hrange : Set.range (fun v : s => φ v) = (s.image φ : Set F) := by ext q; simp
    have h := (hind s hs).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range (fun v : s => φ v))) + 1 = Fintype.card s at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have htRank : Module.finrank ℝ (vectorSpan ℝ (t : Set F)) + 1 = t.card := by
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht
    have : Nonempty t := ⟨⟨v, hv⟩⟩
    have hrange : Set.range ((↑) : t → F) = (t : Set F) := by ext q; simp
    have h := (L.indep ht).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → F))) + 1 = Fintype.card t at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F))
  rw [hst] at hdim
  have hdim' : Module.finrank ℝ F +
      Module.finrank ℝ (vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F) : Submodule ℝ
        F) =
        Module.finrank ℝ (vectorSpan ℝ (s.image φ : Set F)) +
          Module.finrank ℝ (vectorSpan ℝ (t : Set F)) := by simpa using hdim
  have hsbound := hK.card_le K hs
  have htbound := hL.card_le L ht
  have hmaxint : s.card = m + 2 → x ∉ (boundaryComplex (m + 1) K).space := by
    intro hsc
    apply notMem_space_of_notMem_faces (boundaryComplex_faces_subset (m + 1) K) hs _ hxs
    intro hsB
    have hbound := ((hK.mem_boundaryComplex_faces_iff K).mp hsB).2.1
    omega
  have hcases : (s.card = m + 1 ∧ t.card = n + 2) ∨
      (s.card = m + 2 ∧ t.card = n + 1) ∨ (s.card = m + 2 ∧ t.card = n + 2) := by omega
  rcases hcases with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F) : Submodule ℝ F) = 0 := by
          omega
    have hcompl : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    by_cases hxB : x ∈ (boundaryComplex (m + 1) K).space
    · exact Or.inl ⟨hxB, neighbors_singleton_of_preimage_transverse_boundary_face K L G φ hK
        hcard hspace hcarrier hs ht hsc htmax (fun u hu _ => hind u hu) hxs hxt hxG hxB hcompl⟩
    · exact Or.inr ⟨hxB, neighbors_eq_pair_of_preimage_transverse_codimension_one K L G φ hK
        hcard hspace hcarrier hs ht hsc htmax (fun u hu _ => hind u hu) hxs hxt hxG hxB hcompl⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F) : Submodule ℝ F) = 0 := by
          omega
    have hcompl : IsCompl (vectorSpan ℝ (s.image φ : Set F)) (vectorSpan ℝ (t : Set F)) :=
      IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    exact Or.inr ⟨hmaxint hsc, neighbors_eq_pair_of_preimage_target_codimension_one K L G φ hL
      hcard hspace hcarrier hs ht htc hsmax (hind s hs) hxs hxt hxG hcompl.symm⟩
  · have hinf : Module.finrank ℝ
        (vectorSpan ℝ (s.image φ : Set F) ⊓ vectorSpan ℝ (t : Set F) : Submodule ℝ F) = 1 := by
          omega
    have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
      intro u hu _
      rw [hsc]
      exact hK.card_le K hu
    have htmax : ∀ u ∈ L.faces, t ⊆ u → u.card ≤ t.card := by
      intro u hu _
      rw [htc]
      exact hL.card_le L hu
    exact Or.inr ⟨hmaxint hsc, neighbors_eq_pair_of_preimage_finrank_inter_eq_one K L G φ hcard
      hspace hcarrier hs ht hsmax htmax (hind s hs) hxs hxt hxG hinf⟩

open Classical in
theorem isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    (G : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] [Finite G.faces]
    (φ : E → F) {m n : ℕ} (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdimF : Module.finrank ℝ F = m + n + 1)
    (hspace : G.space = K.space ∩ simplicialMap K φ ⁻¹' L.space)
    (hcarrier : ∀ u ∈ G.faces, ∃ v ∈ K.faces, ∃ z ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) ∩
        simplicialMap K φ ⁻¹' convexHull ℝ (z : Set F))
    (hind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => φ v))
    (htrans : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) :
    IsCombinatorialManifoldWithBoundary 1 G := by
  have hcard : ∀ u ∈ G.faces, u.card ≤ 2 := by
    intro u hu
    obtain ⟨s, hs, t, ht, hsub⟩ := hcarrier u hu
    obtain ⟨p, hp⟩ := G.nonempty_of_mem_faces hu
    have hpst := hsub (subset_convexHull ℝ _ hp)
    have hst := htrans s hs t ht ⟨simplicialMap K φ p,
      simplicialMap_mem_convexHull_image K φ hs hpst.1, hpst.2⟩
    have hbound := card_add_finrank_le_of_preimage_transverse_faces K L φ hs ht (G.indep hu)
      (G.nonempty_of_mem_faces hu) (hind s hs) ((subset_convexHull ℝ _).trans hsub) hst
    have hsbound := hK.card_le K hs
    have htbound := hL.card_le L ht
    omega
  apply (isCombinatorialManifoldWithBoundary_one_iff G).mpr
  refine ⟨hcard, fun x hx => ?_⟩
  rcases neighbors_singleton_or_pair_of_preimage_transverse_faces K L G φ hK hL hdimF hcard
    hspace hcarrier hind htrans hx with ⟨_, hsingle⟩ | ⟨_, hpair⟩
  · exact Or.inl hsingle
  · exact Or.inr hpair

open Classical in
theorem exists_small_simplicialMap_preimage_manifold_relative [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K B : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] (hBK : B.faces ⊆ K.faces) {m n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hL : IsCombinatorialManifold (n + 1) L) (hdimF : Module.finrank ℝ F = m + n + 1)
    (φ₀ : E → F)
    (hB : ∀ s ∈ B.faces, AffineIndependent ℝ (fun v : s => φ₀ v) ∧
      ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F) (G : Geometry.SimplicialComplex ℝ E),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ B.faces ⊆ K'.faces ∧
        IsPiecewiseAffineOn (simplicialMap K' φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap K' φ x) (simplicialMap K φ₀ x) < ε) ∧
        EqOn (simplicialMap K' φ) (simplicialMap K φ₀) B.space ∧
        (∀ s ∈ K'.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
          InjOn (simplicialMap K' φ) (convexHull ℝ (s : Set E)) ∧
          ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) ∧
        G.faces.Finite ∧ G.space = K.space ∩ simplicialMap K' φ ⁻¹' L.space ∧
        IsCombinatorialManifoldWithBoundary 1 G ∧
        ∀ x, {x} ∈ G.faces →
          (x ∈ (boundaryComplex (m + 1) K').space ∧
            ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
          (x ∉ (boundaryComplex (m + 1) K').space ∧
            ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b}) := by
  have hcard : ∀ s ∈ K.faces, s.card ≤ Module.finrank ℝ F + 1 := by
    intro s hs
    have h := hK.card_le K hs
    omega
  obtain ⟨K', φ, hK', hfinite, hB', hpl, hclose, hfix, hgood⟩ :=
    exists_small_simplicialMap_transverse_on_subcomplex K B L hBK hcard φ₀ hB hε
  have : Finite K'.faces := hfinite.to_subtype
  have hKman := hK.of_isSubdivision hK'
  obtain ⟨G, hGfinite, hGspace, hcarrier⟩ := exists_triangulation_preimage_of_transverse_faces
    K' L φ (fun s hs => (hgood s hs).1) (fun s hs => (hgood s hs).2.2)
  have : Finite G.faces := hGfinite.to_subtype
  have hcar : ∀ u ∈ G.faces, ∃ s ∈ K'.faces, ∃ t ∈ L.faces,
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (s : Set E) ∩
        simplicialMap K' φ ⁻¹' convexHull ℝ (t : Set F) := by
    intro u hu
    obtain ⟨s, hs, t, ht, hsub, _⟩ := hcarrier u hu
    exact ⟨s, hs, t, ht, hsub⟩
  have hGman := isCombinatorialManifoldWithBoundary_preimage_of_transverse_faces K' L G φ
    hKman hL hdimF hGspace hcar (fun s hs => (hgood s hs).1) (fun s hs => (hgood s hs).2.2)
  have hGspace' : G.space = K.space ∩ simplicialMap K' φ ⁻¹' L.space := by
    rwa [hK'.space_eq] at hGspace
  refine ⟨K', φ, G, hK', hfinite, hB', hpl, hclose, hfix, hgood, hGfinite, hGspace', hGman, ?_⟩
  intro x hx
  exact neighbors_singleton_or_pair_of_preimage_transverse_faces K' L G φ hKman hL hdimF
    (fun u hu => hGman.card_le G hu) hGspace hcar
    (fun s hs => (hgood s hs).1) (fun s hs => (hgood s hs).2.2) hx

open Classical in
theorem exists_small_simplicialMap_preimage_manifold_of_isPLBall [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    [Finite K.faces] [Finite L.faces] {m n : ℕ} (hK : IsPLBall (m + 1) K.space)
    (hL : IsCombinatorialManifold (n + 1) L) (hdimF : Module.finrank ℝ F = m + n + 1)
    (φ₀ : E → F)
    (hB : ∀ s ∈ (boundaryComplex (m + 1) K).faces, AffineIndependent ℝ (fun v : s => φ₀ v) ∧
      ∀ t ∈ L.faces, (convexHull ℝ (s.image φ₀ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
        vectorSpan ℝ (s.image φ₀ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F) (G : Geometry.SimplicialComplex ℝ E),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ (boundaryComplex (m + 1) K).faces ⊆ K'.faces ∧
        IsPiecewiseAffineOn (simplicialMap K' φ) K.space ∧
        (∀ x ∈ K.space, dist (simplicialMap K' φ x) (simplicialMap K φ₀ x) < ε) ∧
        EqOn (simplicialMap K' φ) (simplicialMap K φ₀) (boundaryComplex (m + 1) K).space ∧
        (∀ s ∈ K'.faces, AffineIndependent ℝ (fun v : s => φ v) ∧
          InjOn (simplicialMap K' φ) (convexHull ℝ (s : Set E)) ∧
          ∀ t ∈ L.faces, (convexHull ℝ (s.image φ : Set F) ∩ convexHull ℝ (t : Set F)).Nonempty →
            vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤) ∧
        G.faces.Finite ∧ G.space = K.space ∩ simplicialMap K' φ ⁻¹' L.space ∧
        IsCombinatorialManifoldWithBoundary 1 G ∧
        ∀ x, {x} ∈ G.faces →
          (x ∈ (boundaryComplex (m + 1) K).space ∧
            ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∨
          (x ∉ (boundaryComplex (m + 1) K).space ∧
            ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b}) := by
  obtain ⟨K', φ, G, hK', hfinite, hB', hpl, hclose, hfix, hgood, hGfinite, hGspace, hGman, hdeg⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative K (boundaryComplex (m + 1) K) L
      (boundaryComplex_faces_subset (m + 1) K) hK.isCombinatorialManifoldWithBoundary hL hdimF φ₀
        hB hε
  have : Finite K'.faces := hfinite.to_subtype
  obtain ⟨f, hf⟩ := hK
  have hf' : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) K'.space := by rwa [hK'.space_eq]
  have hboundary : (boundaryComplex (m + 1) K').space = (boundaryComplex (m + 1) K).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K' hf',
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hf]
  rw [hboundary] at hdeg
  exact ⟨K', φ, G, hK', hfinite, hB', hpl, hclose, hfix, hgood, hGfinite, hGspace, hGman, hdeg⟩

theorem IsPiecewiseAffineOn.exists_lipschitzWith_of_eq_zero_off [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : IsPiecewiseAffineOn f univ) {C : Set E} (hC : IsCompact C)
    (hzero : EqOn f (fun _ => 0) Cᶜ) : ∃ k : NNReal, LipschitzWith k f := by
  classical
  choose ι hι D A hD hnhds using fun x => hf x (mem_univ x)
  have hneigh : ∀ x ∈ C, (⋃ i, D x i) ∈ 𝓝 x := by
    intro x _
    simpa only [nhdsWithin_univ] using hnhds x
  obtain ⟨t, _, hcover⟩ := hC.elim_nhds_subcover (fun x => ⋃ i, D x i) hneigh
  have : ∀ x : t, Finite (ι x) := fun x => hι x
  let models : Unit ⊕ (Σ x : t, ι x) → E →ᵃ[ℝ] F :=
    Sum.elim (fun _ => AffineMap.const ℝ E 0) (fun p => A p.1 p.2)
  apply DifferentialGeometry.Analysis.exists_lipschitzWith_of_continuous_finite_affine_selection
    models (continuousOn_univ.mp hf.continuousOn)
  intro x
  by_cases hx : x ∈ C
  · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxy
    exact ⟨Sum.inr ⟨⟨y, hyt⟩, i⟩, (hD y i).2.2 hxi⟩
  · exact ⟨Sum.inl (), hzero hx⟩

theorem exists_isPolyhedron_neighborhood [FiniteDimensional ℝ E] {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ P : Set E, IsPolyhedron P ∧ C ⊆ interior P ∧ P ⊆ U := by
  classical
  choose P hP hPU hPx using fun x : C => exists_isHPolytope_subset_mem_nhds (hU.mem_nhds (hCU
    x.property))
  have hcover : C ⊆ ⋃ x : C, interior (P x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hPx ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (P x))
    (fun _ => isOpen_interior) hcover
  let Q : Set E := ⋃ x : t, P x
  refine ⟨Q, IsPolyhedron.iUnion (fun x : t => (hP x).isPolyhedron), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact interior_mono (subset_iUnion (fun y : t => P y) ⟨y, hyt⟩) hxy
  · exact iUnion_subset fun x => hPU x

theorem convexHull_subset_of_mem_interior_subcomplex (K B : Geometry.SimplicialComplex ℝ E)
    (hBK : B.faces ⊆ K.faces) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxB : x ∈ interior B.space) :
    convexHull ℝ (s : Set E) ⊆ B.space := by
  have hxcl : x ∈ closure (openSimplex s) :=
    convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hs) hx
  obtain ⟨y, hyB, hys⟩ := mem_closure_iff.mp hxcl (interior B.space) isOpen_interior hxB
  obtain ⟨t, ht, hyt⟩ := B.mem_space_iff.mp (interior_subset hyB)
  have hst := face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hBK ht) hys hyt
  exact (convexHull_mono (Finset.coe_subset.mpr hst)).trans (B.convexHull_subset_space ht)

open Classical in
theorem exists_piecewiseAffine_lipschitz_extension_of_affineOn_faces [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) :
    ∃ (g : E → F) (k : NNReal), IsPiecewiseAffineOn g univ ∧ LipschitzWith k g ∧
      EqOn g f K.space ∧ EqOn g (fun _ => 0) Uᶜ ∧
      ∀ x, g x ∈ convexHull ℝ (insert 0 (f '' K.space)) := by
  obtain ⟨C, hC, hKC, hCU⟩ := exists_isPolyhedron_neighborhood (isPolyhedron_space K).isCompact hU
    hKU
  obtain ⟨r, hr⟩ := hC.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨T, hT, hTcard, hTP⟩ := exists_affineIndependent_openSimplex_superset
    (Module.finrank ℝ E) rfl (isBounded_ball (x := (0 : E)) (r := r))
  let P := simplexComplex T hT
  have : Finite P.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hPspace : P.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hCP : C ⊆ interior P.space := by
    apply hr.trans
    apply interior_maximal _ isOpen_ball
    rw [hPspace]
    exact hTP.trans (openSimplex_subset_convexHull T)
  have hKP : K.space ⊆ P.space := (hKC.trans interior_subset).trans (hCP.trans interior_subset)
  let Q : K.faces ⊕ Unit → Set E := Sum.elim
    (fun s => convexHull ℝ ((s : Finset E) : Set E)) (fun _ => C)
  have hQ : ∀ i, IsPolyhedron (Q i) := by
    rintro (s | _)
    · exact isPolyhedron_convexHull_of_affineIndependent _ (K.indep s.property)
    · exact hC
  have hQP : ∀ i, Q i ⊆ P.space := by
    rintro (s | _)
    · exact (K.convexHull_subset_space s.property).trans hKP
    · exact hCP.trans interior_subset
  obtain ⟨R, hR, hRfinite, hcover⟩ := exists_isSubdivision_subcomplexes P Q hQ hQP
  have : Finite R.faces := hRfinite.to_subtype
  have hRC : (restrict R C).space = C := restrict_space_of_eq_biUnion R C (hcover (Sum.inr ()))
  let ψ : E → F := fun v => if v ∈ K.space then f v else 0
  let g := simplicialMap R ψ
  have hfix : EqOn g f K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    have hscover := hcover (Sum.inl ⟨s, hs⟩)
    change convexHull ℝ (s : Set E) = _ at hscover
    rw [hscover] at hxs
    obtain ⟨t, ⟨ht, hts⟩, hxt⟩ := mem_iUnion₂.mp hxs
    obtain ⟨A, hA⟩ := hf s hs
    rw [show g x = ∑ v ∈ t, weights t x v • ψ v from simplicialMap_eq_of_mem R ψ ht hxt]
    calc ∑ v ∈ t, weights t x v • ψ v = ∑ v ∈ t, weights t x v • A v := by
          apply Finset.sum_congr rfl
          intro v hv
          have hvs := hts (subset_convexHull ℝ _ hv)
          rw [show ψ v = f v from ite_eq_left (K.convexHull_subset_space hs hvs), hA hvs]
      _ = A (∑ v ∈ t, weights t x v • v) := (affineMap_apply_sum_smul A (sum_weights hxt)).symm
      _ = f x := by rw [sum_weights_smul hxt, ← hA (hts hxt)]
  have hzeroC : EqOn g (fun _ => 0) Cᶜ := by
    intro x hxC
    by_cases hxR : x ∈ R.space
    · obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hxR
      have hvs : ∀ v ∈ s, v ∉ K.space := by
        intro v hv hvK
        have hvC : v ∈ interior (restrict R C).space := by rw [hRC]; exact hKC hvK
        have hsub := convexHull_subset_of_mem_interior_subcomplex R (restrict R C)
          (restrict_faces_subset R C) hs (subset_convexHull ℝ _ hv) hvC
        apply hxC
        rw [← hRC]
        exact hsub hxs
      rw [show g x = ∑ v ∈ s, weights s x v • ψ v from simplicialMap_eq_of_mem R ψ hs hxs]
      exact Finset.sum_eq_zero fun v hv => by rw [show ψ v = 0 from ite_eq_right (hvs v hv), smul_zero]
    · simp only [g, simplicialMap, carrierFace, dite_eq_right hxR, Finset.sum_empty]
  have hgP : IsPiecewiseAffineOn g (interior P.space) :=
    (isPiecewiseAffineOn_simplicialMap R ψ).mono isOpen_interior
      (by rw [hR.space_eq]; exact interior_subset)
  have hgC : IsPiecewiseAffineOn g Cᶜ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (0 : F))
      hC.isCompact.isClosed.isOpen_compl).congr hzeroC
  have hg : IsPiecewiseAffineOn g univ := by
    intro x _
    by_cases hxP : x ∈ interior P.space
    · have h : IsPiecewiseAffineWithinAt g (univ ∩ interior P.space) x := by
        simpa only [univ_inter] using hgP x hxP
      exact h.of_inter_of_mem_nhds (isOpen_interior.mem_nhds hxP)
    · have hxC : x ∈ Cᶜ := fun hx => hxP (hCP hx)
      have h : IsPiecewiseAffineWithinAt g (univ ∩ Cᶜ) x := by
        simpa only [univ_inter] using hgC x hxC
      exact h.of_inter_of_mem_nhds (hC.isCompact.isClosed.isOpen_compl.mem_nhds hxC)
  obtain ⟨k, hk⟩ := hg.exists_lipschitzWith_of_eq_zero_off hC.isCompact hzeroC
  refine ⟨g, k, hg, hk, hfix, hzeroC.mono (compl_subset_compl.mpr hCU), fun x => ?_⟩
  have hmem : ∀ v, ψ v ∈ convexHull ℝ (insert 0 (f '' K.space)) := by
    intro v
    apply subset_convexHull ℝ _
    by_cases hv : v ∈ K.space
    · rw [show ψ v = f v from ite_eq_left hv]
      exact Or.inr ⟨v, hv, rfl⟩
    · rw [show ψ v = 0 from ite_eq_right hv]
      exact mem_insert 0 _
  by_cases hxR : x ∈ R.space
  · obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hxR
    rw [show g x = ∑ v ∈ s, weights s x v • ψ v from simplicialMap_eq_of_mem R ψ hs hxs]
    exact (convex_convexHull ℝ _).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
      (fun v _ => hmem v)
  · simp only [g, simplicialMap, carrierFace, dite_eq_right hxR, Finset.sum_empty]
    exact subset_convexHull ℝ _ (mem_insert 0 _)

theorem IsPiecewiseAffineOn.exists_lipschitz_extension [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P U : Set E}
    (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P) (hU : IsOpen U) (hPU : P ⊆ U) :
    ∃ (g : E → F) (k : NNReal), IsPiecewiseAffineOn g univ ∧ LipschitzWith k g ∧
      EqOn g f P ∧ EqOn g (fun _ => 0) Uᶜ ∧ ∀ x, g x ∈ convexHull ℝ (insert 0 (f '' P)) := by
  obtain ⟨K, hfinite, hspace⟩ := hP.exists_simplicialComplex
  have : Finite K.faces := hfinite.to_subtype
  have hfK : IsPiecewiseAffineOn f K.space := by rwa [hspace]
  obtain ⟨K', hK', hfinite', hfaces⟩ := hfK.exists_isSubdivision_affineOn_faces K
  have : Finite K'.faces := hfinite'.to_subtype
  have hspace' : K'.space = P := hK'.space_eq.trans hspace
  have hKU : K'.space ⊆ U := hspace' ▸ hPU
  simpa only [hspace'] using
    exists_piecewiseAffine_lipschitz_extension_of_affineOn_faces K' f hfaces hU hKU

theorem IsPiecewiseAffineOn.sum [FiniteDimensional ℝ E]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (t : Finset ι) {U : Set E}
    (hU : IsOpen U) {f : ι → E → F} (hf : ∀ i ∈ t, IsPiecewiseAffineOn (f i) U) :
    IsPiecewiseAffineOn (fun x => ∑ i ∈ t, f i x) U := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (0 : F)) hU).congr
        (g := fun _ => (0 : F)) (fun _ _ => rfl)
  | @insert i t hi ih =>
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i t)).add ht

open Classical in
theorem sum_vertex_functions_smul_eq_simplicialMap {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E)
    (V : Finset E) (hV : K.vertices ⊆ (V : Set E)) (b : E → E → ℝ)
    (hb : ∀ v ∈ V, EqOn (b v) (simplicialMap K (fun w => if w = v then 1 else 0)) K.space)
    (φ : E → F) {x : E} (hx : x ∈ K.space) :
    ∑ v ∈ V, b v x • φ v = simplicialMap K φ x := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hsV : s ⊆ V := by
    intro v hv
    exact hV (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  rw [simplicialMap_eq_of_mem K φ hs hxs]
  calc ∑ v ∈ V, b v x • φ v =
        ∑ v ∈ V, (∑ w ∈ s, weights s x w • (if w = v then (1 : ℝ) else 0)) • φ v := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hb v hv hx, simplicialMap_eq_of_mem K _ hs hxs]
    _ = ∑ w ∈ s, weights s x w • φ w := by
      simp_rw [Finset.sum_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      simp [hsV hw]

open Classical in
theorem exists_piecewiseAffine_lipschitz_vertex_function [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (v : E)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) :
    ∃ (b : E → ℝ) (k : NNReal), IsPiecewiseAffineOn b univ ∧ LipschitzWith k b ∧
      EqOn b (simplicialMap K (fun w => if w = v then 1 else 0)) K.space ∧
      EqOn b (fun _ => 0) Uᶜ ∧ ∀ x, 0 ≤ b x ∧ b x ≤ 1 := by
  let f := simplicialMap K (fun w => if w = v then (1 : ℝ) else 0)
  obtain ⟨b, k, hb, hk, hfix, hzero, hrange⟩ :=
    (isPiecewiseAffineOn_simplicialMap K (fun w => if w = v then (1 : ℝ) else
      0)).exists_lipschitz_extension
      (isPolyhedron_space K) hU hKU
  have hf : ∀ x ∈ K.space, f x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    rw [show f x = ∑ w ∈ s, weights s x w • (if w = v then (1 : ℝ) else 0) from
      simplicialMap_eq_of_mem K _ hs hxs]
    apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).sum_mem (fun w hw => weights_nonneg hxs hw) (sum_weights
      hxs)
    intro w _
    split_ifs <;> norm_num
  refine ⟨b, k, hb, hk, hfix, hzero, fun x => ?_⟩
  change b x ∈ Icc (0 : ℝ) 1
  apply convexHull_min _ (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) (hrange x)
  rintro y (rfl | ⟨z, hz, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hf z hz

theorem IsPiecewiseAffineOn.exists_lipschitz_extension_eq_zero
    [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Q U : Set E}
    (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hzero : EqOn f (fun _ => 0) (P ∩ Q)) (hU : IsOpen U) (hPU : P ⊆ U) (hQU : Q ⊆ U) :
    ∃ (g : E → F) (k : NNReal), IsPiecewiseAffineOn g univ ∧ LipschitzWith k g ∧
      EqOn g f P ∧ EqOn g (fun _ => 0) Q ∧ EqOn g (fun _ => 0) Uᶜ ∧
      ∀ x, g x ∈ convexHull ℝ (insert 0 (f '' P)) := by
  classical
  let f' : E → F := P.piecewise f (fun _ => 0)
  have h0 : IsPiecewiseAffineOn (fun _ : E => (0 : F)) Q :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (0 : F)) isOpen_univ).mono_of_isPolyhedron
      hQ (subset_univ _)
  have hf' : IsPiecewiseAffineOn f' (P ∪ Q) :=
    hf.piecewise_of_isClosed h0 hP.isClosed hQ.isClosed hzero
  obtain ⟨g, k, hg, hk, hfix, hfixU, hrange⟩ := hf'.exists_lipschitz_extension
    (hP.union hQ) hU (union_subset hPU hQU)
  refine ⟨g, k, hg, hk, ?_, ?_, hfixU, ?_⟩
  · intro x hx
    exact (hfix (Or.inl hx)).trans (piecewise_eq_of_mem P f (fun _ => 0) hx)
  · intro x hx
    rw [hfix (Or.inr hx)]
    by_cases hxP : x ∈ P
    · exact (piecewise_eq_of_mem P f (fun _ => 0) hxP).trans (hzero ⟨hxP, hx⟩)
    · exact piecewise_eq_of_notMem P f (fun _ => 0) hxP
  · intro x
    apply convexHull_mono ?_ (hrange x)
    rintro y (rfl | ⟨z, hz, rfl⟩)
    · exact mem_insert 0 _
    · by_cases hzP : z ∈ P
      · exact Or.inr ⟨z, hzP, (piecewise_eq_of_mem P f (fun _ => 0) hzP).symm⟩
      · exact Or.inl (piecewise_eq_of_notMem P f (fun _ => 0) hzP)

open Classical in
theorem exists_piecewiseAffine_lipschitz_vertex_function_vanishing_on_polyhedron
    [FiniteDimensional ℝ E] (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hBK : B.faces ⊆ K.faces) {Q : Set E} (hQ : IsPolyhedron Q)
    (hBspace : B.space = K.space ∩ Q) (v : E) (hv : v ∉ B.vertices)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) (hQU : Q ⊆ U) :
    ∃ (b : E → ℝ) (k : NNReal), IsPiecewiseAffineOn b univ ∧ LipschitzWith k b ∧
      EqOn b (simplicialMap K (fun w => if w = v then 1 else 0)) K.space ∧
      EqOn b (fun _ => 0) Uᶜ ∧ (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧ EqOn b (fun _ => 0) Q := by
  let f := simplicialMap K (fun w => if w = v then (1 : ℝ) else 0)
  have hfzero : EqOn f (fun _ => 0) (K.space ∩ Q) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp (hBspace.symm ▸ hx)
    rw [show f x = ∑ w ∈ s, weights s x w • (if w = v then (1 : ℝ) else 0) from
      simplicialMap_eq_of_mem K _ (hBK hs) hxs]
    apply Finset.sum_eq_zero
    intro w hw
    have hwv : w ≠ v := fun heq => hv (heq ▸ B.down_closed hs
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
    rw [ite_eq_right hwv, smul_zero]
  obtain ⟨b, k, hb, hk, hfix, hzeroQ, hzero, hrange⟩ :=
    IsPiecewiseAffineOn.exists_lipschitz_extension_eq_zero
      (isPiecewiseAffineOn_simplicialMap K (fun w => if w = v then (1 : ℝ) else 0))
        (isPolyhedron_space K) hQ hfzero hU hKU hQU
  have hf : ∀ x ∈ K.space, f x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    rw [show f x = ∑ w ∈ s, weights s x w • (if w = v then (1 : ℝ) else 0) from
      simplicialMap_eq_of_mem K _ hs hxs]
    apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).sum_mem
      (fun w hw => weights_nonneg hxs hw) (sum_weights hxs)
    intro w _
    split_ifs <;> norm_num
  refine ⟨b, k, hb, hk, hfix, hzero, ?_, hzeroQ⟩
  intro x
  apply convexHull_min (t := Icc (0 : ℝ) 1) ?_ (convex_Icc _ _) (hrange x)
  rintro y (rfl | ⟨z, hz, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hf z hz

open Classical in
theorem exists_lipschitz_displacement_extending_vertex_perturbation_fixing_polyhedron
  [FiniteDimensional ℝ E]
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hBK : B.faces ⊆ K.faces)
    {Q : Set E} (hQ : IsPolyhedron Q) (hBspace : B.space = K.space ∩ Q) {U : Set E}
    (hU : IsOpen U) (hKU : K.space ⊆ U) (hQU : Q ⊆ U) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : E → E, (∀ v ∈ K.vertices, dist (φ v) v < δ) →
      EqOn φ id B.vertices → ∃ (h : E → E) (k : NNReal),
        LipschitzWith k (fun x => h x - x) ∧ (k : ℝ) < η ∧ k < 1 ∧
        IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧
        EqOn h id Uᶜ ∧ EqOn h (simplicialMap K φ) K.space ∧ EqOn h id Q := by
  have hfunctions : ∀ v : E, ∃ (b : E → ℝ) (k : NNReal),
      IsPiecewiseAffineOn b univ ∧ LipschitzWith k b ∧
      EqOn b (simplicialMap K (fun w => if w = v then 1 else 0)) K.space ∧
      EqOn b (fun _ => 0) Uᶜ ∧ (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      (v ∉ B.vertices → EqOn b (fun _ => 0) Q) := by
    intro v
    by_cases hv : v ∈ B.vertices
    · obtain ⟨b, k, hb, hk, hfix, hzero, hbound⟩ :=
        exists_piecewiseAffine_lipschitz_vertex_function K v hU hKU
      exact ⟨b, k, hb, hk, hfix, hzero, hbound, fun hn => (hn hv).elim⟩
    · obtain ⟨b, k, hb, hk, hfix, hzero, hbound, hzeroQ⟩ :=
        exists_piecewiseAffine_lipschitz_vertex_function_vanishing_on_polyhedron
          K B hBK hQ hBspace v hv hU hKU hQU
      exact ⟨b, k, hb, hk, hfix, hzero, hbound, fun _ => hzeroQ⟩
  choose b k hb hk hfix hzero hbound hzeroQ using hfunctions
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let V := hvertices.toFinset
  have hV : K.vertices ⊆ (V : Set E) := fun _ hv => hvertices.mem_toFinset.mpr hv
  have hV' : ∀ v ∈ V, v ∈ K.vertices := fun _ hv => hvertices.mem_toFinset.mp hv
  let C : ℝ := ∑ v ∈ V, (k v : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun v _ => (k v).property
  let δ : ℝ := min (ε / ((V.card : ℝ) + 1)) (min η 1 / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity))
    (div_pos (lt_min hη zero_lt_one) (by positivity))
  have hδN : (V.card : ℝ) * δ < ε := by
    have h := (le_div_iff₀ (show 0 < (V.card : ℝ) + 1 by positivity)).mp (min_le_left
      (ε / ((V.card : ℝ) + 1)) (min η 1 / (2 * (C + 1))))
    change δ * ((V.card : ℝ) + 1) ≤ ε at h
    nlinarith
  have hδC : C * δ < min η 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp (min_le_right
      (ε / ((V.card : ℝ) + 1)) (min η 1 / (2 * (C + 1))))
    change δ * (2 * (C + 1)) ≤ min η 1 at h
    nlinarith
  refine ⟨δ, hδ, fun φ hφ hφfix => ?_⟩
  let d : E → E := fun x => ∑ v ∈ V, b v x • (φ v - v)
  let kd : NNReal := ⟨C * δ, mul_nonneg hC hδ.le⟩
  have hnorm : ∀ v ∈ V, ‖φ v - v‖ ≤ δ := by
    intro v hv
    simpa only [dist_eq_norm] using (hφ v (hV' v hv)).le
  have hd : IsPiecewiseAffineOn d univ := by
    apply IsPiecewiseAffineOn.sum V isOpen_univ
    intro v _
    exact ((hb v).affine_comp (LinearMap.toSpanSingleton ℝ E (φ v - v)).toAffineMap).congr
      (fun _ _ => rfl)
  have hdlip : LipschitzWith kd d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (∑ v ∈ V, b v x • (φ v - v)) (∑ v ∈ V, b v y • (φ v - v)) ≤ _
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ v ∈ V, (b v x • (φ v - v) - b v y • (φ v - v))‖ ≤
          ∑ v ∈ V, ‖b v x • (φ v - v) - b v y • (φ v - v)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ V, (k v : ℝ) * δ * dist x y := by
        apply Finset.sum_le_sum
        intro v hv
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
        calc dist (b v x) (b v y) * ‖φ v - v‖ ≤ ((k v : ℝ) * dist x y) * δ :=
            mul_le_mul ((hk v).dist_le_mul x y) (hnorm v hv) (norm_nonneg _)
              (mul_nonneg (k v).property dist_nonneg)
          _ = (k v : ℝ) * δ * dist x y := by ring
      _ = kd * dist x y := by rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl
  have hdnorm : ∀ x, ‖d x‖ < ε := by
    intro x
    apply lt_of_le_of_lt _ hδN
    calc ‖d x‖ ≤ ∑ v ∈ V, ‖b v x • (φ v - v)‖ := norm_sum_le _ _
      _ ≤ ∑ _v ∈ V, δ := by
        apply Finset.sum_le_sum
        intro v hv
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hbound v x).1]
        calc b v x * ‖φ v - v‖ ≤ 1 * δ :=
            mul_le_mul (hbound v x).2 (hnorm v hv) (norm_nonneg _) zero_le_one
          _ = δ := one_mul _
      _ = (V.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hkη : (kd : ℝ) < η := hδC.trans_le (min_le_left _ _)
  have hk1 : kd < 1 := hδC.trans_le (min_le_right _ _)
  refine ⟨fun x => x + d x, kd, ?_, hkη, hk1,
    isPLHomeomorphOn_id_add_of_lipschitz hd hdlip hk1, ?_, ?_, ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using hdlip
  · intro x
    simpa only [dist_eq_norm, add_sub_cancel_left] using hdnorm x
  · intro x hx
    have hd0 : d x = 0 := Finset.sum_eq_zero fun v _ => by rw [hzero v hx, zero_smul]
    change x + d x = x
    rw [hd0, add_zero]
  · intro x hx
    have hdmap : d x = simplicialMap K (fun v => φ v - v) x :=
      sum_vertex_functions_smul_eq_simplicialMap K V hV b (fun v _ => hfix v) _ hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    have hsub : simplicialMap K (fun v => φ v - v) x = simplicialMap K φ x - x := by
      rw [simplicialMap_eq_of_mem K _ hs hxs, simplicialMap_eq_of_mem K φ hs hxs]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, sum_weights_smul hxs]
    change x + d x = simplicialMap K φ x
    rw [hdmap, hsub]
    abel
  · intro x hx
    have hd0 : d x = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : v ∈ B.vertices
      · rw [hφfix hv]
        simp only [id_eq, sub_self, smul_zero]
      · rw [hzeroQ v hv hx, zero_smul]
    change x + d x = x
    rw [hd0, add_zero]

open Classical in
theorem exists_isPLHomeomorphOn_extension_of_small_vertex_perturbation [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {U : Set E}
    (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : E → E, (∀ v ∈ K.vertices, dist (φ v) v < δ) →
      ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧
        EqOn h id Uᶜ ∧ EqOn h (simplicialMap K φ) K.space := by
  obtain ⟨δ, hδ, hext⟩ :=
    exists_lipschitz_displacement_extending_vertex_perturbation_fixing_polyhedron K ⊥
      (by rw [Geometry.SimplicialComplex.faces_bot]; exact empty_subset _)
      (Q := ∅) IsPolyhedron.empty (by simp [space_bot]) hU hKU
      (empty_subset _) hε zero_lt_one
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  have hfix : EqOn φ id (⊥ : Geometry.SimplicialComplex ℝ E).vertices := by
    intro v hv
    change {v} ∈ (⊥ : Geometry.SimplicialComplex ℝ E).faces at hv
    simp only [Geometry.SimplicialComplex.faces_bot, mem_empty_iff_false] at hv
  obtain ⟨h, k, _, _, _, hh, hclose, hzero, hagree, _⟩ := hext φ hφ hfix
  exact ⟨h, hh, hclose, hzero, hagree⟩

open Classical in
theorem exists_small_homeomorph_generalPosition_relative [FiniteDimensional ℝ E]
    (K B L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hBK : B.faces ⊆ K.faces) (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) (hdimE : Module.finrank ℝ E = 3)
    (hB : ∀ s ∈ B.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E → E) (G : Geometry.SimplicialComplex ℝ E),
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ EqOn h id B.space ∧
        G.faces.Finite ∧ G.space = h '' K.space ∩ L.space ∧
          IsCombinatorialManifoldWithBoundary 1 G ∧
          ∀ x ∈ h '' K.space ∩ L.space, HasPLCrossingAt (h '' K.space) L.space x := by
  have : Finite B.faces := ((Set.toFinite K.faces).subset hBK).to_subtype
  let hc := centroid_mem_openSimplex_of_mem_faces K
  let R := relDerived hBK (IsSubdivision.refl B) hc
  have hR : IsSubdivision R K := relDerived_isSubdivision hBK (IsSubdivision.refl B) hc
  have : Finite R.faces := (relDerived_faces_finite hBK (IsSubdivision.refl B) hc).to_subtype
  have hBR : B.faces ⊆ R.faces := faces_subset_relDerived hBK (IsSubdivision.refl B) hc
  have hRman : IsCombinatorialManifoldWithBoundary 2 R := hK.of_isSubdivision hR
  have hRU : R.space ⊆ U := by rwa [hR.space_eq]
  obtain ⟨δ, hδ, hext⟩ := exists_isPLHomeomorphOn_extension_of_small_vertex_perturbation R hU hRU hε
  have hcard : ∀ s ∈ R.faces, s.card ≤ Module.finrank ℝ E + 1 := by
    intro s hs
    have h := hRman.card_le R hs
    omega
  have hfixed : ∀ s ∈ R.faces, (s : Set E) ⊆ B.vertices →
      AffineIndependent ℝ (fun v : s => id (v : E)) ∧
        ∀ t ∈ L.faces, (convexHull ℝ (s.image id : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
          vectorSpan ℝ (s.image id : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    intro s hs hsub
    have hsB := mem_faces_of_mem_relDerived_of_forall_singleton_mem hBK (IsSubdivision.refl B)
      hc hs (fun v hv => hsub hv)
    refine ⟨R.indep hs, ?_⟩
    simpa only [Finset.image_id] using hB s hsB
  obtain ⟨φ, hφfix, hφclose, hgood⟩ :=
    exists_small_vertexMap_transverse_relative R L hcard id B.vertices hfixed hδ
  obtain ⟨h, hh, hclose, hzero, hagree⟩ := hext φ (fun v _ => hφclose v)
  have hinj : InjOn (simplicialMap R φ) R.space := by
    intro x hx y hy hxy
    apply hh.bijOn.injOn (mem_univ x) (mem_univ y)
    rw [hagree hx, hagree hy]
    exact hxy
  have hind : ∀ s ∈ R.faces, AffineIndependent ℝ ((↑) : ↥(s.image φ : Set E) → E) := by
    intro s hs
    exact ((affineIndependent_image_iff s φ).mp (hgood s hs).1).2
  let M := simplicialImage R φ hind hinj
  have : Finite M.faces := (simplicialImage_faces_finite R φ hind hinj).to_subtype
  have hMman : IsCombinatorialManifoldWithBoundary 2 M :=
    hRman.of_isPLHomeomorphOn (isPLHomeomorphOn_simplicialImage R φ hind hinj)
  have hMspace : M.space = h '' K.space := by
    rw [simplicialImage_space]
    have himage : simplicialMap R φ '' R.space = h '' R.space := image_congr hagree.symm
    rw [himage, hR.space_eq]
  have htrans : ∀ s ∈ M.faces, ∀ t ∈ L.faces,
      (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
        vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    rintro _ ⟨s, hs, rfl⟩ t ht hinter
    exact (hgood s hs).2 t ht hinter
  obtain ⟨G, hGfinite, hGspace, hGman⟩ :=
    exists_isCombinatorialManifoldWithBoundary_inter_of_transverse_faces M L hMman hL hdimE htrans
  rw [hMspace] at hGspace
  refine ⟨h, G, hh, hclose, hzero, ?_, hGfinite, hGspace, hGman, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    have hxR : x ∈ R.space := R.convexHull_subset_space (hBR hs) hxs
    change h x = x
    rw [hagree hxR, simplicialMap_eq_of_mem R φ (hBR hs) hxs]
    calc ∑ v ∈ s, weights s x v • φ v = ∑ v ∈ s, weights s x v • v := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hφfix (B.down_closed hs (Finset.singleton_subset_iff.mpr hv)
            (Finset.singleton_nonempty v))]
          rfl
      _ = x := sum_weights_smul hxs
  · intro x hx
    have hxM : x ∈ M.space ∩ L.space := by rwa [hMspace]
    have hcross := hasPLCrossingAt_of_transverse_faces M L hMman hL hdimE htrans hxM
    rwa [hMspace] at hcross

open Classical in
private theorem exists_small_homeomorph_generalPosition_fixing_polyhedron_of_subcomplex
    [FiniteDimensional ℝ E]
    (K B L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hBK : B.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {Q : Set E} (hQ : IsPolyhedron Q)
    (hBspace : B.space = K.space ∩ Q) {U : Set E} (hU : IsOpen U)
    (hKU : K.space ⊆ U) (hQU : Q ⊆ U) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (h : E → E) (k : NNReal), LipschitzWith k (fun x => h x - x) ∧
      (k : ℝ) < η ∧ k < 1 ∧ IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ EqOn h id Q ∧
      ∀ x ∈ h '' K.space ∩ L.space, x ∉ Q → HasPLCrossingAt (h '' K.space) L.space x := by
  have : Finite B.faces := ((Set.toFinite K.faces).subset hBK).to_subtype
  let hc := centroid_mem_openSimplex_of_mem_faces K
  let R := relDerived hBK (IsSubdivision.refl B) hc
  have hR : IsSubdivision R K := relDerived_isSubdivision hBK (IsSubdivision.refl B) hc
  have : Finite R.faces := (relDerived_faces_finite hBK (IsSubdivision.refl B) hc).to_subtype
  have hBR : B.faces ⊆ R.faces := faces_subset_relDerived hBK (IsSubdivision.refl B) hc
  have hRman : IsCombinatorialManifoldWithBoundary 2 R := hK.of_isSubdivision hR
  have hRU : R.space ⊆ U := by rwa [hR.space_eq]
  have hBspaceR : B.space = R.space ∩ Q := by rwa [hR.space_eq]
  obtain ⟨δ, hδ, hext⟩ :=
    exists_lipschitz_displacement_extending_vertex_perturbation_fixing_polyhedron R B hBR
      hQ hBspaceR hU hRU hQU hε hη
  have hcard : ∀ s ∈ R.faces, s.card ≤ Module.finrank ℝ E + 1 := by
    intro s hs
    have h := hRman.card_le R hs
    omega
  obtain ⟨φ, hφfix, hφclose, hgood⟩ := exists_small_vertexMap_transverse_off_fixed R L hcard id
    B.vertices
    (fun s hs _ => R.indep hs) hδ
  obtain ⟨h, k, hklip, hkη, hk1, hh, hclose, hzero, hagree, hfixQ⟩ :=
    hext φ (fun v _ => hφclose v) hφfix
  have hinj : InjOn (simplicialMap R φ) R.space := by
    intro x hx y hy hxy
    apply hh.bijOn.injOn (mem_univ x) (mem_univ y)
    rw [hagree hx, hagree hy]
    exact hxy
  have hind : ∀ s ∈ R.faces, AffineIndependent ℝ ((↑) : ↥(s.image φ : Set E) → E) := by
    intro s hs
    exact ((affineIndependent_image_iff s φ).mp (hgood s hs).1).2
  let M := simplicialImage R φ hind hinj
  have : Finite M.faces := (simplicialImage_faces_finite R φ hind hinj).to_subtype
  have hMman : IsCombinatorialManifoldWithBoundary 2 M :=
    hRman.of_isPLHomeomorphOn (isPLHomeomorphOn_simplicialImage R φ hind hinj)
  have hMspace : M.space = h '' K.space := by
    rw [simplicialImage_space]
    have himage : simplicialMap R φ '' R.space = h '' R.space := image_congr hagree.symm
    rw [himage, hR.space_eq]
  have hfixedHull : ∀ s ∈ R.faces, convexHull ℝ (id '' ((s : Set E) ∩ B.vertices)) ⊆ B.space := by
    intro s hs
    let r := s.filter (fun v => v ∈ B.vertices)
    have hrset : (r : Set E) = (s : Set E) ∩ B.vertices := by
      simp only [r, Finset.coe_filter]
      rfl
    rw [image_id, ← hrset]
    by_cases hrne : r.Nonempty
    · have hrR := R.down_closed hs (Finset.filter_subset _ _) hrne
      have hrB := mem_faces_of_mem_relDerived_of_forall_singleton_mem hBK (IsSubdivision.refl B)
        hc hrR (fun v hv => (Finset.mem_filter.mp hv).2)
      exact B.convexHull_subset_space hrB
    · rw [Finset.not_nonempty_iff_eq_empty.mp hrne, Finset.coe_empty, convexHull_empty]
      exact empty_subset _
  refine ⟨h, k, hklip, hkη, hk1, hh, hclose, hzero, hfixQ, fun x hx hxQ => ?_⟩
  have hxM : x ∈ M.space := hMspace.symm ▸ hx.1
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex M hxM
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openSimplex L hx.2
  have htrans : vectorSpan ℝ (u : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤ := by
    obtain ⟨s, hs, rfl⟩ := hu
    rcases (hgood s hs).2 t ht with htop | hsub
    · exact htop
    · exact False.elim (hxQ ((hBspace ▸ hfixedHull s hs (hsub
        ⟨openSimplex_subset_convexHull _ hxu, openSimplex_subset_convexHull _ hxt⟩)).2))
  have hcross := hasPLCrossingAt_of_transverse_face M L hMman hL hdimE hu ht hxu hxt htrans
  rwa [hMspace] at hcross

open Classical in
theorem exists_small_homeomorph_generalPosition_off_polyhedron_with_lipschitz_displacement
    [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {Q : Set E} (hQ : IsPolyhedron Q)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) (hQU : Q ⊆ U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (h : E → E) (k : NNReal), LipschitzWith k (fun x => h x - x) ∧
      (k : ℝ) < η ∧ k < 1 ∧ IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ EqOn h id Q ∧
      ∀ x ∈ h '' K.space ∩ L.space, x ∉ Q → HasPLCrossingAt (h '' K.space) L.space x := by
  obtain ⟨R, hR, hRfinite, hBspace⟩ := exists_isSubdivision_restrict_space K
    ((isPolyhedron_space K).inter hQ) inter_subset_left
  let _ := hRfinite.to_subtype
  have hBspaceR : (restrict R (K.space ∩ Q)).space = R.space ∩ Q := by
    rwa [hR.space_eq]
  obtain ⟨h, k, hklip, hkη, hk1, hh, hclose, hzero, hfix, hcross⟩ :=
    exists_small_homeomorph_generalPosition_fixing_polyhedron_of_subcomplex R
      (restrict R (K.space ∩ Q)) L (restrict_faces_subset R (K.space ∩ Q))
      (hK.of_isSubdivision hR) hL hdimE hQ hBspaceR hU
      (by rwa [hR.space_eq]) hQU hε hη
  rw [hR.space_eq] at hcross
  exact ⟨h, k, hklip, hkη, hk1, hh, hclose, hzero, hfix, hcross⟩

open Classical in
theorem exists_small_homeomorph_generalPosition_off_subcomplex [FiniteDimensional ℝ E]
    (K B L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hBK : B.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hdimE : Module.finrank ℝ E = 3) {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧
      EqOn h id Uᶜ ∧ EqOn h id B.space ∧
        ∀ x ∈ h '' K.space ∩ L.space, x ∉ B.space → HasPLCrossingAt (h '' K.space) L.space x := by
  have : Finite B.faces := ((Set.toFinite K.faces).subset hBK).to_subtype
  obtain ⟨h, k, _, _, _, hh, hclose, hzero, hfix, hcross⟩ :=
    exists_small_homeomorph_generalPosition_off_polyhedron_with_lipschitz_displacement K L
      hK hL hdimE (isPolyhedron_space B) hU hKU
      ((space_mono_of_faces_subset hBK).trans hKU) hε zero_lt_one
  exact ⟨h, hh, hclose, hzero, hfix, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear
