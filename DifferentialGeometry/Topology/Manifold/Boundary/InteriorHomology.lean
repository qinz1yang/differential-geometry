module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryCollarInward
public import DifferentialGeometry.Topology.Manifold.BoundaryCollar.ClosedStripDiffeomorph

@[expose] public section

open Set Topology TopologicalSpace
open DifferentialGeometry.Geometry.Boundary.Manifold
open scoped ContinuousMap Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u


private noncomputable def boundaryCollarPhi (δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ δ / 2 then t / 2 + δ / 4 else t

private theorem continuous_boundaryCollarPhi (δ : ℝ) :
    Continuous (boundaryCollarPhi δ) := by
  unfold boundaryCollarPhi
  refine Continuous.if (p := fun t : ℝ => t ≤ δ / 2) ?_ ?_ ?_
  · intro t ht
    change t ∈ frontier (Iic (δ / 2)) at ht
    rw [frontier_Iic] at ht
    have ht' : t = δ / 2 := by simpa using ht
    subst t
    ring
  · continuity
  · continuity

private theorem boundaryCollarPhi_mem {δ ε t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (ht : t ∈ Icc (0 : ℝ) ε) : boundaryCollarPhi δ t ∈ Icc (0 : ℝ) ε := by
  by_cases h : t ≤ δ / 2
  · simp only [boundaryCollarPhi, h, ite_true]
    constructor <;> linarith [ht.1, ht.2]
  · simp only [boundaryCollarPhi, h, ite_false]
    exact ht

private theorem boundaryCollarPhi_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 < boundaryCollarPhi δ t := by
  by_cases h : t ≤ δ / 2
  · simp only [boundaryCollarPhi, h, ite_true]
    linarith
  · simp only [boundaryCollarPhi, h, ite_false]
    have h' : δ / 2 < t := lt_of_not_ge h
    linarith

private theorem boundaryCollarPhi_eq_self {δ t : ℝ} (h : δ / 2 ≤ t) :
    boundaryCollarPhi δ t = t := by
  by_cases h' : t ≤ δ / 2
  · have ht : t = δ / 2 := le_antisymm h' h
    subst t
    simp only [boundaryCollarPhi, le_refl, ite_true]
    ring
  · simp only [boundaryCollarPhi, h', ite_false]

private theorem boundaryCollarQuotient_mem {δ ε s t : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) ε) :
    (1 - s) * t + s * boundaryCollarPhi δ t ∈ Icc (0 : ℝ) ε := by
  have hp := boundaryCollarPhi_mem hδ hδε ht
  constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hp.1, hp.2]

private theorem boundaryCollarQuotient_pos {δ s t : ℝ} (hδ : 0 < δ)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (h : 0 < s ∨ 0 < t) :
    0 < (1 - s) * t + s * boundaryCollarPhi δ t := by
  have hp := boundaryCollarPhi_pos hδ ht
  rcases h with hs0 | ht0
  · have hleft : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs.2) ht
    have hright : 0 < s * boundaryCollarPhi δ t := mul_pos hs0 hp
    nlinarith
  · by_cases hs1 : s < 1
    · have hleft : 0 < (1 - s) * t := mul_pos (sub_pos.mpr hs1) ht0
      have hright : 0 ≤ s * boundaryCollarPhi δ t := mul_nonneg hs.1 hp.le
      nlinarith
    · have hseq : s = 1 := le_antisymm hs.2 (le_of_not_gt hs1)
      have hright : 0 < s * boundaryCollarPhi δ t := by
        rw [hseq]
        simpa using hp
      nlinarith

private noncomputable def boundaryCollarQfun (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ < ε)
    (s : unitInterval) (t : Icc (0 : ℝ) ε) : Icc (0 : ℝ) ε :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * boundaryCollarPhi δ (t : ℝ),
    boundaryCollarQuotient_mem hδ hδε s.2 t.2⟩

private theorem boundaryCollarQfun_zero (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ < ε)
    (t : Icc (0 : ℝ) ε) :
    (boundaryCollarQfun δ ε hδ hδε 0 t : ℝ) = (t : ℝ) := by
  change (1 - (0 : ℝ)) * (t : ℝ) + (0 : ℝ) * boundaryCollarPhi δ (t : ℝ) = (t : ℝ)
  ring

private theorem continuous_boundaryCollarQfun (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ < ε) :
    Continuous (fun p : unitInterval × Icc (0 : ℝ) ε =>
      boundaryCollarQfun δ ε hδ hδε p.1 p.2) := by
  apply Continuous.subtype_mk
  have hs : Continuous (fun p : unitInterval × Icc (0 : ℝ) ε => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × Icc (0 : ℝ) ε => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hφ : Continuous (fun p : unitInterval × Icc (0 : ℝ) ε =>
      boundaryCollarPhi δ (p.2 : ℝ)) :=
    (continuous_boundaryCollarPhi δ).comp ht
  exact ((continuous_const.sub hs).mul ht).add (hs.mul hφ)

theorem bijective_integralSingularHomologyMap_of_twoSidedCollar
    {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace B] [T2Space X]
    {e : B → X} (c : VanKampen.TwoSidedCollarSeparation.TwoSidedCollar e)
    {K A : Set X} (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hAi : interior K ⊆ A) (hAK : A ⊆ K) (k : ℕ) :
    Function.Bijective (integralSingularHomologyMap k
      (⟨inclusion hAK, continuous_inclusion hAK⟩ : C(A, K))) :=
  (integralSingularHomologyHomotopyEquiv k
    (c.intermediateDomainHomotopyEquiv hfront hside hAi hAK)).bijective

theorem injective_integralSingularHomologyMap_of_homotopy_leftInverse
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(X, Y)) (q : C(Y, Z)) (j : C(Z, X)) (k : ℕ)
    (h : (ContinuousMap.id X).Homotopic (j.comp (q.comp i))) :
    Function.Injective (integralSingularHomologyMap k i) := by
  have hleft : (integralSingularHomologyMap k j).comp
      ((integralSingularHomologyMap k q).comp (integralSingularHomologyMap k i)) =
      LinearMap.id := by
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
    exact (integralSingularHomologyMap_homotopic k h).symm.trans
      (integralSingularHomologyMap_id k)
  intro a b hab
  have hqa : (integralSingularHomologyMap k q) ((integralSingularHomologyMap k i) a) =
      (integralSingularHomologyMap k q) ((integralSingularHomologyMap k i) b) :=
    congrArg (integralSingularHomologyMap k q) hab
  have hja := congrArg (integralSingularHomologyMap k j) hqa
  have ha : (integralSingularHomologyMap k j)
      ((integralSingularHomologyMap k q) ((integralSingularHomologyMap k i) a)) = a := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hleft a
  have hb : (integralSingularHomologyMap k j)
      ((integralSingularHomologyMap k q) ((integralSingularHomologyMap k i) b)) = b := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hleft b
  exact ha.symm.trans (hja.trans hb)


namespace Manifold

theorem bijective_integralSingularHomologyMap_of_interior_subset
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [T2Space M]
    {A : Set M} (hA : (𝓡∂ n).interior M ⊆ A) (k : ℕ) :
    Function.Bijective (integralSingularHomologyMap k
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))) := by
  classical
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    let I := 𝓡∂ (m + 1)
    have hK : IsCompact (I.boundary M) :=
      (I.isClosed_boundary (n := ∞) (by simp)).isCompact
    obtain ⟨ε, hε, c, hc, hcont, hzero, hpos, δ, hδ, hδε, Y, hboundaryY,
      hYeq, e, he⟩ :=
      DifferentialGeometry.Manifold.BoundaryCollar.exists_closed_boundary_collar_diffeomorph
        (n := m) (M := M) hK
    let _ : Fact (0 < ε) := ⟨hε⟩
    let B := BoundaryManifold I M
    let S : Opens (B × Icc (0 : ℝ) ε) :=
      ⟨{q | (q.2 : ℝ) < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd)
        continuous_const⟩
    let φ : ℝ → ℝ := boundaryCollarPhi δ
    let coord (y : Y) : B × Icc (0 : ℝ) ε := (e.symm y).val
    let qfun (s : unitInterval) (q : B × Icc (0 : ℝ) ε) : Icc (0 : ℝ) ε :=
      boundaryCollarQfun δ ε hδ hδε s q.2
    let push (s : unitInterval) (q : B × Icc (0 : ℝ) ε) : M := c (q.1, qfun s q)
    let H : M × unitInterval → M := fun p =>
      if hp : p.1 ∈ Y then push p.2 (coord ⟨p.1, hp⟩) else p.1
    let r : M → M := fun y => H (y, 1)
    have hclosure_subset : closure (Y : Set M) ⊆ c '' {q : B × Icc (0 : ℝ) ε | (q.2 : ℝ) ≤ δ} := by
      rw [hYeq]
      refine closure_minimal ?_ ?_
      · rintro y ⟨q, hq, rfl⟩
        exact ⟨q, show (q.2 : ℝ) ≤ δ from le_of_lt hq, rfl⟩
      · exact hc.isClosedMap _ (isClosed_le
          (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hfrontierY : frontier (Y : Set M) ⊆ c '' {q : B × Icc (0 : ℝ) ε | (q.2 : ℝ) = δ} := by
      intro y hy
      have hycl : y ∈ closure (Y : Set M) := hy.1
      rcases hclosure_subset hycl with ⟨q, hqle, hqeq⟩
      have hqδ : (q.2 : ℝ) = δ := by
        rcases lt_or_eq_of_le (show (q.2 : ℝ) ≤ δ from hqle) with hlt | heq
        · exfalso
          have hyY : c q ∈ (Y : Set M) := by
            rw [hYeq]
            exact ⟨q, hlt, rfl⟩
          rw [Y.isOpen.frontier_eq] at hy
          exact hy.2 (hqeq.symm ▸ hyY)
        · exact heq
      exact ⟨q, hqδ, hqeq⟩
    have hpush_mem_interior (s : unitInterval) (hs : 0 < (s : ℝ))
        (q : B × Icc (0 : ℝ) ε) : push s q ∈ I.interior M := by
      have hqpos : 0 < (qfun s q : ℝ) := by
        change 0 < (boundaryCollarQfun δ ε hδ hδε s q.2 : ℝ)
        exact boundaryCollarQuotient_pos hδ s.2 q.2.2.1 (Or.inl hs)
      change I.IsInteriorPoint (push s q)
      simpa [push] using hpos (q.1, qfun s q) hqpos
    have hH_zero (y : M) : H (y, 0) = y := by
      by_cases hy : y ∈ Y
      · have hq : qfun 0 (coord ⟨y, hy⟩) = (coord ⟨y, hy⟩).2 := by
          apply Subtype.ext
          change (boundaryCollarQfun δ ε hδ hδε 0 (coord ⟨y, hy⟩).2 : ℝ) =
            ((coord ⟨y, hy⟩).2 : ℝ)
          exact boundaryCollarQfun_zero δ ε hδ hδε (coord ⟨y, hy⟩).2
        have hcoord : c (coord ⟨y, hy⟩) = y := by
          rw [← he (e.symm ⟨y, hy⟩)]
          exact congrArg Subtype.val (e.apply_symm_apply (⟨y, hy⟩ : Y))
        simpa [H, hy, push, coord, hq] using hcoord
      · simp [H, hy]
    have hr_mem_interior (y : M) : r y ∈ I.interior M := by
      by_cases hy : y ∈ Y
      · have h := hpush_mem_interior 1 (by norm_num) (coord ⟨y, hy⟩)
        simpa [r, H, hy, push] using h
      · have hyb : y ∉ I.boundary M := fun hb => hy (hboundaryY hb)
        have hyi : y ∈ (I.boundary M)ᶜ := hyb
        have hyint : y ∈ I.interior M := by
          rwa [I.compl_boundary] at hyi
        simpa [r, H, hy] using hyint
    have hH_mem_A (a : A) (s : unitInterval) : H (a.1, s) ∈ A := by
      by_cases hy : a.1 ∈ Y
      · by_cases hs0 : (s : ℝ) = 0
        · have hs : s = 0 := Subtype.ext hs0
          subst s
          simp [hH_zero]
        · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
          exact hA (by simpa [r, H, hy] using hpush_mem_interior s hspos (coord ⟨a.1, hy⟩))
      · simp [H, hy]
    have hpush_cont : Continuous (fun p : unitInterval × (B × Icc (0 : ℝ) ε) =>
        push p.1 p.2) := by
      have hq : Continuous (fun p : unitInterval × (B × Icc (0 : ℝ) ε) =>
          qfun p.1 p.2) := by
        have hpair : Continuous (fun p : unitInterval × (B × Icc (0 : ℝ) ε) =>
            (p.1, p.2.2)) :=
          continuous_fst.prodMk (continuous_snd.comp continuous_snd)
        exact (continuous_boundaryCollarQfun δ ε hδ hδε).comp hpair
      exact hcont.continuous.comp ((continuous_fst.comp continuous_snd).prodMk hq)
    have hH_on_Y : ContinuousOn H ((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let prodVal : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          (p : M × unitInterval)) := continuous_subtype_val
      have hval : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          (p.1.1 : M)) :=
        (continuous_fst (X := M) (Y := unitInterval)).comp prodVal
      have h1 : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          (⟨p.1.1, p.2.1⟩ : Y)) :=
        hval.subtype_mk (fun p => p.2.1)
      have hcoord : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          (e.symm (⟨p.1.1, p.2.1⟩ : Y)).val) :=
        continuous_subtype_val.comp (e.symm.continuous.comp h1)
      have hs : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          p.1.2) :=
        continuous_snd.comp continuous_subtype_val
      have hcomp : Continuous (fun p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval)) =>
          push p.1.2 (coord ⟨p.1.1, p.2.1⟩)) :=
        hpush_cont.comp (hs.prodMk hcoord)
      convert hcomp using 1
      funext p
      have hpY : (p : ↥((Y : Set M) ×ˢ (Set.univ : Set unitInterval))).1.1 ∈ (Y : Set M) := by
        have h := p.2
        simp only [Set.mem_prod, Set.mem_univ, and_true] at h
        exact h
      change (if hp : (p : M × unitInterval).1 ∈ (Y : Set M) then
          push (p : M × unitInterval).2
            (coord ⟨(p : M × unitInterval).1, hp⟩) else (p : M × unitInterval).1) =
        push (p : M × unitInterval).2
          (coord ⟨(p : M × unitInterval).1, hpY⟩)
      rw [dite_eq_left hpY]
    have hH_cont_frontier (p : M × unitInterval) (hp : p.1 ∉ Y)
        (hcl : p.1 ∈ closure (Y : Set M)) : ContinuousAt H p := by
      have hfr : p.1 ∈ frontier (Y : Set M) := by
        rw [Y.isOpen.frontier_eq]
        exact ⟨hcl, hp⟩
      obtain ⟨q, hqδ, hqeq⟩ := hfrontierY hfr
      let K : Set M := c '' {q : B × Icc (0 : ℝ) ε | (q.2 : ℝ) ≤ δ / 2}
      have hKclosed : IsClosed K :=
        hc.isClosedMap _ (isClosed_le
          (continuous_subtype_val.comp continuous_snd) continuous_const)
      have hxO : p.1 ∈ Kᶜ := by
        intro hxK
        rcases hxK with ⟨q', hq'le, hq'eq⟩
        have hq' : q' = q := hc.injective (hq'eq.trans hqeq.symm)
        have hle : (q.2 : ℝ) ≤ δ / 2 := by
          have h := show (q'.2 : ℝ) ≤ δ / 2 from hq'le
          simpa [hq'] using h
        have hqδ' : (q.2 : ℝ) = δ := hqδ
        linarith
      have hEq : H =ᶠ[𝓝 p] (fun x : M × unitInterval => x.1) := by
        have hpre : (fun x : M × unitInterval => x.1) ⁻¹' Kᶜ ∈ 𝓝 p :=
          (hKclosed.isOpen_compl.preimage continuous_fst).mem_nhds hxO
        filter_upwards [hpre] with x hx
        by_cases hxY : x.1 ∈ Y
        · have hcoord_gt : δ / 2 < ((coord ⟨x.1, hxY⟩).2 : ℝ) := by
            by_contra hle
            have hle' : ((coord ⟨x.1, hxY⟩).2 : ℝ) ≤ δ / 2 := le_of_not_gt hle
            have hxK : x.1 ∈ K := by
              refine ⟨coord ⟨x.1, hxY⟩, hle', ?_⟩
              rw [← he (e.symm ⟨x.1, hxY⟩)]
              exact congrArg Subtype.val (e.apply_symm_apply (⟨x.1, hxY⟩ : Y))
            exact hx hxK
          have hqfun : qfun x.2 (coord ⟨x.1, hxY⟩) = (coord ⟨x.1, hxY⟩).2 := by
            apply Subtype.ext
            change (1 - (x.2 : ℝ)) * ((coord ⟨x.1, hxY⟩).2 : ℝ) +
                (x.2 : ℝ) * boundaryCollarPhi δ ((coord ⟨x.1, hxY⟩).2 : ℝ) =
              ((coord ⟨x.1, hxY⟩).2 : ℝ)
            rw [boundaryCollarPhi_eq_self (le_of_lt hcoord_gt)]
            ring
          have hcoord : c (coord ⟨x.1, hxY⟩) = x.1 := by
            rw [← he (e.symm ⟨x.1, hxY⟩)]
            exact congrArg Subtype.val (e.apply_symm_apply (⟨x.1, hxY⟩ : Y))
          simpa [H, hxY, push, hqfun] using hcoord
        · simp [H, hxY]
      exact (continuous_fst.continuousAt).congr hEq.symm
    have hH_cont_notMem (p : M × unitInterval) (hp : p.1 ∉ Y)
        (hcl : p.1 ∉ closure (Y : Set M)) : ContinuousAt H p := by
      have hEq : H =ᶠ[𝓝 p] (fun x : M × unitInterval => x.1) := by
        have hpre : (fun x : M × unitInterval => x.1) ⁻¹' (closure (Y : Set M))ᶜ ∈ 𝓝 p :=
          (isClosed_closure.isOpen_compl.preimage continuous_fst).mem_nhds hcl
        filter_upwards [hpre] with x hx
        have hxY : x.1 ∉ Y := fun h => hx (subset_closure h)
        simp [H, hxY]
      exact (continuous_fst.continuousAt).congr hEq.symm
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p.1 ∈ Y
      · exact hH_on_Y.continuousAt
          ((Y.isOpen.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
      · by_cases hcl : p.1 ∈ closure (Y : Set M)
        · exact hH_cont_frontier p hp hcl
        · exact hH_cont_notMem p hp hcl
    have hr_cont : Continuous r := by
      have h := hH_cont.comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : M => (1 : unitInterval))))
      change Continuous (fun y : M => H (y, 1))
      exact h
    let i : C(A, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let g : C(M, A) :=
      ⟨fun y => ⟨r y, hA (hr_mem_interior y)⟩,
        hr_cont.subtype_mk (fun y => hA (hr_mem_interior y))⟩
    let Hleft : ContinuousMap.Homotopy (ContinuousMap.id M) (i.comp g) :=
      { toFun := fun p : unitInterval × M => H (p.2, p.1)
        continuous_toFun := hH_cont.comp continuous_swap
        map_zero_left := fun y => hH_zero y
        map_one_left := fun _ => rfl }
    let Hright : ContinuousMap.Homotopy (ContinuousMap.id A) (g.comp i) :=
      { toFun := fun p : unitInterval × A => ⟨H (p.2.1, p.1), hH_mem_A p.2 p.1⟩
        continuous_toFun := (hH_cont.comp
          ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk
            (fun p => hH_mem_A p.2 p.1)
        map_zero_left := fun a => Subtype.ext (hH_zero a.1)
        map_one_left := fun _ => rfl }
    let hequiv : A ≃ₕ M := ⟨i, g, ⟨Hright.symm⟩, ⟨Hleft.symm⟩⟩
    exact (integralSingularHomologyHomotopyEquiv k hequiv).bijective

end Manifold

end DifferentialGeometry.Topology
