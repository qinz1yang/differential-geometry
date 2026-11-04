module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.BallChart.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ V H}

def ambientIsotopyConcat (J J' : ℝ → Diffeomorph I I M M ∞) :
    ℝ → Diffeomorph I I M M ∞ :=
  fun t => (J (Real.smoothTransition t)).trans (J' (Real.smoothTransition t))

theorem ambientIsotopyConcat_isAmbientIsotopy
    {J J' : ℝ → Diffeomorph I I M M ∞} {K K' : Set M}
    (h0 : J 0 = Diffeomorph.refl I M ∞)
    (h0' : J' 0 = Diffeomorph.refl I M ∞)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => J q.1 q.2))
    (hc' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => J' q.1 q.2))
    (hci : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (J q.1).symm q.2))
    (hci' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (J' q.1).symm q.2))
    (hfix : ∀ t, Set.EqOn (J t) (id : M → M) Kᶜ)
    (hfix' : ∀ t, Set.EqOn (J' t) (id : M → M) K'ᶜ) :
    ambientIsotopyConcat J J' 0 = Diffeomorph.refl I M ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ambientIsotopyConcat J J' q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (ambientIsotopyConcat J J' q.1).symm q.2) ∧
    (∀ t, Set.EqOn (ambientIsotopyConcat J J' t) (id : M → M) (K ∪ K')ᶜ) ∧
    (∀ t, Set.EqOn ((ambientIsotopyConcat J J' t).symm) (id : M → M) (K ∪ K')ᶜ) ∧
    (∀ x : M, ambientIsotopyConcat J J' 1 x = J' 1 (J 1 x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (J (Real.smoothTransition 0)).trans (J' (Real.smoothTransition 0)) = _
    rw [Real.smoothTransition.zero, h0, h0', Diffeomorph.refl_trans]
  · have hσ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => Real.smoothTransition q.1) :=
      (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
    have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => J (Real.smoothTransition q.1) q.2) :=
      hc.comp (hσ.prodMk contMDiff_snd)
    have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => J' (Real.smoothTransition q.1)
          (J (Real.smoothTransition q.1) q.2)) :=
      hc'.comp (hσ.prodMk h₁)
    exact h₂
  · have hσ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => Real.smoothTransition q.1) :=
      (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
    have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => (J' (Real.smoothTransition q.1)).symm q.2) :=
      hci'.comp (hσ.prodMk contMDiff_snd)
    have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => (J (Real.smoothTransition q.1)).symm
          ((J' (Real.smoothTransition q.1)).symm q.2)) :=
      hci.comp (hσ.prodMk h₁)
    exact h₂
  · intro t x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxK' : x ∉ K' := fun h => hx (Or.inr h)
    have h1 : J (Real.smoothTransition t) x = x := hfix _ hxK
    have h2 : J' (Real.smoothTransition t) x = x := hfix' _ hxK'
    change J' (Real.smoothTransition t) (J (Real.smoothTransition t) x) = x
    rw [h1, h2]
  · intro t x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxK' : x ∉ K' := fun h => hx (Or.inr h)
    have hJ : J (Real.smoothTransition t) x = x := hfix _ hxK
    have hJ' : J' (Real.smoothTransition t) x = x := hfix' _ hxK'
    have hJ's : (J' (Real.smoothTransition t)).symm x = x := by
      calc (J' (Real.smoothTransition t)).symm x
          = (J' (Real.smoothTransition t)).symm ((J' (Real.smoothTransition t)) x) := by
            rw [hJ']
        _ = x := (J' (Real.smoothTransition t)).symm_apply_apply x
    have hJs : (J (Real.smoothTransition t)).symm x = x := by
      calc (J (Real.smoothTransition t)).symm x
          = (J (Real.smoothTransition t)).symm ((J (Real.smoothTransition t)) x) := by
            rw [hJ]
        _ = x := (J (Real.smoothTransition t)).symm_apply_apply x
    change (J (Real.smoothTransition t)).symm
      ((J' (Real.smoothTransition t)).symm x) = x
    rw [hJ's, hJs]
  · intro x
    change J' (Real.smoothTransition 1) (J (Real.smoothTransition 1) x) = J' 1 (J 1 x)
    rw [Real.smoothTransition.one]

private def ballChartComp {n : ℕ} (c : BallChart n I M)
    (Φ : Diffeomorph I I M M ∞) : BallChart n I M where
  chart := c.chart.trans Φ.toPartialDiffeomorph
  closedBall_subset_source := fun _ hx => ⟨c.closedBall_subset_source hx, trivial⟩

private lemma ballChartComp_chart_apply {n : ℕ} (c : BallChart n I M)
    (Φ : Diffeomorph I I M M ∞) (x : EuclideanSpace ℝ (Fin n)) :
    (ballChartComp c Φ).chart x = Φ (c.chart x) := by
  change (c.chart.trans Φ.toPartialDiffeomorph).toPartialEquiv.toFun x = Φ (c.chart x)
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_apply]
  rfl

private lemma ballChartComp_chart_image {n : ℕ} (c : BallChart n I M)
    (Φ : Diffeomorph I I M M ∞) (s : Set (EuclideanSpace ℝ (Fin n))) :
    (ballChartComp c Φ).chart '' s = Φ '' (c.chart '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.chart x, ⟨x, hx, rfl⟩, (ballChartComp_chart_apply c Φ x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, ballChartComp_chart_apply c Φ x⟩

private lemma ballChart_isCompact_closedBall_image {n : ℕ} (c : BallChart n I M) :
    IsCompact (c.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn ?_
  refine c.chart.contMDiffOn_toFun.continuousOn.mono ?_
  intro x hx
  apply c.closedBall_subset_source
  change dist x 0 ≤ 2
  exact le_trans (Metric.mem_closedBall.mp hx) (by norm_num)

private theorem exists_ambientIsotopy_matching_finset
    {n : ℕ} {ι : Type*} [IsManifold I ∞ M]
    (hstraight : ∀ (b b' : BallChart n I M) (C : Set M), IsCompact C →
      Disjoint (b.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C →
      Disjoint (b'.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C →
      ∃ (J : ℝ → Diffeomorph I I M M ∞) (K : Set M),
        IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl I M ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => J q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (J q.1).symm q.2) ∧
        (∀ t, Set.EqOn (J t) (id : M → M) Kᶜ) ∧
        (∀ t, Set.EqOn (J t).symm (id : M → M) Kᶜ) ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          J 1 (b.chart x) = b'.chart x)
    (E E' : ι → BallChart n I M)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ((E j).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ((E' j).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (l : Finset ι) :
    ∃ (H : ℝ → Diffeomorph I I M M ∞) (K : Set M),
      H 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (H q.1).symm q.2) ∧
      IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : M → M) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : M → M) Kᶜ) ∧
      ∀ i ∈ l, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        H 1 ((E i).chart x) = (E' i).chart x := by
  classical
  revert E E'
  refine Finset.induction_on l ?_ ?_
  · intro E E' hdisj hdisj'
    exact ⟨fun _ => Diffeomorph.refl I M ∞, ∅, rfl, contMDiff_snd, contMDiff_snd,
      isCompact_empty, (fun _ _ _ => rfl), (fun _ _ _ => rfl), fun i hi => by simp at hi⟩
  · intro a l ha ih E E' hdisj hdisj'
    obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hmatch⟩ := ih E E' hdisj hdisj'
    let Ba : BallChart n I M := ballChartComp (E a) (H 1)
    let C : Set M := ⋃ i : {i : ι // i ∈ l},
      (E' i.1).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    have hC : IsCompact C := by
      change IsCompact (⋃ i : {i : ι // i ∈ l},
        (E' i.1).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      exact @isCompact_iUnion M _ {i : ι // i ∈ l}
        (fun i => (E' i.1).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (Finset.finite_toSet l).to_subtype
        (fun i => ballChart_isCompact_closedBall_image (E' i.1))
    have hCmem {y : M} (hy : y ∈ C) :
        ∃ i : {i : ι // i ∈ l}, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (E' i.1).chart x = y := by
      simpa only [C, Set.mem_iUnion, Set.mem_image] using hy
    have hCmem' (i : ι) (hi : i ∈ l) {x : EuclideanSpace ℝ (Fin n)}
        (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : (E' i).chart x ∈ C := by
      simp only [C, Set.mem_iUnion, Set.mem_image]
      exact ⟨⟨i, hi⟩, x, hx, rfl⟩
    have himg (i : ι) (hi : i ∈ l) :
        (E' i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
          H 1 '' ((E i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(E i).chart x, ⟨x, hx, rfl⟩, hmatch i hi x hx⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
        exact ⟨x, hx, (hmatch i hi x hx).symm.trans hzy⟩
    have hBa : Ba.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
        H 1 '' ((E a).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ballChartComp_chart_image (E a) (H 1) _
    have hdisjBa : Disjoint (Ba.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C := by
      rw [hBa, Set.disjoint_left]
      intro y hy hyC
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      have hmem : H 1 u ∈ (E' i.1).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩
      rw [himg i.1 i.2] at hmem
      obtain ⟨v, hv, hvEq⟩ := hmem
      have hvu : v = u := (H 1).injective hvEq
      have hu' : u ∈ (E i.1).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [← hvu]
        exact hv
      exact Set.disjoint_left.mp (hdisj a i.1 (fun heq => ha (heq ▸ i.2))) hu hu'
    have hdisjBb : Disjoint ((E' a).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C := by
      rw [Set.disjoint_left]
      intro y hy hyC
      obtain ⟨i, x, hx, hxy⟩ := hCmem hyC
      exact Set.disjoint_left.mp (hdisj' a i.1 (fun heq => ha (heq ▸ i.2))) hy (by
        rw [← hxy]
        exact ⟨x, hx, rfl⟩)
    obtain ⟨J, K', hK', hKC, hJ0, hJc, hJi, hKfix', hKfixi', hJmatch⟩ :=
      hstraight Ba (E' a) C hC hdisjBa hdisjBb
    obtain ⟨hH0', hHc', hHi', hKfix'', hKfixi'', hcomp⟩ :=
      ambientIsotopyConcat_isAmbientIsotopy (I := I) (M := M)
        hH0 hJ0 hHc hJc hHi hJi hKfix hKfix'
    refine ⟨ambientIsotopyConcat H J, K ∪ K', hH0', hHc', hHi', hK.union hK',
      hKfix'', hKfixi'', ?_⟩
    · intro i hi x hx
      rw [Finset.mem_insert] at hi
      rcases hi with hia | hi
      · rw [hia]
        change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E a).chart x)) =
          (E' a).chart x
        rw [Real.smoothTransition.one, ← ballChartComp_chart_apply (E a) (H 1) x, hJmatch x hx]
      · change J (Real.smoothTransition 1) (H (Real.smoothTransition 1) ((E i).chart x)) =
          (E' i).chart x
        rw [Real.smoothTransition.one, hmatch i hi x hx]
        exact hKfix' 1 (fun hmem => Set.disjoint_left.mp hKC hmem (hCmem' i hi hx))

theorem exists_ambientIsotopy_matching_finite_family
    {n : ℕ} {ι : Type*} [Finite ι] [IsManifold I ∞ M]
    (E E' : ι → BallChart n I M)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((E i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ((E j).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hdisj' : ∀ i j, i ≠ j →
      Disjoint ((E' i).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        ((E' j).chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hstraight : ∀ (b b' : BallChart n I M) (C : Set M), IsCompact C →
      Disjoint (b.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C →
      Disjoint (b'.chart '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) C →
      ∃ (J : ℝ → Diffeomorph I I M M ∞) (K : Set M),
        IsCompact K ∧ Disjoint K C ∧ J 0 = Diffeomorph.refl I M ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => J q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (J q.1).symm q.2) ∧
        (∀ t, Set.EqOn (J t) (id : M → M) Kᶜ) ∧
        (∀ t, Set.EqOn (J t).symm (id : M → M) Kᶜ) ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          J 1 (b.chart x) = b'.chart x) :
    ∃ (H : ℝ → Diffeomorph I I M M ∞) (K : Set M),
      H 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => H q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (H q.1).symm q.2) ∧
      IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : M → M) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : M → M) Kᶜ) ∧
      ∀ i, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        H 1 ((E i).chart x) = (E' i).chart x := by
  let s : Finset ι := Set.finite_univ.toFinset
  have hs : ∀ i, i ∈ s := fun i => by simp [s]
  obtain ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, hmatch⟩ :=
    exists_ambientIsotopy_matching_finset (I := I) (M := M) hstraight E E' hdisj hdisj' s
  exact ⟨H, K, hH0, hHc, hHi, hK, hKfix, hKfixi, fun i x hx => hmatch i (hs i) x hx⟩

end DifferentialGeometry.Topology.Manifold
