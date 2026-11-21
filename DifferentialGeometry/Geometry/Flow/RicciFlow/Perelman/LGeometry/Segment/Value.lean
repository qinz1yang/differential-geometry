module

public import Mathlib.Order.Bounds.Lattice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Segment.Regularity
public import DifferentialGeometry.Analysis.Calculus.Variation.Gap
public import DifferentialGeometry.Analysis.Calculus.Variation.DynamicProgramming
public import Mathlib.Order.WithBot

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M] {D : RealTimeInterval}

def lSegmentCosts
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) (a b : ℝ) (x y : M) : Set ℝ :=
  {r | ∃ gamma : ℝ → M,
    isFiniteActionLCurve S T Ω a b gamma ∧
      gamma a = x ∧ gamma b = y ∧ lLength S T gamma a b = r}

private theorem lSegmentCosts_split
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (x z : M) :
    lSegmentCosts S T Ω a c x z =
      ⋃ y : M,
        Set.image2 (fun u v : ℝ ↦ u + v)
          (lSegmentCosts S T Ω a b x y)
          (lSegmentCosts S T Ω b c y z) := by
  classical
  ext r
  constructor
  · rintro ⟨gamma, hgamma, hga, hgc, hr⟩
    have hleft : isFiniteActionLCurve S T Ω a b gamma :=
      hgamma.mono hab
        (fun _ hs ↦ ⟨hs.1, hs.2.trans hbc⟩)
    have hright : isFiniteActionLCurve S T Ω b c gamma :=
      hgamma.mono hbc
        (fun _ hs ↦ ⟨hab.trans hs.1, hs.2⟩)
    apply Set.mem_iUnion_of_mem (gamma b)
    refine ⟨lLength S T gamma a b, ?_,
      lLength S T gamma b c, ?_, ?_⟩
    · exact ⟨gamma, hleft, hga, rfl, rfl⟩
    · exact ⟨gamma, hright, rfl, hgc, rfl⟩
    · exact
        (lLength_add_adj S T gamma a b c
          hleft.2.2.1 hright.2.2.1).trans hr
  · intro hr
    rcases Set.mem_iUnion.mp hr with ⟨y, hy⟩
    rcases hy with ⟨u, hu, v, hv, huv⟩
    rcases hu with ⟨gamma, hgamma, hga, hgb, hu⟩
    rcases hv with ⟨eta, heta, heb, hec, hv⟩
    refine ⟨Set.piecewise (Set.Iic b) gamma eta,
      hgamma.piecewise_Iic heta hab hbc
        (hgb.trans heb.symm), ?_, ?_, ?_⟩
    · rw [Set.piecewise_eq_of_mem (Set.Iic b) gamma eta hab]
      exact hga
    · by_cases hcb : c ≤ b
      · have hcb' : c = b := le_antisymm hcb hbc
        subst c
        rw [Set.piecewise_eq_of_mem
          (Set.Iic b) gamma eta (Set.mem_Iic.mpr le_rfl)]
        exact (hgb.trans heb.symm).trans hec
      · rw [Set.piecewise_eq_of_notMem
          (Set.Iic b) gamma eta hcb]
        exact hec
    · calc
        lLength S T
            (Set.piecewise (Set.Iic b) gamma eta) a c =
            lLength S T gamma a b +
              lLength S T eta b c :=
          lLength_piecewise_Iic S T a b c gamma eta hab hbc
            hgamma.2.2.1 heta.2.2.1
        _ = u + v := congrArg₂ (· + ·) hu hv
        _ = r := huv

def lSegmentValue
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) (a b : ℝ) (x y : M) : WithTop ℝ :=
  sInf ((fun r : ℝ ↦ (r : WithTop ℝ)) '' lSegmentCosts S T Ω a b x y)

theorem le_lSegmentValue
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) (a b : ℝ) (x y : M)
    (A : WithTop ℝ)
    (hA : ∀ gamma : ℝ → M,
      isFiniteActionLCurve S T Ω a b gamma →
      gamma a = x → gamma b = y →
      A ≤ (lLength S T gamma a b : WithTop ℝ)) :
    A ≤ lSegmentValue S T Ω a b x y := by
  unfold lSegmentValue
  by_cases hne : (lSegmentCosts S T Ω a b x y).Nonempty
  · apply le_csInf (hne.image fun r : ℝ ↦ (r : WithTop ℝ))
    intro q hq
    rcases hq with ⟨r, hr, rfl⟩
    rcases hr with ⟨gamma, hgamma, hxa, hyb, rfl⟩
    exact hA gamma hgamma hxa hyb
  · have hempty : lSegmentCosts S T Ω a b x y = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Set.image_empty, WithTop.sInf_empty]
    exact le_top

def isLSegmentMinimizer
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) (a b : ℝ) (x y : M)
    (gamma : ℝ → M) : Prop :=
  isFiniteActionLCurve S T Ω a b gamma ∧
    gamma a = x ∧ gamma b = y ∧
      lSegmentValue S T Ω a b x y = (lLength S T gamma a b : WithTop ℝ)

theorem lSegmentValue_congr_region
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    {Ω Ω' : Set (M × ℝ)} {a b : ℝ} (x y : M)
    (hΩ : ∀ r ∈ Icc a b, ∀ z : M, (z, T - r) ∈ Ω ↔ (z, T - r) ∈ Ω') :
    lSegmentValue S T Ω a b x y = lSegmentValue S T Ω' a b x y := by
  have hcurve (gamma : ℝ → M) :=
    isFiniteActionLCurve_congr_region S T gamma (fun r hr => hΩ r hr (gamma r))
  unfold lSegmentValue
  apply congrArg sInf
  ext q
  constructor
  · rintro ⟨r, ⟨gamma, hgamma, hga, hgb, hr⟩, rfl⟩
    exact ⟨r, ⟨gamma, (hcurve gamma).mp hgamma, hga, hgb, hr⟩, rfl⟩
  · rintro ⟨r, ⟨gamma, hgamma, hga, hgb, hr⟩, rfl⟩
    exact ⟨r, ⟨gamma, (hcurve gamma).mpr hgamma, hga, hgb, hr⟩, rfl⟩

theorem isLSegmentMinimizer_congr_region
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    {Ω Ω' : Set (M × ℝ)} {a b : ℝ} (x y : M) (gamma : ℝ → M)
    (hΩ : ∀ r ∈ Icc a b, ∀ z : M, (z, T - r) ∈ Ω ↔ (z, T - r) ∈ Ω') :
    isLSegmentMinimizer S T Ω a b x y gamma ↔ isLSegmentMinimizer S T Ω' a b x y gamma := by
  unfold isLSegmentMinimizer
  rw [isFiniteActionLCurve_congr_region S T gamma (fun r hr => hΩ r hr (gamma r)),
    lSegmentValue_congr_region S T x y hΩ]

private theorem bddBelow_lSegmentCosts
    (S : SolutionOn (I := I) (M := M) D) (T K : ℝ)
    (Ω : Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1) (x y : M) :
    BddBelow (lSegmentCosts S T Ω a b x y) := by
  refine ⟨-(2 * K / 3) *
    (b * Real.sqrt b - a * Real.sqrt a), ?_⟩
  intro r hr
  rcases hr with ⟨gamma, hgamma, _, _, rfl⟩
  rcases hgamma with ⟨_, _, hInt, hΩ⟩
  exact lLength_ge_of_scalar_lower_bound S T a b K ha hab gamma
    (fun s hs ↦ hR (gamma s, T - s) (hΩ s hs)) hInt

private theorem lSegmentValue_add
    (S : SolutionOn (I := I) (M := M) D)
    (T K : ℝ) (Ω : Set (M × ℝ))
    {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1)
    (x y z : M) :
    lSegmentValue S T Ω a b x y +
        lSegmentValue S T Ω b c y z =
      sInf ((fun r : ℝ ↦ (r : WithTop ℝ)) ''
        Set.image2 (fun u v : ℝ ↦ u + v)
          (lSegmentCosts S T Ω a b x y)
          (lSegmentCosts S T Ω b c y z)) := by
  classical
  let A := lSegmentCosts S T Ω a b x y
  let B := lSegmentCosts S T Ω b c y z
  have hb : 0 ≤ b := ha.trans hab
  change
    sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A) +
        sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B) =
      sInf ((fun r : ℝ => (r : WithTop ℝ)) ''
        Set.image2 (fun u v : ℝ => u + v) A B)
  exact (DifferentialGeometry.Analysis.sInf_image2_add_eq_add_sInf_withTop A B
    (bddBelow_lSegmentCosts S T K Ω ha hab hR x y)
    (bddBelow_lSegmentCosts S T K Ω hb hbc hR y z)).symm

private theorem lSegmentValue_eq_coe_sInf
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ)
    (Ω : Set (M × ℝ)) (a b : ℝ) (x y : M)
    (hne : (lSegmentCosts S T Ω a b x y).Nonempty)
    (hbdd : BddBelow (lSegmentCosts S T Ω a b x y)) :
    lSegmentValue S T Ω a b x y =
      ((sInf (lSegmentCosts S T Ω a b x y) : ℝ) : WithTop ℝ) := by
  unfold lSegmentValue
  exact (WithTop.coe_sInf' hne hbdd).symm

theorem lSegmentValue_le_lLength
    (S : SolutionOn (I := I) (M := M) D) (T K : ℝ)
    (Ω : Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1)
    (x y : M)
    (gamma : ℝ → M) (hgamma : isFiniteActionLCurve S T Ω a b gamma)
    (hxa : gamma a = x) (hyb : gamma b = y) :
    lSegmentValue S T Ω a b x y ≤
      (lLength S T gamma a b : WithTop ℝ) := by
  have hmem : lLength S T gamma a b ∈ lSegmentCosts S T Ω a b x y :=
    ⟨gamma, hgamma, hxa, hyb, rfl⟩
  have hbdd := bddBelow_lSegmentCosts S T K Ω ha hab hR x y
  rw [lSegmentValue_eq_coe_sInf S T Ω a b x y ⟨_, hmem⟩ hbdd]
  exact WithTop.coe_le_coe.2 (csInf_le hbdd hmem)

theorem lSegmentValue_le_lLength_of_scalar_lower_bound_on_time_interval
    (S : SolutionOn (I := I) (M := M) D) (T K : ℝ)
    (Ω : Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : ∀ s ∈ Icc a b, ∀ z : M, -K ≤ S.scalar (T - s) z)
    (x y : M)
    (gamma : ℝ → M) (hgamma : isFiniteActionLCurve S T Ω a b gamma)
    (hxa : gamma a = x) (hyb : gamma b = y) :
    lSegmentValue S T Ω a b x y ≤
      (lLength S T gamma a b : WithTop ℝ) := by
  have hmem : lLength S T gamma a b ∈ lSegmentCosts S T Ω a b x y :=
    ⟨gamma, hgamma, hxa, hyb, rfl⟩
  have hbdd : BddBelow (lSegmentCosts S T Ω a b x y) := by
    refine ⟨-(2 * K / 3) *
      (b * Real.sqrt b - a * Real.sqrt a), ?_⟩
    intro r hr
    rcases hr with ⟨eta, heta, _, _, rfl⟩
    exact lLength_ge_of_scalar_lower_bound S T a b K ha hab eta
      (fun s hs ↦ hR s hs (eta s)) heta.2.2.1
  rw [lSegmentValue_eq_coe_sInf S T Ω a b x y ⟨_, hmem⟩ hbdd]
  exact WithTop.coe_le_coe.2 (csInf_le hbdd hmem)

theorem le_lSegmentValue_of_scalar_lower_bound
    (S : SolutionOn (I := I) (M := M) D) (T K : ℝ)
    (Ω : Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1) (x y : M) :
    ((-(2 * K / 3) *
        (b * Real.sqrt b - a * Real.sqrt a) : ℝ) : WithTop ℝ) ≤
      lSegmentValue S T Ω a b x y := by
  apply le_lSegmentValue
  intro gamma hgamma _ _
  exact WithTop.coe_le_coe.2 (lLength_ge_of_scalar_lower_bound S T a b K ha hab gamma
    (fun s hs ↦ hR (gamma s, T - s) (hgamma.2.2.2 s hs)) hgamma.2.2.1)

theorem lSegmentValue_ne_top
    (S : SolutionOn (I := I) (M := M) D) (T K : ℝ)
    (Ω : Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1)
    (x y : M)
    (gamma : ℝ → M) (hgamma : isFiniteActionLCurve S T Ω a b gamma)
    (hxa : gamma a = x) (hyb : gamma b = y) :
    lSegmentValue S T Ω a b x y ≠ ⊤ := by
  exact ne_top_of_le_ne_top WithTop.coe_ne_top
    (lSegmentValue_le_lLength S T K Ω ha hab hR x y gamma hgamma hxa hyb)

theorem lSegmentValue_le_of_subset
    (S : SolutionOn (I := I) (M := M) D)
    (T K : ℝ) {Ω Ω' : Set (M × ℝ)} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hΩ : Ω ⊆ Ω')
    (hR : ∀ q ∈ Ω', -K ≤ S.scalar q.2 q.1) (x y : M) :
    lSegmentValue S T Ω' a b x y ≤ lSegmentValue S T Ω a b x y := by
  apply le_lSegmentValue
  intro gamma hgamma hxa hyb
  exact lSegmentValue_le_lLength S T K Ω' ha hab hR x y gamma
    ⟨hgamma.1, hgamma.2.1, hgamma.2.2.1,
      fun s hs ↦ hΩ (hgamma.2.2.2 s hs)⟩ hxa hyb

theorem lSegmentValue_eq_sInf_of_covers_curves
    {ι : Sort*} (S : SolutionOn (I := I) (M := M) D)
    (T K : ℝ) (Ω : Set (M × ℝ))
    (Ωj : ι → Set (M × ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hsub : ∀ j, Ωj j ⊆ Ω)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1)
    (x y : M)
    (hgraph : ∀ gamma : ℝ → M,
      isFiniteActionLCurve S T Ω a b gamma →
      gamma a = x → gamma b = y →
      ∃ j, ∀ s ∈ Icc a b, (gamma s, T - s) ∈ Ωj j) :
    lSegmentValue S T Ω a b x y =
      sInf (Set.range fun j : ι ↦
        lSegmentValue S T (Ωj j) a b x y) := by
  let V : ι → WithTop ℝ := fun j ↦ lSegmentValue S T (Ωj j) a b x y
  have hle (j : ι) : lSegmentValue S T Ω a b x y ≤ V j :=
    lSegmentValue_le_of_subset S T K ha hab (hsub j) hR x y
  have hRangeBdd : BddBelow (Set.range V) := by
    refine ⟨lSegmentValue S T Ω a b x y, ?_⟩
    rintro q ⟨j, rfl⟩
    exact hle j
  have hglb := WithTop.isGLB_sInf' hRangeBdd
  change lSegmentValue S T Ω a b x y = sInf (Set.range V)
  apply le_antisymm
  · apply hglb.2
    rintro q ⟨j, rfl⟩
    exact hle j
  · apply le_lSegmentValue
    intro gamma hgamma hxa hyb
    obtain ⟨j, hgraphj⟩ := hgraph gamma hgamma hxa hyb
    exact (hglb.1 ⟨j, rfl⟩).trans
      (lSegmentValue_le_lLength S T K (Ωj j) ha hab
        (fun q hqj ↦ hR q (hsub j hqj)) x y gamma
        ⟨hgamma.1, hgamma.2.1, hgamma.2.2.1, hgraphj⟩ hxa hyb)

theorem lSegmentValue_dynamic_programming
    (S : SolutionOn (I := I) (M := M) D)
    (T K : ℝ) (Ω : Set (M × ℝ))
    {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hR : ∀ q ∈ Ω, -K ≤ S.scalar q.2 q.1)
    (x z : M) :
    lSegmentValue S T Ω a c x z =
      sInf (Set.range fun y : M ↦
        lSegmentValue S T Ω a b x y +
          lSegmentValue S T Ω b c y z) := by
  classical
  have hac : a ≤ c := hab.trans hbc
  have hb : 0 ≤ b := ha.trans hab
  let A : M → Set ℝ := fun y => lSegmentCosts S T Ω a b x y
  let B : M → Set ℝ := fun y => lSegmentCosts S T Ω b c y z
  have hbA : ∀ y, BddBelow (A y) := fun y =>
    bddBelow_lSegmentCosts S T K Ω ha hab hR x y
  have hbB : ∀ y, BddBelow (B y) := fun y =>
    bddBelow_lSegmentCosts S T K Ω hb hbc hR y z
  have hUeq : (⋃ y, (fun r : ℝ => (r : WithTop ℝ)) ''
      Set.image2 (fun u v : ℝ => u + v) (A y) (B y)) =
      (fun r : ℝ => (r : WithTop ℝ)) '' lSegmentCosts S T Ω a c x z := by
    rw [lSegmentCosts_split S T Ω hab hbc x z, Set.image_iUnion]
  have hUbdd : BddBelow (⋃ y, (fun r : ℝ => (r : WithTop ℝ)) ''
      Set.image2 (fun u v : ℝ => u + v) (A y) (B y)) := by
    rw [hUeq]
    exact Monotone.map_bddBelow (fun _ _ h => WithTop.coe_mono h)
      (bddBelow_lSegmentCosts S T K Ω ha hac hR x z)
  have h := DifferentialGeometry.Analysis.sInf_iUnion_image2_add_eq_sInf_range_withTop
    A B hbA hbB hUbdd
  change sInf ((fun r : ℝ => (r : WithTop ℝ)) ''
      lSegmentCosts S T Ω a c x z) =
    sInf (Set.range fun y : M =>
      lSegmentValue S T Ω a b x y + lSegmentValue S T Ω b c y z)
  rw [← hUeq]
  simpa only [A, B, lSegmentValue] using h

theorem lSegmentValue_eq_and_confinement_of_action_gap
    (S : SolutionOn (I := I) (M := M) D)
    (T K : ℝ) (Ω₁ Ω₂ : Set (M × ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hΩ : Ω₁ ⊆ Ω₂)
    (hR : ∀ q ∈ Ω₂, -K ≤ S.scalar q.2 q.1)
    (x y : M) (η : ℝ) (hη : 0 ≤ η)
    (hgap : ∀ gamma : ℝ → M,
      isFiniteActionLCurve S T Ω₂ a b gamma →
      gamma a = x → gamma b = y →
      ¬ isFiniteActionLCurve S T Ω₁ a b gamma →
      lSegmentValue S T Ω₁ a b x y + (η : WithTop ℝ) ≤
        (lLength S T gamma a b : WithTop ℝ)) :
    lSegmentValue S T Ω₂ a b x y = lSegmentValue S T Ω₁ a b x y ∧
      ∀ (ε : ℝ), ε < η →
        ∀ gamma : ℝ → M,
          isFiniteActionLCurve S T Ω₂ a b gamma →
          gamma a = x → gamma b = y →
          (lLength S T gamma a b : WithTop ℝ) <
            lSegmentValue S T Ω₂ a b x y + (ε : WithTop ℝ) →
          isFiniteActionLCurve S T Ω₁ a b gamma := by
  classical
  let A : Set (ℝ → M) := {gamma |
    isFiniteActionLCurve S T Ω₁ a b gamma ∧ gamma a = x ∧ gamma b = y}
  let B : Set (ℝ → M) := {gamma |
    isFiniteActionLCurve S T Ω₂ a b gamma ∧ gamma a = x ∧ gamma b = y}
  let L : (ℝ → M) → WithTop ℝ := fun gamma => (lLength S T gamma a b : WithTop ℝ)
  have hR₁ : ∀ q ∈ Ω₁, -K ≤ S.scalar q.2 q.1 :=
    fun q hq => hR q (hΩ hq)
  have hAB : A ⊆ B := by
    intro gamma hgamma
    exact ⟨⟨hgamma.1.1, hgamma.1.2.1, hgamma.1.2.2.1,
      fun s hs => hΩ (hgamma.1.2.2.2 s hs)⟩, hgamma.2.1, hgamma.2.2⟩
  have hLA : L '' A = (fun r : ℝ => (r : WithTop ℝ)) ''
      lSegmentCosts S T Ω₁ a b x y := by
    ext q
    constructor
    · rintro ⟨gamma, hgamma, rfl⟩
      exact ⟨lLength S T gamma a b, ⟨gamma, hgamma.1, hgamma.2.1, hgamma.2.2, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨gamma, hgamma, hga, hgb, rfl⟩, rfl⟩
      exact ⟨gamma, ⟨hgamma, hga, hgb⟩, rfl⟩
  have hLB : L '' B = (fun r : ℝ => (r : WithTop ℝ)) ''
      lSegmentCosts S T Ω₂ a b x y := by
    ext q
    constructor
    · rintro ⟨gamma, hgamma, rfl⟩
      exact ⟨lLength S T gamma a b, ⟨gamma, hgamma.1, hgamma.2.1, hgamma.2.2, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨gamma, hgamma, hga, hgb, rfl⟩, rfl⟩
      exact ⟨gamma, ⟨hgamma, hga, hgb⟩, rfl⟩
  by_cases hBne : B.Nonempty
  · have hAne : A.Nonempty := by
      rcases hBne with ⟨gamma, hgammaB⟩
      by_cases hgammaA : gamma ∈ A
      · exact ⟨gamma, hgammaA⟩
      · by_contra hAe
        have hcostA : lSegmentCosts S T Ω₁ a b x y = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro r ⟨eta, heta, hetaA, hetaB, -⟩
          exact hAe ⟨eta, heta, hetaA, hetaB⟩
        have hAtop : lSegmentValue S T Ω₁ a b x y = ⊤ := by
          simp [lSegmentValue, hcostA]
        have hgapg := hgap gamma hgammaB.1 hgammaB.2.1 hgammaB.2.2
          (fun hfin => hgammaA ⟨hfin, hgammaB.2.1, hgammaB.2.2⟩)
        rw [hAtop, WithTop.top_add] at hgapg
        exact (not_lt_of_ge hgapg) (WithTop.coe_lt_top _)
    have hb : BddBelow (L '' A) := by
      rw [hLA]
      exact Monotone.map_bddBelow (fun _ _ h => WithTop.coe_mono h)
        (bddBelow_lSegmentCosts S T K Ω₁ ha hab hR₁ x y)
    have hη' : (0 : WithTop ℝ) ≤ (η : WithTop ℝ) := by exact_mod_cast hη
    have hgap' : ∀ gamma ∈ B, gamma ∉ A →
        sInf (L '' A) + (η : WithTop ℝ) ≤ L gamma := by
      intro gamma hgammaB hgammaA
      rw [hLA]
      change lSegmentValue S T Ω₁ a b x y + (η : WithTop ℝ) ≤
        (lLength S T gamma a b : WithTop ℝ)
      exact hgap gamma hgammaB.1 hgammaB.2.1 hgammaB.2.2
        (fun hfin => hgammaA ⟨hfin, hgammaB.2.1, hgammaB.2.2⟩)
    have hmain := DifferentialGeometry.Analysis.sInf_image_eq_and_mem_of_gap_withTop
      (L := L) hAB hAne hb hη' hgap'
    constructor
    · rw [hLB, hLA] at hmain
      simpa [lSegmentValue] using hmain.1
    · intro ε hε gamma hgamma hga hgb hmin
      have hε' : (ε : WithTop ℝ) < (η : WithTop ℝ) := by exact_mod_cast hε
      have hmin' : L gamma < sInf (L '' B) + (ε : WithTop ℝ) := by
        rw [hLB]
        simpa [lSegmentValue] using hmin
      exact (hmain.2 (ε : WithTop ℝ) hε' gamma
        ⟨hgamma, hga, hgb⟩ hmin').1
  · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
    have hBnot : ∀ gamma, gamma ∉ B := by
      intro gamma
      rw [hBe]
      simp
    have hAe : A = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun gamma hgamma => hBnot gamma (hAB hgamma)
    have hAnot : ∀ gamma, gamma ∉ A := by
      intro gamma
      rw [hAe]
      simp
    have hcostA : lSegmentCosts S T Ω₁ a b x y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨gamma, hgamma, hga, hgb, -⟩
      exact hAnot gamma ⟨hgamma, hga, hgb⟩
    have hcostB : lSegmentCosts S T Ω₂ a b x y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨gamma, hgamma, hga, hgb, -⟩
      exact hBnot gamma ⟨hgamma, hga, hgb⟩
    constructor
    · simp [lSegmentValue, hcostA, hcostB]
    · intro ε hε gamma hgamma hga hgb hmin
      exact False.elim (hBnot gamma ⟨hgamma, hga, hgb⟩)

end DifferentialGeometry.RicciFlow.Perelman
