module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Monotonicity.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic

theorem exists_continuous_solution_family_of_compact_of_localExistence_unique
    {P X Y : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [TopologicalSpace X]
    (Top : Real → TopologicalSpace Y)
    (Solves : X → Real → Y → Prop)
    (AgreesOn : Real → Y → Y → Prop)
    (initialOf : Y → X) (a : Real) (initial : P → X)
    (hlocal : ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ d : Real, a < d ∧
      ∃ sol : U → Y,
        (∀ e : Real, a < e → e ≤ d → @Continuous U Y inferInstance (Top e) sol) ∧
        ∀ q : U, Solves (initial q.1) d (sol q) ∧ initialOf (sol q) = initial q.1)
    (mono : ∀ x d d' f, Solves x d f → d' ≤ d → Solves x d' f)
    (unique : ∀ x d f g, Solves x d f → Solves x d g →
      initialOf f = x → initialOf g = x → AgreesOn d f g)
    (continuous_congr : ∀ {V : Set P} {d : Real} {f g : V → Y},
      (∀ p, AgreesOn d (f p) (g p)) →
      @Continuous V Y inferInstance (Top d) f →
      @Continuous V Y inferInstance (Top d) g) :
    ∃ d : Real, a < d ∧ ∃ sol : P → Y,
      @Continuous P Y inferInstance (Top d) sol ∧
      ∀ p : P, Solves (initial p) d (sol p) ∧ initialOf (sol p) = initial p := by
  classical
  choose U hUopen hmem hrest using hlocal
  choose T hT hrest2 using hrest
  choose sol hcont hsol hinit using hrest2
  have hcover : (univ : Set P) ⊆ ⋃ p, U p :=
    fun p _ => mem_iUnion.mpr ⟨p, hmem p⟩
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  have hcoverne : cover.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcover (mem_univ (Classical.arbitrary P)))
    exact ⟨i, hi⟩
  let d : Real := (cover.image T).min' (hcoverne.image T)
  have had : a < d := by
    exact (Finset.lt_min'_iff _ _).mpr (fun z hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hT i)
  have hdT (i : P) (hi : i ∈ cover) : d ≤ T i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hselect : ∀ p : P, ∃ i, i ∈ cover ∧ p ∈ U i := by
    intro p
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hcover (mem_univ p))
    exact ⟨i, hi, hp⟩
  choose choice hchoice hmember using hselect
  let result : P → Y :=
    fun p => sol (choice p) ⟨p, hmember p⟩
  refine ⟨d, had, result, ?_, ?_⟩
  · let _ : TopologicalSpace Y := Top d
    apply continuous_iff_continuousAt.mpr
    intro p₀
    let i := choice p₀
    have hi : i ∈ cover := hchoice p₀
    have hp₀ : p₀ ∈ U i := hmember p₀
    have hlocalcont : Continuous (fun p : U i => sol i p) :=
      hcont i d had (hdT i hi)
    have hagree : ∀ p : U i, AgreesOn d (sol i p) (result p.1) := by
      intro p
      exact unique (initial p.1) d (sol i p)
        (sol (choice p.1) ⟨p.1, hmember p.1⟩)
        (mono (initial p.1) (T i) d (sol i p) (hsol i p) (hdT i hi))
        (mono (initial p.1) (T (choice p.1)) d
          (sol (choice p.1) ⟨p.1, hmember p.1⟩)
          (hsol (choice p.1) ⟨p.1, hmember p.1⟩)
          (hdT (choice p.1) (hchoice p.1)))
        (hinit i p)
        (hinit (choice p.1) ⟨p.1, hmember p.1⟩)
    have hcont_sub : Continuous (fun p : U i => result p.1) :=
      continuous_congr (V := U i) (d := d)
        (f := fun p : U i => sol i p) (g := fun p : U i => result p.1)
        (fun p => hagree p) hlocalcont
    have hca := (hUopen i).isOpenEmbedding_subtypeVal.continuousAt_iff
      (g := result) (x := ⟨p₀, hp₀⟩)
    exact hca.mp hcont_sub.continuousAt
  · intro p
    exact ⟨mono (initial p) (T (choice p)) d
        (sol (choice p) ⟨p, hmember p⟩)
        (hsol (choice p) ⟨p, hmember p⟩)
        (hdT (choice p) (hchoice p)),
      hinit (choice p) ⟨p, hmember p⟩⟩

end DifferentialGeometry.Analysis.Parabolic
