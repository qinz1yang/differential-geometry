module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Analysis.Calculus

theorem bijective_shear_of_compactSupport_lipschitz {X : Type*} [TopologicalSpace X]
    (a : ℝ × X → ℝ) (R : ℝ) (hR : 0 ≤ R) (ha : Continuous a)
    (hzero : ∀ x y, R ≤ |x| → a (x, y) = 0)
    (hslope : ∀ p q y, p ≤ q → a (q, y) ≤ a (p, y) + (q - p) / 2) :
    Function.Bijective (fun p : ℝ × X => (p.1 - a p, p.2)) := by
  constructor
  · rintro ⟨p, y⟩ ⟨q, z⟩ h
    have hz : y = z := congrArg Prod.snd h
    subst hz
    have h1 : p - a (p, y) = q - a (q, y) := congrArg Prod.fst h
    have hpq : p = q := by
      rcases le_total p q with hle | hle
      · have hs := hslope p q y hle
        linarith
      · have hs := hslope q p y hle
        linarith
    subst hpq
    rfl
  · rintro ⟨w, y⟩
    let g : ℝ → ℝ := fun x => x - a (x, y)
    have hg : Continuous g := by
      dsimp [g]
      exact continuous_id.sub (ha.comp (continuous_id.prodMk continuous_const))
    rcases le_or_gt |w| R with hw | hw
    · have hgm : g (-R) = -R := by
        dsimp [g]
        rw [hzero (-R) y (by rw [abs_neg, abs_of_nonneg hR])]
        ring
      have hgp : g R = R := by
        dsimp [g]
        rw [hzero R y (by rw [abs_of_nonneg hR])]
        ring
      have hmem : w ∈ Set.Icc (g (-R)) (g R) := by
        rw [hgm, hgp]
        exact abs_le.mp hw
      obtain ⟨x, -, hx⟩ :=
        intermediate_value_Icc (by linarith : -R ≤ R) hg.continuousOn hmem
      refine ⟨(x, y), Prod.ext ?_ rfl⟩
      simpa [g] using hx
    · refine ⟨(w, y), ?_⟩
      have hz : a (w, y) = 0 := hzero w y (le_of_lt hw)
      simp [hz]

end DifferentialGeometry.Analysis.Calculus
