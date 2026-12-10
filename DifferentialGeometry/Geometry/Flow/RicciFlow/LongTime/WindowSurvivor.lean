module

public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
public import DifferentialGeometry.Analysis.Calculus.DyadicWindow

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Survivor
variable (K : EventData.ObservedHistory.{u}) {f₁ l₁ f l : Fin (K.eventCount + 1)}

def survivorRestrict (h₁ : f₁ ≤ l₁) (h : f ≤ l) (hf : f₁ ≤ f) (hl : l ≤ l₁)
    (x : K.backwardSurvivorDomain f₁ l₁ h₁) : K.backwardSurvivorDomain f l h :=
  ⟨K.backwardSurvivorMap f₁ l₁ h₁ l (hf.trans h) hl x,
   ⟨((Classical.choice x.property).restrictLast (hf.trans h) hl).restrictFirst hf h⟩⟩

theorem backwardSurvivorMap_survivorRestrict (h₁ : f₁ ≤ l₁) (h : f ≤ l) (hf : f₁ ≤ f)
    (hl : l ≤ l₁) (j : Fin (K.eventCount + 1)) (hj : f ≤ j) (hjl : j ≤ l)
    (x : K.backwardSurvivorDomain f₁ l₁ h₁) :
    K.backwardSurvivorMap f l h j hj hjl (survivorRestrict K h₁ h hf hl x) =
      K.backwardSurvivorMap f₁ l₁ h₁ j (hf.trans hj) (hjl.trans hl) x :=
  (K.backwardSurvivorMap_eq_point f l h j hj hjl _
    (((Classical.choice x.property).restrictLast (hf.trans h) hl).restrictFirst hf h)).trans rfl

theorem contMDiff_survivorRestrict (h₁ : f₁ ≤ l₁) (h : f ≤ l) (hf : f₁ ≤ f)
    (hl : l ≤ l₁) : ContMDiff (𝓡 3) (𝓡 3) ∞ (survivorRestrict K h₁ h hf hl) :=
  (ContMDiff.subtypeVal_comp_iff (K.backwardSurvivorDomain f l h) (survivorRestrict K h₁ h hf hl)).mp
    (K.backwardSurvivorMap_isLocalDiffeomorph f₁ l₁ h₁ l (hf.trans h) hl).contMDiff

theorem survivor_join (h : f ≤ l) (j : Fin (K.eventCount + 1)) (hj : f ≤ j) (hjl : j ≤ l)
    {Q : Type u} (x y : K.backwardSurvivorDomain f l h) (u v : Q)
    (hx : HEq (K.backwardSurvivorMap f l h j hj hjl x) u)
    (hy : HEq (K.backwardSurvivorMap f l h j hj hjl y) v) (huv : u = v) : x = y := by
  subst huv
  exact K.backwardSurvivorMap_injective f l h j hj hjl (eq_of_heq (hx.trans hy.symm))

end Survivor

section Windows

theorem exists_windows {T t₀ : ℝ} (hT : 0 < T) (ht₀ : T < t₀) {a₀ b₀ : ℝ}
    (ha₀ : a₀ < t₀) (hb₀ : t₀ < b₀) :
    ∃ (j : ℕ) (a b : ℝ), T < a ∧ a₀ ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ b₀ ∧
      dyadicTime T j < t₀ ∧ t₀ ≤ dyadicTime T (j + 1) ∧
      ((t₀ < dyadicTime T (j + 1) ∧
        (∀ k : ℕ, dyadicTime T k < b → a < dyadicTime T (k + 1) → k = j) ∧
        (∀ k : ℕ, a < dyadicTime T (k + 1) → dyadicTime T (k + 1) < b → False)) ∨
       (t₀ = dyadicTime T (j + 1) ∧
        (∀ k : ℕ, dyadicTime T k < b → a < dyadicTime T (k + 1) → k = j ∨ k = j + 1) ∧
        (∀ k : ℕ, a < dyadicTime T (k + 1) → dyadicTime T (k + 1) < b → k = j))) := by
  have hmono := dyadicTime_strictMono hT
  have htop : Tendsto (dyadicTime T) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hT
  obtain ⟨j, a, b, hTa, ha₀a, hat₀, ht₀b, hbb₀, hlow, hup, hle⟩ :=
    DifferentialGeometry.exists_interval_meeting_at_most_two_consecutive_intervals
      (u := dyadicTime T) hmono htop ht₀ (by rwa [dyadicTime_zero]) ha₀ hb₀
  have hab : a < b := hat₀.trans ht₀b
  have hleft : ∀ k : ℕ, a < dyadicTime T (k + 1) → dyadicTime T k < b →
      (Ioo a b ∩ Ioo (dyadicTime T k) (dyadicTime T (k + 1))).Nonempty := by
    intro k hka hkb
    have hmax : max a (dyadicTime T k) < min b (dyadicTime T (k + 1)) :=
      lt_min (max_lt hab hkb) (max_lt hka (hmono (Nat.lt_succ_self k)))
    obtain ⟨z, hz₁, hz₂⟩ := exists_between hmax
    exact ⟨z,
      ⟨lt_of_le_of_lt (le_max_left _ _) hz₁, hz₂.trans_le (min_le_left _ _)⟩,
      ⟨lt_of_le_of_lt (le_max_right _ _) hz₁, hz₂.trans_le (min_le_right _ _)⟩⟩
  have hright : ∀ k : ℕ, a < dyadicTime T (k + 1) → dyadicTime T (k + 1) < b →
      (Ioo a b ∩ Ioo (dyadicTime T (k + 1)) (dyadicTime T (k + 2))).Nonempty := by
    intro k hka hkb
    have hmin : dyadicTime T (k + 1) < min b (dyadicTime T (k + 2)) :=
      lt_min hkb (hmono (by omega))
    obtain ⟨z, hz₁, hz₂⟩ := exists_between hmin
    exact ⟨z,
      ⟨(hka.trans hz₁), hz₂.trans_le (min_le_left _ _)⟩,
      ⟨hz₁, hz₂.trans_le (min_le_right _ _)⟩⟩
  rcases lt_or_eq_of_le hup with hlt | heq
  · refine ⟨j, a, b, hTa, ha₀a, hat₀, ht₀b, hbb₀, hlow, hup, Or.inl ⟨hlt, ?_, ?_⟩⟩
    · intro k hkb hka
      rcases hle k (hleft k hka hkb) with hk | ⟨heq', -⟩
      · exact hk
      · exact False.elim ((ne_of_lt hlt) heq')
    · intro k hka hkb
      have huk : dyadicTime T k < b := (hmono (Nat.lt_succ_self k)).trans hkb
      rcases hle k (hleft k hka huk) with hk | ⟨heq', -⟩
      · rcases hle (k + 1) (hright k hka hkb) with hk₁ | ⟨heq'', -⟩
        · omega
        · exact (ne_of_lt hlt) heq''
      · exact (ne_of_lt hlt) heq'
  · refine ⟨j, a, b, hTa, ha₀a, hat₀, ht₀b, hbb₀, hlow, hup, Or.inr ⟨heq, ?_, ?_⟩⟩
    · intro k hkb hka
      rcases hle k (hleft k hka hkb) with hk | ⟨-, hk⟩
      · exact Or.inl hk
      · exact Or.inr hk
    · intro k hka hkb
      have huk : dyadicTime T k < b := (hmono (Nat.lt_succ_self k)).trans hkb
      rcases hle k (hleft k hka huk) with hk | ⟨-, hk⟩ <;>
        rcases hle (k + 1) (hright k hka hkb) with hk₁ | ⟨-, hk₁⟩ <;> omega

end Windows

end DifferentialGeometry.RicciFlow.LongTime
