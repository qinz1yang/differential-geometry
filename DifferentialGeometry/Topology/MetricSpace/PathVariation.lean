module

public import Mathlib.Topology.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open Set

namespace Path

variable {X : Type*} [PseudoEMetricSpace X] {x y z : X}

theorem eVariationOn_extend (γ : Path x y) :
    eVariationOn γ.extend (Icc (0 : ℝ) 1) = eVariationOn γ univ := by
  have heq : γ.extend ∘ (fun t : unitInterval => (t : ℝ)) = γ := by
    funext t
    exact γ.extend_extends' t
  have ht := eVariationOn.comp_eq_of_monotoneOn γ.extend
    (fun t : unitInterval => (t : ℝ))
    (show MonotoneOn (fun t : unitInterval => (t : ℝ)) univ from fun _ _ _ _ h => h)
  rw [heq, image_univ, Subtype.range_val] at ht
  exact ht.symm

theorem eVariationOn_symm (γ : Path x y) :
    eVariationOn γ.symm univ = eVariationOn γ univ := by
  have hle {a b : X} (η : Path a b) : eVariationOn η.symm univ ≤ eVariationOn η univ := by
    apply eVariationOn.comp_le_of_antitoneOn η unitInterval.symm
    · intro s hs t ht hst
      change 1 - (t : ℝ) ≤ 1 - (s : ℝ)
      exact sub_le_sub_left (show (s : ℝ) ≤ (t : ℝ) from hst) 1
    · exact fun _ _ => mem_univ _
  exact le_antisymm (hle γ) (by simpa only [symm_symm] using hle γ.symm)

theorem eVariationOn_trans (γ : Path x y) (η : Path y z) :
    eVariationOn (γ.trans η) univ = eVariationOn γ univ + eVariationOn η univ := by
  rw [← eVariationOn_extend, ← eVariationOn_extend γ, ← eVariationOn_extend η]
  have hleft : eVariationOn (γ.trans η).extend (Icc (0 : ℝ) (1 / 2)) =
      eVariationOn γ.extend (Icc (0 : ℝ) 1) := by
    have hc : EqOn (γ.trans η).extend (γ.extend ∘ (fun t : ℝ => 2 * t)) (Icc (0 : ℝ) (1 / 2)) :=
      fun t ht => extend_trans_of_le_half γ η ht.2
    rw [eVariationOn.congr hc,
      eVariationOn.comp_eq_of_monotoneOn γ.extend _
        (show MonotoneOn (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) from
          fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by norm_num))]
    congr 1
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      constructor <;> linarith [hs.1, hs.2]
    · intro ht
      refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hright : eVariationOn (γ.trans η).extend (Icc (1 / 2 : ℝ) 1) =
      eVariationOn η.extend (Icc (0 : ℝ) 1) := by
    have hc : EqOn (γ.trans η).extend (η.extend ∘ (fun t : ℝ => 2 * t - 1)) (Icc (1 / 2 : ℝ) 1) :=
      fun t ht => extend_trans_of_half_le γ η ht.1
    rw [eVariationOn.congr hc,
      eVariationOn.comp_eq_of_monotoneOn η.extend _
        (show MonotoneOn (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) from
          fun _ _ _ _ h => sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) 1)]
    congr 1
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      constructor <;> linarith [hs.1, hs.2]
    · intro ht
      refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have ht := eVariationOn.Icc_add_Icc (γ.trans η).extend (s := univ)
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at ht
  rw [hleft, hright] at ht
  exact ht.symm

theorem eVariationOn_extend_trans {x y z : X} (p : Path x y) (q : Path y z) :
    eVariationOn (p.trans q).extend (Icc (0 : ℝ) 1) =
      eVariationOn p.extend (Icc (0 : ℝ) 1) +
        eVariationOn q.extend (Icc (0 : ℝ) 1) := by
  rw [Path.eVariationOn_extend, Path.eVariationOn_extend, Path.eVariationOn_extend,
    Path.eVariationOn_trans]

theorem eVariationOn_two_mul_le_of_edist_ge {X : Type*} [PseudoEMetricSpace X] {x y : X}
    (p : Path x y) {r : ℝ} (hr : 0 ≤ r) (s : unitInterval)
    (hleft : ENNReal.ofReal r ≤ edist x (p s))
    (hright : ENNReal.ofReal r ≤ edist (p s) y) :
    ENNReal.ofReal (2 * r) ≤ eVariationOn p.extend (Icc (0 : ℝ) 1) := by
  have hsplit := eVariationOn.Icc_add_Icc (⇑p.extend)
    (s := Set.univ) s.2.1 s.2.2 (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  have h₁ := eVariationOn.edist_le (⇑p.extend)
    (show (0 : ℝ) ∈ Icc 0 (s : ℝ) from ⟨le_rfl, s.2.1⟩)
    (show (s : ℝ) ∈ Icc 0 (s : ℝ) from ⟨s.2.1, le_rfl⟩)
  have h₂ := eVariationOn.edist_le (⇑p.extend)
    (show (s : ℝ) ∈ Icc (s : ℝ) 1 from ⟨le_rfl, s.2.2⟩)
    (show (1 : ℝ) ∈ Icc (s : ℝ) 1 from ⟨s.2.2, le_rfl⟩)
  rw [Path.extend_zero, Path.extend_extends'] at h₁
  rw [Path.extend_extends', Path.extend_one] at h₂
  calc
    ENNReal.ofReal (2 * r) = ENNReal.ofReal r + ENNReal.ofReal r := by
      rw [two_mul, ENNReal.ofReal_add hr hr]
    _ ≤ _ := add_le_add (hleft.trans h₁) (hright.trans h₂)
    _ = _ := hsplit

theorem exists_shorter_path_of_excursion {a x y b : X}
    (prefixPath : Path a x) (excursion : Path x y) (suffix : Path y b)
    (hprefix : BoundedVariationOn prefixPath.extend (Icc (0 : ℝ) 1))
    (hsuffix : BoundedVariationOn suffix.extend (Icc (0 : ℝ) 1))
    {r D delta : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hgap : D + delta < 2 * r) (s : unitInterval)
    (hleft : ENNReal.ofReal r ≤ edist x (excursion s))
    (hright : ENNReal.ofReal r ≤ edist (excursion s) y)
    (shortcut : Path x y)
    (hshort : eVariationOn shortcut.extend (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal D)
    (hdelta : 0 ≤ delta) :
    ∃ replacement : Path a b,
      Set.range replacement ⊆ Set.range prefixPath ∪ Set.range shortcut ∪ Set.range suffix ∧
      eVariationOn replacement.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta <
        eVariationOn ((prefixPath.trans excursion).trans suffix).extend (Icc (0 : ℝ) 1) := by
  have hmiddle : eVariationOn shortcut.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta <
      eVariationOn excursion.extend (Icc (0 : ℝ) 1) := by
    calc
      _ ≤ ENNReal.ofReal D + ENNReal.ofReal delta := add_le_add hshort le_rfl
      _ = ENNReal.ofReal (D + delta) := (ENNReal.ofReal_add hD hdelta).symm
      _ < ENNReal.ofReal (2 * r) := ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt (add_nonneg hD hdelta) hgap) |>.2 hgap
      _ ≤ _ := eVariationOn_two_mul_le_of_edist_ge excursion hr s hleft hright
  refine ⟨(prefixPath.trans shortcut).trans suffix, ?_, ?_⟩
  · rw [Path.trans_range, Path.trans_range]
  · rw [eVariationOn_extend_trans, eVariationOn_extend_trans,
      eVariationOn_extend_trans, eVariationOn_extend_trans]
    calc
      _ = (eVariationOn prefixPath.extend (Icc (0 : ℝ) 1) +
          (eVariationOn shortcut.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta)) +
          eVariationOn suffix.extend (Icc (0 : ℝ) 1) := by ac_rfl
      _ < _ := ENNReal.add_lt_add_right hsuffix
        (ENNReal.add_lt_add_left hprefix hmiddle)

end Path

namespace DifferentialGeometry.Topology

theorem no_return_of_near_minimal_path {X : Type*} [PseudoMetricSpace X] {x y : X}
    (p : Path x y) {r D delta : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hdelta : 0 ≤ delta)
    (hgap : D + delta < 2 * r)
    (hminimal : ∀ q : Path x y,
      eVariationOn p.extend (Icc (0 : ℝ) 1) ≤
        eVariationOn q.extend (Icc (0 : ℝ) 1) + ENNReal.ofReal delta)
    (shortcut : Path x y)
    (hshort : eVariationOn shortcut.extend (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal D) :
    ¬ ∃ s : unitInterval, ENNReal.ofReal r ≤ edist x (p s) ∧
      ENNReal.ofReal r ≤ edist (p s) y := by
  rintro ⟨s, hleft, hright⟩
  have hcost := Path.eVariationOn_two_mul_le_of_edist_ge p hr s hleft hright
  have hbudget := (hminimal shortcut).trans (add_le_add hshort le_rfl)
  rw [← ENNReal.ofReal_add hD hdelta] at hbudget
  have hlt : ENNReal.ofReal (D + delta) < ENNReal.ofReal (2 * r) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (add_nonneg hD hdelta) hgap)).2 hgap
  exact (not_lt_of_ge (hcost.trans hbudget)) hlt

end DifferentialGeometry.Topology
