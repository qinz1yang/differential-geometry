module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Function.Basic
public import DifferentialGeometry.Topology.Diffeomorph.HeightReparametrization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

section Extend

variable {X D : Type*}

def isotopyExtend (ι : D → X) (Φ : ℝ → ℝ → D → D) (s t : ℝ) : X → X :=
  Function.extend ι (fun w => ι (Φ s t w)) id

variable {ι : D → X} {Φ : ℝ → ℝ → D → D}

theorem isotopyExtend_eq_function_extend (ι : D → X) (Φ : ℝ → ℝ → D → D) (s t : ℝ) :
    Function.extend ι (fun w => ι (Φ s t w)) id = isotopyExtend ι Φ s t := rfl

theorem isotopyExtend_apply (hι : Injective ι) (s t : ℝ) (w : D) :
    isotopyExtend ι Φ s t (ι w) = ι (Φ s t w) :=
  hι.extend_apply _ _ w

theorem isotopyExtend_of_not_range (s t : ℝ) {x : X} (hx : x ∉ range ι) :
    isotopyExtend ι Φ s t x = x := by
  have h : ¬ ∃ w, ι w = x := fun ⟨w, hw⟩ => hx ⟨w, hw⟩
  simp only [isotopyExtend, Function.extend_apply' _ _ _ h, id]

end Extend

theorem real_halfLine_isotopic {a b h₀ ρ : ℝ} (hah : a < h₀) (hhb : h₀ < b)
    (hρ : ρ ∈ Ioo a b) :
    ∃ Hs : ℝ → Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      Hs 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ ∧
      (∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioo a b ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      Hs 1 '' Iic h₀ = Iic ρ := by
  let l : ℝ := (a + min h₀ ρ) / 2
  let u : ℝ := (max h₀ ρ + b) / 2
  have hamin : a < min h₀ ρ := lt_min hah hρ.1
  have hmaxb : max h₀ ρ < b := max_lt hhb hρ.2
  have hmin : l < min h₀ ρ := by dsimp [l]; linarith
  have hmax : max h₀ ρ < u := by dsimp [u]; linarith
  have h0mem : h₀ ∈ Ioo l u :=
    ⟨hmin.trans_le (min_le_left h₀ ρ), (le_max_left h₀ ρ).trans_lt hmax⟩
  have hρmem : ρ ∈ Ioo l u :=
    ⟨hmin.trans_le (min_le_right h₀ ρ), (le_max_right h₀ ρ).trans_lt hmax⟩
  have hla : a < l := by dsimp [l]; linarith
  have hub : u < b := by dsimp [u]; linarith
  have hsub : Icc l u ⊆ Ioo a b := fun _ hx => ⟨hla.trans_le hx.1, hx.2.trans_lt hub⟩
  obtain ⟨φ, -, -, hφ0, hφ1, hderiv, hfix, -⟩ :=
    _root_.Diffeomorph.exists_compact_isotopy_height_reparametrization
      (E := ℝ) (K := (∅ : Set (ℝ × ℝ))) isCompact_empty (l := l) (u := u)
      (c := h₀) (d := ρ) h0mem hρmem
  refine ⟨φ, hφ0, ?_, ?_⟩
  · refine ⟨Icc l u, isCompact_Icc, hsub, ?_⟩
    intro t x hx
    have hx' : x ∉ Ioo l u := fun h => hx (Ioo_subset_Icc_self h)
    exact ⟨hfix t |>.1 hx', hfix t |>.2 hx'⟩
  · have hmono : StrictMono (φ 1) := strictMono_of_deriv_pos (hderiv 1)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (φ 1) x ≤ ρ
      simpa only [hφ1] using hmono.monotone hx
    · intro hy
      obtain ⟨x, rfl⟩ := (φ 1).toEquiv.surjective y
      have hy' : (φ 1) x ≤ ρ := hy
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      have hx' : h₀ < x := lt_of_not_ge hx
      have hlt : ρ < (φ 1) x := by
        simpa only [hφ1] using hmono hx'
      linarith

theorem real_halfLine_isotopic_of_collar {a b h₀ ρ δ : ℝ} (hah : a < h₀) (hhb : h₀ < b)
    (hρ : ρ ∈ Ioo a b) (hδ : 0 < δ) :
    ∃ Hs : ℝ → Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      Hs 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ ∧
      (∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioo a b ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      Hs 1 '' Iic h₀ = Iic ρ := by
  have hδ' : 0 < δ := hδ
  exact real_halfLine_isotopic hah hhb hρ

end DifferentialGeometry.Topology.Manifold
