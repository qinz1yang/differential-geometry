module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.Order.Floor
public import DifferentialGeometry.Topology.Morse.Handle.Partners.GeneralPosition
public import DifferentialGeometry.Topology.Morse.Level.Retraction
public import DifferentialGeometry.Topology.Morse.StableManifold.Dimension

@[expose] public section

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)
open DifferentialGeometry.Topology.IndexOnePartner

namespace Morse

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_level_loop_through_arc (h5 : 5 ≤ n) (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x) {c₂ : ℝ} (hc : c₂ ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c₂)
    (hdn : ∀ x hx, f x < c₂ → (D.chart x hx).k ≤ 2) (hV₀ : ConnectedSpace (f ⁻¹' {a}))
    {A : ℝ → M} (hA : ContinuousOn A (Icc (-1) 1)) (hAc : ∀ s ∈ Icc (-1 : ℝ) 1, f (A s) = c₂)
    (hA₁ : A 1 ∈ D.bottom) (hA₂ : A (-1) ∈ D.bottom) :
    ∃ γ₀ : ℝ → M, Continuous γ₀ ∧ Periodic γ₀ 1 ∧ (∀ t, f (γ₀ t) = c₂) ∧
      (∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), γ₀ t = A (8 * t)) ∧
      ∀ t ∈ Icc (1 / 8 : ℝ) (7 / 8), γ₀ t ∈ D.bottom := by
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hfc : Continuous f := hfs.continuous
  have hab : a < b := hf.lt
  obtain ⟨⟨U, hUo, hUeq⟩, r, hrc, hrprop, -⟩ := exists_level_retraction hf D hc hcU
  set R : Set M := {x | f x ∈ Icc a b ∧ ∃ t, f (D.flow t x) = c₂} with hR
  set Z : Set M := f ⁻¹' {a} \ U with hZ
  have hZc : IsClosed Z := (isClosed_singleton.preimage hfc).inter hUo.isClosed_compl
  have hZsub : Z ⊆ {x | f x ∈ Icc a c₂ ∧ ∀ t, f (D.flow t x) ≠ c₂} := by
    rintro x ⟨hxa, hxU⟩
    rw [mem_preimage, mem_singleton_iff] at hxa
    refine ⟨⟨hxa.ge, hxa.le.trans hc.1.le⟩, fun t ht => hxU ?_⟩
    have hxR : x ∈ R := ⟨⟨hxa.ge, hxa.le.trans hab.le⟩, t, ht⟩
    rw [hUeq] at hxR
    exact hxR.1
  have hthin : isThin I 2 Z := by
    obtain ⟨ι, hι, U', g, h1, h2, h3⟩ := isThin_forall_flow_ne_level hf D hcrit hc hcU hdn
    exact ⟨ι, hι, U', g, h1, h2, hZsub.trans h3⟩
  have hpc : IsPathConnected (f ⁻¹' {a} \ Z) :=
    isPathConnected_level_diff_thin hfs (fun x hx => hf.regular x (Or.inl hx))
      (isConnected_iff_connectedSpace.2 hV₀) hZc hthin (by omega)
  have hcU' : ∀ y, f y = c₂ → dfV I f D.V y = -1 := fun y hy =>
    D.dfV_eq_neg_one_of_level ⟨hc.1.le, hc.2.le⟩
      (fun p hp z hz => hcU p hp z (D.smallBall_subset_closedSmallBall p hp hz)) hy
  have hdesc : ∀ x, f x = c₂ → x ∈ D.bottom →
      ∃ s, f (D.flow s x) = a ∧ D.flow s x ∈ f ⁻¹' {a} \ Z ∧ r (D.flow s x) = x := by
    intro x hx hxb
    obtain ⟨t, ht, hlt⟩ := hxb
    have hcont : ContinuousOn (fun s => f (D.flow s x)) (Icc 0 t) :=
      (hfc.comp (D.continuous_flow_curve x)).continuousOn
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hcont
      ⟨hlt.le, by simp only [GradientLikeStrip.flow_zero, hx]; exact hc.1.le⟩
    simp only at hs
    have hreach : ∃ t, f (D.flow t (D.flow s x)) = c₂ :=
      ⟨-s, by rw [GradientLikeStrip.flow_neg_flow, hx]⟩
    have hmemR : D.flow s x ∈ R := ⟨⟨hs.ge, hs.le.trans hab.le⟩, hreach⟩
    refine ⟨s, hs, ⟨hs, fun hZ' => hZ'.2 ?_⟩, ?_⟩
    · rw [hUeq] at hmemR
      exact hmemR.1
    · obtain ⟨hr1, t', ht'⟩ := hrprop _ hmemR.1 hmemR.2
      have h1 : f (D.flow t' (D.flow s x)) = c₂ := ht' ▸ hr1
      have h2 : f (D.flow (-s) (D.flow s x)) = c₂ := by
        rw [GradientLikeStrip.flow_neg_flow, hx]
      have := GradientLikeStrip.flow_level_unique hfs hcU' h1 h2
      rw [ht', this, GradientLikeStrip.flow_neg_flow]
  obtain ⟨s₁, -, hy₁, hr₁⟩ := hdesc (A 1) (hAc 1 ⟨by norm_num, le_rfl⟩) hA₁
  obtain ⟨s₂, -, hy₂, hr₂⟩ := hdesc (A (-1)) (hAc (-1) ⟨le_rfl, by norm_num⟩) hA₂
  have hjoin := hpc.joinedIn _ hy₁ _ hy₂
  set P := hjoin.somePath with hP
  have hPmem : ∀ v, P.extend v ∈ f ⁻¹' {a} \ Z := by
    intro v
    have : P.extend v ∈ range P := by rw [← Path.extend_range]; exact mem_range_self v
    obtain ⟨u, hu⟩ := this
    rw [← hu]
    exact hjoin.somePath_mem u
  have hPR : ∀ v, P.extend v ∈ R := by
    intro v
    obtain ⟨hva, hvZ⟩ := hPmem v
    rw [mem_preimage, mem_singleton_iff] at hva
    have hvU : P.extend v ∈ U := by
      by_contra hcon
      exact hvZ ⟨hva, hcon⟩
    have : P.extend v ∈ U ∩ f ⁻¹' Icc a b := ⟨hvU, ⟨hva.ge, hva.le.trans hab.le⟩⟩
    rw [← hUeq] at this
    exact this
  set Q : ℝ → M := fun v => r (P.extend v) with hQ
  have hQc : Continuous Q := hrc.comp_continuous P.continuous_extend hPR
  have hQlev : ∀ v, f (Q v) = c₂ := fun v => (hrprop _ (hPR v).1 (hPR v).2).1
  have hQbot : ∀ v, Q v ∈ D.bottom := by
    intro v
    obtain ⟨t, ht⟩ := (hrprop _ (hPR v).1 (hPR v).2).2
    simp only [hQ]
    rw [ht, GradientLikeStrip.flow_mem_bottom_iff hfs]
    have hva := (hPmem v).1
    rw [mem_preimage, mem_singleton_iff] at hva
    exact GradientLikeStrip.mem_bottom_of_le hfs hab.le hva.le
  have hQ0 : Q 0 = A 1 := by simp only [hQ, Path.extend_zero]; exact hr₁
  have hQ1 : Q 1 = A (-1) := by simp only [hQ, Path.extend_one]; exact hr₂
  set L : ℝ → M := fun u => if u ≤ 1 / 4 then A (8 * u - 1) else Q ((4 * u - 1) / 3) with hL
  have hLc : ContinuousOn L (Icc 0 1) := by
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 4) ∪ Icc (1 / 4) 1 := by
      rw [Icc_union_Icc_eq_Icc] <;> norm_num
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have h1 : ContinuousOn (fun u : ℝ => A (8 * u - 1)) (Icc 0 (1 / 4)) := by
        refine hA.comp (Continuous.continuousOn (by fun_prop)) ?_
        intro u hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine h1.congr fun u hu => ?_
      simp only [hL, hu.2, ↓reduceIte]
    · have h1 : ContinuousOn (fun u : ℝ => Q ((4 * u - 1) / 3)) (Icc (1 / 4) 1) :=
        (hQc.comp (by fun_prop)).continuousOn
      refine h1.congr fun u hu => ?_
      simp only [hL]
      split_ifs with h
      · have : u = 1 / 4 := le_antisymm h hu.1
        subst this
        norm_num
        rw [hQ0]
      · rfl
  have hL01 : L 0 = L 1 := by
    simp only [hL]
    norm_num
    rw [hQ1]
  refine ⟨fun t => L (Int.fract (t + 1 / 8)), ?_, ?_, ?_, ?_, ?_⟩
  · have := ContinuousOn.comp_fract (f := fun (_ : ℝ) u => L u) (s := fun t : ℝ => t + 1 / 8)
      (hLc.comp continuous_snd.continuousOn (fun z hz => hz.2)) (by fun_prop) (fun _ => hL01)
    exact this
  · intro t
    simp only
    rw [show t + 1 + 1 / 8 = (t + 1 / 8) + 1 by ring, Int.fract_add_one]
  · intro t
    have h0 := Int.fract_nonneg (t + 1 / 8)
    have h1 := Int.fract_lt_one (t + 1 / 8)
    simp only [hL]
    split_ifs with h
    · exact hAc _ ⟨by linarith, by linarith⟩
    · exact hQlev _
  · intro t ht
    have hfr : Int.fract (t + 1 / 8) = t + 1 / 8 :=
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [hL, hfr]
    have hle : t + 1 / 8 ≤ 1 / 4 := by linarith [ht.2]
    simp only [hle, ↓reduceIte]
    congr 1
    ring
  · intro t ht
    simp only [hL]
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h
      have hfr : Int.fract ((7 / 8 : ℝ) + 1 / 8) = 0 := by norm_num
      rw [hfr]
      norm_num
      exact hA₂
    · have hfr : Int.fract (t + 1 / 8) = t + 1 / 8 :=
        Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩
      rw [hfr]
      split_ifs with h'
      · have : t = 1 / 8 := by linarith [ht.1]
        subst this
        norm_num
        exact hA₁
      · exact hQbot _

end

end Morse

end DifferentialGeometry.Topology
