module

public import DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis

@[expose] public section

section DiscreteSpectrumBody

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

noncomputable def sInfAscending (S : Set ℝ) : ℕ → ℝ
  | 0 =>
      open Classical in
      if S.Nonempty then sInf S else 0
  | n + 1 =>
      let prev := sInfAscending S n
      open Classical in
      if (S ∩ Set.Ioi prev).Nonempty then sInf (S ∩ Set.Ioi prev) else 0

@[simp] lemma sInfAscending_zero (S : Set ℝ) :
    sInfAscending S 0 =
      (open Classical in if S.Nonempty then sInf S else 0) := rfl

@[simp] lemma sInfAscending_succ (S : Set ℝ) (n : ℕ) :
    sInfAscending S (n + 1) =
      (open Classical in
       if (S ∩ Set.Ioi (sInfAscending S n)).Nonempty then
         sInf (S ∩ Set.Ioi (sInfAscending S n))
       else 0) := rfl

private lemma csInf_mem_of_finite_slice
    {T : Set ℝ} (hT_bddBelow : BddBelow T) (a : ℝ) (ha : a ∈ T)
    (hT_slice_fin : Set.Finite (T ∩ Set.Iic a)) :
    sInf T ∈ T := by
  set Tslice : Set ℝ := T ∩ Set.Iic a
  have hTslice_nonempty : Tslice.Nonempty := ⟨a, ha, le_refl a⟩
  have h_csInf_in_slice : sInf Tslice ∈ Tslice :=
    hTslice_nonempty.csInf_mem hT_slice_fin
  have h_lb : ∀ x ∈ T, sInf Tslice ≤ x := by
    intro x hx
    by_cases hxa : x ≤ a
    · exact csInf_le hT_slice_fin.bddBelow ⟨hx, hxa⟩
    · push Not at hxa
      have h_le_a : sInf Tslice ≤ a :=
        csInf_le hT_slice_fin.bddBelow ⟨ha, le_refl a⟩
      linarith
  have h_eq : sInf T = sInf Tslice := by
    apply le_antisymm
    · exact csInf_le hT_bddBelow h_csInf_in_slice.1
    · exact le_csInf ⟨a, ha⟩ h_lb
  rw [h_eq]
  exact h_csInf_in_slice.1

private lemma inter_Ioi_infinite
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (t : ℝ) :
    (S ∩ Set.Ioi t).Infinite := by
  intro h_fin
  apply h_inf
  have h_below_fin : Set.Finite {x : ℝ | x ∈ S ∧ x ≤ t} := hfin t
  have h_S_eq :
      S = {x : ℝ | x ∈ S ∧ x ≤ t} ∪ (S ∩ Set.Ioi t) := by
    ext x
    constructor
    · intro hx
      by_cases hle : x ≤ t
      · left; exact ⟨hx, hle⟩
      · right; exact ⟨hx, lt_of_not_ge hle⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
  rw [h_S_eq]
  exact h_below_fin.union h_fin

private lemma sInf_inter_Ioi_mem
    (S : Set ℝ) (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (t : ℝ)
    (h_nonempty : (S ∩ Set.Ioi t).Nonempty) :
    sInf (S ∩ Set.Ioi t) ∈ S ∩ Set.Ioi t := by
  obtain ⟨a, ha_S, ha_gt⟩ := h_nonempty
  set T : Set ℝ := S ∩ Set.Ioi t
  have ha_T : a ∈ T := ⟨ha_S, ha_gt⟩
  have hT_bddBelow : BddBelow T := by
    refine ⟨t, ?_⟩
    intro x hx
    exact (Set.mem_Ioi.mp hx.2).le
  have hT_slice_fin : Set.Finite (T ∩ Set.Iic a) := by
    apply (hfin a).subset
    rintro x ⟨⟨hx_S, _⟩, hx_a⟩
    exact ⟨hx_S, hx_a⟩
  exact csInf_mem_of_finite_slice hT_bddBelow a ha_T hT_slice_fin

lemma sInfAscending_mem_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S)
    (n : ℕ) :
    sInfAscending S n ∈ S := by
  induction n with
  | zero =>
      rw [sInfAscending_zero, ite_eq_left h_inf.nonempty]
      obtain ⟨a, ha_S⟩ := h_inf.nonempty
      exact csInf_mem_of_finite_slice hS_bdd a ha_S (hfin a)
  | succ n ih =>
      rw [sInfAscending_succ]
      have h_inter_inf : (S ∩ Set.Ioi (sInfAscending S n)).Infinite :=
        inter_Ioi_infinite S h_inf hfin (sInfAscending S n)
      rw [ite_eq_left h_inter_inf.nonempty]
      exact (sInf_inter_Ioi_mem S hfin (sInfAscending S n) h_inter_inf.nonempty).1

lemma sInfAscending_strictMono_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) :
    StrictMono (sInfAscending S) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sInfAscending_succ]
  have h_inter_inf : (S ∩ Set.Ioi (sInfAscending S n)).Infinite :=
    inter_Ioi_infinite S h_inf hfin (sInfAscending S n)
  rw [ite_eq_left h_inter_inf.nonempty]
  exact (sInf_inter_Ioi_mem S hfin (sInfAscending S n) h_inter_inf.nonempty).2

lemma sInfAscending_tendsto_atTop_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S) :
    Tendsto (sInfAscending S) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have h_strictMono := sInfAscending_strictMono_of_finite_Iic S h_inf hfin
  have h_mem := sInfAscending_mem_of_finite_Iic S h_inf hfin hS_bdd
  set Sbelow : Set ℝ := {lam | lam ∈ S ∧ lam ≤ N}
  have hSbelow_fin : Set.Finite Sbelow := hfin N
  refine ⟨hSbelow_fin.toFinset.card, ?_⟩
  intro n hn
  by_contra h_not
  push Not at h_not
  have h_le_N : ∀ k ≤ n, sInfAscending S k ≤ N := by
    intro k hk
    have h_mono : sInfAscending S k ≤ sInfAscending S n :=
      h_strictMono.monotone hk
    linarith
  have h_in_Sbelow : ∀ k ≤ n, sInfAscending S k ∈ Sbelow := by
    intro k hk
    exact ⟨h_mem k, h_le_N k hk⟩
  classical
  have h_card_le_fin : n + 1 ≤ hSbelow_fin.toFinset.card := by
    have h_inj_to_finset : ∀ k : Fin (n + 1),
        sInfAscending S k.val ∈ hSbelow_fin.toFinset := by
      intro k
      rw [Set.Finite.mem_toFinset]
      exact h_in_Sbelow k.val (Nat.lt_succ_iff.mp k.isLt)
    let g' : Fin (n + 1) → hSbelow_fin.toFinset := fun k =>
      ⟨sInfAscending S k.val, h_inj_to_finset k⟩
    have hg'_inj : Function.Injective g' := by
      intro a b hab
      have heq : sInfAscending S a.val = sInfAscending S b.val :=
        Subtype.mk_eq_mk.mp hab
      exact Fin.ext (h_strictMono.injective heq)
    have h_card := Fintype.card_le_of_injective g' hg'_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at h_card
    exact h_card
  omega

theorem exists_strictMono_enumeration_of_finite_Iic
    (S : Set ℝ) (h_inf : S.Infinite)
    (hfin : ∀ a : ℝ, (S ∩ Set.Iic a).Finite) (hS_bdd : BddBelow S) :
    ∃ e : ℕ → ℝ, (∀ n, e n ∈ S) ∧ StrictMono e ∧ Tendsto e atTop atTop :=
  ⟨sInfAscending S,
    sInfAscending_mem_of_finite_Iic S h_inf hfin hS_bdd,
    sInfAscending_strictMono_of_finite_Iic S h_inf hfin,
    sInfAscending_tendsto_atTop_of_finite_Iic S h_inf hfin hS_bdd⟩

end Spectral
end Analysis
end DifferentialGeometry

end

end DiscreteSpectrumBody

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

def nonzeroLaplacianEigenvalueSet (g : SmoothRiemannianMetric I M) : Set ℝ :=
  { lam : ℝ | ∃ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      μ.val < 1 ∧ laplacianEigenvalueOf μ.val = lam }

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzeroLaplacianEigenvalueSet_pos
    (g : SmoothRiemannianMetric I M) {lam : ℝ}
    (h : lam ∈ nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) :
    0 < lam := by
  rcases h with ⟨μ, hμ_lt, hlam⟩
  rw [← hlam]
  unfold laplacianEigenvalueOf
  have h_pos : 0 < μ.val := nonzeroResolventEigenvalue_pos μ
  have h_num_pos : 0 < 1 - μ.val := by linarith
  exact div_pos h_num_pos h_pos

private lemma resolvent_val_eq_of_laplacianEigenvalueOf
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) (lam : ℝ)
    (hlam_eq : (1 - μ) / μ = lam) :
    μ = 1 / (lam + 1) := by
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  have h1 : 1 - μ = lam * μ := by
    have h2 : ((1 - μ) / μ) * μ = lam * μ := by rw [hlam_eq]
    rwa [div_mul_cancel₀ _ hμ_ne] at h2
  have h_sum : 1 = (lam + 1) * μ := by linarith
  have h_lam1_pos : 0 < lam + 1 := by
    have h_lam_nn : 0 ≤ lam := by
      rw [← hlam_eq]
      have h_num : 0 ≤ 1 - μ := by linarith
      exact div_nonneg h_num hμ_pos.le
    linarith
  have h_lam1_ne : (lam + 1 : ℝ) ≠ 0 := ne_of_gt h_lam1_pos
  field_simp
  linarith

theorem nonzeroLaplacianEigenvalueSet_finite_below
    (g : SmoothRiemannianMetric I M) (N : ℝ) :
    Set.Finite { lam : ℝ |
      lam ∈ nonzeroLaplacianEigenvalueSet (I := I) (M := M) g ∧ lam ≤ N } := by
  by_cases hN : 0 < N
  · set ε : ℝ := 1 / (N + 1) with hε_def
    have hN1_pos : 0 < N + 1 := by linarith
    have hε_pos : 0 < ε := by rw [hε_def]; positivity
    have h_shell_fin :
        Set.Finite { μ : ℝ |
          Module.End.HasEigenvalue
            ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧ ε ≤ |μ| } :=
      resolvent_eigenvalues_finite_above_on_closed
        (I := I) (M := M) g hε_pos
    set S : Set ℝ := { lam : ℝ |
        lam ∈ nonzeroLaplacianEigenvalueSet (I := I) (M := M) g ∧ lam ≤ N }
    set fmap : ℝ → ℝ := fun lam => 1 / (lam + 1) with hfmap_def
    have h_image_subset : fmap '' S ⊆
        { μ : ℝ |
          Module.End.HasEigenvalue
            ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧ ε ≤ |μ| } := by
      rintro y ⟨lam, ⟨h_lam_S, h_lam_le_N⟩, hflam⟩
      rcases h_lam_S with ⟨μ, hμ_lt, hlam_eq⟩
      have hμ_pos : 0 < μ.val := nonzeroResolventEigenvalue_pos μ
      have hμ_le_one : μ.val ≤ 1 := nonzeroResolventEigenvalue_le_one μ
      have ellipticity_pos : 0 < lam := by
        rw [← hlam_eq]
        unfold laplacianEigenvalueOf
        have h_num_pos : 0 < 1 - μ.val := by linarith
        exact div_pos h_num_pos hμ_pos
      have h_mu_eq : μ.val = 1 / (lam + 1) := by
        unfold laplacianEigenvalueOf at hlam_eq
        exact resolvent_val_eq_of_laplacianEigenvalueOf hμ_pos hμ_lt lam hlam_eq
      have h_y_eq : y = μ.val := by
        rw [← hflam, hfmap_def, h_mu_eq]
      have hlam_eq_unfold : (1 - μ.val) / μ.val = lam := by
        unfold laplacianEigenvalueOf at hlam_eq; exact hlam_eq
      refine ⟨?_, ?_⟩
      · rw [h_y_eq]; exact μ.hasEigenvalue
      · rw [h_y_eq, abs_of_pos hμ_pos]
        have h_div_le : (1 - μ.val) / μ.val ≤ N := by
          rw [hlam_eq_unfold]; exact h_lam_le_N
        have h_mul : 1 - μ.val ≤ N * μ.val := by
          have h := (div_le_iff₀ hμ_pos).mp h_div_le
          linarith
        have h_total : 1 ≤ (N + 1) * μ.val := by linarith
        rw [hε_def]
        exact (div_le_iff₀ hN1_pos).mpr (by linarith)
    have h_image_finite : (fmap '' S).Finite :=
      h_shell_fin.subset h_image_subset
    have h_inj_on : Set.InjOn fmap S := by
      intro a ha b hb hab
      have ha_pos : 0 < a := nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g ha.1
      have hb_pos : 0 < b := nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g hb.1
      have ha1_pos : 0 < a + 1 := by linarith
      have hb1_pos : 0 < b + 1 := by linarith
      have ha1_ne : (a + 1 : ℝ) ≠ 0 := ne_of_gt ha1_pos
      have hb1_ne : (b + 1 : ℝ) ≠ 0 := ne_of_gt hb1_pos
      have h_eq : (a + 1) = (b + 1) := by
        rw [hfmap_def] at hab
        field_simp at hab
        linarith
      linarith
    exact Set.Finite.of_finite_image h_image_finite h_inj_on
  · push Not at hN
    have h_empty : { lam : ℝ |
        lam ∈ nonzeroLaplacianEigenvalueSet (I := I) (M := M) g ∧ lam ≤ N } = ∅ := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h_in_S, h_le_N⟩
      have h_pos := nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g h_in_S
      linarith
    rw [h_empty]
    exact Set.finite_empty

theorem nonzeroLaplacianEigenvalueSet_inter_Iic_finite
    (g : SmoothRiemannianMetric I M) (N : ℝ) :
    Set.Finite ((nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) ∩ Set.Iic N) := by
  refine Set.Finite.subset
    (nonzeroLaplacianEigenvalueSet_finite_below (I := I) (M := M) g N) ?_
  intro lam hlam
  exact ⟨hlam.1, hlam.2⟩

noncomputable def laplacianEigenvalueAscending
    (g : SmoothRiemannianMetric I M) : ℕ → ℝ :=
  sInfAscending (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
lemma laplacianEigenvalueAscending_zero
    (g : SmoothRiemannianMetric I M) :
    laplacianEigenvalueAscending (I := I) (M := M) g 0 =
      (open Classical in
       if (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Nonempty then
         sInf (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g)
       else 0) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma laplacianEigenvalueAscending_succ
    (g : SmoothRiemannianMetric I M) (n : ℕ) :
    laplacianEigenvalueAscending (I := I) (M := M) g (n + 1) =
      (open Classical in
       if ((nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) ∩
            Set.Ioi (laplacianEigenvalueAscending (I := I) (M := M) g n)).Nonempty then
         sInf ((nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) ∩
              Set.Ioi (laplacianEigenvalueAscending (I := I) (M := M) g n))
       else 0) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianEigenvalueAscending_zero_eq_sInf
    (g : SmoothRiemannianMetric I M)
    (h_nonempty : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Nonempty) :
    laplacianEigenvalueAscending (I := I) (M := M) g 0 =
      sInf (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) := by
  rw [laplacianEigenvalueAscending_zero, ite_eq_left h_nonempty]

omit [NeZero (Module.finrank ℝ E)] in
private lemma nonzeroLaplacianEigenvalueSet_bddBelow
    (g : SmoothRiemannianMetric I M) :
    BddBelow (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) :=
  ⟨0, fun _ hlam => (nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g hlam).le⟩

theorem laplacianEigenvalueAscending_mem_of_infinite
    (g : SmoothRiemannianMetric I M)
    (h_inf : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Infinite)
    (n : ℕ) :
    laplacianEigenvalueAscending (I := I) (M := M) g n ∈
      nonzeroLaplacianEigenvalueSet (I := I) (M := M) g :=
  sInfAscending_mem_of_finite_Iic (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) h_inf
    (nonzeroLaplacianEigenvalueSet_inter_Iic_finite (I := I) (M := M) g)
    (nonzeroLaplacianEigenvalueSet_bddBelow (I := I) (M := M) g) n

theorem exists_pos_le_nonzeroLaplacianEigenvalueSet
    (g : SmoothRiemannianMetric I M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ lam ∈ nonzeroLaplacianEigenvalueSet (I := I) (M := M) g, c ≤ lam := by
  by_cases hne : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Nonempty
  · by_cases hinf : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Infinite
    · refine ⟨laplacianEigenvalueAscending (I := I) (M := M) g 0, ?_, ?_⟩
      · exact nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g
          (laplacianEigenvalueAscending_mem_of_infinite (I := I) (M := M) g hinf 0)
      · intro lam hlam
        rw [laplacianEigenvalueAscending_zero_eq_sInf (I := I) (M := M) g hne]
        exact csInf_le (nonzeroLaplacianEigenvalueSet_bddBelow (I := I) (M := M) g) hlam
    · have hfin : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Finite := by
        simpa using hinf
      have hfinne : hfin.toFinset.Nonempty := by
        rwa [Set.Finite.toFinset_nonempty]
      refine ⟨hfin.toFinset.min' hfinne, ?_, ?_⟩
      · have hmem : hfin.toFinset.min' hfinne ∈
            nonzeroLaplacianEigenvalueSet (I := I) (M := M) g := by
          rw [← Set.Finite.mem_toFinset]
          exact Finset.min'_mem _ _
        exact nonzeroLaplacianEigenvalueSet_pos (I := I) (M := M) g hmem
      · intro lam hlam
        exact Finset.min'_le _ _ (by rwa [Set.Finite.mem_toFinset])
  · exact ⟨1, one_pos, fun lam hlam => absurd ⟨lam, hlam⟩ hne⟩

end Laplacian
end Analysis
end DifferentialGeometry

end
