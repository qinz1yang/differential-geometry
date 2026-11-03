module

public import DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis
public import DifferentialGeometry.Analysis.Spectral.DiscreteSpectrum

@[expose] public section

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
    (g : SmoothRiemannianMetric I M) : ℕ → ℝ
  | 0 =>
      open Classical in
      if (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Nonempty then
        sInf (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g)
      else 0
  | n + 1 =>
      let prev := laplacianEigenvalueAscending g n
      open Classical in
      if ((nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) ∩
              Set.Ioi prev).Nonempty then
        sInf ((nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) ∩
              Set.Ioi prev)
      else 0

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
theorem laplacianEigenvalueAscending_zero_of_empty
    (g : SmoothRiemannianMetric I M)
    (h_empty : ¬ (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Nonempty) :
    laplacianEigenvalueAscending (I := I) (M := M) g 0 = 0 := by
  rw [laplacianEigenvalueAscending_zero, ite_eq_right h_empty]

omit [NeZero (Module.finrank ℝ E)] in
private lemma laplacianEigenvalueAscending_eq_sInfAscending
    (g : SmoothRiemannianMetric I M) :
    laplacianEigenvalueAscending (I := I) (M := M) g =
      sInfAscending (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) := by
  funext n
  induction n with
  | zero =>
      rw [laplacianEigenvalueAscending_zero, sInfAscending_zero]
  | succ n ih =>
      rw [laplacianEigenvalueAscending_succ, sInfAscending_succ, ih]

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
      nonzeroLaplacianEigenvalueSet (I := I) (M := M) g := by
  have h := sInfAscending_mem_of_finite_Iic
    (S := nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) h_inf
    (fun a => nonzeroLaplacianEigenvalueSet_inter_Iic_finite (I := I) (M := M) g a)
    (nonzeroLaplacianEigenvalueSet_bddBelow (I := I) (M := M) g) n
  rw [laplacianEigenvalueAscending_eq_sInfAscending]
  exact h

theorem laplacianEigenvalueAscending_strictMono_of_infinite
    (g : SmoothRiemannianMetric I M)
    (h_inf : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Infinite) :
    StrictMono (laplacianEigenvalueAscending (I := I) (M := M) g) := by
  have h := sInfAscending_strictMono_of_finite_Iic
    (S := nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) h_inf
    (fun a => nonzeroLaplacianEigenvalueSet_inter_Iic_finite (I := I) (M := M) g a)
  rw [laplacianEigenvalueAscending_eq_sInfAscending]
  exact h

theorem laplacianEigenvalueAscending_tendsto_atTop_of_infinite
    (g : SmoothRiemannianMetric I M)
    (h_inf : (nonzeroLaplacianEigenvalueSet (I := I) (M := M) g).Infinite) :
    Filter.Tendsto (laplacianEigenvalueAscending (I := I) (M := M) g)
      Filter.atTop Filter.atTop := by
  have h := sInfAscending_tendsto_atTop_of_finite_Iic
    (S := nonzeroLaplacianEigenvalueSet (I := I) (M := M) g) h_inf
    (fun a => nonzeroLaplacianEigenvalueSet_inter_Iic_finite (I := I) (M := M) g a)
    (nonzeroLaplacianEigenvalueSet_bddBelow (I := I) (M := M) g)
  rw [laplacianEigenvalueAscending_eq_sInfAscending]
  exact h

end Laplacian
end Analysis
end DifferentialGeometry

end
