module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapMixed
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionHeadline
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity.Iteration
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.Basic

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section ChartPerturbedSource

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [T2Space M] [NeZero (Module.finrank ℝ E)] in
theorem tensorComponent_perturbedSource_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞
      (perturbedSource (d := Module.finrank ℝ E)
        (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        l) := by
  classical
  have hu_cd : ContDiff ℝ ∞
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
    WeakSolution.tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P₀ hT_support
  have hf_cd : ContDiff ℝ ∞
      (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  set B := WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target with hB_def
  set u := WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀ with hu_def
  set f := WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀
    with hf_def
  unfold perturbedSource
  have h_dlf : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ f x) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_dlc : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ B.c) :=
      B.smooth_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_dlc_u : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x) :=
    h_dlc.mul hu_cd
  refine (h_dlf.sub h_dlc_u).add ?_
  refine ContDiff.sum ?_
  intro i _
  refine ContDiff.sum ?_
  intro j _
  have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun z : EuclN => B.a z i j)) :=
      (B.smooth_a i j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_diu : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_prod : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    h_deTurckLieConnectionDifferenceDerivative.mul h_diu
  have h_fderiv_prod : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1))) :=
    h_prod.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h_fderiv_prod

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponent_partial_isSmoothWeakSolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    (l : Fin (Module.finrank ℝ E)) :
    (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (fun y : EuclN =>
        (fderiv ℝ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
          (EuclideanSpace.single l 1))
      (perturbedSource (d := Module.finrank ℝ E)
        (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        l) := by
  classical
  have h_base :
      (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponent_isSmoothWeakSolution (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞)
      (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    WeakSolution.tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  exact partial_smooth_weak_solution (d := Module.finrank ℝ E)
    (Ω := (Set.univ : Set EuclN)) isOpen_univ
    (WeakSolution.tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
    h_base hf_cd l

end ChartPerturbedSource

section GenericAdapter

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem memW1p_of_smooth_compactSupport_anyOpen
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) {p : ℝ≥0∞} :
    DeGiorgi.MemW1p p ψ Ω := by
  classical
  refine ⟨(hψ_smooth.continuous.memLp_of_hasCompactSupport
    (μ := (volume : Measure EE)) hψ_compact).restrict _, ?_⟩
  intro i
  refine ⟨fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1), ?_, ?_⟩
  · have h_cont : Continuous
        (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
      (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have h_compact : HasCompactSupport
        (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
      hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    exact (h_cont.memLp_of_hasCompactSupport
      (μ := (volume : Measure EE)) h_compact).restrict _
  · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ_open
      (hψ_smooth.of_le (by norm_cast))

omit [NeZero d] in
theorem memWkp_of_smooth_compactSupport_anyOpen
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    MemWkp (d := d) k p ψ Ω := by
  classical
  induction k generalizing ψ with
  | zero =>
      rw [MemWkp_zero]
      exact (hψ_smooth.continuous.memLp_of_hasCompactSupport
        (μ := (volume : Measure EE)) hψ_compact).restrict _
  | succ k ih =>
      rw [MemWkp_succ]
      have hψ_W1p : DeGiorgi.MemW1p p ψ Ω :=
        memW1p_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hψ_smooth hψ_compact
      refine ⟨hψ_W1p, ?_⟩
      intro i
      have h_ae := chosenWeakPartial_smooth_ae_eq (d := d) hp hΩ_open hψ_smooth
        hψ_W1p i
      have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_classical_compact : HasCompactSupport
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      have h_ih_classical := ih h_classical_smooth h_classical_compact
      exact (MemWkp_congr_ae (d := d) hp hΩ_open h_ae).mpr h_ih_classical

omit [NeZero d] in
private theorem iterWeakPartial_smooth_ae_eq_iterClassical_anyOpen
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set EE} (hΩ_open : IsOpen Ω) :
    ∀ (j : ℕ) (β : Fin j → Fin d) {ψ : EE → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      iterWeakPartial (d := d) p j β ψ Ω
        =ᵐ[volume.restrict Ω] iterClassicalPartial (d := d) j β ψ := by
  intro j
  induction j with
  | zero =>
      intro β ψ _ _
      rw [iterWeakPartial_zero, iterClassicalPartial_zero]
  | succ j ih =>
      intro β ψ hψ_smooth hψ_compact
      rw [iterWeakPartial_succ, iterClassicalPartial_succ]
      have hψ_W1p : DeGiorgi.MemW1p p ψ Ω :=
        memW1p_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hψ_smooth hψ_compact
      have h_ae := chosenWeakPartial_smooth_ae_eq (d := d) hp hΩ_open hψ_smooth
        hψ_W1p (β 0)
      have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_classical_compact : HasCompactSupport
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)
      have h_ih := ih (fun i : Fin j => β i.succ) h_classical_smooth h_classical_compact
      have h_iter_congr := iterWeakPartial_ae_congr (d := d) hp hΩ_open j
        (fun i : Fin j => β i.succ) h_ae
      exact h_iter_congr.trans h_ih

omit [NeZero d] in
lemma hasCompactSupport_sq {h : EE → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (fun x => h x ^ 2) := by
  have h_eq : (fun x => h x ^ 2) = h * h := by funext x; rw [Pi.mul_apply, sq]
  rw [h_eq]
  exact hh.mul_right

omit [NeZero d] in
private lemma eLpNorm_two_sq_eq_ofReal_integral_sq
    {Ω : Set EE} {h : EE → ℝ}
    (hh_l2 : MemLp h 2 (volume.restrict Ω)) :
    (eLpNorm h 2 (volume.restrict Ω)) ^ 2 =
      ENNReal.ofReal (∫ x in Ω, h x ^ 2 ∂(volume : Measure EE)) := by
  classical
  have h_sq_lintegral :
      (eLpNorm h 2 (volume.restrict Ω)) ^ 2 =
        ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume.restrict Ω) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
      hh_l2.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
    rw [h2]
    have h_inner_eq : ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂(volume.restrict Ω) =
        ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume.restrict Ω) := by
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
    rw [h_inner_eq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h_sq_lintegral]
  have h_pt : ∀ x : EE, (‖h x‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (h x ^ 2) := by
    intro x
    rw [← Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [show h x ^ 2 = h x * h x from by ring, eNorm_mul]
    rw [show (‖h x‖ₑ : ℝ≥0∞) ^ 2 = ‖h x‖ₑ * ‖h x‖ₑ from by ring]
  rw [lintegral_congr (fun x => h_pt x)]
  have h_sq_int : Integrable (fun x => h x ^ 2) (volume.restrict Ω) := by
    have := hh_l2.integrable_sq
    simpa [pow_two] using this
  have h_sq_nn : 0 ≤ᵐ[volume.restrict Ω] fun x => h x ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  exact (ofReal_integral_eq_lintegral_ofReal h_sq_int h_sq_nn).symm

theorem smooth_cc_h2_local_memWkp_two
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    {Ω'' : Set EE} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u f : EE → ℝ}, B.IsSmoothWeakSolution u f →
        HasCompactSupport u → ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      MemWkp (d := d) 2 2 u Ω'' ∧
        iteratedWeakSobolevNorm (d := d) 2 2 u Ω'' ≤
          ENNReal.ofReal
            (C * Real.sqrt
              ((∫ x, ∑ j : Fin d,
                  ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
                  ∂(volume : Measure EE)) +
                (∫ x, (u x) ^ 2 ∂(volume : Measure EE)) +
                (∫ x, (f x) ^ 2 ∂(volume : Measure EE)))) := by
  classical
  have h_room :
      Metric.cthickening 2 (closure Ω'') ⊆ (Set.univ : Set EE) :=
    fun y _ => Set.mem_univ y
  obtain ⟨C_engine, hC_engine_nn, h_engine⟩ :=
    local_smooth_solution (d := d) B hΩ'' hΩ''_compact_closure
      h_room
  set C₀ : ℝ :=
    ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ)) * C_engine + 1
    with hC₀_def
  have hC₀_nn : 0 ≤ C₀ := by
    rw [hC₀_def]
    have : 0 ≤ ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ))
        * C_engine :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        hC_engine_nn
    linarith only [this]
  have h_one_le_C₀ : (1 : ℝ) ≤ C₀ := by
    rw [hC₀_def]
    have : 0 ≤ ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ))
        * C_engine :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        hC_engine_nn
    linarith only [this]
  have hC_engine_le_C₀ : C_engine ≤ C₀ := by
    rw [hC₀_def]
    have h_card_pos : (1 : ℝ) ≤ (Fintype.card (Fin d) : ℝ) := by
      have := Fintype.card_pos (α := Fin d)
      exact_mod_cast this
    have h_le : C_engine ≤
        ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ)) * C_engine := by
      have h_one_le : (1 : ℝ) ≤
          (Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ) := by
        nlinarith only [h_card_pos]
      nlinarith only [h_one_le, hC_engine_nn]
    linarith only [h_le]
  set Nterms : ℕ := ∑ j ∈ Finset.range 3, (d ^ j : ℕ) with hN_def
  have hNterms_real_nn : (0 : ℝ) ≤ (Nterms : ℝ) := Nat.cast_nonneg _
  refine ⟨(Nterms : ℝ) * Real.sqrt C₀, by positivity, ?_⟩
  intro u f h_weak hu_compact hf_cd hf_compact
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := h_weak.1
  have hu_partial_smooth : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
    intro j
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have hu_partial_compact : ∀ j : Fin d, HasCompactSupport
      (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
    intro j
    exact hu_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  set D : ℝ :=
    (∫ x, ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
      ∂(volume : Measure EE)) +
    (∫ x, (u x) ^ 2 ∂(volume : Measure EE)) +
    (∫ x, (f x) ^ 2 ∂(volume : Measure EE)) with hD_def
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ ∫ x, ∑ j : Fin d,
        ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have h2 : 0 ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => sq_nonneg _)
    have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => sq_nonneg _)
    rw [hD_def]; positivity
  have hΩ''_meas : MeasurableSet Ω'' := hΩ''.measurableSet
  have h_memWkp : MemWkp (d := d) 2 2 u Ω'' :=
    memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ'' hu_cd hu_compact
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2
  refine ⟨h_memWkp, ?_⟩
  have hf_l2_local : ∀ {Ω' : Set EE}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω') := by
    intro Ω' _
    exact (hf_cd.continuous.memLp_of_hasCompactSupport
      (μ := (volume : Measure EE)) (p := 2) hf_compact).restrict _
  have h_engine_inst := h_engine h_weak hf_l2_local
  have h_engine_bound : ∀ i k : Fin d,
      ∫ x in Ω'',
          ((fderiv ℝ (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single k 1)) ^ 2 ∂(volume : Measure EE) ≤
        C_engine * D := by
    intro i k
    obtain ⟨g_ik, hg_memLp, hg_weak, Ω', _hΩ'_open, _hΩ''_in_Ω', _hΩ'_in,
      _hΩ'_compact, hC_bound⟩ := h_engine_inst i k
    have h_classical_weak :
        DeGiorgi.HasWeakPartialDeriv (d := d) k
          (fun y : EE => (fderiv ℝ
            (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
            (EuclideanSpace.single k 1))
          (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ''
        ((hu_partial_smooth i).of_le (by norm_cast))
    have hg_local : LocallyIntegrable g_ik (volume.restrict Ω'') :=
      hg_memLp.locallyIntegrable (by norm_num)
    have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) := by
      have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fderiv ℝ (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1))) :=
        (hu_partial_smooth i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single k (1 : ℝ))).contDiff.comp h_fderiv_smooth
    have h_classical_local : LocallyIntegrable
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) (volume.restrict Ω'') :=
      h_classical_smooth.continuous.locallyIntegrable.mono_measure
        Measure.restrict_le_self
    have h_ae : g_ik =ᵐ[volume.restrict Ω'']
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ'' hg_weak h_classical_weak
        hg_local h_classical_local
    have h_sq_ae : (fun x => g_ik x ^ 2) =ᵐ[volume.restrict Ω'']
        (fun x => ((fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single k 1)) ^ 2) := by
      filter_upwards [h_ae] with x hx
      rw [hx]
    have h_int_eq :
        ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EE) =
          ∫ x in Ω'',
            ((fderiv ℝ
              (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single k 1)) ^ 2 ∂(volume : Measure EE) :=
      integral_congr_ae h_sq_ae
    have h_data_le :
        (∫ x in Ω',
            ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
          ∂(volume : Measure EE)) +
          (∫ x in Ω', (u x) ^ 2 ∂(volume : Measure EE)) +
          (∫ x in Ω', (f x) ^ 2 ∂(volume : Measure EE)) ≤ D := by
      have h_grad_int : Integrable
          (fun x => ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (volume : Measure EE) := by
        refine integrable_finsetSum Finset.univ (fun j _ => ?_)
        have h_cont : Continuous
            (fun x => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2) :=
          ((hu_partial_smooth j).continuous).pow 2
        have h_compact : HasCompactSupport
            (fun x => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2) :=
          hasCompactSupport_sq (d := d) (hu_partial_compact j)
        exact h_cont.integrable_of_hasCompactSupport h_compact
      have h_u_int : Integrable (fun x => (u x) ^ 2) (volume : Measure EE) :=
        (hu_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hu_compact)
      have h_f_int : Integrable (fun x => (f x) ^ 2) (volume : Measure EE) :=
        (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hf_compact)
      have h_grad_le :
          ∫ x in Ω', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
        setIntegral_le_integral h_grad_int
          (Filter.Eventually.of_forall
            (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have h_u_le :
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_u_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      have h_f_le :
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_f_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      rw [hD_def]
      exact add_le_add (add_le_add h_grad_le h_u_le) h_f_le
    have hC_bound' :
        ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EE) ≤ C_engine * D := by
      refine hC_bound.trans ?_
      exact mul_le_mul_of_nonneg_left h_data_le hC_engine_nn
    rw [← h_int_eq]
    exact hC_bound'
  have h_iter_classical_bound : ∀ (j : ℕ), j ≤ 2 → ∀ β : Fin j → Fin d,
      ∫ x in Ω'', (iterClassicalPartial (d := d) j β u x) ^ 2
        ∂(volume : Measure EE) ≤ C₀ * D := by
    intro j hj β
    have h_iter_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (iterClassicalPartial (d := d) j β u) :=
      contDiff_iterClassicalPartial (d := d) j β hu_cd
    have h_iter_compact : HasCompactSupport (iterClassicalPartial (d := d) j β u) :=
      hasCompactSupport_iterClassicalPartial (d := d) j β hu_compact
    interval_cases j
    · have h_eq : iterClassicalPartial (d := d) 0 β u = u := by
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_u_int : Integrable (fun x => (u x) ^ 2) (volume : Measure EE) :=
        (hu_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hu_compact)
      have h_le : ∫ x in Ω'', (u x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_u_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      have h_le_D : ∫ x, (u x) ^ 2 ∂(volume : Measure EE) ≤ D := by
        have h1 : 0 ≤ ∫ x, ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
          integral_nonneg (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        rw [hD_def]; linarith only [h1, h3]
      calc ∫ x in Ω'', (u x) ^ 2 ∂(volume : Measure EE)
          ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) := h_le
        _ ≤ D := h_le_D
        _ = 1 * D := (one_mul D).symm
        _ ≤ C₀ * D := mul_le_mul_of_nonneg_right h_one_le_C₀ hD_nn
    · have h_eq : iterClassicalPartial (d := d) 1 β u =
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) := by
        rw [iterClassicalPartial_succ]
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_ptwise : ∀ x : EE,
          ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2 ≤
          ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2 :=
        fun x => Finset.single_le_sum
          (f := fun j => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (β 0))
      have h_grad_int : Integrable
          (fun x => ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (volume : Measure EE) := by
        refine integrable_finsetSum Finset.univ (fun j _ => ?_)
        exact (((hu_partial_smooth j).continuous).pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) (hu_partial_compact j))
      have h_partial_sq_int : Integrable
          (fun x => ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2)
          (volume : Measure EE) :=
        (((hu_partial_smooth (β 0)).continuous).pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) (hu_partial_compact (β 0)))
      have h_step1 :
          ∫ x in Ω'', ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := by
        refine setIntegral_mono_on h_partial_sq_int.restrict h_grad_int.restrict
          hΩ''_meas ?_
        intro x _
        exact h_ptwise x
      have h_step2 :
          ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
        setIntegral_le_integral h_grad_int
          (Filter.Eventually.of_forall
            (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have h_le_D : ∫ x, ∑ j : Fin d,
          ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
          ∂(volume : Measure EE) ≤ D := by
        have h2 : 0 ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        rw [hD_def]; linarith only [h2, h3]
      calc ∫ x in Ω'', ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2
              ∂(volume : Measure EE)
          ≤ ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := h_step1
        _ ≤ ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := h_step2
        _ ≤ D := h_le_D
        _ = 1 * D := (one_mul D).symm
        _ ≤ C₀ * D := mul_le_mul_of_nonneg_right h_one_le_C₀ hD_nn
    · have h_eq : iterClassicalPartial (d := d) 2 β u =
          (fun x => (fderiv ℝ
            (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single (β 0) 1)) x)
            (EuclideanSpace.single (β 1) 1)) := by
        rw [iterClassicalPartial_succ, iterClassicalPartial_succ]
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_engine_term := h_engine_bound (β 0) (β 1)
      have h_pair_le :
          C_engine * D ≤ C₀ * D :=
        mul_le_mul_of_nonneg_right hC_engine_le_C₀ hD_nn
      exact h_engine_term.trans h_pair_le
  have hΩ''_open := hΩ''
  have h_iterWeak_ae : ∀ (j : ℕ) (β : Fin j → Fin d),
      iterWeakPartial (d := d) 2 j β u Ω''
        =ᵐ[volume.restrict Ω''] iterClassicalPartial (d := d) j β u :=
    fun j β => iterWeakPartial_smooth_ae_eq_iterClassical_anyOpen (d := d)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open j β hu_cd hu_compact
  have h_term_bound : ∀ (j : ℕ), j ∈ Finset.range 3 → ∀ β : Fin j → Fin d,
      eLpNorm (iterWeakPartial (d := d) 2 j β u Ω'') 2 (volume.restrict Ω'') ≤
        ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    intro j hj β
    have hj_le : j ≤ 2 := by rw [Finset.mem_range] at hj; omega
    have h_ae := h_iterWeak_ae j β
    rw [eLpNorm_congr_ae h_ae]
    have h_iter_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (iterClassicalPartial (d := d) j β u) :=
      contDiff_iterClassicalPartial (d := d) j β hu_cd
    have h_iter_compact : HasCompactSupport (iterClassicalPartial (d := d) j β u) :=
      hasCompactSupport_iterClassicalPartial (d := d) j β hu_compact
    have h_iter_l2 : MemLp (iterClassicalPartial (d := d) j β u) 2
        (volume.restrict Ω'') :=
      (h_iter_smooth.continuous.memLp_of_hasCompactSupport
        (μ := (volume : Measure EE)) (p := 2) h_iter_compact).restrict _
    have h_sq_eq := eLpNorm_two_sq_eq_ofReal_integral_sq (d := d)
      (Ω := Ω'') (h := iterClassicalPartial (d := d) j β u) h_iter_l2
    have h_int_le := h_iter_classical_bound j hj_le β
    have h_sq_le : (eLpNorm (iterClassicalPartial (d := d) j β u) 2
        (volume.restrict Ω'')) ^ 2 ≤ ENNReal.ofReal (C₀ * D) := by
      rw [h_sq_eq]
      exact ENNReal.ofReal_le_ofReal h_int_le
    have h_le_rpow := Sobolev.Nirenberg.H2Regularity.le_sqrt_of_sq_le h_sq_le
    rwa [Sobolev.Nirenberg.H2Regularity.sqrt_ofReal_eq_ofReal_sqrt (by positivity)] at h_le_rpow
  have h_wkp_le :
      iteratedWeakSobolevNorm (d := d) 2 2 u Ω'' ≤
        ∑ j ∈ Finset.range 3, ∑ _β : Fin j → Fin d,
          ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    rw [wkpNorm_eq_sum]
    refine Finset.sum_le_sum ?_
    intro j hj
    refine Finset.sum_le_sum ?_
    intro β _
    exact h_term_bound j hj β
  have h_const_sum :
      ∑ j ∈ Finset.range 3, ∑ _β : Fin j → Fin d,
        ENNReal.ofReal (Real.sqrt (C₀ * D)) =
      (Nterms : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    rw [hN_def, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  refine h_wkp_le.trans ?_
  rw [h_const_sum, ← ENNReal.ofReal_natCast Nterms,
    ← ENNReal.ofReal_mul hNterms_real_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_mul hC₀_nn]
  exact le_of_eq (by ring)

end GenericAdapter




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap

end

section CommutatorRegularitySource

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap





open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem tsupport_finsetSum_subset_of_forall
    {ι : Type*} (S : Finset ι) (F : ι → EE → ℝ) {B : Set EE}
    (hB_closed : IsClosed B) (hF : ∀ a ∈ S, tsupport (F a) ⊆ B) :
    tsupport (fun x => ∑ a ∈ S, F a x) ⊆ B := by
  classical
  refine closure_minimal ?_ hB_closed
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxB
  exact hx (Finset.sum_eq_zero (fun a ha => by
    have hax : x ∉ tsupport (F a) := fun h => hxB (hF a ha h)
    exact image_eq_zero_of_notMem_tsupport hax))

omit [NeZero d] in
theorem tsupport_perturbedSource_subset
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    {u f : EE → ℝ} {S : Set EE} (hS_closed : IsClosed S)
    (hu_S : tsupport u ⊆ S) (hf_S : tsupport f ⊆ S) (l : Fin d) :
    tsupport (perturbedSource (d := d) B u f l) ⊆ S := by
  classical
  set termA : EE → ℝ :=
    fun x => (fderiv ℝ f x) (EuclideanSpace.single l 1) with hA_def
  set termB : EE → ℝ :=
    fun x => (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x with hB_def
  set termC : EE → ℝ :=
    fun x => ∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : EE =>
      (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
      (EuclideanSpace.single j 1) with hC_def
  have h_dlf : tsupport termA ⊆ S := by
    rw [hA_def]
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single l 1)).trans hf_S
  have h_dlc_u : tsupport termB ⊆ S := by
    rw [hB_def]
    exact (tsupport_mul_subset_right
      (f := fun x : EE => (fderiv ℝ B.c x) (EuclideanSpace.single l 1))
      (g := u)).trans hu_S
  have h_div_summand : ∀ i j : Fin d, tsupport
      (fun x : EE => (fderiv ℝ (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1)) ⊆ S := by
    intro i j
    refine (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ?_
    refine (tsupport_mul_subset_right
      (f := fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1))
      (g := fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single i 1))).trans ?_
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hu_S
  have h_row : ∀ i : Fin d, tsupport
      (fun x : EE => ∑ j : Fin d, (fderiv ℝ (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1)) ⊆ S :=
    fun i => tsupport_finsetSum_subset_of_forall Finset.univ _ hS_closed
      (fun j _ => h_div_summand i j)
  have h_div : tsupport termC ⊆ S := by
    rw [hC_def]
    exact tsupport_finsetSum_subset_of_forall Finset.univ _ hS_closed
      (fun i _ => h_row i)
  have h_pert_eq : perturbedSource (d := d) B u f l =
      (fun x => (termA x - termB x) + termC x) := by
    funext x; rw [hA_def, hB_def, hC_def]; unfold perturbedSource; rfl
  rw [h_pert_eq]
  refine closure_minimal ?_ hS_closed
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxS
  apply hx
  have hx1 : termA x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_dlf h))
  have hx2 : termB x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_dlc_u h))
  have hx3 : termC x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxS (h_div h))
  rw [hx1, hx2, hx3]; ring

theorem wkpNorm_iteratedPerturbedSource_le
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE)) (m : ℕ)
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    (hΩ_compact_closure : IsCompact (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : EE → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ idx : Fin m → Fin d,
        iteratedWeakSobolevNorm (d := d) 0 2
            (iteratedPerturbedSource (d := d) B m u f idx) Ω ≤
          ENNReal.ofReal C *
            (iteratedWeakSobolevNorm (d := d) m 2 f Ω + iteratedWeakSobolevNorm (d := d) (m + 1) 2 u
              Ω) := by
  classical
  induction m with
  | zero =>
      refine ⟨1, by norm_num, fun {u f} _hu_cd _hu_compact _hf_cd _hf_compact idx => ?_⟩
      rw [iteratedPerturbedSource_zero, _root_.ENNReal.ofReal_one, one_mul]
      exact le_self_add
  | succ m ih =>
      obtain ⟨C, hC_nn, hC⟩ := ih
      have h_step_data : ∀ l : Fin d, ∃ K : ℝ, 0 ≤ K ∧ ∀ {u f : EE → ℝ},
          ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
          ContDiff ℝ (⊤ : ℕ∞) f →
          MemWkp (d := d) (m + 2) 2 u Ω → MemWkp (d := d) (m + 1) 2 f Ω →
          MemWkp (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ∧
            iteratedWeakSobolevNorm (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ≤
              ENNReal.ofReal K *
                (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                  iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := fun l =>
        perturbedSource_memWkp_of_source_memWkp (d := d) B m hΩ_open
          hΩ_compact_closure l
      choose K_step hK_step_nn hK_step_bound using h_step_data
      set Kmax : ℝ := (Finset.univ : Finset (Fin d)).sup'
        (Finset.univ_nonempty) K_step with hKmax_def
      have hKmax_nn : 0 ≤ Kmax := by
        rw [hKmax_def]
        exact le_trans (hK_step_nn (Classical.arbitrary (Fin d)))
          (Finset.le_sup' K_step (Finset.mem_univ _))
      have hK_step_le_Kmax : ∀ l : Fin d, K_step l ≤ Kmax :=
        fun l => Finset.le_sup' K_step (Finset.mem_univ l)
      refine ⟨C * (Kmax + 1), by positivity,
        fun {u f} hu_cd hu_compact hf_cd hf_compact idx => ?_⟩
      rw [iteratedPerturbedSource_succ]
      set u' : EE → ℝ :=
        fun x => (fderiv ℝ u x) (EuclideanSpace.single (idx 0) 1) with hu'_def
      have hu'_cd : ContDiff ℝ (⊤ : ℕ∞) u' := by
        have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
          hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (idx 0) (1 : ℝ))).contDiff.comp h_fderiv
      have hu'_compact : HasCompactSupport u' :=
        hu_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (idx 0) 1)
      set f' : EE → ℝ := perturbedSource (d := d) B u f (idx 0) with hf'_def
      have hf'_cd : ContDiff ℝ (⊤ : ℕ∞) f' :=
        contDiff_perturbedSource (d := d) B hu_cd hf_cd (idx 0)
      have hf'_compact : HasCompactSupport f' := by
        rw [hf'_def]
        refine HasCompactSupport.of_support_subset_isCompact
          (hu_compact.union hf_compact) ?_
        refine subset_trans (subset_tsupport _) ?_
        exact tsupport_perturbedSource_subset (d := d) B
          (isClosed_tsupport u |>.union (isClosed_tsupport f))
          (subset_union_left) (subset_union_right) (idx 0)
      have h_ih := hC hu'_cd hu'_compact hf'_cd hf'_compact (fun i : Fin m => idx i.succ)
      have hu_mem_succ2 : MemWkp (d := d) (m + 2) 2 u Ω :=
        memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hu_cd hu_compact
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 2)
      have hf_mem_succ : MemWkp (d := d) (m + 1) 2 f Ω :=
        memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hf_cd hf_compact
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)
      have hf'_norm :=
        (hK_step_bound (idx 0) hu_cd hu_compact hf_cd hu_mem_succ2 hf_mem_succ).2
      have hf'_le :
          iteratedWeakSobolevNorm (d := d) m 2 f' Ω ≤
            ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
        refine hf'_norm.trans ?_
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hK_step_le_Kmax (idx 0))) (zero_le)
      have hu'_le : iteratedWeakSobolevNorm (d := d) (m + 1) 2 u' Ω ≤
          iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω :=
        wkpNorm_classicalPartial_le (d := d) hΩ_open hu_cd hu_mem_succ2 (idx 0)
      refine h_ih.trans ?_
      rw [ENNReal.ofReal_mul hC_nn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le)
      calc iteratedWeakSobolevNorm (d := d) m 2 f' Ω + iteratedWeakSobolevNorm (d := d) (m + 1) 2 u'
             Ω
          ≤ (ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω)) +
              iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω :=
            add_le_add hf'_le hu'_le
        _ ≤ ENNReal.ofReal Kmax *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) +
              (1 : ℝ≥0∞) * (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
            refine add_le_add le_rfl ?_
            rw [one_mul]
            exact le_add_self
        _ = (ENNReal.ofReal Kmax + 1) *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by rw [add_mul]
        _ = ENNReal.ofReal (Kmax + 1) *
              (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
                iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
            rw [ENNReal.ofReal_add hKmax_nn (by norm_num : (0 : ℝ) ≤ 1),
              _root_.ENNReal.ofReal_one]





end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap

end

end CommutatorRegularitySource
