module

public import DifferentialGeometry.Analysis.Heat.Smoothing.Spectral.IteratedDomain

@[expose] public section

section SpectralLift

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Semigroup



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]


noncomputable def heatSemigroupSpectralLift
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (k : ℕ) :
    Elliptic.Regularity.H1Compl (I := I) (M := M) g :=
  (Smoothing.Spectral.heatSemigroup_mem_laplacianDomainPow_all
    (I := I) (M := M) g ht u_0 k).choose

theorem heatSemigroupSpectralLift_mem
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (k : ℕ) :
    heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 k ∈
      laplacianDomainPow (I := I) (M := M) g k :=
  (Smoothing.Spectral.heatSemigroup_mem_laplacianDomainPow_all
    (I := I) (M := M) g ht u_0 k).choose_spec.1

theorem H1ComplToLp_heatSemigroupSpectralLift
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) (k : ℕ) :
    Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 k) =
      heatSemigroup (I := I) (M := M) g t u_0 :=
  (Smoothing.Spectral.heatSemigroup_mem_laplacianDomainPow_all
    (I := I) (M := M) g ht u_0 k).choose_spec.2

noncomputable def heatSemigroupExplicitLift
    (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Elliptic.Regularity.H1Compl (I := I) (M := M) g :=
  Elliptic.Operator.resolvent (I := I) (M := M) g
    (iteratedResolventL2 (I := I) (M := M) g k
      (Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0))

theorem heatSemigroupExplicitLift_mem
    (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupExplicitLift (I := I) (M := M) g k t u_0 ∈
      laplacianDomainPow (I := I) (M := M) g (k + 1) := by
  unfold heatSemigroupExplicitLift
  rw [laplacianDomainPow_succ_mem_iff]
  exact ⟨Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0, rfl⟩

theorem H1ComplToLp_heatSemigroupExplicitLift
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (heatSemigroupExplicitLift (I := I) (M := M) g k t u_0) =
      heatSemigroup (I := I) (M := M) g t u_0 := by
  unfold heatSemigroupExplicitLift
  rw [show Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Elliptic.Operator.resolvent (I := I) (M := M) g
          (iteratedResolventL2 (I := I) (M := M) g k
            (Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0))) =
      Spectral.Scalar.resolventL2 (I := I) (M := M) g
        (iteratedResolventL2 (I := I) (M := M) g k
          (Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0)) from
    (Spectral.Scalar.resolventL2_apply (I := I) (M := M) g _).symm]
  rw [show Spectral.Scalar.resolventL2 (I := I) (M := M) g
        (iteratedResolventL2 (I := I) (M := M) g k
          (Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0)) =
      iteratedResolventL2 (I := I) (M := M) g (k + 1)
        (Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g (k + 1) t u_0) from
    (iteratedResolventL2_succ_apply (I := I) (M := M) g k _).symm]
  exact Smoothing.Spectral.iteratedResolventL2_oneMinusLapHeat_apply (I := I) (M := M) g (k + 1) ht u_0

theorem heatSemigroup_in_laplacianDomainPow_succ_explicit
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∃ u_h : Elliptic.Regularity.H1Compl (I := I) (M := M) g,
      u_h ∈ laplacianDomainPow (I := I) (M := M) g (k + 1) ∧
        Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h =
          heatSemigroup (I := I) (M := M) g t u_0 :=
  Smoothing.Spectral.heatSemigroup_mem_laplacianDomainPow_all (I := I) (M := M) g ht u_0 (k + 1)



end DifferentialGeometry.Analysis.Heat.Semigroup

end

end SpectralLift


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Semigroup



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

lemma oneMinusLapHeat_one_apply
    (g : SmoothRiemannianMetric I M) (t : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g 1 t u =
      heatSemigroup (I := I) (M := M) g t u +
        heatPower (I := I) (M := M) g 1 t u := by
  rw [Smoothing.Spectral.oneMinusLapHeat_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_smul]
  rw [heatPower_zero (I := I) (M := M) g t]

lemma heatSemigroupExplicitLift_zero_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0 ∈
      Elliptic.Operator.laplacianDomain (I := I) (M := M) g := by
  rw [Elliptic.Operator.laplacianDomain_mem_iff]
  refine ⟨Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g 1 t u_0, ?_⟩
  unfold heatSemigroupExplicitLift
  rw [iteratedResolventL2_zero_apply]

theorem laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Elliptic.Operator.laplacianOp (I := I) (M := M) g
        ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
          heatSemigroupExplicitLift_zero_mem_laplacianDomain
            (I := I) (M := M) g t u_0⟩ =
      -(heatPower (I := I) (M := M) g 1 t u_0) := by
  set f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Smoothing.Spectral.oneMinusLapHeat (I := I) (M := M) g 1 t u_0 with hf_def
  have h_lift_eq :
      heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0 =
        Elliptic.Operator.resolvent (I := I) (M := M) g f := by
    unfold heatSemigroupExplicitLift
    rw [iteratedResolventL2_zero_apply]
  rw [show (⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
        heatSemigroupExplicitLift_zero_mem_laplacianDomain
          (I := I) (M := M) g t u_0⟩ :
        Elliptic.Operator.laplacianDomain (I := I) (M := M) g) =
      ⟨Elliptic.Operator.resolvent (I := I) (M := M) g f,
        (Elliptic.Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ from ?_]
  · rw [Elliptic.Operator.laplacianOp_resolvent (I := I) (M := M) g f]
    have h_H1 : Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (Elliptic.Operator.resolvent (I := I) (M := M) g f) =
        heatSemigroup (I := I) (M := M) g t u_0 := by
      have := H1ComplToLp_heatSemigroupExplicitLift
        (I := I) (M := M) g 0 ht u_0
      rwa [h_lift_eq] at this
    rw [h_H1]
    rw [hf_def, oneMinusLapHeat_one_apply (I := I) (M := M) g t u_0]
    abel
  · apply Subtype.ext
    exact h_lift_eq

theorem hasDerivAt_heatSemigroup_eq_laplacianOp
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    HasDerivAt (fun s : ℝ => heatSemigroup (I := I) (M := M) g s u_0)
      (Elliptic.Operator.laplacianOp (I := I) (M := M) g
        ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
          heatSemigroupExplicitLift_zero_mem_laplacianDomain
            (I := I) (M := M) g t u_0⟩)
      t := by
  have h_op := hasDerivAt_heatSemigroup (I := I) (M := M) g ht
  have h_u_const : HasDerivAt (fun _ : ℝ => u_0) (0 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) t :=
    hasDerivAt_const t u_0
  have h_apply : HasDerivAt
      (fun s : ℝ => heatSemigroup (I := I) (M := M) g s u_0)
      ((-heatPower (I := I) (M := M) g 1 t) u_0 +
        heatSemigroup (I := I) (M := M) g t 0) t :=
    h_op.clm_apply h_u_const
  have h_simp :
      ((-heatPower (I := I) (M := M) g 1 t) u_0 +
        heatSemigroup (I := I) (M := M) g t 0) =
      -(heatPower (I := I) (M := M) g 1 t u_0) := by
    rw [(heatSemigroup (I := I) (M := M) g t).map_zero]
    rw [add_zero]
    rfl
  rw [h_simp] at h_apply
  rw [laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
    (I := I) (M := M) g ht u_0]
  exact h_apply

lemma heatSemigroupSpectralLift_one_eq_explicit_zero
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1 :
        Elliptic.Regularity.H1Compl (I := I) (M := M) g) =
      heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0 := by
  have h_can_mem_pow : heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1 ∈
      laplacianDomainPow (I := I) (M := M) g 1 :=
    heatSemigroupSpectralLift_mem (I := I) (M := M) g ht u_0 1
  have h_can_mem : heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1 ∈
      Elliptic.Operator.laplacianDomain (I := I) (M := M) g := by
    rw [← laplacianDomainPow_one (I := I) (M := M) g]
    exact h_can_mem_pow
  have h_exp_mem : heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0 ∈
      Elliptic.Operator.laplacianDomain (I := I) (M := M) g :=
    heatSemigroupExplicitLift_zero_mem_laplacianDomain
      (I := I) (M := M) g t u_0
  have h_proj_eq :
      Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1) =
      Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0) := by
    rw [H1ComplToLp_heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1]
    rw [H1ComplToLp_heatSemigroupExplicitLift (I := I) (M := M) g 0 ht u_0]
  exact Spectral.Scalar.H1ComplToLp_injective_on_laplacianDomain (I := I) (M := M) g
    (u := ⟨_, h_can_mem⟩) (v := ⟨_, h_exp_mem⟩) h_proj_eq

theorem laplacianOp_heatSemigroupSpectralLift_one_eq_neg_heatPower_one
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Elliptic.Operator.laplacianOp (I := I) (M := M) g
        ⟨(heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1 :
            Elliptic.Regularity.H1Compl (I := I) (M := M) g),
          by
            rw [← laplacianDomainPow_one (I := I) (M := M) g]
            exact heatSemigroupSpectralLift_mem
              (I := I) (M := M) g ht u_0 1⟩ =
      -(heatPower (I := I) (M := M) g 1 t u_0) := by
  rw [show (⟨(heatSemigroupSpectralLift (I := I) (M := M) g ht u_0 1 :
        Elliptic.Regularity.H1Compl (I := I) (M := M) g),
        by
          rw [← laplacianDomainPow_one (I := I) (M := M) g]
          exact heatSemigroupSpectralLift_mem
            (I := I) (M := M) g ht u_0 1⟩ :
        Elliptic.Operator.laplacianDomain (I := I) (M := M) g) =
      ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t u_0,
        heatSemigroupExplicitLift_zero_mem_laplacianDomain
          (I := I) (M := M) g t u_0⟩ from ?_]
  · exact laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
      (I := I) (M := M) g ht u_0
  · apply Subtype.ext
    exact heatSemigroupSpectralLift_one_eq_explicit_zero
      (I := I) (M := M) g ht u_0



end DifferentialGeometry.Analysis.Heat.Semigroup

end
