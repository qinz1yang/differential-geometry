module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing.Chart
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing.LaplacianDomain
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.LpIdentity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Ricci.PairingCLM
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

@[expose] public section

section PairingsSource
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLaplacianRhsOfPairings
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  CLM.gradInnerCLM (I := I) (M := M) g φ u_h
    - CLM.gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
    - CLM.gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)
    - (2 : ℝ) • h_ricci_part
    - (2 : ℝ) • h_hess_part

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem gradInnerLaplacianRhsOfPairings_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part h_hess_part =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part
        - (2 : ℝ) • h_hess_part := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_ricci_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part1 h_ricci_part2 h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        (h_ricci_part1 + h_ricci_part2) h_hess_part =
      gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
          h_ricci_part1 h_hess_part -
        (2 : ℝ) • h_ricci_part2 := by
  unfold gradInnerLaplacianRhsOfPairings
  rw [smul_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_hess_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part1 h_hess_part2 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part (h_hess_part1 + h_hess_part2) =
      gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
          h_ricci_part h_hess_part1 -
        (2 : ℝ) • h_hess_part2 := by
  unfold gradInnerLaplacianRhsOfPairings
  rw [smul_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_norm_lt_top
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    eLpNorm
        ((gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
            h_ricci_part h_hess_part : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) < ⊤ :=
  Lp.memLp _

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part h_hess_part‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖CLM.gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)‖ +
      2 * ‖h_ricci_part‖ +
      2 * ‖h_hess_part‖ := by
  unfold gradInnerLaplacianRhsOfPairings
  have hstep1 : ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part
        - (2 : ℝ) • h_hess_part‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part‖ +
      ‖(2 : ℝ) • h_hess_part‖ := by
    exact norm_sub_le _ _
  have hstep2 : ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)‖ +
      ‖(2 : ℝ) • h_ricci_part‖ := by
    exact norm_sub_le _ _
  have hstep3 : ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)‖ := by
    exact norm_sub_le _ _
  have hstep4 : ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖CLM.gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ := by
    exact norm_sub_le _ _
  have h_smul_ricci : ‖(2 : ℝ) • h_ricci_part‖ = 2 * ‖h_ricci_part‖ := by
    rw [norm_smul]
    simp
  have h_smul_hess : ‖(2 : ℝ) • h_hess_part‖ = 2 * ‖h_hess_part‖ := by
    rw [norm_smul]
    simp
  linarith [hstep1, hstep2, hstep3, hstep4, h_smul_ricci, h_smul_hess,
    norm_nonneg (CLM.gradInnerCLM (I := I) (M := M) g φ u_h),
    norm_nonneg (CLM.gradInnerCLM (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) u_h),
    norm_nonneg (CLM.gradInnerCLM (I := I) (M := M) g φ
      (preimageLift (I := I) (M := M) g hu_h)),
    norm_nonneg ((2 : ℝ) • h_ricci_part),
    norm_nonneg ((2 : ℝ) • h_hess_part)]




end DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian

end
end PairingsSource


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.Rhs
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Ricci

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLapU
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  CLM.gradInnerCLM (I := I) (M := M) g φ
    (u_h - preimageLift (I := I) (M := M) g hu_h)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerLapU_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      CLM.gradInnerCLM (I := I) (M := M) g φ
        (u_h - preimageLift (I := I) (M := M) g hu_h) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerLapU_eq_sub
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h -
        CLM.gradInnerCLM (I := I) (M := M) g φ
          (preimageLift (I := I) (M := M) g hu_h) := by
  unfold gradInnerLapU
  rw [map_sub]

noncomputable def gradInnerLaplacianRhs
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  CLM.gradInnerCLM (I := I) (M := M) g φ u_h
    - CLM.gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
    - gradInnerLapU (I := I) (M := M) g φ hu_h
    - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
    - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
        (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)

@[simp] theorem gradInnerLaplacianRhs_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h
        - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerLapU (I := I) (M := M) g φ hu_h
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := rfl

theorem gradInnerLaplacianRhs_explicit
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      - CLM.gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        + CLM.gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := by
  unfold gradInnerLaplacianRhs
  rw [gradInnerLapU_eq_sub]
  abel


omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem gradInnerCLM_mem_image_laplacianDomain_of_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift_dom : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (hw_lift_eq : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  ⟨w_lift, hw_lift_dom, hw_lift_eq⟩

theorem gradInnerLaplacianRhs_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    ‖gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h‖ ≤
      ‖CLM.gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖CLM.gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖gradInnerLapU (I := I) (M := M) g φ hu_h‖ +
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ +
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
  unfold gradInnerLaplacianRhs
  have hstep1 := norm_sub_le
    (CLM.gradInnerCLM (I := I) (M := M) g φ u_h
      - CLM.gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h
      - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
    ((2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
      (Iterated.laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h))
  have hstep2 := norm_sub_le
    (CLM.gradInnerCLM (I := I) (M := M) g φ u_h
      - CLM.gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h)
    ((2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
  have hstep3 := norm_sub_le
    (CLM.gradInnerCLM (I := I) (M := M) g φ u_h
      - CLM.gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
    (gradInnerLapU (I := I) (M := M) g φ hu_h)
  have hstep4 := norm_sub_le (CLM.gradInnerCLM (I := I) (M := M) g φ u_h)
    (CLM.gradInnerCLM (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
  have h_smul_ricci :
      ‖(2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h‖ =
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ := by
    rw [norm_smul]; simp
  have h_smul_hess :
      ‖(2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
          (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)‖ =
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
    rw [norm_smul]; simp
  linarith [hstep1, hstep2, hstep3, hstep4, h_smul_ricci, h_smul_hess]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      LaplacianDomain.smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  rw [CLM.gradInnerCLM_smoothToH1Compl]
  exact gradInnerSmooth_eq_smoothToLp_bundle (I := I) (M := M) g φ v

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ricciPairingCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      LaplacianDomain.smoothToLp (I := I) (M := M) g
        (smoothRicciPairingBundle (I := I) (M := M) g φ v) := by
  rw [ricciPairingCLM_smoothToH1Compl]
  rfl

noncomputable def smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1Compl (I := I) (M := M) g :=
  smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v ∈
      Operator.laplacianDomain (I := I) (M := M) g := by
  unfold smoothGradInnerPreimage
  exact Operator.smoothToH1Compl_mem_laplacianDomain
    (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) =
      CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) := by
  unfold smoothGradInnerPreimage
  rw [LaplacianDomain.H1ComplToLp_smoothToH1Compl]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) := by
  rw [H1ComplToLp_smoothGradInnerPreimage]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_laplacianDomain_preimage_gradInnerCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ∃ w_lift : H1Compl (I := I) (M := M) g,
      w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g ∧
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
        CLM.gradInnerCLM (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g v) := by
  refine ⟨smoothGradInnerPreimage (I := I) (M := M) g φ v, ?_, ?_⟩
  · exact smoothGradInnerPreimage_mem_laplacianDomain (I := I) (M := M) g φ v
  · exact H1ComplToLp_smoothGradInnerPreimage (I := I) (M := M) g φ v

theorem gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h =
        LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (Operator.resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨Operator.resolvent (I := I) (M := M) g
    (gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h),
    ?_, hvar_id.symm⟩
  exact (Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mpr
    ⟨gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h, rfl⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_eq_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v =
      Operator.resolvent (I := I) (M := M) g
        (LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  unfold smoothGradInnerPreimage
  exact Operator.smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Operator.resolvent (I := I) (M := M) g
          (LaplacianDomain.smoothToLp (I := I) (M := M) g
            (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical)) := by
  rw [gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage]
  rw [smoothGradInnerPreimage_eq_resolvent]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_resolventL2
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      Spectral.Scalar.resolventL2 (I := I) (M := M) g
        (LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem hessPairingChart_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    4 * hessPairingChart (I := I) g φ v b =
      chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b := by
  rw [hessPairingChart_def]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartHessFrobeniusSq_polar_eq_hessPairing
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b =
      4 * hessPairingChart (I := I) g φ v b :=
  (hessPairingChart_polar (I := I) (M := M) g φ v b).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem g_inner_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    g.inner b (u + w) (u + w) - g.inner b (u - w) (u - w) =
      4 * g.inner b u w := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I b) :=
    LinearMap.mk₂ ℝ (fun v w => g.inner b v w)
      (fun v₁ v₂ w => by simp)
      (fun c v w => by simp)
      (fun v w₁ w₂ => by simp)
      (fun c v w => by simp)
  have hsymm : B.IsSymm := ⟨fun v w => g.symm b v w⟩
  have h₁ := LinearMap.BilinForm.IsSymm.polarization (B := B) u w hsymm
  have h₂ := LinearMap.BilinForm.IsSymm.polarization (B := B) u (-w) hsymm
  have h₂' : -B u w =
      (B (u - w) (u - w) - B u u - B w w) / 2 := by
    simpa only [sub_eq_add_neg, map_add, map_neg, neg_neg, add_apply,
      LinearMap.neg_apply] using h₂
  have hplus : B (u + w) (u + w) =
      2 * B u w + B u u + B w w := by
    nlinarith [h₁]
  have hminus : B (u - w) (u - w) =
      -2 * B u w + B u u + B w w := by
    nlinarith [h₂']
  change B (u + w) (u + w) - B (u - w) (u - w) = 4 * B u w
  rw [hplus, hminus]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    ricciTensor (I := I) g b (u + w) (u + w) -
        ricciTensor (I := I) g b (u - w) (u - w) =
      4 * ricciTensor (I := I) g b u w := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I b) :=
    LinearMap.mk₂ ℝ (fun v w => ricciTensor (I := I) g b v w)
      (fun v₁ v₂ w => by simp)
      (fun c v w => by simp)
      (fun v w₁ w₂ => by simp)
      (fun c v w => by simp)
  have hsymm : B.IsSymm := ⟨fun v w => ricciTensor_symm (I := I) g b v w⟩
  have h₁ := LinearMap.BilinForm.IsSymm.polarization (B := B) u w hsymm
  have h₂ := LinearMap.BilinForm.IsSymm.polarization (B := B) u (-w) hsymm
  have h₂' : -B u w =
      (B (u - w) (u - w) - B u u - B w w) / 2 := by
    simpa only [sub_eq_add_neg, map_add, map_neg, neg_neg, add_apply,
      LinearMap.neg_apply] using h₂
  have hplus : B (u + w) (u + w) =
      2 * B u w + B u u + B w w := by
    nlinarith [h₁]
  have hminus : B (u - w) (u - w) =
      -2 * B u w + B u u + B w w := by
    nlinarith [h₂']
  change B (u + w) (u + w) - B (u - w) (u - w) = 4 * B u w
  rw [hplus, hminus]
  ring

theorem gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify :
      gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Operator.resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rw [h_identify]




end DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian

end

section VariationalIdentitySource
noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.Rhs
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Ricci

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLaplacianPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  Operator.resolvent (I := I) (M := M) g
    (gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h)

theorem gradInnerLaplacianPreimage_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h ∈
      Operator.laplacianDomain (I := I) (M := M) g := by
  unfold gradInnerLaplacianPreimage
  exact (Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mpr
    ⟨gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h, rfl⟩

theorem gradInnerCLM_mem_image_laplacianDomain_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h =
        LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h)) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  ⟨gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h,
    gradInnerLaplacianPreimage_mem_laplacianDomain
      (I := I) (M := M) g φ hu_h, hvar_id.symm⟩

theorem gradInnerLaplacianPreimage_eq_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h =
      Operator.resolvent (I := I) (M := M) g
        (gradInnerLaplacianRhs
          (I := I) (M := M) g φ hu_h) := rfl

theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify : gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)
    (gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification
      (I := I) (M := M) g φ v h_identify)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mem_image_laplacianDomain_iff_smoothMulH1Compl_mem_pow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) ↔
      smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
        Iterated.laplacianDomainPow (I := I) (M := M) g 2 := by
  rw [← smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ hu_h]

theorem smoothMulH1Compl_mem_pow_two_of_variational_identity
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h =
        LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (Operator.resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 := by
  have h_image := gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational
    (I := I) (M := M) g φ hu_h hvar_id
  exact (smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ hu_h).mpr h_image




end DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian

end
end VariationalIdentitySource
