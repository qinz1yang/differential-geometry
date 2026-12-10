module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletEigenBasis
public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Inclusion

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletH1EigenBasis.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem inner_dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) (v : H1ComplDirichlet g) :
    ⟪(dirichletLaplacianEigenvector g i : H1ComplDirichlet g), v⟫_ℝ =
      i.1.1⁻¹ * ⟪H1ComplDirichletToLp g v,
        dirichletLaplacianHilbertBasis g i⟫_ℝ := by
  change ⟪i.1.1⁻¹ • resolventDirichlet g
      (dirichletLaplacianHilbertBasis g i), v⟫_ℝ = _
  rw [real_inner_smul_left,
    resolventDirichlet_inner_eq_lpFunctional]

noncomputable def dirichletH1Eigenvector
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) : H1ComplDirichlet g :=
  Real.sqrt i.1.1 •
    (dirichletLaplacianEigenvector g i : H1ComplDirichlet g)

theorem dirichletH1Eigenvector_orthonormal
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M) :
    Orthonormal ℝ (dirichletH1Eigenvector g) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [dirichletH1Eigenvector, dirichletH1Eigenvector,
    real_inner_smul_left, real_inner_smul_right,
    inner_dirichletLaplacianEigenvector,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector]
  have horth := (orthonormal_iff_ite.mp
    (dirichletLaplacianHilbertBasis g).orthonormal) j i
  by_cases h : i = j
  · subst j
    rw [horth, ite_eq_left rfl]
    have hμ : 0 ≤ i.1.1 :=
      (resolvent_eigenvalue_pos g i.1.property).le
    calc
      Real.sqrt i.1.1 *
          (Real.sqrt i.1.1 * (i.1.1⁻¹ * 1)) =
        (Real.sqrt i.1.1) ^ 2 * i.1.1⁻¹ := by ring
      _ = i.1.1 * i.1.1⁻¹ := by rw [Real.sq_sqrt hμ]
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (resolvent_eigenvalue_pos g i.1.property))
  · rw [horth, ite_eq_right (Ne.symm h), mul_zero, mul_zero,
      ite_eq_right h]
    exact mul_zero _

theorem span_dirichletH1Eigenvector_orthogonal_eq_bot
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M) :
    ((Submodule.span ℝ (Set.range (dirichletH1Eigenvector g)) :
      Submodule ℝ (H1ComplDirichlet g)))ᗮ = ⊥ := by
  apply le_antisymm
  · intro v hv
    change v = 0
    apply H1ComplDirichletToLp_injective g
    rw [(H1ComplDirichletToLp g).map_zero]
    have hcoeff : ∀ i : DirichletLaplacianEigenIndex g,
        ⟪dirichletLaplacianHilbertBasis g i,
          H1ComplDirichletToLp g v⟫_ℝ = 0 := by
      intro i
      have hψ : ⟪dirichletH1Eigenvector g i, v⟫_ℝ = 0 :=
        ((Submodule.mem_orthogonal _ _).mp hv)
          _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [dirichletH1Eigenvector, real_inner_smul_left,
        inner_dirichletLaplacianEigenvector] at hψ
      have hsqrt : Real.sqrt i.1.1 ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr
          (resolvent_eigenvalue_pos g i.1.property))
      have hinv : i.1.1⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (resolvent_eigenvalue_pos g i.1.property))
      have hinner : ⟪H1ComplDirichletToLp g v,
          dirichletLaplacianHilbertBasis g i⟫_ℝ = 0 :=
        (mul_eq_zero.mp (mul_eq_zero.mp hψ |>.resolve_left hsqrt)).resolve_left hinv
      rw [real_inner_comm]
      exact hinner
    have hdense : Dense
        (↑(Submodule.span ℝ
          (Set.range (dirichletLaplacianHilbertBasis g))) : Set
            (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1EigenBasis.halfSpaceModel n) (M := M) g))) := by
      rw [dense_iff_closure_eq]
      change closure (↑(Submodule.span ℝ
          (Set.range (dirichletLaplacianHilbertBasis g))) : Set
            (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1EigenBasis.halfSpaceModel n) (M := M) g))) =
        (↑(⊤ : Submodule ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletH1EigenBasis.halfSpaceModel n) (M := M) g))) : Set _)
      simpa only [Submodule.topologicalClosure_coe] using
        congrArg SetLike.coe (dirichletLaplacianHilbertBasis g).dense_span
    apply hdense.eq_zero_of_inner_right ℝ
    intro x hx
    refine Submodule.span_induction
      (p := fun y _ => ⟪y, H1ComplDirichletToLp g v⟫_ℝ = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, rfl⟩
      exact hcoeff i
    · change ⟪(0 : Lp ℝ 2
          (riemannianVolumeMeasure (I := DirichletH1EigenBasis.halfSpaceModel n) (M := M) g)),
        H1ComplDirichletToLp g v⟫_ℝ = 0
      exact inner_zero_left _
    · intro y z _ _ hy hz
      rw [inner_add_left, hy, hz, add_zero]
    · intro a y _ hy
      rw [real_inner_smul_left, hy, mul_zero]
  · exact bot_le

noncomputable def dirichletH1HilbertBasis
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M) :
    HilbertBasis (DirichletLaplacianEigenIndex g) ℝ (H1ComplDirichlet g) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (dirichletH1Eigenvector_orthonormal g)
    (span_dirichletH1Eigenvector_orthogonal_eq_bot g)

@[simp] theorem dirichletH1HilbertBasis_apply
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletH1HilbertBasis g i = Real.sqrt i.1.1 •
      (dirichletLaplacianEigenvector g i : H1ComplDirichlet g) := by
  unfold dirichletH1HilbertBasis
  exact congr_fun
    (HilbertBasis.coe_mkOfOrthogonalEqBot
      (dirichletH1Eigenvector_orthonormal g)
      (span_dirichletH1Eigenvector_orthogonal_eq_bot g)) i

theorem resolventDirichlet_H1ComplDirichletToLp_dirichletH1HilbertBasis
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    resolventDirichlet g
        (H1ComplDirichletToLp g (dirichletH1HilbertBasis g i)) =
      i.1.1 • dirichletH1HilbertBasis g i := by
  rw [dirichletH1HilbertBasis_apply,
    (H1ComplDirichletToLp g).map_smul,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector,
    (resolventDirichlet g).map_smul]
  change Real.sqrt i.1.1 • resolventDirichlet g
      (dirichletLaplacianHilbertBasis g i) =
    i.1.1 • (Real.sqrt i.1.1 •
      (i.1.1⁻¹ • resolventDirichlet g
        (dirichletLaplacianHilbertBasis g i)))
  simp only [smul_smul]
  congr 1
  rw [mul_left_comm, mul_inv_cancel₀ (ne_of_gt (resolvent_eigenvalue_pos g i.1.property)),
    mul_one]

end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary




variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n


private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem dirichletL2Coeff_oneSubLaplacian
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (u : SmoothScalarDirichlet g)
    (i : DirichletLaplacianEigenIndex g) :
    Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u.oneSubLaplacian) i =
      (1 + dirichletLaplacianEigenvalue i) *
        Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i := by
  change Sobolev.dirichletL2Coeff (smoothToLpInterior g u.oneSubLaplacian) i = _
  rw [u.smoothToLpInterior_oneSubLaplacian]
  unfold Sobolev.dirichletL2Coeff
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  calc
    ⟪dirichletLaplacianHilbertBasis g i, u.oneSubLapClassicalLp⟫_ℝ =
        ⟪H1ComplDirichletToLp g
            (dirichletLaplacianEigenvector g i : H1ComplDirichlet g),
          u.oneSubLapClassicalLp⟫_ℝ := by
            rw [H1ComplDirichletToLp_dirichletLaplacianEigenvector]
    _ = ⟪resolventDirichlet g u.oneSubLapClassicalLp,
          (dirichletLaplacianEigenvector g i : H1ComplDirichlet g)⟫_ℝ := by
            rw [resolventDirichlet_inner_eq_lpFunctional]
    _ = ⟪(dirichletLaplacianEigenvector g i : H1ComplDirichlet g),
          resolventDirichlet g u.oneSubLapClassicalLp⟫_ℝ := real_inner_comm _ _
    _ = ⟪(dirichletLaplacianEigenvector g i : H1ComplDirichlet g),
          smoothToH1ComplDirichlet g u⟫_ℝ := by
            rw [smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap]
    _ = i.1.1⁻¹ *
          ⟪H1ComplDirichletToLp g (smoothToH1ComplDirichlet g u),
            dirichletLaplacianHilbertBasis g i⟫_ℝ :=
          inner_dirichletLaplacianEigenvector g i
            (smoothToH1ComplDirichlet g u)
    _ = i.1.1⁻¹ *
          ⟪smoothToLpDirichlet g u,
            dirichletLaplacianHilbertBasis g i⟫_ℝ := by
          rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    _ = (1 + dirichletLaplacianEigenvalue i) *
          ⟪dirichletLaplacianHilbertBasis g i,
            smoothToLpDirichlet g u⟫_ℝ := by
          rw [one_add_dirichletLaplacianEigenvalue_eq_inv]
          congr 1
          exact real_inner_comm _ _

private def smoothScalarDirichletOneSubLaplacianIterate
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (m : ℕ) (u : SmoothScalarDirichlet g) : SmoothScalarDirichlet g :=
  (InteriorSmoothScalar.oneSubLaplacian (g := g))^[m] u

private theorem dirichletL2Coeff_oneSubLaplacianIterate
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (m : ℕ) (u : SmoothScalarDirichlet g)
    (i : DirichletLaplacianEigenIndex g) :
    Sobolev.dirichletL2Coeff
        (smoothToLpDirichlet g
          (smoothScalarDirichletOneSubLaplacianIterate m u)) i =
      (1 + dirichletLaplacianEigenvalue i) ^ m *
        Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i := by
  induction m with
  | zero => simp [smoothScalarDirichletOneSubLaplacianIterate]
  | succ m ih =>
      rw [smoothScalarDirichletOneSubLaplacianIterate,
        Function.iterate_succ_apply']
      rw [dirichletL2Coeff_oneSubLaplacian]
      change (1 + dirichletLaplacianEigenvalue i) *
          Sobolev.dirichletL2Coeff
            (smoothToLpDirichlet g
              (smoothScalarDirichletOneSubLaplacianIterate m u)) i = _
      rw [ih, pow_succ]
      ring

private theorem smoothScalarDirichlet_even_weighted_summable
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (m : ℕ) (u : SmoothScalarDirichlet g) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      Sobolev.dirichletSobolevWeight i ((2 * m : ℕ) : ℝ) *
        (Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i) ^ 2) := by
  let v : Sobolev.DirichletHs g 0 :=
    (Sobolev.dirichletHsZeroEquivL2 g).symm
      (smoothToLpDirichlet g
        (smoothScalarDirichletOneSubLaplacianIterate m u))
  have hv := v.weighted_summable
  rw [show (fun i : DirichletLaplacianEigenIndex g =>
      Sobolev.dirichletSobolevWeight i ((2 * m : ℕ) : ℝ) *
        (Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i) ^ 2) =
      (fun i => Sobolev.dirichletSobolevWeight i 0 * (v.coeff i) ^ 2) by
    funext i
    rw [Sobolev.DirichletHs.dirichletHsZeroEquivL2_symm_coeff,
      dirichletL2Coeff_oneSubLaplacianIterate,
      Sobolev.dirichletSobolevWeight_zero, one_mul]
    unfold Sobolev.dirichletSobolevWeight
    rw [Real.rpow_natCast, mul_pow, ← pow_mul]
    congr 2
    omega]
  exact hv

theorem smoothScalarDirichlet_weighted_summable
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (σ : ℝ) (u : SmoothScalarDirichlet g) :
    Summable (fun i : DirichletLaplacianEigenIndex g =>
      Sobolev.dirichletSobolevWeight i σ *
        (Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i) ^ 2) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (σ / 2)
  have hσm : σ ≤ ((2 * m : ℕ) : ℝ) := by
    push_cast
    linarith
  let T : Sobolev.DirichletHs g ((2 * m : ℕ) : ℝ) :=
    ⟨fun i => Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i,
      smoothScalarDirichlet_even_weighted_summable m u⟩
  exact Sobolev.DirichletHs.weighted_summable_of_le hσm T

def smoothToDirichletHs
    (g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M) (σ : ℝ)
    (u : SmoothScalarDirichlet g) : Sobolev.DirichletHs g σ where
  coeff i := Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i
  weighted_summable := smoothScalarDirichlet_weighted_summable σ u

@[simp] theorem smoothToDirichletHs_coeff
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (σ : ℝ) (u : SmoothScalarDirichlet g)
    (i : DirichletLaplacianEigenIndex g) :
    (smoothToDirichletHs g σ u).coeff i =
      Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i := rfl

theorem dirichletHsInclusion_smoothToDirichletHs
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    {τ σ : ℝ} (hτσ : τ ≤ σ) (u : SmoothScalarDirichlet g) :
    Sobolev.dirichletHsInclusion (g := g) hτσ (smoothToDirichletHs g σ u) =
      smoothToDirichletHs g τ u := by
  ext i
  simp only [Sobolev.DirichletHs.dirichletHsInclusion_coeff,
    smoothToDirichletHs_coeff]

theorem dirichletHsZeroEquivL2_smoothToDirichletHs
    {g : SmoothRiemannianMetric (DirichletH1EigenBasis.SmoothEmbedding.halfSpaceModel n) M}
    (u : SmoothScalarDirichlet g) :
    Sobolev.dirichletHsZeroEquivL2 g (smoothToDirichletHs g 0 u) =
      smoothToLpDirichlet g u := by
  apply (dirichletLaplacianHilbertBasis g).repr.injective
  ext i
  change Sobolev.dirichletL2Coeff
      (Sobolev.dirichletHsZeroEquivL2 g (smoothToDirichletHs g 0 u)) i =
    Sobolev.dirichletL2Coeff (smoothToLpDirichlet g u) i
  rw [Sobolev.DirichletHs.dirichletHsZeroEquivL2_dirichletL2Coeff,
    smoothToDirichletHs_coeff]




end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end
