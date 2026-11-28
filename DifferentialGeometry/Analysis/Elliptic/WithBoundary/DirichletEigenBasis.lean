module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSpectrum
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDensity
public import DifferentialGeometry.Analysis.Spectral.CompactSelfAdjoint.Eigenbasis

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev DirichletEigenBasis.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma resolvent_eigenvalues_set_eq_iUnion
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :
    { μ : ℝ | Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ } =
      ⋃ k : ℕ, { μ : ℝ |
        Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ ∧
          (1 : ℝ) / (k + 1) ≤ |μ| } := by
  ext μ
  constructor
  · intro heig
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (abs_pos.mpr (ne_of_gt (resolvent_eigenvalue_pos g heig)))
    exact Set.mem_iUnion.mpr ⟨k, heig, hk.le⟩
  · intro hμ
    obtain ⟨_, heig, _⟩ := Set.mem_iUnion.mp hμ
    exact heig

theorem resolvent_eigenvalues_countable
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :
    Set.Countable { μ : ℝ |
      Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ } := by
  rw [resolvent_eigenvalues_set_eq_iUnion]
  apply Set.countable_iUnion
  intro k
  exact (resolvent_eigenvalues_finite_above g (by positivity :
    (0 : ℝ) < 1 / (k + 1))).countable

instance instCountableResolventEigenvalues
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :
    Countable (Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :=
  (resolvent_eigenvalues_countable g).to_subtype

noncomputable instance instEncodableResolventEigenvalues
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :
    Encodable (Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :=
  Encodable.ofCountable _

noncomputable instance instFiniteDimensionalResolventEigenspace
    {g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M}
    (μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :
    FiniteDimensional ℝ (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.1) :=
  resolventEigenspace_finiteDim g (ne_of_gt (resolvent_eigenvalue_pos g μ.property))

abbrev DirichletLaplacianEigenIndex
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :=
  Σ μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap,
    Fin (Module.finrank ℝ
      (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.1))

private noncomputable def resolventDirichletEigenspaceONB
    {g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M}
    (μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.1)))
      ℝ (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.1) :=
  stdOrthonormalBasis ℝ (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.1)

private noncomputable def resolventDirichletEigenbasisVec
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g) :=
  ((resolventDirichletEigenspaceONB i.1 i.2 :
    Module.End.eigenspace (resolventDirichletL2 g).toLinearMap i.1.1) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g))

private lemma resolventDirichletEigenbasisVec_mem
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    resolventDirichletEigenbasisVec g i ∈
      Module.End.eigenspace (resolventDirichletL2 g).toLinearMap i.1.1 := by
  unfold resolventDirichletEigenbasisVec
  exact (resolventDirichletEigenspaceONB i.1 i.2).property

noncomputable def dirichletLaplacianHilbertBasis
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M) :
    HilbertBasis (DirichletLaplacianEigenIndex g) ℝ
      (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g)) :=
  by
    change HilbertBasis
      (Σ μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap,
        Fin (Module.finrank ℝ
          (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.val)))
      ℝ (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g))
    exact ContinuousLinearMap.eigenvectorHilbertBasisSigma
      (resolventDirichletL2 g)
      (resolventDirichletL2_isCompactOperator g)
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
        (resolventDirichletL2_isSelfAdjoint g))
      (resolventDirichletL2_injective g)

private lemma dirichletLaplacianHilbertBasis_apply
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacianHilbertBasis g i =
      resolventDirichletEigenbasisVec g i := by
  dsimp only [dirichletLaplacianHilbertBasis]
  change ContinuousLinearMap.eigenvectorHilbertBasisSigma
      (resolventDirichletL2 g)
      (resolventDirichletL2_isCompactOperator g)
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
        (resolventDirichletL2_isSelfAdjoint g))
      (resolventDirichletL2_injective g)
      (⟨i.1, i.2⟩ : Σ μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap,
        Fin (Module.finrank ℝ
          (Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ.val))) =
      resolventDirichletEigenbasisVec g i
  rw [ContinuousLinearMap.eigenvectorHilbertBasisSigma_apply]
  rfl

theorem resolventDirichletL2_apply_dirichletLaplacianHilbertBasis
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    resolventDirichletL2 g (dirichletLaplacianHilbertBasis g i) =
      i.1.1 • dirichletLaplacianHilbertBasis g i := by
  rw [dirichletLaplacianHilbertBasis_apply]
  exact (mem_resolventEigenspace_iff g i.1.1
    (resolventDirichletEigenbasisVec g i)).mp
      (resolventDirichletEigenbasisVec_mem g i)

def dirichletLaplacianEigenvalue
    {g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M}
    (i : DirichletLaplacianEigenIndex g) : ℝ :=
  (1 - i.1.1) / i.1.1

theorem dirichletLaplacianEigenvalue_nonneg
    {g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M}
    (i : DirichletLaplacianEigenIndex g) :
    0 ≤ dirichletLaplacianEigenvalue i := by
  obtain ⟨u, hu, hune⟩ := Module.End.HasEigenvalue.exists_hasEigenvector i.1.property
  unfold dirichletLaplacianEigenvalue
  exact div_nonneg
    (sub_nonneg.mpr (resolvent_eigenvalue_le_one g hu hune))
    (resolvent_eigenvalue_pos g i.1.property).le

theorem one_add_dirichletLaplacianEigenvalue_eq_inv
    {g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M}
    (i : DirichletLaplacianEigenIndex g) :
    1 + dirichletLaplacianEigenvalue i = i.1.1⁻¹ := by
  unfold dirichletLaplacianEigenvalue
  field_simp [ne_of_gt (resolvent_eigenvalue_pos g i.1.property)]
  ring

lemma dirichletLaplacianEigenvector_mem
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i) ∈
      dirichletLaplacianDomain g := by
  rw [dirichletLaplacianDomain_mem_iff]
  refine ⟨i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i, ?_⟩
  rw [(resolventDirichlet g).map_smul]

noncomputable def dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacianDomain g :=
  ⟨i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i),
    dirichletLaplacianEigenvector_mem g i⟩

theorem H1ComplDirichletToLp_dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    H1ComplDirichletToLp g
        (dirichletLaplacianEigenvector g i : H1ComplDirichlet g) =
      dirichletLaplacianHilbertBasis g i := by
  change H1ComplDirichletToLp g
      (i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i)) =
    dirichletLaplacianHilbertBasis g i
  rw [(H1ComplDirichletToLp g).map_smul]
  rw [show H1ComplDirichletToLp g
      (resolventDirichlet g (dirichletLaplacianHilbertBasis g i)) =
      resolventDirichletL2 g (dirichletLaplacianHilbertBasis g i) from
        (resolventDirichletL2_apply g _).symm]
  rw [resolventDirichletL2_apply_dirichletLaplacianHilbertBasis,
    smul_smul, inv_mul_cancel₀ (ne_of_gt (resolvent_eigenvalue_pos g i.1.property)), one_smul]

theorem dirichletLaplacian_dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacian g (dirichletLaplacianEigenvector g i) =
      -(dirichletLaplacianEigenvalue i) •
        dirichletLaplacianHilbertBasis g i := by
  rw [dirichletLaplacian_apply,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector]
  have hpreimage : (dirichletResolventEquiv g).symm
      (dirichletLaplacianEigenvector g i) =
      i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i := by
    apply resolventDirichlet_injective g
    rw [resolventDirichlet_dirichletResolventEquiv_symm]
    change i.1.1⁻¹ • resolventDirichlet g
        (dirichletLaplacianHilbertBasis g i) =
      resolventDirichlet g
        (i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i)
    rw [(resolventDirichlet g).map_smul]
  rw [hpreimage]
  unfold dirichletLaplacianEigenvalue
  have halg : (1 : ℝ) - i.1.1⁻¹ = -((1 - i.1.1) / i.1.1) := by
    field_simp [(ne_of_gt (resolvent_eigenvalue_pos g i.1.property))]
    ring
  calc
    dirichletLaplacianHilbertBasis g i -
        i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i =
      ((1 : ℝ) - i.1.1⁻¹) • dirichletLaplacianHilbertBasis g i := by
        rw [sub_smul, one_smul]
    _ = -((1 - i.1.1) / i.1.1) •
        dirichletLaplacianHilbertBasis g i := by rw [halg]

theorem integral_dirichletLaplacianHilbertBasis_mul_laplacian
    (g : SmoothRiemannianMetric (DirichletEigenBasis.halfSpaceModel n) M)
    (i : DirichletLaplacianEigenIndex g) (φ : SmoothScalarDirichlet g) :
    (∫ x, dirichletLaplacianHilbertBasis g i x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := DirichletEigenBasis.halfSpaceModel n) g φ.smooth φ.interior_support x
      ∂(riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g)) =
      -dirichletLaplacianEigenvalue i *
        ∫ x, dirichletLaplacianHilbertBasis g i x * φ.toFun x
          ∂(riemannianVolumeMeasure (I := DirichletEigenBasis.halfSpaceModel n) (M := M) g) := by
  have h := integral_dirichletLaplacian_mul_smooth g
    (dirichletLaplacianEigenvector g i) φ
  rw [H1ComplDirichletToLp_dirichletLaplacianEigenvector,
    dirichletLaplacian_dirichletLaplacianEigenvector] at h
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (-dirichletLaplacianEigenvalue i)
    (dirichletLaplacianHilbertBasis g i)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
