module

public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Analysis.Calculus.RegularizedExp
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletCompactness
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletVariationalLaplacian

@[expose] public section

section

noncomputable section

open Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

def dirichletResolventBilin
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M) (τ : ℝ) :
    H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ :=
  τ • innerSL ℝ + (1 - τ) • (innerSL ℝ).bilinearComp
    (H1ComplDirichletToLp g) (H1ComplDirichletToLp g)

theorem dirichletResolventBilin_apply
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M) (τ : ℝ)
    (u v : H1ComplDirichlet g) :
    dirichletResolventBilin g τ u v =
      τ * ⟪u, v⟫_ℝ + (1 - τ) * ⟪H1ComplDirichletToLp g u, H1ComplDirichletToLp g v⟫_ℝ := by
  rfl

theorem dirichletResolventBilin_isCoercive
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {τ : ℝ} (hτ : 0 < τ) : IsCoercive (dirichletResolventBilin g τ) := by
  refine ⟨min τ 1, lt_min hτ zero_lt_one, ?_⟩
  intro u
  rw [dirichletResolventBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnorm := norm_H1ComplDirichletToLp_apply_le g u
  have hsq : ‖H1ComplDirichletToLp g u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  rcases le_total τ 1 with hle | hge
  · rw [min_eq_left hle]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg ‖H1ComplDirichletToLp g u‖)]
  · rw [min_eq_right hge]
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hsq)]

theorem norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {τ : ℝ} (hτ : 0 ≤ τ) (u : H1ComplDirichlet g) :
    ‖H1ComplDirichletToLp g u‖ ^ 2 ≤ dirichletResolventBilin g τ u u := by
  rw [dirichletResolventBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hsq : ‖H1ComplDirichletToLp g u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_H1ComplDirichletToLp_apply_le g u)
  nlinarith [mul_nonneg hτ (sub_nonneg.mpr hsq)]

def weightedResolventDirichlet
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g :=
  (dirichletResolventBilin_isCoercive g hτ).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (resolventDirichlet g)

theorem weightedResolventDirichlet_bilin_eq
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (v : H1ComplDirichlet g) :
    dirichletResolventBilin g τ (weightedResolventDirichlet g τ hτ f) v =
      ⟪H1ComplDirichletToLp g v, f⟫_ℝ := by
  rw [← (dirichletResolventBilin_isCoercive g hτ).continuousLinearEquivOfBilin_apply]
  change ⟪(dirichletResolventBilin_isCoercive g hτ).continuousLinearEquivOfBilin
    ((dirichletResolventBilin_isCoercive g hτ).continuousLinearEquivOfBilin.symm
      (resolventDirichlet g f)), v⟫_ℝ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact resolventDirichlet_inner_eq_lpFunctional g f v

theorem weightedResolventDirichlet_variational
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (v : H1ComplDirichlet g) :
    let u := weightedResolventDirichlet g τ hτ f
    ⟪H1ComplDirichletToLp g u, H1ComplDirichletToLp g v⟫_ℝ +
      τ * (⟪u, v⟫_ℝ - ⟪H1ComplDirichletToLp g u, H1ComplDirichletToLp g v⟫_ℝ) =
        ⟪H1ComplDirichletToLp g v, f⟫_ℝ := by
  dsimp only
  have h := weightedResolventDirichlet_bilin_eq g τ hτ f v
  rw [dirichletResolventBilin_apply] at h
  nlinarith only [h]

def weightedResolventDirichletL2
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
  (H1ComplDirichletToLp g).comp (weightedResolventDirichlet g τ hτ)

theorem norm_weightedResolventDirichletL2_apply_le
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    ‖weightedResolventDirichletL2 g τ hτ f‖ ≤ ‖f‖ := by
  let u := weightedResolventDirichlet g τ hτ f
  have henergy : ‖H1ComplDirichletToLp g u‖ * ‖H1ComplDirichletToLp g u‖ ≤
      ‖H1ComplDirichletToLp g u‖ * ‖f‖ := by
    calc
      _ = ‖H1ComplDirichletToLp g u‖ ^ 2 := (pow_two _).symm
      _ ≤ dirichletResolventBilin g τ u u :=
        norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin g hτ.le u
      _ = ⟪H1ComplDirichletToLp g u, f⟫_ℝ :=
        weightedResolventDirichlet_bilin_eq g τ hτ f u
      _ ≤ ‖H1ComplDirichletToLp g u‖ * ‖f‖ := real_inner_le_norm _ _
  change ‖H1ComplDirichletToLp g u‖ ≤ ‖f‖
  rcases eq_or_lt_of_le (norm_nonneg (H1ComplDirichletToLp g u)) with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left henergy hpos

theorem norm_weightedResolventDirichletL2_le_one
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ) :
    ‖weightedResolventDirichletL2 g τ hτ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_weightedResolventDirichletL2_apply_le g τ hτ f

theorem weightedResolventDirichletL2_lipschitzWith
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ) :
    LipschitzWith 1 (weightedResolventDirichletL2 g τ hτ) :=
  ContinuousLinearMap.lipschitzWith_of_opNorm_le (norm_weightedResolventDirichletL2_le_one g τ hτ)

theorem weightedResolventDirichlet_eq_resolventDirichlet
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    weightedResolventDirichlet g τ hτ f = resolventDirichlet g
      ((1 - τ⁻¹) • weightedResolventDirichletL2 g τ hτ f + τ⁻¹ • f) := by
  apply ext_inner_right ℝ
  intro v
  rw [resolventDirichlet_inner_eq_lpFunctional, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  have h := weightedResolventDirichlet_bilin_eq g τ hτ f v
  rw [dirichletResolventBilin_apply,
    real_inner_comm (H1ComplDirichletToLp g v)
      (H1ComplDirichletToLp g (weightedResolventDirichlet g τ hτ f))] at h
  change ⟪weightedResolventDirichlet g τ hτ f, v⟫_ℝ =
    (1 - τ⁻¹) * ⟪H1ComplDirichletToLp g v,
      H1ComplDirichletToLp g (weightedResolventDirichlet g τ hτ f)⟫_ℝ +
        τ⁻¹ * ⟪H1ComplDirichletToLp g v, f⟫_ℝ
  apply (mul_left_cancel₀ hτ.ne')
  field_simp
  nlinarith only [h]

theorem weightedResolventDirichlet_mem_dirichletLaplacianDomain
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    weightedResolventDirichlet g τ hτ f ∈ dirichletLaplacianDomain g := by
  apply (dirichletLaplacianDomain_mem_iff g).2
  exact ⟨_, weightedResolventDirichlet_eq_resolventDirichlet g τ hτ f⟩

theorem smul_dirichletLaplacian_weightedResolventDirichlet
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    τ • dirichletLaplacian g
      ⟨weightedResolventDirichlet g τ hτ f,
        weightedResolventDirichlet_mem_dirichletLaplacianDomain g τ hτ f⟩ =
      weightedResolventDirichletL2 g τ hτ f - f := by
  have hpre : (dirichletResolventEquiv g).symm
      ⟨weightedResolventDirichlet g τ hτ f,
        weightedResolventDirichlet_mem_dirichletLaplacianDomain g τ hτ f⟩ =
      (1 - τ⁻¹) • weightedResolventDirichletL2 g τ hτ f + τ⁻¹ • f := by
    apply resolventDirichlet_injective g
    exact (resolventDirichlet_dirichletResolventEquiv_symm g _).trans
      (weightedResolventDirichlet_eq_resolventDirichlet g τ hτ f)
  have halg (a b : Lp ℝ 2
      (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
      τ • (a - ((1 - τ⁻¹) • a + τ⁻¹ • b)) = a - b := by
    rw [sub_smul, one_smul, sub_add_eq_sub_sub, sub_sub_cancel, ← smul_sub,
      smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  exact (congrArg (fun z => τ • (weightedResolventDirichletL2 g τ hτ f - z)) hpre).trans
    (halg (weightedResolventDirichletL2 g τ hτ f) f)

theorem weightedResolventDirichlet_oneSub_smul_dirichletLaplacian
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ) (u : dirichletLaplacianDomain g) :
    weightedResolventDirichlet g τ hτ
      (H1ComplDirichletToLp g (u : H1ComplDirichlet g) - τ • dirichletLaplacian g u) =
        (u : H1ComplDirichlet g) := by
  apply (dirichletResolventBilin_isCoercive g hτ).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  simp only [IsCoercive.continuousLinearEquivOfBilin_apply]
  rw [weightedResolventDirichlet_bilin_eq, dirichletResolventBilin_apply,
    dirichletLaplacian_apply, inner_sub_right, real_inner_smul_right, inner_sub_right,
    real_inner_comm (H1ComplDirichletToLp g v) (H1ComplDirichletToLp g (u : H1ComplDirichlet g))]
  have h := resolventDirichlet_inner_eq_lpFunctional g ((dirichletResolventEquiv g).symm u) v
  rw [resolventDirichlet_dirichletResolventEquiv_symm] at h
  rw [h]
  ring

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

end

end

noncomputable section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal NNReal
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_dirichlet_semilinear_solution_of_lipschitz
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hFzero : F 0 = 0)
    (hL : L < 1)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    ∃ u : dirichletLaplacianDomain g,
      τ • dirichletLaplacian g u =
        H1ComplDirichletToLp g (u : H1ComplDirichlet g) +
          hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)) - f := by
  let N : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) →
      Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := hF.compLp hFzero
  let Ψ : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) →
      Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := fun u => weightedResolventDirichletL2 g τ hτ (f - N u)
  have hN : LipschitzWith L N := hF.lipschitzWith_compLp hFzero
  have hΨ : LipschitzWith L Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    calc
      dist (Ψ u) (Ψ v) ≤ 1 * dist (f - N u) (f - N v) := (weightedResolventDirichletL2_lipschitzWith g τ hτ).dist_le_mul _ _
      _ = dist (N u) (N v) := by rw [one_mul, dist_sub_left]
      _ ≤ L * dist u v := hN.dist_le_mul u v
  have hcon : ContractingWith L Ψ := ⟨hL, hΨ⟩
  let u₀ := ContractingWith.fixedPoint Ψ hcon
  have hfix : Ψ u₀ = u₀ := ContractingWith.fixedPoint_isFixedPt hcon
  let u : dirichletLaplacianDomain g :=
    ⟨weightedResolventDirichlet g τ hτ (f - N u₀),
      weightedResolventDirichlet_mem_dirichletLaplacianDomain g τ hτ (f - N u₀)⟩
  have hu : H1ComplDirichletToLp g (u : H1ComplDirichlet g) = u₀ := hfix
  refine ⟨u, ?_⟩
  change τ • dirichletLaplacian g
    ⟨weightedResolventDirichlet g τ hτ (f - N u₀), _⟩ = _
  rw [smul_dirichletLaplacian_weightedResolventDirichlet]
  change H1ComplDirichletToLp g (u : H1ComplDirichlet g) - (f - N u₀) = _
  rw [hu]
  dsimp [N]
  abel

private theorem resolventDirichletL2_fixedPoint_of_semilinear_solution
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hFzero : F 0 = 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (u : dirichletLaplacianDomain g)
    (hu : τ • dirichletLaplacian g u =
      H1ComplDirichletToLp g (u : H1ComplDirichlet g) +
        hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)) - f) :
    weightedResolventDirichletL2 g τ hτ
      (f - hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g))) =
      H1ComplDirichletToLp g (u : H1ComplDirichlet g) := by
  have heq : H1ComplDirichletToLp g (u : H1ComplDirichlet g) -
      τ • dirichletLaplacian g u =
      f - hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)) := by
    rw [hu]
    abel
  change H1ComplDirichletToLp g (weightedResolventDirichlet g τ hτ
      (f - hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)))) = _
  rw [← heq, weightedResolventDirichlet_oneSub_smul_dirichletLaplacian]

private theorem semilinear_resolvent_fixedPoints_eq
    {E : Type*} [NormedAddCommGroup E] {L : ℝ≥0} (hL : L < 1)
    {N R : E → E} (hN : LipschitzWith L N) (hR : LipschitzWith 1 R)
    {f U V : E} (hU : R (f - N U) = U) (hV : R (f - N V) = V) : U = V := by
  have hdist : dist U V ≤ L * dist U V := by
    calc
      dist U V = dist (R (f - N U)) (R (f - N V)) :=
        congrArg₂ dist hU.symm hV.symm
      _ ≤ 1 * dist (f - N U) (f - N V) := hR.dist_le_mul _ _
      _ = dist (N U) (N V) := by rw [one_mul, dist_sub_left]
      _ ≤ L * dist U V := hN.dist_le_mul U V
  apply dist_eq_zero.mp
  have hL' : (L : ℝ) < 1 := hL
  rcases lt_or_eq_of_le (dist_nonneg (x := U) (y := V)) with hpos | hzero
  · have hlt : (L : ℝ) * dist U V < dist U V := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hL' hpos
    exact False.elim ((not_lt_of_ge hdist) hlt)
  · exact hzero.symm

theorem dirichlet_semilinear_solution_unique_of_lipschitz
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hFzero : F 0 = 0)
    (hL : L < 1)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (u v : dirichletLaplacianDomain g)
    (hu : τ • dirichletLaplacian g u =
      H1ComplDirichletToLp g (u : H1ComplDirichlet g) +
        hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)) - f)
    (hv : τ • dirichletLaplacian g v =
      H1ComplDirichletToLp g (v : H1ComplDirichlet g) +
        hF.compLp hFzero (H1ComplDirichletToLp g (v : H1ComplDirichlet g)) - f) :
    u = v := by
  let U := H1ComplDirichletToLp g (u : H1ComplDirichlet g)
  let V := H1ComplDirichletToLp g (v : H1ComplDirichlet g)
  let N : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) →
      Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := hF.compLp hFzero
  have hfu := resolventDirichletL2_fixedPoint_of_semilinear_solution g τ hτ hF hFzero f u hu
  have hfv := resolventDirichletL2_fixedPoint_of_semilinear_solution g τ hτ hF hFzero f v hv
  have hUV : U = V := semilinear_resolvent_fixedPoints_eq hL
    (hF.lipschitzWith_compLp hFzero)
    (weightedResolventDirichletL2_lipschitzWith g τ hτ) hfu hfv
  have heq : U - τ • dirichletLaplacian g u =
      V - τ • dirichletLaplacian g v := by
    calc
      U - τ • dirichletLaplacian g u = U - (U + N U - f) :=
        congrArg (fun W => U - W) hu
      _ = V - (V + N V - f) :=
        congrArg (fun W => W - (W + N W - f)) hUV
      _ = V - τ • dirichletLaplacian g v :=
        congrArg (fun W => V - W) hv.symm
  apply Subtype.ext
  exact (weightedResolventDirichlet_oneSub_smul_dirichletLaplacian g τ hτ u).symm.trans
    ((congrArg (weightedResolventDirichlet g τ hτ) heq).trans
      (weightedResolventDirichlet_oneSub_smul_dirichletLaplacian g τ hτ v))

theorem exists_unique_dirichlet_semilinear_solution_of_lipschitz
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hFzero : F 0 = 0)
    (hL : L < 1)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    ∃! u : dirichletLaplacianDomain g,
      τ • dirichletLaplacian g u =
        H1ComplDirichletToLp g (u : H1ComplDirichlet g) +
          hF.compLp hFzero (H1ComplDirichletToLp g (u : H1ComplDirichlet g)) - f := by
  obtain ⟨u, hu⟩ := exists_dirichlet_semilinear_solution_of_lipschitz g τ hτ hF hFzero hL f
  exact ⟨u, hu, fun v hv => dirichlet_semilinear_solution_unique_of_lipschitz
    g τ hτ hF hFzero hL f v u hv hu⟩

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

end

noncomputable section

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open MeasureTheory Filter
open scoped _root_.Manifold ContDiff ENNReal NNReal
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_regularizedExp_dirichlet_solution
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (τ : ℝ) (hτ : 0 < τ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)) :
    ∃ u : dirichletLaplacianDomain g,
      (fun x => Real.regularizedExp (H1ComplDirichletToLp g (u : H1ComplDirichlet g) x) -
        1 - τ * dirichletLaplacian g u x) =ᵐ[riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g] f := by
  have hzero : (fun r : ℝ => Real.regularizedExp r - 1 - r) 0 = 0 := by simp
  obtain ⟨u, hu⟩ := exists_dirichlet_semilinear_solution_of_lipschitz g τ hτ
    Real.regularizedExp_sub_one_sub_lipschitzWith hzero (by norm_num) f
  refine ⟨u, ?_⟩
  let U := H1ComplDirichletToLp g (u : H1ComplDirichlet g)
  let N := Real.regularizedExp_sub_one_sub_lipschitzWith.compLp hzero U
  have hN := Real.regularizedExp_sub_one_sub_lipschitzWith.coeFn_compLp hzero U
  have hsum := Lp.coeFn_add U N
  have hsub := Lp.coeFn_sub (U + N) f
  filter_upwards [hN, hsum, hsub, Lp.coeFn_smul τ (dirichletLaplacian g u)] with x hxN hxsum hxsub hxsmul
  have heq := congrArg (fun a : Lp ℝ 2
    (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) => a x) hu
  change (τ • dirichletLaplacian g u) x = (U + N - f) x at heq
  rw [hxsmul] at heq
  rw [hxsub] at heq
  change τ * dirichletLaplacian g u x = (U + N) x - f x at heq
  rw [hxsum] at heq
  change τ * dirichletLaplacian g u x = U x + N x - f x at heq
  change N x = Real.regularizedExp (U x) - 1 - U x at hxN
  change Real.regularizedExp (U x) - 1 - τ * dirichletLaplacian g u x = f x
  rw [heq, hxN]
  ring

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

end
