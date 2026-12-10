module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletFormCompletion
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSmoothMul
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeakDerivative
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.CovariantTrace
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary

open DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev DirichletWeakFormIntegration.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private theorem dirichletDrift_eq_neg_integral_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (u v : SmoothScalarDirichlet q) :
    dirichletDrift h X u v =
      -∫ x, u.toFun x * (tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x +
        divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
          v.toFun x) ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) := by
  let uh : SmoothScalarDirichlet h := ⟨u.toFun, u.smooth, u.interior_support⟩
  let vh : SmoothScalarDirichlet h := ⟨v.toFun, v.smooth, v.interior_support⟩
  have hi := integral_dirichletDirectionalDerivativeCLM_mul_smooth h X
    (smoothToH1ComplDirichlet h uh) vh
  rw [dirichletDirectionalDerivativeCLM_smoothToH1ComplDirichlet,
    H1ComplDirichletToLp_smoothToH1ComplDirichlet] at hi
  have hleft : (∫ x, dirichletDirectionalDerivativeSmooth h X uh x * vh.toFun x
      ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h)) = dirichletDrift h X u v := by
    apply integral_congr_ae
    filter_upwards [dirichletDirectionalDerivativeSmooth_coeFn h X uh] with x hx
    rw [hx]
    rfl
  have hright : (∫ x, smoothToLpDirichlet h uh x *
      (tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X vh.toFun x +
        divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
          vh.toFun x) ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h)) =
      ∫ x, u.toFun x * (tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x +
        divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
          v.toFun x) ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) := by
    apply integral_congr_ae
    have hu : (smoothToLpDirichlet h uh : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h] uh.toFun :=
      MemLp.coeFn_toLp uh.memLp_two
    filter_upwards [hu] with x hx
    rw [hx]
  rwa [hleft, hright] at hi

omit [T2Space M] [CompactSpace M] in
private def dirichletAdjointTest
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a : ℝ) (v : SmoothScalarDirichlet q) : M → ℝ :=
  fun x => ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
    tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x -
    divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
      v.toFun x - a * v.toFun x

omit [CompactSpace M] in
private theorem dirichletAdjointTest_continuous
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a : ℝ) (v : SmoothScalarDirichlet q) :
    Continuous (dirichletAdjointTest h X a v) :=
  (((Δ_g_with_boundary_continuous (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support).sub
    (tangentSectionAction_continuous_of_interior_support X v.smooth v.interior_support)).sub
      ((leviCivita_divergence_contMDiff h X).continuous.mul v.smooth.continuous)).sub
        (v.smooth.continuous.const_mul a)

theorem dirichletWeakForm_eq_integral_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a : ℝ) (u v : SmoothScalarDirichlet q) :
    dirichletWeakForm h X a u v =
      ∫ x, u.toFun x *
        (ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
          tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x -
          divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
            v.toFun x - a * v.toFun x)
        ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) := by
  have hgreen := Integration.DivergenceTheorem.WithBoundary.GradientLaplacian.integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary
    (I := DirichletWeakFormIntegration.halfSpaceModel n) h u.smooth v.smooth u.interior_support v.interior_support
      (HasCompactSupport.of_compactSpace _)
  have hΔ : Integrable (fun x => u.toFun x *
      ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x)
      (riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure h
      (u.smooth.continuous.mul
        (Δ_g_with_boundary_continuous (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support))
      (HasCompactSupport.of_compactSpace _)
  have hX : Integrable (fun x => u.toFun x *
      (tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x +
        divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
          v.toFun x)) (riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure h
      (u.smooth.continuous.mul
        ((tangentSectionAction_continuous_of_interior_support X v.smooth v.interior_support).add
          ((leviCivita_divergence_contMDiff h X).continuous.mul v.smooth.continuous)))
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (fun x => u.toFun x *
      (ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
        tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x -
        divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
          v.toFun x - a * v.toFun x)) =
      fun x => (u.toFun x * ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
        u.toFun x * (tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x +
          divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
            v.toFun x)) - a * (u.toFun x * v.toFun x) := by
    funext x
    ring
  have hm : Integrable (fun x => u.toFun x * v.toFun x)
      (riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure h
      (u.smooth.continuous.mul v.smooth.continuous) (HasCompactSupport.of_compactSpace _)
  have hsub := integral_sub (hΔ.sub hX) (hm.const_mul a)
  simp only [Pi.sub_apply] at hsub
  rw [hsplit, hsub, integral_sub hΔ hX, integral_const_mul, dirichletWeakForm, dirichletEnergy,
    hgreen, dirichletDrift_eq_neg_integral_adjoint, dirichletMass]
  ring

private theorem dirichletAdjointTest_memLp
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a : ℝ) (v : SmoothScalarDirichlet q) :
    MemLp (dirichletAdjointTest h X a v) 2
      (riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q) := by
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q
  exact (dirichletAdjointTest_continuous h X a v).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem dirichletWeakFormCompl_apply_eq_integral_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a B : ℝ) (hX : ∀ x : M, h.inner x (X x) (X x) ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletWeakFormCompl h X a B hX hCg hequiv Cv hCv0 hCvtop hvol
        u (smoothToH1ComplDirichlet q v) =
      ∫ x, H1ComplDirichletToLp q u x *
        (ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
          tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x -
          divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
            v.toFun x - a * v.toFun x)
        ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) := by
  let F := (dirichletAdjointTest_memLp h X a v).toLp (dirichletAdjointTest h X a v)
  have hac : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≪
      riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q :=
    Measure.absolutelyContinuous_of_le_smul hvol
  have hF : (F : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h] dirichletAdjointTest h X a v :=
    hac.ae_eq (MemLp.coeFn_toLp (dirichletAdjointTest_memLp h X a v))
  have heq : ∀ w : H1ComplDirichlet q,
      dirichletWeakFormCompl h X a B hX hCg hequiv Cv hCv0 hCvtop hvol
          w (smoothToH1ComplDirichlet q v) =
        dirichletMassLp h Cv hCvtop hvol (H1ComplDirichletToLp q w) F := by
    intro w
    refine UniformSpace.Completion.induction_on (α := SmoothScalarDirichlet q) w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w
    change dirichletWeakFormCompl h X a B hX hCg hequiv Cv hCv0 hCvtop hvol
        (smoothToH1ComplDirichlet q w) (smoothToH1ComplDirichlet q v) =
      dirichletMassLp h Cv hCvtop hvol
        (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q w)) F
    rw [dirichletWeakFormCompl_apply_smooth, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      dirichletMassLp_apply_eq_integral, dirichletWeakForm_eq_integral_adjoint]
    have hw : (smoothToLpDirichlet q w : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q] w.toFun :=
      MemLp.coeFn_toLp w.memLp_two
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hw, hF] with x hwx hFx
    rw [hwx, hFx]
    rfl
  rw [heq u, dirichletMassLp_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  rw [hx]
  rfl

theorem dirichletWeakFormCompl_apply_eq_integral_volumeDensity_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (X : Cₛ^∞⟮DirichletWeakFormIntegration.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) : M → Type _)⟯)
    (a B : ℝ) (hX : ∀ x : M, h.inner x (X x) (X x) ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletWeakFormCompl h X a B hX hCg hequiv Cv hCv0 hCvtop hvol
        u (smoothToH1ComplDirichlet q v) =
      ∫ x, Integration.Measure.riemannianVolumeDensity q h x * H1ComplDirichletToLp q u x *
        (ΔGWithBoundary (I := DirichletWeakFormIntegration.halfSpaceModel n) h v.smooth v.interior_support x -
          tangentSectionAction (I := DirichletWeakFormIntegration.halfSpaceModel n) X v.toFun x -
          divergence (I := DirichletWeakFormIntegration.halfSpaceModel n) (leviCivitaConnection (I := DirichletWeakFormIntegration.halfSpaceModel n) h) X x *
            v.toFun x - a * v.toFun x)
        ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q) := by
  rw [dirichletWeakFormCompl_apply_eq_integral_adjoint,
    Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q h]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_assoc _ _ _ |>.symm

theorem dirichletMassCompl_apply_eq_integral
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (u v : H1ComplDirichlet q) :
    dirichletMassCompl h hCg hequiv Cv hCv0 hCvtop hvol u v =
      ∫ x, H1ComplDirichletToLp q u x * H1ComplDirichletToLp q v x
        ∂(riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h) := by
  have heq : dirichletMassCompl h hCg hequiv Cv hCv0 hCvtop hvol u v =
      dirichletMassLp h Cv hCvtop hvol
        (H1ComplDirichletToLp q u) (H1ComplDirichletToLp q v) := by
    refine UniformSpace.Completion.induction_on₂ (α := SmoothScalarDirichlet q)
      (β := SmoothScalarDirichlet q) u v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u v
    change dirichletMassCompl h hCg hequiv Cv hCv0 hCvtop hvol
        (smoothToH1ComplDirichlet q u) (smoothToH1ComplDirichlet q v) =
      dirichletMassLp h Cv hCvtop hvol
        (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q u))
        (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v))
    rw [dirichletMassCompl_apply_smooth, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet, dirichletMassLp_apply_smooth]
  rw [heq, dirichletMassLp_apply_eq_integral]

theorem dirichletMassLp_smoothMul_volumeDensity_swap
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    (Cv : ℝ≥0∞) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := (DirichletWeakFormIntegration.halfSpaceModel n)) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := (DirichletWeakFormIntegration.halfSpaceModel n)) (M := M) q)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure (I := (DirichletWeakFormIntegration.halfSpaceModel n)) (M := M) q)) :
    dirichletMassLp h Cv hCvtop hvol u
      (smoothMulLp q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v) = inner ℝ u v := by
  rw [dirichletMassLp_apply_eq_integral,
    Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q h, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothMulLp_apply_coeFn q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v]
    with x hx
  rw [hx]
  change Integration.Measure.riemannianVolumeDensity q h x *
    (u x * (Integration.Measure.riemannianVolumeDensity h q x * v x)) = _
  simp only [Real.inner_apply]
  calc
    _ = (Integration.Measure.riemannianVolumeDensity q h x * Integration.Measure.riemannianVolumeDensity h q x) *
      (v x * u x) := by ring
    _ = _ := by rw [Integration.Measure.riemannianVolumeDensity_mul_swap, one_mul]; ring

theorem dirichletMassCompl_smoothMul_volumeDensity_swap
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (u v : H1ComplDirichlet q) :
    dirichletMassCompl h hCg hequiv Cv hCv0 hCvtop hvol u
      (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v) =
        inner ℝ (H1ComplDirichletToLp q u) (H1ComplDirichletToLp q v) := by
  rw [dirichletMassCompl_apply_eq_integral,
    H1ComplDirichletToLp_smoothMulH1ComplDirichlet]
  have hp := dirichletMassLp_smoothMul_volumeDensity_swap h Cv hCvtop hvol
    (H1ComplDirichletToLp q u) (H1ComplDirichletToLp q v)
  rw [dirichletMassLp_apply_eq_integral] at hp
  exact hp

theorem dirichletWeakFormCompl_volumeDensity_eq_integral_laplacian_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletWeakFormCompl h 0 0 0 (by intro x; simp) hCg hequiv Cv hCv0 hCvtop hvol
      u (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap h q)
        (smoothToH1ComplDirichlet q v)) =
      ∫ x, H1ComplDirichletToLp q u x *
        (Integration.Measure.riemannianVolumeDensity q h x * DifferentialGeometry.Geometry.Operator.laplacian (leviCivitaConnection h) h
          (fun y => v.toFun y / Integration.Measure.riemannianVolumeDensity q h y) x)
        ∂riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q := by
  rw [smoothMulH1ComplDirichlet_smoothToH1ComplDirichlet,
    dirichletWeakFormCompl_apply_eq_integral_volumeDensity_adjoint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    have hv : (smoothScalarDirichletMul q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v).toFun =
        fun y => v.toFun y / Integration.Measure.riemannianVolumeDensity q h y := by
      funext y
      rw [smoothScalarDirichletMul_toFun]
      change Integration.Measure.riemannianVolumeDensity h q y * v.toFun y = _
      apply (eq_div_iff (ne_of_gt (Integration.Measure.riemannianVolumeDensity_pos q h y))).mpr
      calc
        _ = (Integration.Measure.riemannianVolumeDensity q h y * Integration.Measure.riemannianVolumeDensity h q y) * v.toFun y := by ring
        _ = _ := by rw [Integration.Measure.riemannianVolumeDensity_mul_swap, one_mul]
    rw [Integration.DivergenceTheorem.Global.tangentSectionAction_zero_of_X_zero (hx := by rfl)]
    simp only [ContMDiffSection.coe_zero]
    rw [divergence_zero]
    simp only [zero_mul, sub_zero]
    rw [Δ_g_with_boundary_def, divergence_g_with_boundary_eq_divergence_metricCov]
    change _ * _ * DifferentialGeometry.Geometry.Operator.laplacian (leviCivitaConnection h) h
      (smoothScalarDirichletMul q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v).toFun x = _
    rw [hv]
    ring

theorem eq_dirichletWeakFormCompl_of_heat_adjoint
    {q : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M}
    (h : SmoothRiemannianMetric (DirichletWeakFormIntegration.halfSpaceModel n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (DirichletWeakFormIntegration.halfSpaceModel n) x,
      Cg⁻¹ * q.inner x w w ≤ h.inner x w w ∧
        h.inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q)
    (a : C^∞⟮DirichletWeakFormIntegration.halfSpaceModel n, M; ℝ⟯)
    (u : H1ComplDirichlet q) (ℓ F : H1ComplDirichlet q →L[ℝ] ℝ)
    (heq : ∀ v : SmoothScalarDirichlet q,
      ℓ (smoothToH1ComplDirichlet q v) =
        (∫ x, H1ComplDirichletToLp q u x *
          (Integration.Measure.riemannianVolumeDensity q h x * DifferentialGeometry.Geometry.Operator.laplacian (leviCivitaConnection h) h
            (fun y => v.toFun y / Integration.Measure.riemannianVolumeDensity q h y) x - a x * v.toFun x)
          ∂riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q) +
        F (smoothToH1ComplDirichlet q v))
    (v : H1ComplDirichlet q) :
    ℓ v = dirichletWeakFormCompl h 0 0 0 (by intro x; simp) hCg hequiv
      Cv hCv0 hCvtop hvol u
        (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap h q) v) -
      inner ℝ (smoothMulLp q a (H1ComplDirichletToLp q u)) (H1ComplDirichletToLp q v) +
      F v := by
  refine UniformSpace.Completion.induction_on (α := SmoothScalarDirichlet q) v
    (isClosed_eq ℓ.continuous
      ((((dirichletWeakFormCompl h 0 0 0 (by intro x; simp) hCg hequiv
        Cv hCv0 hCvtop hvol u).continuous.comp
          (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap h q)).continuous).sub
            (continuous_const.inner (H1ComplDirichletToLp q).continuous)).add F.continuous)) ?_
  intro v
  change ℓ (smoothToH1ComplDirichlet q v) =
    dirichletWeakFormCompl h 0 0 0 (by intro x; simp) hCg hequiv Cv hCv0 hCvtop hvol u
      (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap h q)
        (smoothToH1ComplDirichlet q v)) -
    inner ℝ (smoothMulLp q a (H1ComplDirichletToLp q u))
      (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)) +
    F (smoothToH1ComplDirichlet q v)
  rw [heq, dirichletWeakFormCompl_volumeDensity_eq_integral_laplacian_adjoint]
  have hpot : inner ℝ (smoothMulLp q a (H1ComplDirichletToLp q u))
      (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q v)) =
      ∫ x, H1ComplDirichletToLp q u x * (a x * v.toFun x)
        ∂riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q := by
    rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothMulLp_apply_coeFn q a (H1ComplDirichletToLp q u),
      MemLp.coeFn_toLp v.memLp_two] with x hax hvx
    change (smoothToLpDirichlet q v : M → ℝ) x = v.toFun x at hvx
    rw [hax, hvx]
    simp only [Real.inner_apply]
    ring
  rw [hpot]
  congr 1
  let μ := riemannianVolumeMeasure (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := DirichletWeakFormIntegration.halfSpaceModel n) (M := M) q
  have hi (w : M → ℝ) (hw : Continuous w) :
      Integrable (fun x => H1ComplDirichletToLp q u x * w x) μ :=
    (Lp.memLp _).integrable_mul
      (hw.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _))
  have hvdiv : ContMDiff (DirichletWeakFormIntegration.halfSpaceModel n) 𝓘(ℝ) ∞
      (fun y => v.toFun y / Integration.Measure.riemannianVolumeDensity q h y) :=
    v.smooth.div₀ (Integration.Measure.riemannianVolumeDensity_contMDiff q h)
      (fun y => ne_of_gt (Integration.Measure.riemannianVolumeDensity_pos q h y))
  have hΔ : Integrable (fun x => H1ComplDirichletToLp q u x *
      (Integration.Measure.riemannianVolumeDensity q h x * DifferentialGeometry.Geometry.Operator.laplacian (leviCivitaConnection h) h
        (fun y => v.toFun y / Integration.Measure.riemannianVolumeDensity q h y) x)) μ :=
    hi _ ((Integration.Measure.riemannianVolumeDensity_contMDiff q h).continuous.mul
      (leviCivita_divergence_contMDiff h
        ⟨gradientFun h _, gradientFun_smooth h hvdiv⟩).continuous)
  have ha : Integrable (fun x => H1ComplDirichletToLp q u x * (a x * v.toFun x)) μ :=
    hi _ (a.contMDiff.continuous.mul v.smooth.continuous)
  rw [← integral_sub hΔ ha]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by dsimp only; ring

end DifferentialGeometry.Analysis.Elliptic.WithBoundary
