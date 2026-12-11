module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.Intrinsic

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix BigOperators

namespace DifferentialGeometry.Analysis.Elliptic

namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace H1Intrinsic

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) : ℝ :=
  ∫ x : M,
    g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x)
      ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x)
    ∂(riemannianVolumeMeasure I M g)

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v =
      Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g v u := by
  unfold Regularity.H1Compl.H1Intrinsic.dirichletForm
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  exact g.symm x _ _

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_self_nonneg (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    0 ≤ Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u u := by
  unfold Regularity.H1Compl.H1Intrinsic.dirichletForm
  apply integral_nonneg
  intro x
  change (0 : ℝ) ≤
    g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x)
      ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x)
  rcases eq_or_ne ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x) 0 with h0 | h0
  · have h_zero : g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x) = 0 := by
      rw [h0]
      change g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0
      rw [map_zero]
    linarith [h_zero]
  · exact (g.pos x _ h0).le

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_zero_left (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g 0 u = 0 := by
  unfold Regularity.H1Compl.H1Intrinsic.dirichletForm
  have h0 : (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (0 : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
      Lp E 2 (riemannianVolumeMeasure I M g)) = 0 := by
    rw [(Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g).map_zero]
  have h_ae : (fun x : M =>
        g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g (0 : Regularity.H1Compl.H1Intrinsic g) : M → E) x)
          ((Regularity.H1Compl.H1Intrinsic.gradL2 g u : M → E) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun _ : M => (0 : ℝ)) := by
    have hzero_fn : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.gradL2 g (0 : Regularity.H1Compl.H1Intrinsic g) :
          Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      rw [h0]
      filter_upwards [Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))] with x hx
      exact hx
    filter_upwards [hzero_fn] with x hx
    rw [hx]
    let w : TangentSpace I x := (Regularity.H1Compl.H1Intrinsic.gradL2 g u : M → E) x
    let h : g.inner x (0 : TangentSpace I x) w = 0 := by
      rw [map_zero]
      rfl
    exact h
  rw [integral_congr_ae h_ae]
  simp

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_zero_right (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u 0 = 0 := by
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g u 0]
  exact Regularity.H1Compl.H1Intrinsic.dirichletForm_zero_left (I := I) (M := M) g u

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) : ℝ :=
  Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v +
    ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u : M → ℝ) x) *
      ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
    ∂(riemannianVolumeMeasure I M g)

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v =
      Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g v u := by
  unfold Regularity.H1Compl.H1Intrinsic.shiftedForm
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g u v]
  congr 1
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_self_nonneg (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    0 ≤ Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u u := by
  unfold Regularity.H1Compl.H1Intrinsic.shiftedForm
  refine add_nonneg (Regularity.H1Compl.H1Intrinsic.dirichletForm_self_nonneg (I := I) (M := M) g u) ?_
  apply integral_nonneg
  intro
  exact mul_self_nonneg _

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_zero_left (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g 0 u = 0 := by
  unfold Regularity.H1Compl.H1Intrinsic.shiftedForm
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_zero_left (I := I) (M := M) g u]
  rw [zero_add]
  have hzero : (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (0 : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
      Lp ℝ 2 (riemannianVolumeMeasure I M g)) = 0 := by
    rw [(Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g).map_zero]
  have h_ae : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp g (0 : Regularity.H1Compl.H1Intrinsic g) : M → ℝ) x) *
      ((Regularity.H1Compl.H1Intrinsic.toLp g u : M → ℝ) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun _ : M => (0 : ℝ)) := by
    have hzero_fn : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp g (0 : Regularity.H1Compl.H1Intrinsic g) :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : ℝ)) := by
      rw [hzero]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))] with x hx
      exact hx
    filter_upwards [hzero_fn] with x hx
    rw [hx, zero_mul]
  rw [integral_congr_ae h_ae]
  simp

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_zero_right (g : SmoothRiemannianMetric I M)
    (u : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u 0 = 0 := by
  rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g u 0]
  exact Regularity.H1Compl.H1Intrinsic.shiftedForm_zero_left (I := I) (M := M) g u

private lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_integrand_add_left
    (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    (fun x : M => g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (u₁ + u₂) : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₁ : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x) +
        g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₂ : M → E) x)
          ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x)) := by
  have hgrad_add : (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (u₁ + u₂) :
        Lp E 2 (riemannianVolumeMeasure I M g)) =
      Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₁ + Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₂ :=
    map_add (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g) u₁ u₂
  have hfn_add : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (u₁ + u₂) :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₁ :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x +
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₂ :
          Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x) := by
    rw [hgrad_add]
    filter_upwards [Lp.coeFn_add (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₁)
      (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u₂)] with x hx
    exact hx
  filter_upwards [hfn_add] with x hx
  show g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (u₁ + u₂) : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x) = _
  calc g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g (u₁ + u₂) : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)
      = g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x + (Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x)
          ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by rw [hx]
    _ = (g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x) + g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x))
          ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by
          congr 1
          exact map_add (g.inner x) _ _
    _ = g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) +
          g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by
          rfl

private lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_integrand_smul_left
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    (fun x : M => g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (c • u) : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c * g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x)) := by
  have hgrad_smul : (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (c • u) :
        Lp E 2 (riemannianVolumeMeasure I M g)) =
      c • Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u :=
    map_smul (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g) c u
  have hfn_smul : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (c • u) :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c • ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x) := by
    rw [hgrad_smul]
    filter_upwards [Lp.coeFn_smul c (Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g u)] with x hx
    exact hx
  filter_upwards [hfn_smul] with x hx
  show g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g (c • u) : M → E) x)
        ((Regularity.H1Compl.H1Intrinsic.gradL2 (I := I) (M := M) g v : M → E) x) = _
  calc g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g (c • u) : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)
      = g.inner x (c • (Regularity.H1Compl.H1Intrinsic.gradL2 g u : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by rw [hx]
    _ = (c • g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u : M → E) x)) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by
          congr 1
          exact map_smul (g.inner x) c _
    _ = c * g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) := by
          rfl

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_add_left (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g (u₁ + u₂) v =
      Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u₁ v +
        Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u₂ v := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  unfold Regularity.H1Compl.H1Intrinsic.dirichletForm
  rw [integral_congr_ae (Regularity.H1Compl.H1Intrinsic.dirichletForm_integrand_add_left
    (I := I) (M := M) g u₁ u₂ v)]
  rw [integral_add ?_ ?_]
  · have hL2_u₁ := (u₁.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.1
    have hL2_v := (v.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.1
    refine MeasureTheory.Integrable.mono' (g := fun x =>
      Real.sqrt (g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x)) *
        Real.sqrt (g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)))
      ?_ ?_ ?_
    · exact MemLp.integrable_mul hL2_u₁ hL2_v
    · have hpair_u₁ := (u₁.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.2
      exact hpair_u₁ _ (Lp.aestronglyMeasurable (Regularity.H1Compl.H1Intrinsic.gradL2 g v))
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hCS := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M)
        g x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₁ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)
      rwa [show ‖_‖ = |_| from Real.norm_eq_abs _]
  · have hL2_u₂ := (u₂.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.1
    have hL2_v := (v.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.1
    refine MeasureTheory.Integrable.mono' (g := fun x =>
      Real.sqrt (g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x)) *
        Real.sqrt (g.inner x ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)))
      ?_ ?_ ?_
    · exact MemLp.integrable_mul hL2_u₂ hL2_v
    · have hpair_u₂ := (u₂.2 : Regularity.H1Compl.IsH1Pair (I := I) (M := M) g _ _).2.2
      exact hpair_u₂ _ (Lp.aestronglyMeasurable (Regularity.H1Compl.H1Intrinsic.gradL2 g v))
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M)
        g x ((Regularity.H1Compl.H1Intrinsic.gradL2 g u₂ : M → E) x) ((Regularity.H1Compl.H1Intrinsic.gradL2 g v : M → E) x)
      rwa [show ‖_‖ = |_| from Real.norm_eq_abs _]

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g (c • u) v =
      c * Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v := by
  unfold Regularity.H1Compl.H1Intrinsic.dirichletForm
  rw [integral_congr_ae (Regularity.H1Compl.H1Intrinsic.dirichletForm_integrand_smul_left
    (I := I) (M := M) g c u v)]
  rw [integral_const_mul]

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_add_right (g : SmoothRiemannianMetric I M)
    (u v₁ v₂ : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u (v₁ + v₂) =
      Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v₁ +
        Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v₂ := by
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g u (v₁ + v₂),
    Regularity.H1Compl.H1Intrinsic.dirichletForm_add_left (I := I) (M := M) g v₁ v₂ u]
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g v₁ u,
    Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g v₂ u]

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_right (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u (c • v) =
      c * Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v := by
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g u (c • v),
    Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_left (I := I) (M := M) g c v u,
    Regularity.H1Compl.H1Intrinsic.dirichletForm_symm (I := I) (M := M) g v u]

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletFormBilin (g : SmoothRiemannianMetric I M) :
    Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g →ₗ[ℝ]
      Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v
      map_add' := fun v₁ v₂ => Regularity.H1Compl.H1Intrinsic.dirichletForm_add_right (I := I) (M := M) g u v₁ v₂
      map_smul' := fun c v => by
        change Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u (c • v) = _
        rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_right (I := I) (M := M) g c u v]
        rfl }
  map_add' u₁ u₂ := by
    ext v
    change Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g (u₁ + u₂) v = _
    rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_add_left (I := I) (M := M) g u₁ u₂ v]
    rfl
  map_smul' c u := by
    ext v
    change Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g (c • u) v = _
    rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_left (I := I) (M := M) g c u v]
    rfl

@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.dirichletFormBilin_apply (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.dirichletFormBilin (I := I) (M := M) g u v =
      Regularity.H1Compl.H1Intrinsic.dirichletForm (I := I) (M := M) g u v := rfl

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_add_left (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g (u₁ + u₂) v =
      Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u₁ v +
        Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u₂ v := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  unfold Regularity.H1Compl.H1Intrinsic.shiftedForm
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_add_left (I := I) (M := M) g u₁ u₂ v]
  have h_to_add : (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (u₁ + u₂) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁ + Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂ :=
    map_add (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g) u₁ u₂
  have h_fn_add : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (u₁ + u₂) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁ :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x +
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂ :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x) := by
    rw [h_to_add]
    filter_upwards [Lp.coeFn_add (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁)
      (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂)] with x hx
    exact hx
  have h_int_eq : ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (u₁ + u₂) : M → ℝ) x) *
      ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
      ∂(riemannianVolumeMeasure I M g) =
      ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) +
      ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) := by
    have h_ae : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (u₁ + u₂) : M → ℝ) x) *
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
          ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x) +
          ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
            ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)) := by
      filter_upwards [h_fn_add] with x hx
      rw [hx, add_mul]
    rw [integral_congr_ae h_ae]
    refine integral_add ?_ ?_
    · exact (MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _) :
        Integrable (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
            ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)) _)
    · exact (MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _) :
        Integrable (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
            ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)) _)
  rw [h_int_eq]
  ring

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g (c • u) v =
      c * Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v := by
  unfold Regularity.H1Compl.H1Intrinsic.shiftedForm
  rw [Regularity.H1Compl.H1Intrinsic.dirichletForm_smul_left (I := I) (M := M) g c u v]
  have h_to_smul : (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (c • u) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      c • Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u :=
    map_smul (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g) c u
  have h_fn_smul : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (c • u) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c * ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x) := by
    rw [h_to_smul]
    filter_upwards [Lp.coeFn_smul c (Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u)] with x hx
    simpa using hx
  have h_int_eq : ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (c • u) : M → ℝ) x) *
      ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
      ∂(riemannianVolumeMeasure I M g) =
      c * ∫ x : M, ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u : M → ℝ) x) *
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) := by
    have h_ae : (fun x : M => ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g (c • u) : M → ℝ) x) *
        ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c * (((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g u : M → ℝ) x) *
          ((Regularity.H1Compl.H1Intrinsic.toLp (I := I) (M := M) g v : M → ℝ) x))) := by
      filter_upwards [h_fn_smul] with x hx
      rw [hx]; ring
    rw [integral_congr_ae h_ae, integral_const_mul]
  rw [h_int_eq]; ring

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_add_right (g : SmoothRiemannianMetric I M)
    (u v₁ v₂ : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u (v₁ + v₂) =
      Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v₁ +
        Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v₂ := by
  rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g u (v₁ + v₂),
    Regularity.H1Compl.H1Intrinsic.shiftedForm_add_left (I := I) (M := M) g v₁ v₂ u]
  rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g v₁ u,
    Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g v₂ u]

theorem _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedForm_smul_right (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u (c • v) =
      c * Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v := by
  rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g u (c • v),
    Regularity.H1Compl.H1Intrinsic.shiftedForm_smul_left (I := I) (M := M) g c v u,
    Regularity.H1Compl.H1Intrinsic.shiftedForm_symm (I := I) (M := M) g v u]

def _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedFormBilin (g : SmoothRiemannianMetric I M) :
    Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g →ₗ[ℝ]
      Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v
      map_add' := fun v₁ v₂ => Regularity.H1Compl.H1Intrinsic.shiftedForm_add_right (I := I) (M := M) g u v₁ v₂
      map_smul' := fun c v => by
        change Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u (c • v) = _
        rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_smul_right (I := I) (M := M) g c u v]
        rfl }
  map_add' u₁ u₂ := by
    ext v
    change Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g (u₁ + u₂) v = _
    rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_add_left (I := I) (M := M) g u₁ u₂ v]
    rfl
  map_smul' c u := by
    ext v
    change Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g (c • u) v = _
    rw [Regularity.H1Compl.H1Intrinsic.shiftedForm_smul_left (I := I) (M := M) g c u v]
    rfl

@[simp] lemma _root_.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.H1Intrinsic.shiftedFormBilin_apply (g : SmoothRiemannianMetric I M)
    (u v : Regularity.H1Compl.H1Intrinsic (I := I) (M := M) g) :
    Regularity.H1Compl.H1Intrinsic.shiftedFormBilin (I := I) (M := M) g u v =
      Regularity.H1Compl.H1Intrinsic.shiftedForm (I := I) (M := M) g u v := rfl

end H1Intrinsic

end Operator

end DifferentialGeometry.Analysis.Elliptic

end
