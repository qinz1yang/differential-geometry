module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
public import DifferentialGeometry.Geometry.Operator.WithBoundary.Laplacian

@[expose] public section
section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary




variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

structure InteriorSmoothScalar (g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M) where
  toFun : M → ℝ
  smooth : ContMDiff (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) 𝓘(ℝ, ℝ) ∞ toFun
  interior_support : tsupport toFun ⊆ (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n).interior M

namespace InteriorSmoothScalar

variable {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}

@[ext] theorem ext {f h : InteriorSmoothScalar g} (hfh : f.toFun = h.toFun) : f = h := by
  cases f; cases h; congr

instance : Zero (InteriorSmoothScalar g) where
  zero :=
    { toFun := fun _ => 0
      smooth := contMDiff_const
      interior_support := by
        simp [tsupport] }

instance : Add (InteriorSmoothScalar g) where
  add f h :=
    { toFun := f.toFun + h.toFun
      smooth := f.smooth.add h.smooth
      interior_support := by
        refine (tsupport_add (f := f.toFun) (g := h.toFun)).trans ?_
        exact Set.union_subset f.interior_support h.interior_support }

instance : Neg (InteriorSmoothScalar g) where
  neg f :=
    { toFun := -f.toFun
      smooth := f.smooth.neg
      interior_support := by
        rw [tsupport_neg]
        exact f.interior_support }

instance : Sub (InteriorSmoothScalar g) where
  sub f h :=
    { toFun := f.toFun - h.toFun
      smooth := f.smooth.sub h.smooth
      interior_support := by
        have h_eq : f.toFun - h.toFun = f.toFun + (-h.toFun) := by
          funext x; ring_nf
        rw [h_eq]
        refine (tsupport_add (f := f.toFun) (g := -h.toFun)).trans ?_
        refine Set.union_subset f.interior_support ?_
        rw [tsupport_neg]
        exact h.interior_support }

instance : SMul ℝ (InteriorSmoothScalar g) where
  smul c f :=
    { toFun := c • f.toFun
      smooth := by
        have h : (c • f.toFun) = (fun x : M => c * f.toFun x) := by
          funext x; rfl
        rw [h]
        exact contMDiff_const.mul f.smooth
      interior_support := by
        have h_support : Function.support (c • f.toFun) ⊆ Function.support f.toFun := by
          intro x hx hx_zero
          apply hx
          change c * f.toFun x = 0
          rw [hx_zero, mul_zero]
        have h_tsupp : tsupport (c • f.toFun) ⊆ tsupport f.toFun :=
          closure_mono h_support
        exact h_tsupp.trans f.interior_support }

@[simp] lemma toFun_zero : (0 : InteriorSmoothScalar g).toFun = (fun _ : M => 0) := rfl

@[simp] lemma toFun_zero_apply (x : M) : (0 : InteriorSmoothScalar g).toFun x = 0 := rfl

@[simp] lemma toFun_add (f h : InteriorSmoothScalar g) :
    (f + h).toFun = f.toFun + h.toFun := rfl

@[simp] lemma toFun_add_apply (f h : InteriorSmoothScalar g) (x : M) :
    (f + h).toFun x = f.toFun x + h.toFun x := rfl

@[simp] lemma toFun_neg (f : InteriorSmoothScalar g) :
    (-f).toFun = -f.toFun := rfl

@[simp] lemma toFun_neg_apply (f : InteriorSmoothScalar g) (x : M) :
    (-f).toFun x = -f.toFun x := rfl

@[simp] lemma toFun_sub (f h : InteriorSmoothScalar g) :
    (f - h).toFun = f.toFun - h.toFun := rfl

@[simp] lemma toFun_sub_apply (f h : InteriorSmoothScalar g) (x : M) :
    (f - h).toFun x = f.toFun x - h.toFun x := rfl

@[simp] lemma toFun_smul (c : ℝ) (f : InteriorSmoothScalar g) :
    (c • f).toFun = c • f.toFun := rfl

@[simp] lemma toFun_smul_apply (c : ℝ) (f : InteriorSmoothScalar g) (x : M) :
    (c • f).toFun x = c * f.toFun x := rfl

lemma toFun_injective :
    Function.Injective (fun f : InteriorSmoothScalar g => f.toFun) := by
  intro f h hfh
  exact ext hfh

instance : SMul ℕ (InteriorSmoothScalar g) := ⟨nsmulRec⟩
instance : SMul ℤ (InteriorSmoothScalar g) := ⟨zsmulRec⟩

@[simp] lemma toFun_nsmul (f : InteriorSmoothScalar g) (k : ℕ) :
    (k • f).toFun = k • f.toFun := by
  induction k with
  | zero =>
    change (nsmulRec 0 f).toFun = (0 : ℕ) • f.toFun
    change (0 : InteriorSmoothScalar g).toFun = (0 : ℕ) • f.toFun
    rw [toFun_zero, zero_nsmul]
    rfl
  | succ k ih =>
    change (nsmulRec (k + 1) f).toFun = (k + 1) • f.toFun
    change (nsmulRec k f + f).toFun = (k + 1) • f.toFun
    have hk : (nsmulRec k f).toFun = k • f.toFun := ih
    rw [toFun_add, hk, succ_nsmul]

@[simp] lemma toFun_zsmul (f : InteriorSmoothScalar g) (z : ℤ) :
    (z • f).toFun = z • f.toFun := by
  rcases z with k | k
  · change (k • f).toFun = (Int.ofNat k) • f.toFun
    rw [toFun_nsmul]; simp
  · change (-((k + 1) • f)).toFun = (Int.negSucc k) • f.toFun
    rw [toFun_neg, toFun_nsmul]
    show -((k + 1) • f.toFun) = Int.negSucc k • f.toFun
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) from rfl,
      neg_zsmul, natCast_zsmul]

instance : AddCommGroup (InteriorSmoothScalar g) :=
  toFun_injective.addCommGroup
    (fun f => f.toFun)
    toFun_zero
    toFun_add
    toFun_neg
    toFun_sub
    toFun_nsmul
    toFun_zsmul

def toFunAddHom : InteriorSmoothScalar g →+ (M → ℝ) where
  toFun := fun f => f.toFun
  map_zero' := toFun_zero
  map_add' := toFun_add

instance : Module ℝ (InteriorSmoothScalar g) :=
  toFun_injective.module ℝ toFunAddHom toFun_smul

end InteriorSmoothScalar

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.continuous_inner_grad
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    Continuous (fun x : M =>
      g.inner x ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)) :=
  TangentBundle.continuous_g_inner_of_smooth_sections (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g
    (gradGWithBoundarySection (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support)
    (gradGWithBoundarySection (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support)

omit [T2Space M] [CompactSpace M] in
protected lemma InteriorSmoothScalar.continuous_mul
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    Continuous (fun x : M => f.toFun x * h.toFun x) :=
  f.smooth.continuous.mul h.smooth.continuous

lemma InteriorSmoothScalar.integrable_mul
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    Integrable (fun x : M => f.toFun x * h.toFun x)
      (riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g
  exact (f.continuous_mul h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma InteriorSmoothScalar.integrable_inner_grad
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    Integrable (fun x : M =>
        g.inner x ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x))
      (riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g
  exact (f.continuous_inner_grad h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def interiorSmoothScalarH1Inner
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f h : InteriorSmoothScalar g) : ℝ :=
  (∫ x, f.toFun x * h.toFun x
      ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) +
  (∫ x, g.inner x ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
      ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g))

lemma interiorSmoothScalarH1Inner_def
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner f h =
      (∫ x, f.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) +
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) := rfl

lemma interiorSmoothScalarH1Inner_symm
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner f h = interiorSmoothScalarH1Inner h f := by
  unfold interiorSmoothScalarH1Inner
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x; exact mul_comm _ _
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    exact g.symm x _ _

lemma InteriorSmoothScalar.integral_mul_self_nonneg
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    0 ≤ ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) := by
  refine integral_nonneg ?_
  intro x
  exact mul_self_nonneg _

omit [T2Space M] [CompactSpace M] in
lemma SmoothRiemannianMetric_inner_self_nonneg
    (g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M) (x : M)
    (v : TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · subst hv; simp [map_zero]
  · exact (g.pos x v hv).le

lemma InteriorSmoothScalar.integral_inner_grad_self_nonneg
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    0 ≤ ∫ x, g.inner x ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g) := by
  refine integral_nonneg ?_
  intro x
  exact SmoothRiemannianMetric_inner_self_nonneg g x _

lemma interiorSmoothScalarH1Inner_nonneg
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    0 ≤ interiorSmoothScalarH1Inner f f := by
  unfold interiorSmoothScalarH1Inner
  exact add_nonneg f.integral_mul_self_nonneg f.integral_inner_grad_self_nonneg

omit [CompactSpace M] in
omit [T2Space M] in
@[simp] lemma InteriorSmoothScalar.grad_g_with_boundary_section_apply
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
      Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x =
      gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.toFun x := rfl

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.grad_g_with_boundary_section_add_apply
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f₁ f₂ : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
      Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x =
      ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) +
      ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) := by
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply]
  have hfun : (f₁ + f₂).toFun = f₁.toFun + f₂.toFun := rfl
  rw [hfun]
  exact gradFun_add (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g
    (f₁.smooth.mdifferentiable (by simp) x)
    (f₂.smooth.mdifferentiable (by simp) x)

lemma interiorSmoothScalar_integral_mul_add_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    (∫ x, (f₁ + f₂).toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) =
      (∫ x, f₁.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) +
      (∫ x, f₂.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) := by
  have hpt : ∀ x : M, (f₁ + f₂).toFun x * h.toFun x =
      f₁.toFun x * h.toFun x + f₂.toFun x * h.toFun x := by
    intro x
    rw [InteriorSmoothScalar.toFun_add_apply]
    ring
  rw [show (fun x : M => (f₁ + f₂).toFun x * h.toFun x) =
      (fun x : M => f₁.toFun x * h.toFun x + f₂.toFun x * h.toFun x) from
      funext hpt]
  exact integral_add (f₁.integrable_mul h) (f₂.integrable_mul h)

lemma interiorSmoothScalar_integral_inner_grad_add_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    (∫ x, g.inner x ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) =
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₁.smooth f₁.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) +
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₂.smooth f₂.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) := by
  have hpt : ∀ x : M, g.inner x
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) =
      g.inner x
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) +
      g.inner x
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) := by
    intro x
    rw [InteriorSmoothScalar.grad_g_with_boundary_section_add_apply f₁ f₂ x]
    rw [map_add, add_apply]
  rw [show (fun x : M => g.inner x
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)) =
      (fun x : M => g.inner x
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) +
      g.inner x
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)) from funext hpt]
  exact integral_add (f₁.integrable_inner_grad h) (f₂.integrable_inner_grad h)

lemma interiorSmoothScalarH1Inner_add_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner (f₁ + f₂) h =
      interiorSmoothScalarH1Inner f₁ h + interiorSmoothScalarH1Inner f₂ h := by
  unfold interiorSmoothScalarH1Inner
  rw [interiorSmoothScalar_integral_mul_add_left,
    interiorSmoothScalar_integral_inner_grad_add_left]
  ring

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.grad_g_with_boundary_section_smul_apply
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (c : ℝ) (f : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (c • f).smooth (c • f).interior_support :
      Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x =
      c • ((gradGWithBoundarySection
        (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
      Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x) := by
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply]
  apply metricFlatLinear_injective (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g x
  ext v
  change g.inner x (gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (c • f.toFun) x) v =
    g.inner x (c • gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.toFun x) v
  rw [inner_gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (c • f.toFun) x v]
  rw [show g.inner x (c • gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.toFun x) v =
      c * g.inner x (gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.toFun x) v from ?_]
  swap
  · rw [map_smul, smul_apply, smul_eq_mul]
  rw [inner_gradFun (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.toFun x v]
  set d_f : TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) x →L[ℝ] ℝ := mfderiv (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) 𝓘(ℝ, ℝ) f.toFun x
    with hd_f_def
  have hHaf : HasMFDerivAt (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) 𝓘(ℝ, ℝ) f.toFun x d_f := by
    rw [hd_f_def]
    exact (f.smooth.mdifferentiable (by simp) x).hasMFDerivAt
  have hHa_smul : HasMFDerivAt (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) 𝓘(ℝ, ℝ) (c • f.toFun) x (c • d_f) :=
    hHaf.const_smul c
  have hd_smul : mfderiv (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) 𝓘(ℝ, ℝ) (c • f.toFun) x = c • d_f :=
    hHa_smul.mfderiv
  rw [hd_smul]
  change (c • d_f) v = c * d_f v
  rw [smul_apply, smul_eq_mul]

lemma interiorSmoothScalar_integral_mul_smul_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    (∫ x, (c • f).toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) =
      c * (∫ x, f.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) := by
  have hpt : (fun x : M => (c • f).toFun x * h.toFun x) =
      (fun x : M => c * (f.toFun x * h.toFun x)) := by
    funext x; rw [InteriorSmoothScalar.toFun_smul_apply]; ring
  rw [hpt]
  rw [integral_const_mul]

lemma interiorSmoothScalar_integral_inner_grad_smul_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    (∫ x, g.inner x ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (c • f).smooth (c • f).interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
            Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) =
      c * (∫ x, g.inner x ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
              Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) (M := M) g)) := by
  have hpt : (fun x : M => g.inner x
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g (c • f).smooth (c • f).interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
        Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)) =
      (fun x : M => c * g.inner x
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g f.smooth f.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) g h.smooth h.interior_support :
          Cₛ^∞⟮InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) : M → Type _)⟯) x)) := by
    funext x
    rw [InteriorSmoothScalar.grad_g_with_boundary_section_smul_apply c f x]
    rw [map_smul, smul_apply, smul_eq_mul]
  rw [hpt, integral_const_mul]

lemma interiorSmoothScalarH1Inner_smul_left
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner (c • f) h =
      c * interiorSmoothScalarH1Inner f h := by
  unfold interiorSmoothScalarH1Inner
  rw [interiorSmoothScalar_integral_mul_smul_left,
    interiorSmoothScalar_integral_inner_grad_smul_left]
  ring

noncomputable instance instPreInnerProductSpaceCoreInteriorSmoothScalar
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} :
    PreInnerProductSpace.Core ℝ (InteriorSmoothScalar g) where
  inner f h := interiorSmoothScalarH1Inner f h
  conj_inner_symm f h := by
    change (interiorSmoothScalarH1Inner h f : ℝ) =
      interiorSmoothScalarH1Inner f h
    exact interiorSmoothScalarH1Inner_symm h f
  re_inner_nonneg f := by
    change (0 : ℝ) ≤ interiorSmoothScalarH1Inner f f
    exact interiorSmoothScalarH1Inner_nonneg f
  add_left f₁ f₂ h := by
    change interiorSmoothScalarH1Inner (f₁ + f₂) h =
      interiorSmoothScalarH1Inner f₁ h + interiorSmoothScalarH1Inner f₂ h
    exact interiorSmoothScalarH1Inner_add_left f₁ f₂ h
  smul_left f h c := by
    change interiorSmoothScalarH1Inner (c • f) h =
      c * interiorSmoothScalarH1Inner f h
    exact interiorSmoothScalarH1Inner_smul_left c f h

noncomputable instance instSeminormedAddCommGroupInteriorSmoothScalar
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} :
    SeminormedAddCommGroup (InteriorSmoothScalar g) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpaceInteriorSmoothScalar
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} :
    InnerProductSpace ℝ (InteriorSmoothScalar g) :=
  InnerProductSpace.ofCore _

@[simp] lemma InteriorSmoothScalar.inner_def
    {g : SmoothRiemannianMetric (InteriorH1Compl.InteriorSmoothScalarPreH1.halfSpaceModel n) M} (f h : InteriorSmoothScalar g) :
    @inner ℝ _ _ f h = interiorSmoothScalarH1Inner f h := rfl




end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end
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

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev InteriorH1Compl.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

abbrev H1ComplInterior (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) : Type _ :=
  UniformSpace.Completion (InteriorSmoothScalar g)

noncomputable def smoothToH1ComplInterior (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    InteriorSmoothScalar g →L[ℝ] H1ComplInterior g :=
  UniformSpace.Completion.toComplL

@[simp] lemma smoothToH1ComplInterior_apply
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M)
    (f : InteriorSmoothScalar g) :
    smoothToH1ComplInterior g f = (f : H1ComplInterior g) := rfl

lemma InteriorSmoothScalar.memLp_two
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    MemLp f.toFun 2 (riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := InteriorH1Compl.halfSpaceModel n) (M := M) g
  exact f.smooth.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def smoothToLpLinInterior (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    InteriorSmoothScalar g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) where
  toFun f := f.memLp_two.toLp f.toFun
  map_add' f h := by
    have h_lhs_rfl : (f + h).memLp_two.toLp (f + h).toFun =
        (f.memLp_two.add h.memLp_two).toLp (f.toFun + h.toFun) := rfl
    rw [h_lhs_rfl, MemLp.toLp_add]
  map_smul' c f := by
    have h_lhs_rfl : (c • f).memLp_two.toLp (c • f).toFun =
        (f.memLp_two.const_smul c).toLp (c • f.toFun) := rfl
    rw [h_lhs_rfl, MemLp.toLp_const_smul]
    rfl

@[simp] lemma smoothToLpLinInterior_apply
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M)
    (f : InteriorSmoothScalar g) :
    smoothToLpLinInterior g f = f.memLp_two.toLp f.toFun := rfl

lemma InteriorSmoothScalar.norm_smoothToLp_sq
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    ‖smoothToLpLinInterior g f‖ ^ 2 =
      ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) := by
  have h := real_inner_self_eq_norm_sq (smoothToLpLinInterior g f)
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)] at h
  have hae : (fun a : M =>
        @inner ℝ _ _
          ((smoothToLpLinInterior g f : Lp ℝ 2 _) a)
          ((smoothToLpLinInterior g f : Lp ℝ 2 _) a)) =ᵐ[
        riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g]
      (fun a : M => f.toFun a * f.toFun a) := by
    have hae_coe : (smoothToLpLinInterior g f : Lp ℝ 2 _) =ᵐ[
        riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g] f.toFun :=
      MemLp.coeFn_toLp f.memLp_two
    filter_upwards [hae_coe] with a hae_a
    rw [hae_a]
    rfl
  rw [integral_congr_ae hae] at h
  exact h.symm

lemma InteriorSmoothScalar.norm_sq_eq_inner_self
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    ‖f‖ ^ 2 = interiorSmoothScalarH1Inner f f := by
  have h := real_inner_self_eq_norm_sq f
  rw [InteriorSmoothScalar.inner_def] at h
  exact h.symm

lemma InteriorSmoothScalar.norm_smoothToLp_sq_le
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    ‖smoothToLpLinInterior g f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [f.norm_smoothToLp_sq, f.norm_sq_eq_inner_self]
  unfold interiorSmoothScalarH1Inner
  have h_grad_nonneg :
      0 ≤ ∫ x, g.inner x ((gradGWithBoundarySection
              (I := InteriorH1Compl.halfSpaceModel n) g f.smooth f.interior_support :
            Cₛ^∞⟮InteriorH1Compl.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.halfSpaceModel n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
              (I := InteriorH1Compl.halfSpaceModel n) g f.smooth f.interior_support :
            Cₛ^∞⟮InteriorH1Compl.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (InteriorH1Compl.halfSpaceModel n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) :=
    f.integral_inner_grad_self_nonneg
  linarith

lemma InteriorSmoothScalar.norm_smoothToLp_le
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    ‖smoothToLpLinInterior g f‖ ≤ ‖f‖ := by
  have h_sq := f.norm_smoothToLp_sq_le
  have h_lhs_nn : 0 ≤ ‖smoothToLpLinInterior g f‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ‖f‖ := norm_nonneg _
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

lemma InteriorSmoothScalar.norm_smoothToLp_le_one_mul
    {g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M} (f : InteriorSmoothScalar g) :
    ‖smoothToLpLinInterior g f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]; exact f.norm_smoothToLp_le

noncomputable def smoothToLpInterior (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    InteriorSmoothScalar g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) :=
  (smoothToLpLinInterior g).mkContinuous 1
    (fun f => f.norm_smoothToLp_le_one_mul)

@[simp] lemma smoothToLpInterior_apply
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M)
    (f : InteriorSmoothScalar g) :
    smoothToLpInterior g f = f.memLp_two.toLp f.toFun := rfl

private lemma denseRange_toComplL_interiorSmoothScalar
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    DenseRange (UniformSpace.Completion.toComplL :
      InteriorSmoothScalar g →L[ℝ] H1ComplInterior g) := by
  rw [show (UniformSpace.Completion.toComplL :
      InteriorSmoothScalar g → H1ComplInterior g) =
      ((↑) : InteriorSmoothScalar g →
        UniformSpace.Completion (InteriorSmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

private lemma isUniformInducing_toComplL_interiorSmoothScalar
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    IsUniformInducing
      (UniformSpace.Completion.toComplL :
        InteriorSmoothScalar g →L[ℝ] H1ComplInterior g) := by
  rw [show (UniformSpace.Completion.toComplL :
      InteriorSmoothScalar g → H1ComplInterior g) =
      ((↑) : InteriorSmoothScalar g →
        UniformSpace.Completion (InteriorSmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (InteriorSmoothScalar g)

noncomputable def H1ComplInteriorToLp
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M) :
    H1ComplInterior g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := InteriorH1Compl.halfSpaceModel n) (M := M) g) :=
  ContinuousLinearMap.extend (smoothToLpInterior g)
    (UniformSpace.Completion.toComplL :
      InteriorSmoothScalar g →L[ℝ] H1ComplInterior g)

lemma H1ComplInteriorToLp_smoothToH1ComplInterior
    (g : SmoothRiemannianMetric (InteriorH1Compl.halfSpaceModel n) M)
    (f : InteriorSmoothScalar g) :
    H1ComplInteriorToLp g (smoothToH1ComplInterior g f) =
      smoothToLpInterior g f := by
  unfold H1ComplInteriorToLp
  exact ContinuousLinearMap.extend_eq (smoothToLpInterior g)
    (e := UniformSpace.Completion.toComplL)
    (denseRange_toComplL_interiorSmoothScalar g)
    (isUniformInducing_toComplL_interiorSmoothScalar g) f




end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end
