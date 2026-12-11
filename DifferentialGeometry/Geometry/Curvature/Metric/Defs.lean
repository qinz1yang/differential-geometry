module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Identities
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Hessian.Basic
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.MetricTrace.Higher
public import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ F]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [FiniteDimensional ℝ F] in
theorem covApply_outer_swap_eq_riemannSec
    (cov : CovariantDerivative I F V)
    (X Y : Π b : M, TangentSpace I b) (T : Π b : M, V b) (x : M) :
    cov.toFun (covApply cov Y T) x (X x) =
      cov.toFun (covApply cov X T) x (Y x)
        + cov.toFun T x (VectorField.mlieBracket I X Y x)
        + riemannSec cov X Y T x := by
  rw [riemannSec_def]
  abel

end General

section IteratedSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [FiniteDimensional ℝ F]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F] in
theorem covApply_contMDiff
    (cov : CovariantDerivative I F V)
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X : Π b : M, TangentSpace I b} {T : Π b : M, V b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% T)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov X T)) := by
  rw [← contMDiffOn_univ]
  refine covApply_contMDiffOn (cov := cov) hX ?_
  rw [show ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) from by rw [ENat.coe_top_add_one]]
  exact hT

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F] in
theorem covApply_covApply_contMDiff
    (cov : CovariantDerivative I F V)
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y : Π b : M, TangentSpace I b} {T : Π b : M, V b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% T)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov X (covApply cov Y T))) :=
  covApply_contMDiff (cov := cov) hX (covApply_contMDiff (cov := cov) hY hT)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
theorem mlieBracket_contMDiff
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I X Y)) := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have : IsManifold I (minSmoothness ℝ 2) M := by
    have h_eq : (minSmoothness ℝ 2 : WithTop ℕ∞) = (2 : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
    rw [h_eq]; infer_instance
  intro b
  have hn_le : minSmoothness ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    have h_eq : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = (((⊤ : ℕ∞) : WithTop ℕ∞)) := by
      rw [ENat.coe_top_add_one]
    rw [h_eq]
  have hX_inf : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ((⊤ : ℕ∞) : WithTop ℕ∞) (T% X) b := hX b
  have hY_inf : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ((⊤ : ℕ∞) : WithTop ℕ∞) (T% Y) b := hY b
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    have h_eq : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = (((⊤ : ℕ∞) : WithTop ℕ∞)) := by
      rw [ENat.coe_top_add_one]
    rw [h_eq]; infer_instance
  exact hX_inf.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) hY_inf hn_le

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F] in
theorem riemannSec_contMDiff
    (cov : CovariantDerivative I F V)
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y : Π b : M, TangentSpace I b} {T : Π b : M, V b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% T)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun b : M => riemannSec cov X Y T b)) := by
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I X Y)) :=
    mlieBracket_contMDiff (I := I) hX hY
  have h1 := covApply_covApply_contMDiff (cov := cov) hX hY hT
  have h2 := covApply_covApply_contMDiff (cov := cov) hY hX hT
  have h3 := covApply_contMDiff (cov := cov) hbr hT
  have hresult : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (T% (covApply cov X (covApply cov Y T) -
        covApply cov Y (covApply cov X T) -
        covApply cov (VectorField.mlieBracket I X Y) T)) :=
    (h1.sub_section h2).sub_section h3
  refine hresult.congr ?_
  intro b
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [FiniteDimensional ℝ F] in
theorem covApply_covApply_eq_section
    (cov : CovariantDerivative I F V)
    (X Y : Π b : M, TangentSpace I b) (T : Π b : M, V b) :
    covApply cov X (covApply cov Y T) =
      covApply cov Y (covApply cov X T)
        + covApply cov (VectorField.mlieBracket I X Y) T
        + (fun b : M => riemannSec cov X Y T b) := by
  funext b
  simp only [Pi.add_apply, covApply_apply]
  exact covApply_outer_swap_eq_riemannSec cov X Y T b

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F] in
theorem secondCovDeriv_swap_outer
    (cov : CovariantDerivative I F V)
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {B W : Π b : M, TangentSpace I b} {T : Π b : M, V b} {x : M}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% T)) :
    cov.toFun (covApply cov B (covApply cov W T)) x (B x) =
      cov.toFun (covApply cov B (covApply cov B T)) x (W x)
        + cov.toFun (covApply cov B T) x (VectorField.mlieBracket I B W x)
        + riemannSec cov B W (covApply cov B T) x
        + cov.toFun (covApply cov (VectorField.mlieBracket I B W) T) x (B x)
        + cov.toFun (fun b : M => riemannSec cov B W T b) x (B x) := by
  classical
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I B W)) :=
    mlieBracket_contMDiff (I := I) hB hW
  have hWBT : MDiffAt (T% (covApply cov W (covApply cov B T))) x :=
    (covApply_covApply_contMDiff (cov := cov) hW hB hT x).mdifferentiableAt (by simp)
  have hbrT : MDiffAt (T% (covApply cov (VectorField.mlieBracket I B W) T)) x :=
    (covApply_contMDiff (cov := cov) hbr hT x).mdifferentiableAt (by simp)
  have hRsec : MDiffAt (T% (fun b : M => riemannSec cov B W T b)) x :=
    (riemannSec_contMDiff (cov := cov) hB hW hT x).mdifferentiableAt (by simp)
  have hinner : covApply cov B (covApply cov W T) =
      covApply cov W (covApply cov B T)
        + covApply cov (VectorField.mlieBracket I B W) T
        + (fun b : M => riemannSec cov B W T b) :=
    covApply_covApply_eq_section cov B W T
  have hsum12 : MDiffAt (T% (covApply cov W (covApply cov B T)
      + covApply cov (VectorField.mlieBracket I B W) T)) x :=
    (((covApply_covApply_contMDiff (cov := cov) hW hB hT).add_section
        (covApply_contMDiff (cov := cov) hbr hT)) x).mdifferentiableAt (by simp)
  have hadd_full : cov.toFun (covApply cov B (covApply cov W T)) x =
      cov.toFun (covApply cov W (covApply cov B T)) x
        + cov.toFun (covApply cov (VectorField.mlieBracket I B W) T) x
        + cov.toFun (fun b : M => riemannSec cov B W T b) x := by
    rw [hinner]
    rw [cov.isCovariantDerivativeOnUniv.add hsum12 hRsec]
    rw [cov.isCovariantDerivativeOnUniv.add hWBT hbrT]
  have hat := congrFun (congrArg DFunLike.coe hadd_full) (B x)
  simp only [add_apply] at hat
  have hWBatom :
      cov.toFun (covApply cov W (covApply cov B T)) x (B x) =
        cov.toFun (covApply cov B (covApply cov B T)) x (W x)
          + cov.toFun (covApply cov B T) x (VectorField.mlieBracket I B W x)
          + riemannSec cov B W (covApply cov B T) x :=
    covApply_outer_swap_eq_riemannSec cov B W (covApply cov B T) x
  rw [hat, hWBatom]

end IteratedSmooth

section TensorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

noncomputable def tensorThirdOrderCurvatureDefect
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : Π b : M, TangentSpace I b) (T : Π b : M, TensorField.TensorRSSpace r s I b) (x : M) :
    TensorField.TensorRSSpace r s I x :=
  ∑ i : Fin (Module.finrank ℝ E),
    ((tensorCov (I := I) g r s).toFun
        (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) T) x
        (VectorField.mlieBracket I (smoothOrthoFrame (I := I) g x i) W x)
      + riemannSec (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) W
          (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) T) x
      + (tensorCov (I := I) g r s).toFun
          (covApply (tensorCov (I := I) g r s)
            (VectorField.mlieBracket I (smoothOrthoFrame (I := I) g x i) W) T) x
          (smoothOrthoFrame (I := I) g x i x)
      + (tensorCov (I := I) g r s).toFun
          (fun b : M => riemannSec (tensorCov (I := I) g r s)
            (smoothOrthoFrame (I := I) g x i) W T b) x
          (smoothOrthoFrame (I := I) g x i x))

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma Tensor3rdCurv_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : Π b : M, TangentSpace I b) (T : Π b : M, TensorField.TensorRSSpace r s I b) (x : M) :
    tensorThirdOrderCurvatureDefect (I := I) g r s W T x =
      ∑ i : Fin (Module.finrank ℝ E),
        ((tensorCov (I := I) g r s).toFun
            (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) T) x
            (VectorField.mlieBracket I (smoothOrthoFrame (I := I) g x i) W x)
          + riemannSec (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) W
              (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) T) x
          + (tensorCov (I := I) g r s).toFun
              (covApply (tensorCov (I := I) g r s)
                (VectorField.mlieBracket I (smoothOrthoFrame (I := I) g x i) W) T) x
              (smoothOrthoFrame (I := I) g x i x)
          + (tensorCov (I := I) g r s).toFun
              (fun b : M => riemannSec (tensorCov (I := I) g r s)
                (smoothOrthoFrame (I := I) g x i) W T b) x
              (smoothOrthoFrame (I := I) g x i x)) := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem covApplyRS_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorField.TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => TensorField.TensorRSSpace r s I z) y (T y)))
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => TensorField.TensorRSSpace r s I z) y
        (covApply (tensorCov (I := I) g r s) X T y)) := by
  classical
  have hT_plus : ContMDiff I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E))
      ((∞ : WithTop ℕ∞) + 1)
      (fun y : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => TensorField.TensorRSSpace r s I z) y (T y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hT
  have hOn :
      ContMDiffOn I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
          (E := fun z : M => TensorField.TensorRSSpace r s I z) y
          (covApply (tensorCov (I := I) g r s) X T y)) Set.univ :=
    covApply_contMDiffOn (cov := tensorCov (I := I) g r s) hX hT_plus
  intro b
  exact hOn.contMDiffAt (Filter.univ_mem)

omit [BoundarylessManifold I M] in
theorem frame_trace_thirdCovDeriv_swap
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {W : Π b : M, TangentSpace I b} {T : Π b : M, TensorField.TensorRSSpace r s I b} {x : M}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => TensorField.TensorRSSpace r s I z) b (T b))) :
    ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g r s) W T)) x
          (smoothOrthoFrame (I := I) g x i x) =
      ∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g r s).toFun
            (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i)
              (covApply (tensorCov (I := I) g r s) (smoothOrthoFrame (I := I) g x i) T)) x
            (W x)
        + tensorThirdOrderCurvatureDefect (I := I) g r s W T x := by
  classical
  rw [Tensor3rdCurv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothOrthoFrame (I := I) g x i)) :=
    smoothOrthoFrame_smooth (I := I) g x i
  have hstep := secondCovDeriv_swap_outer (cov := tensorCov (I := I) g r s)
    (B := smoothOrthoFrame (I := I) g x i) (W := W) (T := T) (x := x) hB hW hT
  rw [hstep]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem riemannSec_eq_riemannOp_tensorCov
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {X W : Π b : M, TangentSpace I b} {Z : Π b : M, TensorField.TensorRSSpace r s I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, TensorField.TensorRSModel r s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => TensorField.TensorRSSpace r s I z) b (Z b))) :
    riemannSec (tensorCov (I := I) g r s) X W Z x =
      riemannOp (tensorCov (I := I) g r s) x (X x) (W x) (Z x) :=
  riemannSec_eq_riemannOp_smooth (cov := tensorCov (I := I) g r s) hX hW hZ

end TensorBundle

end Curvature
end Geometry
end DifferentialGeometry

end

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

section CovToFunArith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

lemma cov_toFun_neg (cov : CovariantDerivative I F V)
    {σ : Π b : M, V b} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.toFun (-σ) x = - cov.toFun σ x := by
  have hneg : MDiffAt (T% (-σ)) x := mdifferentiableAt_neg_section hσ
  have hsum : cov.toFun (σ + (-σ)) x = cov.toFun σ x + cov.toFun (-σ) x :=
    cov.isCovariantDerivativeOnUniv.add hσ hneg
  have hzero : cov.toFun (σ + (-σ)) x = 0 := by
    rw [add_neg_cancel]
    exact cov.isCovariantDerivativeOnUniv.zero (Set.mem_univ x)
  rw [hzero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

lemma cov_toFun_sub (cov : CovariantDerivative I F V)
    {σ τ : Π b : M, V b} {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    cov.toFun (σ - τ) x = cov.toFun σ x - cov.toFun τ x := by
  have hneg : MDiffAt (T% (-τ)) x := mdifferentiableAt_neg_section hτ
  have hadd : cov.toFun (σ + (-τ)) x = cov.toFun σ x + cov.toFun (-τ) x :=
    cov.isCovariantDerivativeOnUniv.add hσ hneg
  rw [show σ - τ = σ + (-τ) from by abel, hadd, cov_toFun_neg cov hτ, sub_eq_add_neg]

end CovToFunArith

section SecondBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def nablaCurvSec (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z W : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  cov.toFun (fun b => riemannSec cov Y Z W b) x (X x)
    - riemannSec cov (covApply cov X Y) Z W x
    - riemannSec cov Y (covApply cov X Z) W x
    - riemannSec cov Y Z (covApply cov X W) x

omit [CompleteSpace E] [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
lemma nablaCurvSec_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z W : Π b : M, TangentSpace I b) (x : M) :
    nablaCurvSec cov X Y Z W x =
      cov.toFun (fun b => riemannSec cov Y Z W b) x (X x)
        - riemannSec cov (covApply cov X Y) Z W x
        - riemannSec cov Y (covApply cov X Z) W x
        - riemannSec cov Y Z (covApply cov X W) x := rfl

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem nablaCurvSec_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative C ∞]
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    {X Y Z W : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) (x : M) :
    nablaCurvSec D X Y Z W x = nablaCurvSec C X Y Z W x := by
  have happly (A : Π b : M, TangentSpace I b) {B : Π b : M, TangentSpace I b}
      (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
      covApply D A B = covApply C A B := by
    funext y
    exact covApply_congr D C (fun σ hσ => hDC σ y hσ) A
      ((hB y).mdifferentiableAt (by simp))
  have hR : riemannSec D Y Z W = riemannSec C Y Z W := by
    funext y
    exact riemannSec_congr D C hDC hY hZ hW y
  have hR_at := (riemannSec_contMDiff (cov := D) hY hZ hW x).mdifferentiableAt
    (by simp)
  unfold nablaCurvSec
  rw [hDC _ x hR_at, hR, happly X hY, happly X hZ, happly X hW,
    riemannSec_congr D C hDC (covApply_contMDiff (cov := C) hX hY) hZ hW x,
    riemannSec_congr D C hDC hY (covApply_contMDiff (cov := C) hX hZ) hW x,
    riemannSec_congr D C hDC hY hZ (covApply_contMDiff (cov := C) hX hW) x]

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma covApply_riemannSec_section_distrib
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y Z W : Π b : M, TangentSpace I b} {x : M}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) :
    cov.toFun (fun b => riemannSec cov Y Z W b) x (X x) =
      cov.toFun (covApply cov Y (covApply cov Z W)) x (X x)
        - cov.toFun (covApply cov Z (covApply cov Y W)) x (X x)
        - cov.toFun (covApply cov (VectorField.mlieBracket I Y Z) W) x (X x) := by
  classical
  have hsec : (fun b => riemannSec cov Y Z W b) =
      covApply cov Y (covApply cov Z W) - covApply cov Z (covApply cov Y W)
        - covApply cov (VectorField.mlieBracket I Y Z) W := by
    funext b; rw [riemannSec_def]; rfl
  rw [hsec]
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I Y Z)) :=
    mlieBracket_contMDiff (I := I) hY hZ
  have h1 : MDiffAt (T% (covApply cov Y (covApply cov Z W))) x :=
    (covApply_covApply_contMDiff (cov := cov) hY hZ hW x).mdifferentiableAt (by simp)
  have h2 : MDiffAt (T% (covApply cov Z (covApply cov Y W))) x :=
    (covApply_covApply_contMDiff (cov := cov) hZ hY hW x).mdifferentiableAt (by simp)
  have h3 : MDiffAt (T% (covApply cov (VectorField.mlieBracket I Y Z) W)) x :=
    (covApply_contMDiff (cov := cov) hbr hW x).mdifferentiableAt (by simp)
  have h12 : MDiffAt (T% (covApply cov Y (covApply cov Z W)
      - covApply cov Z (covApply cov Y W))) x :=
    (((covApply_covApply_contMDiff (cov := cov) hY hZ hW).sub_section
      (covApply_covApply_contMDiff (cov := cov) hZ hY hW)) x).mdifferentiableAt (by simp)
  rw [cov_toFun_sub cov h12 h3, cov_toFun_sub cov h1 h2]
  simp only [sub_apply]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma covApply_torsionFree_inner_section_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    {A B W : Π b : M, TangentSpace I b}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% A))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
    covApply cov (covApply cov A B) W - covApply cov (covApply cov B A) W
      - covApply cov (VectorField.mlieBracket I A B) W = 0 := by
  classical
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  funext b
  simp only [Pi.sub_apply, Pi.zero_apply, covApply_apply]
  have htf : covApply cov A B b - covApply cov B A b = VectorField.mlieBracket I A B b :=
    covApply_sub_eq_mlieBracket (cov := cov) htor
      ((hA b).mdifferentiableAt (by simp)) ((hB b).mdifferentiableAt (by simp))
  rw [show VectorField.mlieBracket I A B b = covApply cov A B b - covApply cov B A b
      from htf.symm, map_sub]
  simp only [covApply_apply]
  abel

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma covApply_outer_torsionFree_collapse
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {a A B W : Π b : M, TangentSpace I b} {x : M}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% A))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) :
    cov.toFun (covApply cov (covApply cov A B) W) x (a x)
      - cov.toFun (covApply cov (covApply cov B A) W) x (a x)
      - cov.toFun (covApply cov (VectorField.mlieBracket I A B) W) x (a x) = 0 := by
  classical
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I A B)) :=
    mlieBracket_contMDiff (I := I) hA hB
  have hcAB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov A B)) :=
    covApply_contMDiff (cov := cov) hA hB
  have hcBA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov B A)) :=
    covApply_contMDiff (cov := cov) hB hA
  have h1 : MDiffAt (T% (covApply cov (covApply cov A B) W)) x :=
    (covApply_contMDiff (cov := cov) hcAB hW x).mdifferentiableAt (by simp)
  have h2 : MDiffAt (T% (covApply cov (covApply cov B A) W)) x :=
    (covApply_contMDiff (cov := cov) hcBA hW x).mdifferentiableAt (by simp)
  have h12 : MDiffAt (T% (covApply cov (covApply cov A B) W
      - covApply cov (covApply cov B A) W)) x :=
    (((covApply_contMDiff (cov := cov) hcAB hW).sub_section
      (covApply_contMDiff (cov := cov) hcBA hW)) x).mdifferentiableAt (by simp)
  have h3 : MDiffAt (T% (covApply cov (VectorField.mlieBracket I A B) W)) x :=
    (covApply_contMDiff (cov := cov) hbr hW x).mdifferentiableAt (by simp)
  have key : cov.toFun (covApply cov (covApply cov A B) W
      - covApply cov (covApply cov B A) W
      - covApply cov (VectorField.mlieBracket I A B) W) x = 0 := by
    rw [covApply_torsionFree_inner_section_eq_zero cov htor hA hB]
    exact cov.isCovariantDerivativeOnUniv.zero (Set.mem_univ x)
  have hd : cov.toFun (covApply cov (covApply cov A B) W
      - covApply cov (covApply cov B A) W
      - covApply cov (VectorField.mlieBracket I A B) W) x =
      (cov.toFun (covApply cov (covApply cov A B) W) x
        - cov.toFun (covApply cov (covApply cov B A) W) x)
        - cov.toFun (covApply cov (VectorField.mlieBracket I A B) W) x := by
    rw [cov_toFun_sub cov h12 h3, cov_toFun_sub cov h1 h2]
  rw [key] at hd
  have := congrFun (congrArg DFunLike.coe hd.symm) (a x)
  simpa [sub_apply] using this

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma nablaCurvSec_flat
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y Z W : Π b : M, TangentSpace I b} {x : M}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) :
    nablaCurvSec cov X Y Z W x =
      cov.toFun (covApply cov Y (covApply cov Z W)) x (X x)
        - cov.toFun (covApply cov Z (covApply cov Y W)) x (X x)
        - cov.toFun (covApply cov (VectorField.mlieBracket I Y Z) W) x (X x)
      - (cov.toFun (covApply cov Z W) x ((covApply cov X Y) x)
          - cov.toFun (covApply cov (covApply cov X Y) W) x (Z x)
          - cov.toFun W x (VectorField.mlieBracket I (covApply cov X Y) Z x))
      - (cov.toFun (covApply cov (covApply cov X Z) W) x (Y x)
          - cov.toFun (covApply cov Y W) x ((covApply cov X Z) x)
          - cov.toFun W x (VectorField.mlieBracket I Y (covApply cov X Z) x))
      - (cov.toFun (covApply cov Z (covApply cov X W)) x (Y x)
          - cov.toFun (covApply cov Y (covApply cov X W)) x (Z x)
          - cov.toFun (covApply cov X W) x (VectorField.mlieBracket I Y Z x)) := by
  rw [nablaCurvSec_def, covApply_riemannSec_section_distrib cov hY hZ hW]
  rw [riemannSec_def (cov := cov) (covApply cov X Y) Z W x,
      riemannSec_def (cov := cov) Y (covApply cov X Z) W x,
      riemannSec_def (cov := cov) Y Z (covApply cov X W) x]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma cov_toFun_torsionFree_vector_collapse
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    {A B S : Π b : M, TangentSpace I b} {x : M}
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
    cov.toFun S x ((covApply cov A B) x) - cov.toFun S x ((covApply cov B A) x)
      - cov.toFun S x (VectorField.mlieBracket I A B x) = 0 := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have htf : covApply cov A B x - covApply cov B A x = VectorField.mlieBracket I A B x :=
    covApply_sub_eq_mlieBracket (cov := cov) htor hA hB
  rw [show VectorField.mlieBracket I A B x = covApply cov A B x - covApply cov B A x
      from htf.symm, map_sub]
  abel

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma covApply_eq_swap_add_mlieBracket
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    {A B : Π b : M, TangentSpace I b}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% A))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
    covApply cov A B = covApply cov B A + VectorField.mlieBracket I A B := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  funext b
  have htf : covApply cov A B b - covApply cov B A b = VectorField.mlieBracket I A B b :=
    covApply_sub_eq_mlieBracket (cov := cov) htor
      ((hA b).mdifferentiableAt (by simp)) ((hB b).mdifferentiableAt (by simp))
  simp only [Pi.add_apply]
  rw [← htf]; abel

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma mlieBracket_covApply_pair
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    {A B C : Π b : M, TangentSpace I b} {x : M}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% A))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hcBA : MDiffAt (T% (covApply cov B A)) x)
    (hbrAB : MDiffAt (T% (VectorField.mlieBracket I A B)) x) :
    VectorField.mlieBracket I (covApply cov A B) C x
      + VectorField.mlieBracket I C (covApply cov B A) x =
      VectorField.mlieBracket I (VectorField.mlieBracket I A B) C x := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  rw [VectorField.mlieBracket_swap_apply (V := C) (W := covApply cov B A)]
  rw [covApply_eq_swap_add_mlieBracket cov htor hA hB]
  rw [VectorField.mlieBracket_add_left hcBA hbrAB]
  abel

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma bianchi_bracket_jacobi_sum_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {X Y Z : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    VectorField.mlieBracket I (covApply cov X Y) Z x
      + VectorField.mlieBracket I Y (covApply cov X Z) x
      + VectorField.mlieBracket I (covApply cov Y Z) X x
      + VectorField.mlieBracket I Z (covApply cov Y X) x
      + VectorField.mlieBracket I (covApply cov Z X) Y x
      + VectorField.mlieBracket I X (covApply cov Z Y) x = 0 := by
  classical
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hcYX : MDiffAt (T% (covApply cov Y X)) x :=
    (covApply_contMDiff (cov := cov) hY hX x).mdifferentiableAt (by simp)
  have hcXZ : MDiffAt (T% (covApply cov X Z)) x :=
    (covApply_contMDiff (cov := cov) hX hZ x).mdifferentiableAt (by simp)
  have hcZY : MDiffAt (T% (covApply cov Z Y)) x :=
    (covApply_contMDiff (cov := cov) hZ hY x).mdifferentiableAt (by simp)
  have hbrXY : MDiffAt (T% (VectorField.mlieBracket I X Y)) x :=
    (mlieBracket_contMDiff (I := I) hX hY x).mdifferentiableAt (by simp)
  have hbrZX : MDiffAt (T% (VectorField.mlieBracket I Z X)) x :=
    (mlieBracket_contMDiff (I := I) hZ hX x).mdifferentiableAt (by simp)
  have hbrYZ : MDiffAt (T% (VectorField.mlieBracket I Y Z)) x :=
    (mlieBracket_contMDiff (I := I) hY hZ x).mdifferentiableAt (by simp)
  have p1 := mlieBracket_covApply_pair cov htor (A := X) (B := Y) (C := Z) hX hY hcYX hbrXY
  have p2 := mlieBracket_covApply_pair cov htor (A := Z) (B := X) (C := Y) hZ hX hcXZ hbrZX
  have p3 := mlieBracket_covApply_pair cov htor (A := Y) (B := Z) (C := X) hY hZ hcZY hbrYZ
  have hX2 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) (minSmoothness ℝ 2) (T% X) x := by
    have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
    exact (hX x).of_le hle
  have hY2 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) (minSmoothness ℝ 2) (T% Y) x := by
    have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
    exact (hY x).of_le hle
  have hZ2 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) (minSmoothness ℝ 2) (T% Z) x := by
    have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
    exact (hZ x).of_le hle
  have hJacobi := VectorField.leibniz_identity_mlieBracket_apply (I := I)
    (U := X) (V := Y) (W := Z) (x := x) hX2 hY2 hZ2
  have hJacobian_cyc :
      VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z x +
        VectorField.mlieBracket I (VectorField.mlieBracket I Z X) Y x +
        VectorField.mlieBracket I (VectorField.mlieBracket I Y Z) X x = 0 := by
    rw [VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I X Y) (W := Z),
        VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I Z X) (W := Y),
        VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I Y Z) (W := X)]
    have hbr_XZ : VectorField.mlieBracket I X Z = - VectorField.mlieBracket I Z X :=
      VectorField.mlieBracket_swap (V := X) (W := Z)
    have e2 : VectorField.mlieBracket I Y (VectorField.mlieBracket I X Z) x =
        - VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) x := by
      conv_lhs => rw [hbr_XZ]
      have hsmul : (-VectorField.mlieBracket I Z X)
          = (-1 : ℝ) • VectorField.mlieBracket I Z X := by ext b; simp
      rw [hsmul, VectorField.mlieBracket_const_smul_right (c := (-1 : ℝ)) (V := Y)
        (W := VectorField.mlieBracket I Z X) (x := x) hbrZX]
      simp
    have hab1 : VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z x =
        - VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) x :=
      VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I X Y) (W := Z)
    rw [hab1, e2] at hJacobi
    linear_combination (norm := abel) -hJacobi
  calc VectorField.mlieBracket I (covApply cov X Y) Z x
      + VectorField.mlieBracket I Y (covApply cov X Z) x
      + VectorField.mlieBracket I (covApply cov Y Z) X x
      + VectorField.mlieBracket I Z (covApply cov Y X) x
      + VectorField.mlieBracket I (covApply cov Z X) Y x
      + VectorField.mlieBracket I X (covApply cov Z Y) x
      = (VectorField.mlieBracket I (covApply cov X Y) Z x
          + VectorField.mlieBracket I Z (covApply cov Y X) x)
        + (VectorField.mlieBracket I (covApply cov Z X) Y x
          + VectorField.mlieBracket I Y (covApply cov X Z) x)
        + (VectorField.mlieBracket I (covApply cov Y Z) X x
          + VectorField.mlieBracket I X (covApply cov Z Y) x) := by abel
    _ = VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z x
        + VectorField.mlieBracket I (VectorField.mlieBracket I Z X) Y x
        + VectorField.mlieBracket I (VectorField.mlieBracket I Y Z) X x := by
        rw [p1, p2, p3]
    _ = 0 := hJacobian_cyc

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem second_bianchi_levi_civita
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {X Y Z W : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) :
    nablaCurvSec cov X Y Z W x + nablaCurvSec cov Y Z X W x
      + nablaCurvSec cov Z X Y W x = 0 := by
  classical
  rw [nablaCurvSec_flat cov hY hZ hW, nablaCurvSec_flat cov hZ hX hW,
      nablaCurvSec_flat cov hX hY hW]
  have g1XYZ := covApply_outer_torsionFree_collapse cov htor (a := X) (A := Y) (B := Z)
    (x := x) hY hZ hW
  have g1YZX := covApply_outer_torsionFree_collapse cov htor (a := Y) (A := Z) (B := X)
    (x := x) hZ hX hW
  have g1ZXY := covApply_outer_torsionFree_collapse cov htor (a := Z) (A := X) (B := Y)
    (x := x) hX hY hW
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZat : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have g2XYZ := cov_toFun_torsionFree_vector_collapse cov htor (A := X) (B := Y)
    (S := covApply cov Z W) hXat hYat
  have g2YZX := cov_toFun_torsionFree_vector_collapse cov htor (A := Y) (B := Z)
    (S := covApply cov X W) hYat hZat
  have g2ZXY := cov_toFun_torsionFree_vector_collapse cov htor (A := Z) (B := X)
    (S := covApply cov Y W) hZat hXat
  have g3 := bianchi_bracket_jacobi_sum_eq_zero cov htor (x := x) hX hY hZ
  have g3W : cov.toFun W x (VectorField.mlieBracket I (covApply cov X Y) Z x)
      + cov.toFun W x (VectorField.mlieBracket I Y (covApply cov X Z) x)
      + cov.toFun W x (VectorField.mlieBracket I (covApply cov Y Z) X x)
      + cov.toFun W x (VectorField.mlieBracket I Z (covApply cov Y X) x)
      + cov.toFun W x (VectorField.mlieBracket I (covApply cov Z X) Y x)
      + cov.toFun W x (VectorField.mlieBracket I X (covApply cov Z Y) x) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add, g3, map_zero]
  linear_combination (norm := abel) g1XYZ + g1YZX + g1ZXY
    - g2XYZ - g2YZX - g2ZXY + g3W

end SecondBianchi

section LeviCivitaSecondBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem second_bianchi_levi_civita_metric
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {X Y Z W : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W)) :
    nablaCurvSec (leviCivitaConnection (I := I) g) X Y Z W x
      + nablaCurvSec (leviCivitaConnection (I := I) g) Y Z X W x
      + nablaCurvSec (leviCivitaConnection (I := I) g) Z X Y W x = 0 :=
  second_bianchi_levi_civita (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_torsion_eq_zero (I := I) g) hX hY hZ hW

end LeviCivitaSecondBianchi

end Curvature
end Geometry
end DifferentialGeometry

end

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature.Metric

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped _root_.Topology Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] in
omit [IsManifold I 1 M] in
omit [SigmaCompactSpace M] in
theorem scalar_curvature_differential_eq_ricci_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  dsimp [DScalarTraceAt]
  intro X
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := differential1FormFun (I := I) scalar x
  simpa [cov, hcov, Ric, scalar, nablaRic, dScalar] using
    differential_metricTrace_eq_trace_totalNabla_inBasis (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv X

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem scalar_curvature_hessian_trace_symmetric
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (i j : Idx) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRic :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov Ric)
    let nabla2Ric :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaRic x
    (∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis i) (basis j)
          (basis k) (basis l))) =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis j) (basis i)
          (basis k) (basis l)) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real := fun y => metricTracePair0SAt (I := I) g (Ric y)
  let hscalar : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) scalar :=
    trace02_smooth (I := I) g Ric
  let Hess := hessianSec (I := I) cov hcov scalar hscalar
  let nablaRic :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov Ric)
  let nabla2Ric :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaRic x
  have hleft :=
    hessian_metricTrace_eq_sum_secondCovariantDerivative (I := I) (M := M) cov hcov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv (basis i) (basis j)
  have hright :=
    hessian_metricTrace_eq_sum_secondCovariantDerivative (I := I) (M := M) cov hcov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      Ric basis gInv hinv (basis j) (basis i)
  have hsymm :=
    DifferentialGeometry.Geometry.Connection.hessSymm (I := I) (M := M) g scalar hscalar (basis i)
      (basis j)
  calc
    (∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis i) (basis j)
          (basis k) (basis l)))
        =
      Hess x (vec2 (I := I) (basis i) (basis j)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess, nablaRic, nabla2Ric]
          using hleft.symm
    _ =
      Hess x (vec2 (I := I) (basis j) (basis i)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess] using hsymm
    _ =
      ∑ k : Idx, ∑ l : Idx,
        gInv k l * nabla2Ric (vec4 (I := I) (basis j) (basis i)
          (basis k) (basis l)) := by
        simpa [cov, hcov, Ric, scalar, hscalar, Hess, nablaRic, nabla2Ric]
          using hright

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
private theorem tensor0S_update_zero {s : ℕ} {x : M}
    (A : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s -> TangentSpace I x) (a : Fin s) :
    A (Function.update slots a 0) = 0 := by
  exact A.map_coord_zero a (by simp)

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem nabla0SFun_perm
    {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (σ : Equiv.Perm (Fin s)) (c : Real) (hc : c ≠ 0)
    (hperm : ∀ y : M, ∀ slots : Fin s -> TangentSpace I y,
      A y slots = c * A y (fun q : Fin s => slots (σ q)))
    (slots : Fin s -> TangentSpace I x) :
    (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov X A x) slots =
      c * (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x) (fun q : Fin s => slots (σ q)) := by
  classical
  have hdom : TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ A = c⁻¹ • A := by
    apply DFunLike.ext _ _
    intro y
    apply TensorField.tensor0SSpace_ext (I := I) s y
    intro slots
    rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply]
    change (A y) (fun i => slots (σ i)) = c⁻¹ * (A y) slots
    rw [hperm y slots, inv_mul_cancel_left₀ hc]
  have h := TensorNabla.Naturality.nabla0SFun_domDomCongr (I := I) cov X σ A x slots
  rw [hdom, nabla0SFun_smul] at h
  rw [TensorField.Tensor0SSpace.smul_apply, smul_eq_mul] at h
  have hmul := congrArg (fun t : Real => c * t) h
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hmul
  exact hmul

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
theorem finCons_vec4_eq_vec5 {x : M}
    (A W X Y Z : TangentSpace I x) :
    Fin.cons A (vec4 (I := I) W X Y Z) =
      vec5 (I := I) A W X Y Z := by
  funext q
  fin_cases q <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem slots4_eq_vec4 {x : M}
    (slots : Fin 4 -> TangentSpace I x) :
    slots = vec4 (I := I) (slots 0) (slots 1) (slots 2) (slots 3) := by
  funext q
  fin_cases q <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
private theorem slots5_eq_vec5 {x : M}
    (slots : Fin 5 -> TangentSpace I x) :
    slots = vec5 (I := I) (slots 0) (slots 1) (slots 2) (slots 3) (slots 4) := by
  funext q
  fin_cases q <;> rfl

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_output_skew
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hskew : ∀ y : M, Rm04OutputSkewAt (I := I) (Rm04 y)) :
    ∀ W Y Z U : TangentSpace I x,
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) W Y Z U) =
        - (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) W Y U Z) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (-1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hskew y (slots 0) (slots 1) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (-1 : Real) (by norm_num) hperm (vec4 (I := I) W Y Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) W Y Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_input_skew
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hskew : ∀ y : M, ∀ W Y Z U : TangentSpace I y,
      Rm04 y (vec4 (I := I) Y W Z U) =
        -Rm04 y (vec4 (I := I) W Y Z U)) :
    ∀ W Y Z U : TangentSpace I x,
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) Y W Z U) =
        - (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) W Y Z U) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (-1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hskew y (slots 1) (slots 0) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (-1 : Real) (by norm_num) hperm (vec4 (I := I) Y W Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) Y W Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covariant_derivative_preserves_pair_symmetry
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (Rm04 : Tensor04Section (I := I) (M := M))
    (x : M)
    (hpair : ∀ y : M, ∀ W Y Z U : TangentSpace I y,
      Rm04 y (vec4 (I := I) W Y Z U) =
        Rm04 y (vec4 (I := I) Z U W Y)) :
    ∀ W Y Z U : TangentSpace I x,
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X Rm04 x) (vec4 (I := I) W Y Z U) =
        (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov X Rm04 x) (vec4 (I := I) Z U W Y) := by
  intro W Y Z U
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hperm : ∀ y : M, ∀ slots : Fin 4 -> TangentSpace I y,
      Rm04 y slots = (1 : Real) * Rm04 y (fun q : Fin 4 => slots (σ q)) := by
    intro y slots
    rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => slots (σ q))]
    rw [slots4_eq_vec4 (I := I) slots]
    have h := hpair y (slots 0) (slots 1) (slots 2) (slots 3)
    simpa [σ, vec4, Equiv.swap_apply_def] using h
  have h := nabla0SFun_perm (I := I)
    cov X Rm04 x σ (1 : Real) (by norm_num) hperm (vec4 (I := I) W Y Z U)
  rw [slots4_eq_vec4 (I := I) (fun q : Fin 4 => vec4 (I := I) W Y Z U (σ q))] at h
  simpa [σ, vec4, Equiv.swap_apply_def] using h

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem levi_civita_covariant_riemann_symmetries
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    NablaRmSymmAt (I := I) nablaRm04 := by
  classical
  dsimp [NablaRmSymmAt]
  constructor
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let hcov1 :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_output_skew (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Z Y)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) W X Z Y =
        Fin.cons (Asec x) (vec4 (I := I) W X Z Y) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm
  constructor
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_input_skew (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) X W Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) X W Y Z =
        Fin.cons (Asec x) (vec4 (I := I) X W Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm
  · intro A W X Y Z
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let hcov1 :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have hsymm :=
      covariant_derivative_preserves_pair_symmetry (I := I) cov Asec Rm04 x
        (fun y =>
          DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
            (I := I) g Rm04
            (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes
              (I := I) g cov hcov) (x := y))
        W X Y Z
    have hleft :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) W X Y Z)
    have hright :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Asec Rm04 x (vec4 (I := I) Y Z W X)
    rw [← hAsec]
    rw [show vec5 (I := I) (Asec x) W X Y Z =
        Fin.cons (Asec x) (vec4 (I := I) W X Y Z) by
        rw [finCons_vec4_eq_vec5]]
    rw [show vec5 (I := I) (Asec x) Y Z W X =
        Fin.cons (Asec x) (vec4 (I := I) Y Z W X) by
        rw [finCons_vec4_eq_vec5]]
    rw [hleft, hright]
    exact hsymm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem levi_civita_second_bianchi
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    SecondBianchiAt (I := I) nablaRm04 := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let hcov1 :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  dsimp [SecondBianchiAt]
  intro A X Y Z W
  obtain ⟨Asec, hAsec, hcovA⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x A
  obtain ⟨Xsec, hXsec, hcovX⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x X
  obtain ⟨Ysec, hYsec, hcovY⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x Y
  obtain ⟨Zsec, hZsec, hcovZ⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x Z
  obtain ⟨Wsec, hWsec, hcovW⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x W
  let Rsec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ⟨fun p : M =>
      connectionRiemannCurvatureField (I := I) cov
        (fun q : M => Xsec q) (fun q : M => Ysec q)
        (fun q : M => Zsec q) p,
      by
        intro p
        exact DifferentialGeometry.Geometry.Curvature.CovariantDerivative.curvField_contMDiffAt
          (I := I) cov hcov Xsec Ysec Zsec p⟩
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
      (I := I) g
  have term_eq
      (D : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
      (D0 : TangentSpace I x) (hD : D x = D0)
      (P Q R : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _))
      (hcovP : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => P p) x) (V x) = 0)
      (hcovQ : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => Q p) x) (V x) = 0)
      (hcovR : ∀ V : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _), (cov (fun p => R p) x) (V x) = 0) :
      nablaRm04 (vec5 (I := I) D0 (P x) (Q x) (R x) W) =
        g.inner x W
          (curvCovDerivOpAt (I := I) cov D P Q R x) := by
    let Rcurv : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) :=
      ⟨fun p : M =>
        connectionRiemannCurvatureField (I := I) cov
          (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p,
        by
          intro p
          exact DifferentialGeometry.Geometry.Curvature.CovariantDerivative.curvField_contMDiffAt
            (I := I) cov hcov P Q R p⟩
    have htotal :=
      totalNabla0SFun_apply_section
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov D Rm04 x (vec4 (I := I) (P x) (Q x) (R x) W)
    have heval :=
      TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) cov D
        (fun a : Fin 4 =>
          match a with
          | ⟨0, _⟩ => P
          | ⟨1, _⟩ => Q
          | ⟨2, _⟩ => R
          | ⟨3, _⟩ => Wsec)
        Rm04 x
    have hderiv :
        mvfderiv (I := I)
            (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p))
            x (D x) =
          g.inner x W ((cov (fun p : M => Rcurv p) x) (D x)) := by
      have hfun :
          (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p)) =
            fun p : M => g.inner p (Wsec p) (Rcurv p) := by
        funext p
        change Rm04 p
            (vec4 (I := I) (P p) (Q p) (R p) (Wsec p)) =
          g.inner p (Wsec p)
            (connectionRiemannCurvatureField (I := I) cov
              (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p)
        exact
          DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section_apply_smooth
            (I := I) g cov hcov P Q R Wsec p
      have hWmd : MDiffAt (T% fun p : M => Wsec p) x :=
        (Wsec.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
      have hRmd : MDiffAt (T% fun p : M => Rcurv p) x :=
        (Rcurv.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
      have hmetric :=
        DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
          (I := I) (x := x) hmc (D x) hWmd hRmd
      rw [hfun]
      rw [hmetric]
      rw [hcovW D]
      simp [hWsec]
    have hcorr :
        (∑ a : Fin 4,
          Rm04 x
            (Function.update
              (fun b : Fin 4 =>
                (match b with
                  | ⟨0, _⟩ => P
                  | ⟨1, _⟩ => Q
                  | ⟨2, _⟩ => R
                  | ⟨3, _⟩ => Wsec) x) a
              ((cov
                (fun p : M =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p) x) (D x)))) = 0 := by
      rw [Fin.sum_univ_four]
      simp [hcovW D, hcovP D, hcovQ D, hcovR D, tensor0S_update_zero]
    have hop :
        curvCovDerivOpAt (I := I) cov D P Q R x =
          (cov (fun p : M => Rcurv p) x) (D x) := by
      let Z0 : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) := 0
      let DP : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => P q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D P p⟩
      let DQ : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => Q q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D Q p⟩
      let DR : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) :=
        ⟨fun p : M => (cov (fun q : M => R q) p) (D p), by
          intro p
          exact
            CovariantDerivative.cov_smooth_apply_contMDiffAt
            (I := I) cov hcov D R p⟩
      have hzero_first
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hU : U x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        let Φ : ((p : M) -> TangentSpace I p) -> TangentSpace I x := fun X =>
          connectionRiemannCurvatureField (I := I) cov
            X (fun p : M => V p) (fun p : M => T p) x
        have hTens : TensorialAt I E Φ x :=
          CovariantDerivative.connectionRiemannCurvatureField_tensorial_left
            (I := I) cov hcov V T x
        have hUmd : MDiffAt (T% fun p : M => U p) x :=
          (U.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        have hZmd : MDiffAt (T% fun p : M => Z0 p) x :=
          (Z0.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        calc
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x
              = Φ (fun p : M => Z0 p) := by
                exact TensorialAt.pointwise (I := I) (F := E) hTens hUmd hZmd hU
          _ = 0 := by
                have hZ0 : (fun p : M => Z0 p) =
                    (0 : (p : M) → TangentSpace I p) := by
                  funext p
                  rfl
                change Φ (fun p : M => Z0 p) = 0
                rw [hZ0]
                exact TensorialAt.zero (I := I) (F := E) hTens
      have hzero_mid
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hV : V x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        let Φ : ((p : M) -> TangentSpace I p) -> TangentSpace I x := fun Y =>
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => U p) Y (fun p : M => T p) x
        have hTens : TensorialAt I E Φ x :=
          CovariantDerivative.connectionRiemannCurvatureField_tensorial_middle
            (I := I) cov hcov U T x
        have hVmd : MDiffAt (T% fun p : M => V p) x :=
          (V.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        have hZmd : MDiffAt (T% fun p : M => Z0 p) x :=
          (Z0.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
        calc
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x
              = Φ (fun p : M => Z0 p) := by
                exact TensorialAt.pointwise (I := I) (F := E) hTens hVmd hZmd hV
          _ = 0 := by
                have hZ0 : (fun p : M => Z0 p) =
                    (0 : (p : M) → TangentSpace I p) := by
                  funext p
                  rfl
                change Φ (fun p : M => Z0 p) = 0
                rw [hZ0]
                exact TensorialAt.zero (I := I) (F := E) hTens
      have hzero_right
          (U V T : ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M -> Type _)) (hT : T x = 0) :
          connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => T p) x = 0 := by
        have hcong :=
          CovariantDerivative.connectionRiemannCurvatureField_congr_point
            (I := I) cov hcov U U V V T Z0 rfl rfl hT
        have hz :
            connectionRiemannCurvatureField (I := I) cov
              (fun p : M => U p) (fun p : M => V p) (fun p : M => Z0 p) x = 0 := by
          simp only [DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField,
            DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField]
          have hV0 :
              (fun y : M => (cov (fun p : M => Z0 p) y) (V y)) =
                fun y : M => 0 := by
            funext y
            have hzeroCov :
                cov (fun p : M => Z0 p) y = 0 := by
              change cov (0 : (p : M) -> TangentSpace I p) y = 0
              exact cov.isCovariantDerivativeOnUniv.zero
            simp [hzeroCov]
          have hU0 :
              (fun y : M => (cov (fun p : M => Z0 p) y) (U y)) =
                fun y : M => 0 := by
            funext y
            have hzeroCov :
                cov (fun p : M => Z0 p) y = 0 := by
              change cov (0 : (p : M) -> TangentSpace I p) y = 0
              exact cov.isCovariantDerivativeOnUniv.zero
            simp [hzeroCov]
          rw [hV0, hU0]
          have hzeroCov :
              cov (fun y : M => (0 : TangentSpace I y)) x = 0 := by
            change cov (0 : (y : M) -> TangentSpace I y) x = 0
            exact cov.isCovariantDerivativeOnUniv.zero
          have hzeroCovZ :
              cov (fun p : M => Z0 p) x = 0 := by
            change cov (0 : (p : M) -> TangentSpace I p) x = 0
            exact cov.isCovariantDerivativeOnUniv.zero
          rw [hzeroCov]
          rw [hzeroCovZ]
          simp
        exact hcong.trans hz
      have hDPx : DP x = 0 := by
        change (cov (fun q : M => P q) x) (D x) = 0
        exact hcovP D
      have hDQx : DQ x = 0 := by
        change (cov (fun q : M => Q q) x) (D x) = 0
        exact hcovQ D
      have hDRx : DR x = 0 := by
        change (cov (fun q : M => R q) x) (D x) = 0
        exact hcovR D
      have hPterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => (cov (fun q : M => P q) p) (D p))
            (fun p : M => Q p) (fun p : M => R p) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => DP p) (fun p : M => Q p) (fun p : M => R p) x = 0
        exact hzero_first DP Q R hDPx
      have hQterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => P p)
            (fun p : M => (cov (fun q : M => Q q) p) (D p))
            (fun p : M => R p) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => P p) (fun p : M => DQ p) (fun p : M => R p) x = 0
        exact hzero_mid P DQ R hDQx
      have hRterm :
          connectionRiemannCurvatureField (I := I) cov
            (fun p : M => P p) (fun p : M => Q p)
            (fun p : M => (cov (fun q : M => R q) p) (D p)) x = 0 := by
        change connectionRiemannCurvatureField (I := I) cov
          (fun p : M => P p) (fun p : M => Q p) (fun p : M => DR p) x = 0
        exact hzero_right P Q DR hDRx
      have hRcurvFun : (fun p : M => Rcurv p) =
          fun p : M => connectionRiemannCurvatureField (I := I) cov
            (fun q : M => P q) (fun q : M => Q q) (fun q : M => R q) p := rfl
      unfold curvCovDerivOpAt
      rw [hPterm, hQterm, hRterm, sub_zero, sub_zero, sub_zero]
      exact congrArg (fun S : (p : M) → TangentSpace I p => (cov S x) (D x))
        hRcurvFun.symm
    calc
      nablaRm04 (vec5 (I := I) D0 (P x) (Q x) (R x) W)
          =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov D Rm04 x (vec4 (I := I) (P x) (Q x) (R x) W) := by
            rw [← hD]
            rw [show vec5 (I := I) (D x) (P x) (Q x) (R x) W =
                Fin.cons (D x) (vec4 (I := I) (P x) (Q x) (R x) W) by
                rw [finCons_vec4_eq_vec5]]
            exact htotal
      _ =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 cov D Rm04 x
            (fun a : Fin 4 =>
              (match a with
                | ⟨0, _⟩ => P
                | ⟨1, _⟩ => Q
                | ⟨2, _⟩ => R
                | ⟨3, _⟩ => Wsec) x) := by
            rw [show vec4 (I := I) (P x) (Q x) (R x) W =
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) x) by
                funext a
                fin_cases a <;> simp [hWsec, vec4, DifferentialGeometry.Geometry.Curvature.vec4]]
      _ =
          mvfderiv (I := I)
            (fun p : M =>
              Rm04 p
                (fun a : Fin 4 =>
                  (match a with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) p))
            x (D x) -
          (∑ a : Fin 4,
            Rm04 x
              (Function.update
                (fun b : Fin 4 =>
                  (match b with
                    | ⟨0, _⟩ => P
                    | ⟨1, _⟩ => Q
                    | ⟨2, _⟩ => R
                    | ⟨3, _⟩ => Wsec) x) a
                ((cov
                  (fun p : M =>
                    (match a with
                      | ⟨0, _⟩ => P
                      | ⟨1, _⟩ => Q
                      | ⟨2, _⟩ => R
                      | ⟨3, _⟩ => Wsec) p) x) (D x)))) := heval
      _ = g.inner x W ((cov (fun p : M => Rcurv p) x) (D x)) := by
            rw [hderiv, hcorr]
            simp
      _ = g.inner x W (curvCovDerivOpAt (I := I) cov D P Q R x) := by
            rw [hop]
  have h1 :
      nablaRm04 (vec5 (I := I) A X Y Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Asec Xsec Ysec Zsec x) := by
    simpa [hXsec, hYsec, hZsec] using
      term_eq Asec A hAsec Xsec Ysec Zsec hcovX hcovY hcovZ
  have h2 :
      nablaRm04 (vec5 (I := I) X Y A Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Xsec Ysec Asec Zsec x) := by
    simpa [hAsec, hYsec, hZsec] using
      term_eq Xsec X hXsec Ysec Asec Zsec hcovY hcovA hcovZ
  have h3 :
      nablaRm04 (vec5 (I := I) Y A X Z W) =
        g.inner x W (curvCovDerivOpAt (I := I) cov Ysec Asec Xsec Zsec x) := by
    simpa [hAsec, hXsec, hZsec] using
      term_eq Ysec Y hYsec Asec Xsec Zsec hcovA hcovX hcovZ
  have hb :
      curvCovDerivOpAt (I := I) cov Asec Xsec Ysec Zsec x +
        curvCovDerivOpAt (I := I) cov Xsec Ysec Asec Zsec x +
          curvCovDerivOpAt (I := I) cov Ysec Asec Xsec Zsec x = 0 :=
    second_bianchi_levi_civita (I := I) cov
      (hcov := by
        dsimp [cov]
        exact leviCivitaConnection_contMDiffCovariantDerivative (I := I) g)
      (htor := by
        funext y
        exact leviCivitaConnection_isTorsionFree (I := I) g y)
      Asec.contMDiff Xsec.contMDiff Ysec.contMDiff Zsec.contMDiff
  have hinner :
      g.inner x W
        (curvCovDerivOpAt (I := I) cov Asec Xsec Ysec Zsec x +
          curvCovDerivOpAt (I := I) cov Xsec Ysec Asec Zsec x +
            curvCovDerivOpAt (I := I) cov Ysec Asec Xsec Zsec x) = 0 := by
    rw [hb, map_zero]
  rw [h1, h2, h3]
  simpa [add_assoc] using hinner

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem levi_civita_ricci_section_eq_riemann_trace
    (g : SmoothRiemannianMetric I M) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm13 : Tensor13Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm13Section (I := I) (M := M) cov
      hcov
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  have hRic13 : ricciTensorRealizesRm13Trace (I := I) Ric Rm13 := by
    intro y
    simp [Ric, Rm13,
      (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection_eq_trace
        (I := I) (M := M) cov hcov y)]
  have hRm13 : rm13RealizesConnection (I := I) cov Rm13 := by
    simpa [Rm13] using
      (rm13Section_realizes (I := I) (M := M) (cov := cov) (hcov := hcov))
  have hRm04 : rm04RealizesConnection (I := I) g cov Rm04 := by
    simpa [Rm04] using
      (rm04Section_realizes (I := I) (M := M) g (cov := cov) (hcov := hcov))
  let _ := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 2
  dsimp
  apply ContMDiffSection.ext
  intro y
  let basis := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) y
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g y k
        l (extChartAt I y y)
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g y basis gInv := by
    simpa [basis, gInv] using
      (Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g y)
  have hLower :
      Rm04LowersRm13At (I := I) g y (Rm13 y) (Rm04 y) :=
    rm04LowersRm13At_of_realizes (I := I) g cov Rm13 Rm04 hRm13 hRm04 y
  have hTrace :
      RicciRealizesRm04FirstTraceAt (I := I) (Ric y) (Rm04 y) gInv basis := by
    exact ricciFirstTraceAt_of_curvatureTensor_section (I := I) g basis gInv hinv
      Ric Rm13 Rm04 hRic13 hLower
  apply TensorField.Coordinates.ext0S_basis (I := I) basis
  intro slots
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply]
  rw [hslots]
  calc
    Ric y (vec2 (I := I) (basis (slots 0)) (basis (slots 1)))
        =
      ∑ i : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        ∑ j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            Rm04 y (vec4 (I := I) (basis i) (basis (slots 0))
              (basis (slots 1)) (basis j)) := by
        simpa using hTrace (slots 0) (slots 1)
    _ =
      metricTraceFirstTwo0SAt (I := I) g
        ((Rm04 y).domDomCongr covariantFourTracePerm)
        (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) := by
        rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        congr 1
    _ =
      metricTraceCovariantFourField (I := I) (M := M) g Rm04 y
        (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) := by
        simp [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0SAt]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_covariant_ricci_eq_riemann_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  dsimp
  intro A B C
  have hRicField : Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    simpa [cov, hcov, Rm04, Ric] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) g)
  have htrace :=
    nabla_metricTraceCovariantFourField (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      Rm04 basis gInv hinv A B C
  simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic, hRicField,
    finCons_vec4_eq_vec5] using htrace

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_second_covariant_ricci_eq_riemann_trace
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B C D : TangentSpace I x) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I)
        (M := M) cov hcov
    let nablaRm04 :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          4 cov hcov Rm04)
    let nabla2Rm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        5 cov nablaRm04 x
    let nablaRic :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov Ric)
    let nabla2Ric :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaRic x
    nabla2Ric (vec4 (I := I) A B C D) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2Rm04
          (Fin.cons A (vec5 (I := I) B (basis i) C D (basis j))) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I)
      (M := M) cov hcov
  let nablaRm04 :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        4 cov hcov Rm04)
  let nabla2Rm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov nablaRm04 x
  let nablaRic :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov Ric)
  let nabla2Ric :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaRic x
  let rmPerm : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) covariantFourTracePerm Rm04
  let nablaRmPerm : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1) :=
    TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (TensorNabla.Naturality.frontExtendEquiv covariantFourTracePerm) nablaRm04
  let traceInput : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (3 + 2) :=
    TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (traceNablaShuffle 2) nablaRmPerm
  let traceNablaRm : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
    metricTraceFirstTwoField (I := I) (M := M) g traceInput
  have hRm : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov Rm04 nablaRm04 := by
    exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 4 cov Rm04 _
  have hRmPerm : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov rmPerm nablaRmPerm := by
    exact TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I) cov covariantFourTracePerm
      Rm04 nablaRm04 hRm
  have hTrace : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov
        (metricTraceFirstTwoField (I := I) (M := M) g rmPerm) traceNablaRm := by
    exact nablaRealizes_metricTraceFirstTwo (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      rmPerm nablaRmPerm hRmPerm
  have hTraceField :
      metricTraceFirstTwoField (I := I) (M := M) g rmPerm =
        metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    apply ContMDiffSection.ext
    intro y
    rfl
  have hRicField : Ric = metricTraceCovariantFourField (I := I) (M := M) g Rm04 := by
    simpa [cov, hcov, Rm04, Ric] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) g)
  have hTraceRic : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric traceNablaRm := by
    rw [hRicField, ← hTraceField]
    exact hTrace
  have hCanRic : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric nablaRic := by
    exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 2 cov Ric _
  have hnablaRic : nablaRic = traceNablaRm :=
    TensorNabla.Naturality.totalNabla0SRealizes_unique (I := I) hCanRic hTraceRic
  have hmain :
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          3 cov nablaRic x (Fin.cons A (vec3 (I := I) B C D)) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2Rm04
            (Fin.cons A (vec5 (I := I) B (basis i) C D (basis j))) := by
    rw [hnablaRic]
    rw [show traceNablaRm = metricTraceFirstTwoField (I := I) (M := M) g traceInput
      from rfl]
    rw [nabla_metricTraceFirstTwo0S (s := 3) (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      traceInput basis gInv hinv A (vec3 (I := I) B C D)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply congrArg (fun z : Real => gInv i j * z)
    dsimp [traceInput]
    rw [TensorNabla.Naturality.totalNabla0SFun_domDomCongr (I := I)]
    rw [TensorField.Tensor0SSpace.domDomCongr_apply]
    dsimp [nablaRmPerm]
    rw [TensorNabla.Naturality.totalNabla0SFun_domDomCongr (I := I)]
    rw [TensorField.Tensor0SSpace.domDomCongr_apply]
    let e : Equiv.Perm (Fin 6) :=
      (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv covariantFourTracePerm)).trans
        (TensorNabla.Naturality.frontExtendEquiv (traceNablaShuffle 2))
    change nabla2Rm04
        ((Fin.cons A (metricTraceInput (I := I) (basis i) (basis j)
          (vec3 (I := I) B C D))) ∘ e) = _
    apply congrArg nabla2Rm04
    funext q
    fin_cases q
    · simp only [Function.comp_apply]
      change A = A
      rfl
    · simp only [Function.comp_apply]
      change B = B
      rfl
    · simp only [Function.comp_apply]
      change basis i = basis i
      rfl
    · simp only [Function.comp_apply]
      change C = C
      rfl
    · simp only [Function.comp_apply]
      change D = D
      rfl
    · simp only [Function.comp_apply]
      change basis j = basis j
      rfl
  simpa [cov, hcov, Rm04, Ric, nablaRm04, nabla2Rm04, nablaRic, nabla2Ric,
    metricTrace_finCons_vec3_eq_vec4] using hmain

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem levi_civita_second_covariant_riemann_symmetries
    (g : SmoothRiemannianMetric I M)
    {x : M} :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let nablaRm04 :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          4 cov hcov Rm04)
    let nabla2Rm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        5 cov nablaRm04 x
    (∀ A B X Y Z W : TangentSpace I x,
        nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W)) =
          -nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y W Z))) ∧
      (∀ A B X Y Z W : TangentSpace I x,
        nabla2Rm04 (Fin.cons A (vec5 (I := I) B Y X Z W)) =
          -nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W))) ∧
        ∀ A B X Y Z W : TangentSpace I x,
          nabla2Rm04 (Fin.cons A (vec5 (I := I) B X Y Z W)) =
            nabla2Rm04 (Fin.cons A (vec5 (I := I) B Z W X Y)) := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let nablaRm04 :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        4 cov hcov Rm04)
  let nabla2Rm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov nablaRm04 x
  dsimp
  constructor
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 1, 2, 4, 3] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (-1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).1
        (slots 0) (slots 1) (slots 2) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (-1 : Real) (by norm_num) hperm
        (vec5 (I := I) B X Y Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B X Y Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y W Z)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h
  constructor
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 2, 1, 3, 4] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (-1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).2.1
        (slots 0) (slots 2) (slots 1) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (-1 : Real) (by norm_num) hperm
        (vec5 (I := I) B Y X Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B Y X Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B Y X Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h
  · intro A B X Y Z W
    let σ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![0, 3, 4, 1, 2] (by decide)
    have hperm : ∀ y : M, ∀ slots : Fin 5 -> TangentSpace I y,
        nablaRm04 y slots =
          (1 : Real) * nablaRm04 y (fun q : Fin 5 => slots (σ q)) := by
      intro y slots
      rw [slots5_eq_vec5 (I := I) (fun q : Fin 5 => slots (σ q))]
      rw [slots5_eq_vec5 (I := I) slots]
      have h := (levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := y)).2.2
        (slots 0) (slots 1) (slots 2) (slots 3) (slots 4)
      simpa [nablaRm04, totalNabla0S_apply, σ, vec5, Equiv.ofBijective] using h
    obtain ⟨Asec, hAsec⟩ :=
      ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x A
    have h := nabla0SFun_perm (I := I)
      cov Asec nablaRm04 x σ (1 : Real) (by norm_num) hperm
        (vec5 (I := I) B X Y Z W)
    rw [slots5_eq_vec5 (I := I)
      (fun q : Fin 5 => vec5 (I := I) B X Y Z W (σ q))] at h
    have hleft := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B X Y Z W)
    have hright := totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      5 cov Asec nablaRm04 x (vec5 (I := I) B Z W X Y)
    rw [← hAsec]
    rw [hleft, hright]
    simpa [σ, vec5, Equiv.ofBijective] using h

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_bianchi_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    SecondBianchiAt (I := I) nablaRm04 ∧
      NablaRmSymmAt (I := I) nablaRm04 ∧
        NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  have hSecond : SecondBianchiAt (I := I) nablaRm04 := by
    simpa [cov, hcov, Rm04, nablaRm04] using
      levi_civita_second_bianchi (I := I) (M := M) g (x := x)
  have hSymm : NablaRmSymmAt (I := I) nablaRm04 := by
    simpa [cov, hcov, Rm04, nablaRm04] using
      levi_civita_covariant_riemann_symmetries (I := I) (M := M) g (x := x)
  have hTrace : NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
    simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic] using
      levi_civita_covariant_ricci_eq_riemann_trace (I := I) (M := M) g basis gInv hinv
  exact ⟨hSecond, hSymm, hTrace⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem levi_civita_bianchi_scalar_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Rm04 : Tensor04Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRm04 :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov Rm04 x
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    SecondBianchiAt (I := I) nablaRm04 ∧
      NablaRmSymmAt (I := I) nablaRm04 ∧
        NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic ∧
          DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := differential1FormFun (I := I) scalar x
  have hcore :
      SecondBianchiAt (I := I) nablaRm04 ∧
        NablaRmSymmAt (I := I) nablaRm04 ∧
          NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic := by
    simpa [cov, hcov, Rm04, Ric, nablaRm04, nablaRic] using
      levi_civita_bianchi_trace_identities (I := I) (M := M) g basis gInv hinv
  have hscalar :
      DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
    simpa [cov, hcov, Ric, scalar, nablaRic, dScalar] using
      scalar_curvature_differential_eq_ricci_trace (I := I) (M := M) g basis gInv hinv
  exact ⟨hcore.1, hcore.2.1, hcore.2.2, hscalar⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem exists_levi_civita_bianchi_trace_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv) :
    let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
    let hcov :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g
    let Ric : Tensor02Section (I := I) (M := M) :=
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M)
        cov hcov
    let scalar : M -> Real :=
      fun y => metricTracePair0SAt (I := I) g (Ric y)
    let nablaRic :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Ric x
    let dScalar := differential1FormFun (I := I) scalar x
    ∃ nablaRm04 :
        TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x,
      SecondBianchiAt (I := I) nablaRm04 ∧
        NablaRmSymmAt (I := I) nablaRm04 ∧
          NablaRicTraceAt (I := I) basis gInv nablaRm04 nablaRic ∧
            DScalarTraceAt (I := I) basis gInv nablaRic dScalar := by
  classical
  let cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Rm04 : Tensor04Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section (I := I) g cov hcov
  let Ric : Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRm04 :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov Rm04 x
  refine ⟨nablaRm04, ?_⟩
  simpa [cov, hcov, Rm04, Ric, scalar, nablaRm04] using
    levi_civita_bianchi_scalar_trace_identities (I := I) (M := M) g basis gInv hinv

end DifferentialGeometry.Geometry.Curvature.Metric

end

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [completeSpaceE : CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

include completeSpaceE in
noncomputable def metricCov (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M -> Type _) :=
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricCov_smooth (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (metricCov (I := I) (M := M) g) ∞ := by
  simpa [metricCov] using
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g

omit [SigmaCompactSpace M] [T2Space M] in
omit completeSpaceE in
theorem metricCov_congr_nhds
    (g : SmoothRiemannianMetric I M)
    {Y Y' : (y : M) → TangentSpace I y} {x : M}
    (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (hY' : MDifferentiableAt I I.tangent (T% Y') x)
    (hEq : Y =ᶠ[nhds x] Y') :
    (metricCov (I := I) (M := M) g).toFun Y x =
      (metricCov (I := I) (M := M) g).toFun Y' x := by
  exact (metricCov (I := I) (M := M) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hY hY' Filter.univ_mem hEq

noncomputable def metricRm13At (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor13At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvatureAt
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x

noncomputable def metricRm04At (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor04At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
    (I := I) g
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x

noncomputable def metricRicciAt (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciCurvatureAt
    (I := I)
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x

noncomputable def metricScalarAt (g : SmoothRiemannianMetric I M) (x : M) :
    Real :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
    (metricRicciAt (I := I) (M := M) g x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricRicciAt_eq_trace (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) g x
      = DifferentialGeometry.Geometry.Curvature.ricciFromRm13At
          (metricRm13At (I := I) (M := M) g x) := rfl

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricScalarAt_def (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt (I := I) g x
      = DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
          (metricRicciAt (I := I) (M := M) g x) := rfl

noncomputable def metricRm04 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section
    (I := I) g (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

noncomputable def metricRm13 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm13Section
    (I := I) (M := M) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

noncomputable def metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) : Real :=
  tensor04StandardAt (I := I) (M := M)
    (metricRm04At (I := I) (M := M) g x) X Y Z W

noncomputable def metricRicci (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor02Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
    (I := I) (M := M) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

noncomputable def metricNablaRic (g : SmoothRiemannianMetric I M) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 (metricCov (I := I) (M := M) g)
      (metricCov_smooth (I := I) (M := M) g)
      (metricRicci (I := I) (M := M) g))

noncomputable def metricNabla2Ric (g : SmoothRiemannianMetric I M) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    3 (metricCov (I := I) (M := M) g) (metricNablaRic (I := I) (M := M) g)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      3 (metricCov (I := I) (M := M) g)
      (metricCov_smooth (I := I) (M := M) g)
      (metricNablaRic (I := I) (M := M) g))

omit [SigmaCompactSpace M] in
@[simp] theorem metricRm04_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 (I := I) (M := M) g x =
      metricRm04At (I := I) (M := M) g x := by
  simp [metricRm04, metricRm04At]

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem metricRm04StandardAt_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M) g x X Y Z W =
      metricRm04At (I := I) (M := M) g x (vec4 X Y Z W) := by
  rfl

noncomputable def metricRm04LastDualAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z : TangentSpace I x) :
    Module.Dual Real (TangentSpace I x) where
  toFun W := metricRm04StandardAt (I := I) (M := M) g x X Y Z W
  map_add' W W' := by
    have h :=
      (metricRm04At (I := I) (M := M) g x).map_update_add
        (vec4 (I := I) X Y Z 0) (3 : Fin 4) W W'
    change
      metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) X Y Z (W + W')) =
        metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) X Y Z W) +
          metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) X Y Z W')
    have hupdate (V : TangentSpace I x) :
        Function.update (vec4 (I := I) X Y Z 0) (3 : Fin 4) V =
          vec4 (I := I) X Y Z V := by
      funext i
      fin_cases i <;> rfl
    rw [hupdate, hupdate, hupdate] at h
    exact h
  map_smul' c W := by
    have h :=
      (metricRm04At (I := I) (M := M) g x).map_update_smul
        (vec4 (I := I) X Y Z 0) (3 : Fin 4) c W
    change
      metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) X Y Z (c • W)) =
        c * metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) X Y Z W)
    have hupdate (V : TangentSpace I x) :
        Function.update (vec4 (I := I) X Y Z 0) (3 : Fin 4) V =
          vec4 (I := I) X Y Z V := by
      funext i
      fin_cases i <;> rfl
    rw [hupdate, hupdate] at h
    simpa only [smul_eq_mul] using h

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem metricRm04LastDualAt_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04LastDualAt (I := I) (M := M) g x X Y Z W =
      metricRm04StandardAt (I := I) (M := M) g x X Y Z W := by
  rfl

omit [SigmaCompactSpace M] in
@[simp] theorem metricRm13_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm13 (I := I) (M := M) g x =
      metricRm13At (I := I) (M := M) g x := by
  simp [metricRm13, metricRm13At]

omit [SigmaCompactSpace M] in
@[simp] theorem metricRicci_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicci (I := I) (M := M) g x =
      metricRicciAt (I := I) (M := M) g x := by
  simp [metricRicci, metricRicciAt]

include completeSpaceE in
noncomputable def metricCurvatureSections
    (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureSections (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) g where
  rm13 := metricRm13 (I := I) (M := M) g
  rm04 := metricRm04 (I := I) (M := M) g
  ricci := metricRicci (I := I) (M := M) g
  rm13Realizes := by
    simpa [metricRm13, metricCov] using
      (DifferentialGeometry.Geometry.Curvature.rm13Section_realizes (I := I) (M := M)
        (cov := metricCov (I := I) (M := M) g)
        (hcov := metricCov_smooth (I := I) (M := M) g))
  rm04Realizes := by
    simpa [metricRm04, metricCov] using
      (DifferentialGeometry.Geometry.Curvature.rm04Section_realizes (I := I) (M := M) g
        (cov := metricCov (I := I) (M := M) g)
        (hcov := metricCov_smooth (I := I) (M := M) g))
  ricciRealizes := by
    intro x
    simp [metricRicci, metricRm13]

omit [SigmaCompactSpace M] in
theorem metricScalar_smooth
    (g : SmoothRiemannianMetric I M) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => metricScalarAt (I := I) (M := M) g x) := by
  simpa [metricScalarAt] using
    DifferentialGeometry.Geometry.Connection.MetricTrace.trace02_smooth (I := I) (M := M) g
      (metricRicci (I := I) (M := M) g)

omit [SigmaCompactSpace M] in
theorem metricRicci_divergence
    (g : SmoothRiemannianMetric I M) (x : M) (Y : TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g (metricNablaRic g x)
        (fun _ : Fin 1 => Y) =
      (1 / 2 : Real) * differential1FormFun (I := I) (metricScalarAt g) x
        (fun _ : Fin 1 => Y) := by
  classical
  let b := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv := fun i j => Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
    (I := I) g x i j (extChartAt I x x)
  have hinv := Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
    (I := I) g x
  obtain ⟨nRm, hsecond, hsymm, hRic, hscalar⟩ :=
    Curvature.Metric.exists_levi_civita_bianchi_trace_identities (I := I) g b gInv hinv
  have hcontract := contractOfSecond (I := I) b gInv nRm _ _ hsymm hRic hscalar
    (hinv.symmetric (I := I) g x b gInv)
  have hbianchi := contracted_bianchi_of_second (I := I) b gInv nRm _ _
    hcontract hsecond
  have hScalar : metricScalarAt (I := I) g =
      fun y : M => metricTracePair0SAt (I := I) g (metricRicci g y) := by
    funext y
    rw [metricRicci_apply, metricScalarAt_def]
  rw [hScalar, metricTraceFirstTwo0SAt_eq_sum_basis g b gInv hinv]
  simpa only [metricTrace0S2InBasis,
    RicciIdentity.OneForm.metricTraceInput_one_eq_vec3,
    metricNablaRic, metricRicci, metricCov, totalNabla0S_apply] using hbianchi Y

omit [SigmaCompactSpace M] in
theorem metricScalar_const_of_dScalar_zero
    [I.Boundaryless] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hzero : ∀ x : M, ∀ X : TangentSpace I x,
      DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
          (fun y : M => metricScalarAt (I := I) (M := M) g y)
          x (fun _ : Fin 1 => X) = 0) :
    ∃ R0 : Real, ∀ x : M,
      metricScalarAt (I := I) (M := M) g x = R0 := by
  classical
  let scalar : M -> Real := fun y => metricScalarAt (I := I) (M := M) g y
  have hmdiff : MDifferentiable I 𝓘(Real, Real) scalar :=
    (metricScalar_smooth (I := I) (M := M) g).mdifferentiable (by simp)
  have hmf_zero : ∀ x : M, mfderiv I 𝓘(Real, Real) scalar x = 0 := by
    intro x
    ext X
    have hx := hzero x X
    rw [DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv] at hx
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv] at hx
    simpa [scalar] using hx
  have hloc : IsLocallyConstant scalar :=
    DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero (I := I) hmdiff hmf_zero
  by_cases hne : Nonempty M
  · let x0 : M := Classical.choice hne
    refine ⟨scalar x0, ?_⟩
    intro x
    let : PreconnectedSpace M := inferInstance
    exact hloc.apply_eq_of_preconnectedSpace x x0
  · refine ⟨0, ?_⟩
    intro x
    exact False.elim (hne ⟨x⟩)

omit [SigmaCompactSpace M] in
theorem nablaRic_ein3
    (g : SmoothRiemannianMetric I M)
    (hEin : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRicciAt (I := I) (M := M) g x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / 3) * g.inner x v w)
    (x : M) :
    let cov := metricCov (I := I) (M := M) g
    let Ric := metricRicci (I := I) (M := M) g
    let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
    let nablaRic := totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric x
    let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
    ∀ A B C : TangentSpace I x,
      nablaRic (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / 3 : Real) * dScalar (fun _ : Fin 1 => A) * g.inner x B C := by
  classical
  dsimp
  intro A B C
  let cov := metricCov (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
  let f3 : M -> Real := fun y : M => (1 / 3 : Real) * scalar y
  let hscalar : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) scalar :=
    metricScalar_smooth (I := I) (M := M) g
  have hf3 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f3 := by
    exact contMDiff_const.mul hscalar
  let := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 1)
  let dScalarSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    DifferentialGeometry.Geometry.Operator.duSec (I := I) scalar hscalar
  let df3 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 1)
      (fun _ : M => (1 / 3 : Real)) contMDiff_const dScalarSec
  let metricSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    MetricCompatibility.Tensor.metricTensorField (I := I) g
  let smulSec : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
      f3 hf3 metricSec
  have hdf3 : ∀ y : M, ∀ v : TangentSpace I y,
      df3 y (fun _ : Fin 1 => v) = mvfderiv (I := I) f3 y v := by
    intro y v
    have hf_y : MDifferentiableAt I 𝓘(Real, Real) scalar y :=
      hscalar.contMDiffAt.mdifferentiableAt (by simp)
    have hconst := DifferentialGeometry.mvfderiv_const_mul
      (I := I) (c := (1 / 3 : Real)) (f := scalar) (x := y) hf_y
    have hv := DFunLike.congr_fun hconst v
    calc
      df3 y (fun _ : Fin 1 => v)
          = (1 / 3 : Real) *
              DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar y
                (fun _ : Fin 1 => v) := by
            simp [df3, dScalarSec]
      _ = (1 / 3 : Real) * mvfderiv (I := I) scalar y v := by
            rw [DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv]
       _ = mvfderiv (I := I) f3 y v := by
             simpa [f3, Pi.smul_apply, smul_eq_mul] using hv.symm
  have hRicEq : Ric = smulSec := by
    apply DFunLike.ext
    intro y
    apply ContinuousMultilinearMap.ext
    intro slots
    have hslots : slots = DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0)
      (slots 1) := by
      funext i
      fin_cases i <;> rfl
    have hEin_y := hEin y (slots 0) (slots 1)
    rw [hslots]
    change metricRicciAt (I := I) (M := M) g y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0) (slots 1)) =
      f3 y * metricSec y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (slots 0) (slots 1))
    simpa [Ric, smulSec, metricSec, f3, scalar, metricRicci_apply,
      smul_eq_mul, MetricCompatibility.Tensor.metricTensorField_apply, DifferentialGeometry.Geometry.Curvature.vec2,
        div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hEin_y
  let := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundleFiber (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundle_vector (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (s := 2)
  let := TensorField.tensor0SBundle_smooth (𝕜 := Real) (E := E) (H := H)
    (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let slots : Fin 2 -> TangentSpace I x := DifferentialGeometry.Geometry.Curvature.vec2 (I := I) B
    C
  have hreal :=
    MetricCompatibility.Tensor.nabla_smul_metric (I := I) (M := M) cov g
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) g)
      f3 hf3 df3 hdf3
  have happly :=
    TotalNabla0SRealizes.apply (I := I) hreal X x slots
  have hsection :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X smulSec x slots
  have htot :
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov smulSec x (Fin.cons (X x) slots) := by
    calc
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots)
          =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov X smulSec x slots := by
          exact happly
      _ =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 cov smulSec x (Fin.cons (X x) slots) := by
          exact hsection.symm
  have hslots3 : Fin.cons A slots = DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B
    C := by
    funext i
    fin_cases i <;> rfl
  have hslots3X : Fin.cons (X x) slots = DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B
    C := by
    rw [hX, hslots3]
  have hprodEval :
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) =
        (1 / 3 : Real) *
          DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
            (fun _ : Fin 1 => A) * g.inner x B C := by
    change (Bundle.continuousMultilinearMap.productFun
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x (df3 x))
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricSec x)))
        (Fin.cons (X x) slots) =
      (1 / 3 : Real) *
        DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
          (fun _ : Fin 1 => A) * g.inner x B C
    rw [Bundle.continuousMultilinearMap.product_fun_apply]
    have hleft :
        Fin.cons (X x) slots ∘ Fin.castAdd 2 =
          fun _ : Fin 1 => A := by
      funext i
      fin_cases i
      exact hX
    have hright :
        Fin.cons (X x) slots ∘ Fin.natAdd 1 = slots := by
      funext i
      fin_cases i <;> rfl
    rw [hleft, hright]
    simp only [df3, TensorField.Coordinates.tensor0SField_smulByFun_apply]
    change ((1 / 3 : Real) * dScalarSec x (fun _ : Fin 1 => A)) * metricSec x slots = _
    simp [dScalarSec, metricSec, slots, DifferentialGeometry.Geometry.Curvature.vec2, mul_assoc]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov Ric x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C)
        =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 cov smulSec x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) := by
          rw [hRicEq]
    _ =
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
          (E := TangentSpace I) (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
          df3 metricSec) x (Fin.cons (X x) slots) := by
          rw [← hslots3X, ← htot]
    _ =
      (1 / 3 : Real) *
        DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
          (fun _ : Fin 1 => A) * g.inner x B C := hprodEval

omit [SigmaCompactSpace M] in
theorem dScalar_zero_ein3_at
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (gInv : Fin 3 -> Fin 3 -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (hEin : ∀ y : M, ∀ v w : TangentSpace I y,
      metricRicciAt (I := I) (M := M) g y
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g y / 3) * g.inner y v w) :
    let scalar := fun y : M => metricScalarAt (I := I) (M := M) g y
    let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
    ∀ X : TangentSpace I x, dScalar (fun _ : Fin 1 => X) = 0 := by
  classical
  dsimp
  intro X
  let cov := metricCov (I := I) (M := M) g
  let hcov :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  let Ric : DifferentialGeometry.Geometry.Curvature.Tensor02Section (I := I) (M := M) :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection (I := I) (M := M) cov
      hcov
  let scalar : M -> Real :=
    fun y => DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g (Ric y)
  let nablaRic :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov Ric x
  let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I) scalar x
  obtain ⟨nablaRm04, hsecond, hRmSymm, hRicTrace, hScalar⟩ :=
    DifferentialGeometry.Geometry.Curvature.Metric.exists_levi_civita_bianchi_trace_identities (I := I) (M := M) g basis gInv hinv
  have hInv : ∀ i j : Fin 3, gInv i j = gInv j i :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv
  have hEinNabla : ∀ A B C : TangentSpace I x,
      nablaRic (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / 3 : Real) * dScalar (fun _ : Fin 1 => A) * g.inner x B C := by
    change ∀ A B C : TangentSpace I x,
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g) x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) A B C) =
        (1 / 3 : Real) *
          DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
            (fun y : M => metricScalarAt (I := I) (M := M) g y) x
            (fun _ : Fin 1 => A) * g.inner x B C
    exact nablaRic_ein3 (I := I) (M := M) g hEin x
  have hNablaSymm : DifferentialGeometry.Geometry.Curvature.NablaRicSymmAt (I := I) nablaRic := by
    intro A B C
    rw [hEinNabla A B C, hEinNabla A C B]
    rw [g.symm x C B]
  have hcontract :
      DifferentialGeometry.Geometry.Curvature.ContractedBianchiOfSecondAt (I := I) basis gInv
        nablaRm04
        nablaRic dScalar :=
    DifferentialGeometry.Geometry.Curvature.contractOfSecond (I := I) basis gInv nablaRm04
      nablaRic dScalar hRmSymm hRicTrace hScalar hInv
  have hBianchi : DifferentialGeometry.Geometry.Curvature.ContractedBianchiAt (I := I) basis gInv
    nablaRic
      dScalar :=
    DifferentialGeometry.Geometry.Curvature.contracted_bianchi_of_second (I := I) basis gInv
      nablaRm04
      nablaRic dScalar hcontract hsecond
  exact DifferentialGeometry.Geometry.Curvature.dR_zero_nablaEin3 (I := I) (M := M) g basis gInv
    hinv
    nablaRic dScalar hBianchi hEinNabla X

omit [SigmaCompactSpace M] in
theorem metricRicciSymm
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (i j : Idx) :
    metricRicciAt (I := I) (M := M) g x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) =
      metricRicciAt (I := I) (M := M) g x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis j) (basis i)) := by
  let K := metricCurvatureSections (I := I) (M := M) g
  have hLower :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x
        (metricRm13 (I := I) (M := M) g x)
        (metricRm04 (I := I) (M := M) g x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) g (metricCov (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hTrace :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (metricRicciAt (I := I) (M := M) g x)
        (metricRm04At (I := I) (M := M) g x) gInv basis := by
    have hTrace' :=
      DifferentialGeometry.Geometry.Curvature.ricciFirstTraceAt_of_curvatureTensor_section
        (I := I) g basis gInv hinv
        (metricRicci (I := I) (M := M) g)
        (metricRm13 (I := I) (M := M) g)
        (metricRm04 (I := I) (M := M) g)
        K.ricciRealizes hLower
    simpa using hTrace'
  have hcov1 :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (1 : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) g
  have hPair :
      ∀ X Y Z W : TangentSpace I x,
        metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) =
          metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) Z W X Y) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes
        (x := x))
  have hOutput :
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I)
        (metricRm04At (I := I) (M := M) g x) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes
        (x := x))
  have hInput :
      ∀ X Y Z W : TangentSpace I x,
        metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) Y X Z W) =
          -metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes
        (x := x))
  exact
    DifferentialGeometry.Geometry.Curvature.ricciSymm_of_rm04 (I := I) basis gInv
      (metricRicciAt (I := I) (M := M) g x)
      (metricRm04At (I := I) (M := M) g x)
      hTrace hPair hOutput hInput
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv) i j

omit [SigmaCompactSpace M] in
theorem metricRicciAt_symm
    (g : SmoothRiemannianMetric I M) (x : M)
    (U V : TangentSpace I x) :
    metricRicciAt (I := I) (M := M) g x (vec2 U V) =
      metricRicciAt (I := I) (M := M) g x (vec2 V U) := by
  classical
  let basis := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis
    (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E →
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x x)
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv := by
    simpa [basis, gInv] using
      (Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g x)
  have hcomp :
      ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        metricRicciAt (I := I) (M := M) g x (vec2 (basis i) (basis j)) =
          metricRicciAt (I := I) (M := M) g x (vec2 (basis j) (basis i)) := by
    intro i j
    exact metricRicciSymm (I := I) (M := M) g basis gInv hinv i j
  exact
    DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_two_symm_of_coordFrame
      (I := I) basis (metricRicciAt (I := I) (M := M) g x) hcomp U V

omit [SigmaCompactSpace M] in
theorem metricNablaSymm
    (g : SmoothRiemannianMetric I M) (x : M) :
    NablaRicSymmAt (I := I)
      (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g) x) := by
  classical
  intro A B C
  obtain ⟨X, hX⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x A
  have hRicSymm :
      ∀ y : M, ∀ U V : TangentSpace I y,
        metricRicci (I := I) (M := M) g y
            (fun q : Fin 2 => if q = 0 then U else V) =
          metricRicci (I := I) (M := M) g y
            (fun q : Fin 2 => if q = 0 then V else U) := by
    intro y U V
    let basis := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis
      (I := I) y
    let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E →
        DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
      fun i j =>
        DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
          (I := I) g y i j (extChartAt I y y)
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g y basis gInv := by
      simpa [basis, gInv] using
        (Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
          (I := I) g y)
    have hcomp :
        ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
          metricRicci (I := I) (M := M) g y
              (fun q : Fin 2 => if q = 0 then basis i else basis j) =
            metricRicci (I := I) (M := M) g y
              (fun q : Fin 2 => if q = 0 then basis j else basis i) := by
      intro i j
      change metricRicciAt (I := I) (M := M) g y
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) =
        metricRicciAt (I := I) (M := M) g y
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis j) (basis i))
      exact metricRicciSymm (I := I) (M := M) g basis gInv hinv i j
    exact
      DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_two_symm_of_coordFrame
        (I := I) basis (metricRicci (I := I) (M := M) g y) hcomp U V
  have hsymm :=
    DifferentialGeometry.Geometry.Coordinates.NablaComponents.nabla0SFun_two_symm_of_symm
      (I := I) (metricCov (I := I) (M := M) g) X
      (metricRicci (I := I) (M := M) g) x hRicSymm B C
  have hleft :=
    totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (metricCov (I := I) (M := M) g) X
      (metricRicci (I := I) (M := M) g) x (vec2 (I := I) B C)
  have hright :=
    totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (metricCov (I := I) (M := M) g) X
      (metricRicci (I := I) (M := M) g) x (vec2 (I := I) C B)
  rw [← hX]
  rw [show vec3 (I := I) (X x) B C = Fin.cons (X x) (vec2 (I := I) B C) by
    ext q
    fin_cases q <;> rfl]
  rw [show vec3 (I := I) (X x) C B = Fin.cons (X x) (vec2 (I := I) C B) by
    ext q
    fin_cases q <;> rfl]
  rw [hleft, hright]
  exact hsymm

omit [SigmaCompactSpace M] in
theorem metricNablaRic_last_two_symm
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C : TangentSpace I x) :
    metricNablaRic (I := I) (M := M) g x (vec3 A B C) =
      metricNablaRic (I := I) (M := M) g x (vec3 A C B) := by
  change
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g) x
        (vec3 A B C) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (metricCov (I := I) (M := M) g) (metricRicci (I := I) (M := M) g) x
        (vec3 A C B)
  exact metricNablaSymm (I := I) (M := M) g x A B C

omit [SigmaCompactSpace M] in
theorem metricNabla2Ric_last_two_symm
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C D : TangentSpace I x) :
    metricNabla2Ric (I := I) (M := M) g x (vec4 A B C D) =
      metricNabla2Ric (I := I) (M := M) g x (vec4 A B D C) := by
  classical
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hfield :
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
          (metricNablaRic (I := I) (M := M) g) =
        metricNablaRic (I := I) (M := M) g := by
    apply DFunLike.ext _ _
    intro y
    apply TensorField.tensor0SSpace_ext (I := I) 3 y
    intro slots
    rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply]
    change metricNablaRic (I := I) (M := M) g y (slots ∘ e) =
      metricNablaRic (I := I) (M := M) g y slots
    have hleft : slots ∘ e = vec3 (slots 0) (slots 2) (slots 1) := by
      funext q
      fin_cases q <;> rfl
    have hright : slots = vec3 (slots 0) (slots 1) (slots 2) := by
      funext q
      fin_cases q <;> rfl
    rw [hleft, hright]
    exact (metricNablaRic_last_two_symm (I := I) (M := M) g y
      (slots 0) (slots 1) (slots 2)).symm
  have hcongr := TensorNabla.Naturality.totalNabla0SFun_domDomCongr
    (I := I) (metricCov (I := I) (M := M) g) e
    (metricNablaRic (I := I) (M := M) g) x
  rw [hfield] at hcongr
  change
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 (metricCov (I := I) (M := M) g)
          (metricNablaRic (I := I) (M := M) g) x (vec4 A B C D) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 (metricCov (I := I) (M := M) g)
          (metricNablaRic (I := I) (M := M) g) x (vec4 A B D C)
  have happly := congrArg (fun T : TensorField.Tensor0SSpace 4 I x => T (vec4 A B C D)) hcongr
  rw [TensorField.Tensor0SSpace.domDomCongr_apply] at happly
  have hslots :
      (fun q => vec4 A B C D (TensorNabla.Naturality.frontExtendEquiv e q)) = vec4 A B D C := by
    funext q
    fin_cases q <;> rfl
  rw [hslots] at happly
  exact happly

omit [SigmaCompactSpace M] in
theorem metricRicci_apply_eq_sum_metricRm04StandardAt_of_orthonormal_basis
    (g : SmoothRiemannianMetric I M) {m : Nat} {x : M}
    (basis : Module.Basis (Fin (m + 1)) Real (TangentSpace I x))
    (hON : forall a b,
      g.inner x (basis a) (basis b) = if a = b then 1 else 0)
    {T : TangentSpace I x} {E : Fin m -> TangentSpace I x}
    (h0 : basis 0 = T)
    (hSucc : forall i : Fin m, basis i.succ = E i) :
    metricRicci (I := I) (M := M) g x (vec2 (I := I) T T) =
      ∑ i, metricRm04StandardAt (I := I) (M := M) g x (E i) T T (E i) := by
  classical
  let K := metricCurvatureSections (I := I) (M := M) g
  have hLower :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) g x
        (metricRm13 (I := I) (M := M) g x)
        (metricRm04 (I := I) (M := M) g x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) g (metricCov (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.rm13Realizes K.rm04Realizes x
  have hTrace :=
    DifferentialGeometry.Geometry.Curvature.ricci_apply_eq_sum_riemannCurvature_diag_of_orthonormal
      (I := I) (M := M) (Idx := Fin (m + 1)) g basis
      (metricRicci (I := I) (M := M) g)
      (metricRm13 (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g)
      K.ricciRealizes hLower hON
      (0 : Fin (m + 1)) (0 : Fin (m + 1))
  have hTraceSplit :
      metricRicci (I := I) (M := M) g x
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis 0) (basis 0)) =
        metricRm04 (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis 0) (basis 0) (basis 0)
              (basis 0)) +
          ∑ i : Fin m,
            metricRm04 (I := I) (M := M) g x
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (basis i.succ) (basis 0) (basis 0) (basis i.succ)) := by
    simpa [Fin.sum_univ_succ] using hTrace
  have hInput :
      forall X Y Z W : TangentSpace I x,
        metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) Y X Z W) =
          -metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes
        (x := x))
  have hzero :
      metricRm04 (I := I) (M := M) g x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis 0) (basis 0) (basis 0)
            (basis 0)) =
        0 := by
    have hself :
        metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis 0) (basis 0) (basis 0)
              (basis 0)) =
          -metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis 0) (basis 0) (basis 0)
              (basis 0)) :=
      hInput (basis 0) (basis 0) (basis 0) (basis 0)
    have hzeroAt :
        metricRm04At (I := I) (M := M) g x
            (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis 0) (basis 0) (basis 0)
              (basis 0)) =
          0 := by
      linarith
    simpa [metricRm04_apply] using hzeroAt
  have hTail := hTraceSplit
  rw [hzero, zero_add] at hTail
  simpa [h0, hSucc, metricRm04_apply, metricRm04StandardAt_apply,
    vec2, vec4, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.vec4] using hTail

omit [SigmaCompactSpace M] in
theorem metricRicci_velocity_eq_sum_inner_curv_frame
    (g : SmoothRiemannianMetric I M) {m : Nat} {x : M}
    (basis : Module.Basis (Fin (m + 1)) Real (TangentSpace I x))
    (hON : forall a b,
      g.inner x (basis a) (basis b) = if a = b then 1 else 0)
    {T : TangentSpace I x} {E : Fin m -> TangentSpace I x}
    (h0 : basis 0 = T)
    (hSucc : forall i : Fin m, basis i.succ = E i) :
    metricRicci (I := I) (M := M) g x (vec2 (I := I) T T) =
      ∑ i, g.inner x
        (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
          (metricRm04LastDualAt (I := I) (M := M) g x (E i) T T))
        (E i) := by
  rw [metricRicci_apply_eq_sum_metricRm04StandardAt_of_orthonormal_basis
    (I := I) (M := M) g basis hON h0 hSucc]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rfl

end DifferentialGeometry.Geometry.Curvature

end
