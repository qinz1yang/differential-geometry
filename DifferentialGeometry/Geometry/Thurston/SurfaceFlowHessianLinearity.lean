module

public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Thurston.SurfaceFlowCovariantCommutator

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

theorem hessFun_add_mul_add_const (g : SmoothRiemannianMetric I M) {u w : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (β c : ℝ) (x : M)
    (a b : TangentSpace I x) :
    hessFun g (fun y => u y + β * w y + c) x a b =
      hessFun g u x a b + β * hessFun g w x a b := by
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u y + β * w y + c) :=
    (hu.add (contMDiff_const.mul hw)).add contMDiff_const
  rw [← covStep_duSec_apply_vec g _ hF, ← covStep_duSec_apply_vec g u hu,
    ← covStep_duSec_apply_vec g w hw]
  have hfield : duSec (fun y => u y + β * w y + c) hF = duSec u hu + β • duSec w hw := by
    refine ContMDiffSection.ext fun y => ?_
    refine tensor0SSpace_ext (I := I) 1 y fun s => ?_
    have hs : s = ![s 0] := by funext i; fin_cases i; rfl
    change duSec _ hF y s = (duSec u hu y + β • duSec w hw y) s
    rw [hs, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, duSec_apply_vec, duSec_apply_vec,
      duSec_apply_vec]
    have hmu : MDifferentiableAt I 𝓘(ℝ, ℝ) u y := (hu y).mdifferentiableAt (by simp)
    have hmw : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => β * w y) y :=
      mdifferentiableAt_const.mul ((hw y).mdifferentiableAt (by simp))
    have hmuw : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => u y + β * w y) y := hmu.add hmw
    rw [mvfderiv_fun_add hmuw mdifferentiableAt_const, mvfderiv_fun_add hmu hmw,
      mvfderiv_const_mul I β ((hw y).mdifferentiableAt (by simp)), mvfderiv_const]
    simp
  rw [hfield, covStep_add, covStep_smul]
  rfl

theorem hessFun_mul_add_const (g : SmoothRiemannianMetric I M) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (β c : ℝ) (x : M) (a b : TangentSpace I x) :
    hessFun g (fun y => β * w y + c) x a b = β * hessFun g w x a b := by
  have h := hessFun_add_mul_add_const g (contMDiff_const (c := (0 : ℝ))) hw β c x a b
  have h0 : hessFun g (fun _ : M => (0 : ℝ)) x a b = 0 := by
    have h1 := hessFun_smul g 0 w
    rw [zero_smul, zero_smul] at h1
    have h2 : (fun _ : M => (0 : ℝ)) = (0 : M → ℝ) := rfl
    rw [h2, h1]
    rfl
  simp only [zero_add] at h
  rw [h, h0, zero_add]

end DifferentialGeometry.Geometry
