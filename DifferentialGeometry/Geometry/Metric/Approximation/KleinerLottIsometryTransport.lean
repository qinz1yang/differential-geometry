module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.MetricGeometry

section RealLine

variable (Y : Type*) [MetricSpace Y]

def realProdFinOneIsometry : WithLp 2 (ℝ × Y) ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 1) × Y) where
  toFun z := WithLp.toLp 2 (EuclideanSpace.single 0 z.fst, z.snd)
  invFun z := WithLp.toLp 2 (z.fst 0, z.snd)
  left_inv z := by simp; rfl
  right_inv z := by
    have h : EuclideanSpace.single (0 : Fin 1) (z.fst 0) = z.fst := by
      ext i
      fin_cases i
      simp
    simp [h]; rfl
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    rw [WithLp.prod_dist_eq_add (by norm_num), WithLp.prod_dist_eq_add (by norm_num)]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [PiLp.dist_single_same]

end RealLine

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.MetricGeometry.KleinerLottApprox

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
variable {p : X} {q : Y} {δ : ℝ}

def mapTargetIsometry (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Z) :
    KleinerLottApprox p (e q) δ where
  error_pos := f.error_pos
  error_lt_one := f.error_lt_one
  toFun x := e (f.toFun x)
  basepoint := congrArg e f.basepoint
  distortion x hx y hy := by
    simpa only [e.dist_eq] using f.distortion x hx y hy
  coverage z hz := by
    have hd : dist (e.symm z) q = dist z (e q) := by
      rw [← e.dist_eq, e.apply_symm_apply]
    have hh := f.coverage (e.symm z) (by rwa [hd])
    rw [← Metric.infDist_image e.isometry, e.apply_symm_apply, Set.image_image] at hh
    exact hh

theorem mapTargetIsometry_apply (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Z) (x : X) :
    (f.mapTargetIsometry e).toFun x = e (f.toFun x) := rfl

def mapTargetIsometryAt (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Z)
    (z : Z) (he : e q = z) : KleinerLottApprox p z δ where
  error_pos := f.error_pos
  error_lt_one := f.error_lt_one
  toFun x := e (f.toFun x)
  basepoint := by rw [f.basepoint, he]
  distortion := (f.mapTargetIsometry e).distortion
  coverage y hy := (f.mapTargetIsometry e).coverage y (by rwa [he])

theorem mapTargetIsometryAt_apply (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Z)
    (z : Z) (he : e q = z) (x : X) :
    (f.mapTargetIsometryAt e z he).toFun x = e (f.toFun x) := rfl

def comapSourceIsometryAt (f : KleinerLottApprox p q δ) (e : Z ≃ᵢ X)
    (z : Z) (he : e z = p) : KleinerLottApprox z q δ where
  error_pos := f.error_pos
  error_lt_one := f.error_lt_one
  toFun x := f.toFun (e x)
  basepoint := by rw [he, f.basepoint]
  distortion x hx y hy := by
    have hx' : e x ∈ Metric.ball p δ⁻¹ := by
      simpa only [Metric.mem_ball, ← he, e.dist_eq] using hx
    have hy' : e y ∈ Metric.ball p δ⁻¹ := by
      simpa only [Metric.mem_ball, ← he, e.dist_eq] using hy
    simpa only [e.dist_eq] using f.distortion (e x) hx' (e y) hy'
  coverage y hy := by
    have hm : (fun x => f.toFun (e x)) '' Metric.ball z δ⁻¹ =
        f.toFun '' Metric.ball p δ⁻¹ := by
      rw [← Set.image_image, e.image_ball, he]
    rw [hm]
    exact f.coverage y hy

theorem comapSourceIsometryAt_apply (f : KleinerLottApprox p q δ) (e : Z ≃ᵢ X)
    (z : Z) (he : e z = p) (x : Z) :
    (f.comapSourceIsometryAt e z he).toFun x = f.toFun (e x) := rfl

def comapSourceIsometry (f : KleinerLottApprox p q δ) (e : Z ≃ᵢ X) :
    KleinerLottApprox (e.symm p) q δ :=
  f.comapSourceIsometryAt e (e.symm p) (e.apply_symm_apply p)

theorem comapSourceIsometry_apply (f : KleinerLottApprox p q δ) (e : Z ≃ᵢ X) (x : Z) :
    (f.comapSourceIsometry e).toFun x = f.toFun (e x) := rfl

theorem exists_finOne_split {X Y : Type*} [MetricSpace Y] {m : MetricSpace X} {p : X}
    {q : Y} {δ : ℝ} (f : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) m _ p (WithLp.toLp 2 (0, q)) δ) :
    ∃ f' : @KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Y)) m _ p
        (WithLp.toLp 2 (0, q)) δ,
      ∀ x, (@KleinerLottApprox.toFun X _ m _ _ _ _ f' x).fst =
        EuclideanSpace.single 0 (@KleinerLottApprox.toFun X _ m _ _ _ _ f x).fst := by
  have he : DifferentialGeometry.MetricGeometry.realProdFinOneIsometry Y (WithLp.toLp 2 ((0 : ℝ), q)) =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), q) := by
    change WithLp.toLp 2 (EuclideanSpace.single 0 (0 : ℝ), q) = _
    simp
  exact ⟨@KleinerLottApprox.mapTargetIsometryAt X _ _ m _ _ _ _ _ f (DifferentialGeometry.MetricGeometry.realProdFinOneIsometry Y)
    _ he, fun x => rfl⟩

end DifferentialGeometry.MetricGeometry.KleinerLottApprox

namespace DifferentialGeometry.MetricGeometry

noncomputable section

section RealLine

variable (Y : Type*) [MetricSpace Y]

def realProdFinOneIsometry : WithLp 2 (ℝ × Y) ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 1) × Y) where
  toFun z := WithLp.toLp 2 (EuclideanSpace.single 0 z.fst, z.snd)
  invFun z := WithLp.toLp 2 (z.fst 0, z.snd)
  left_inv z := by simp; rfl
  right_inv z := by
    have h : EuclideanSpace.single (0 : Fin 1) (z.fst 0) = z.fst := by
      ext i
      fin_cases i
      simp
    simp [h]; rfl
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    rw [WithLp.prod_dist_eq_add (by norm_num), WithLp.prod_dist_eq_add (by norm_num)]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [PiLp.dist_single_same]

end RealLine

namespace KleinerLottApprox

theorem exists_finOne_split {X Y : Type*} [MetricSpace Y] {m : MetricSpace X} {p : X}
    {q : Y} {δ : ℝ} (f : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) m _ p (WithLp.toLp 2 (0, q)) δ) :
    ∃ f' : @KleinerLottApprox X (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Y)) m _ p
        (WithLp.toLp 2 (0, q)) δ,
      ∀ x, (@KleinerLottApprox.toFun X _ m _ _ _ _ f' x).fst =
        EuclideanSpace.single 0 (@KleinerLottApprox.toFun X _ m _ _ _ _ f x).fst := by
  have he : realProdFinOneIsometry Y (WithLp.toLp 2 ((0 : ℝ), q)) =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), q) := by
    change WithLp.toLp 2 (EuclideanSpace.single 0 (0 : ℝ), q) = _
    simp
  exact ⟨@KleinerLottApprox.mapTargetIsometryAt X _ _ m _ _ _ _ _ f (realProdFinOneIsometry Y)
    _ he, fun x => rfl⟩

end KleinerLottApprox

end

end DifferentialGeometry.MetricGeometry
