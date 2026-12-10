module

public import DifferentialGeometry.Geometry.Comparison.Volume.Radial.JacobiScaling

@[expose] public section


noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume.Radial




open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

open _root_.Bundle in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
def Rm04DataAt
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) : Prop :=
  ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
    ∀ {K R Vb b : ℝ}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
    Real.sqrt (g.inner p x x) ≤ Vb →
    Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : ℝ)) *
        R * Vb ^ 2 ≤ K →
    (∀ t (_ht : t ∈ Ioo (0 : ℝ) b),
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
    (∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t) ∧
    (∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g
            (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t) t) ∧
    ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g
            (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g
            (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t) ≤
      K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] in
lemma jacobi_radius_le_c2
    (g : SmoothRiemannianMetric I M) (p : M) :
    Variation.jacobiVarRadius (I := I) g p ≤ GaussLemma.expMapC2Radius (I := I) g p := by
  rw [Variation.jacobiVarRadius]
  have hpos := GaussLemma.expMapC2Radius_pos (I := I) g p
  linarith

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma jacobiRadius_lt_exp
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : ‖x‖ < Variation.jacobiVarRadius (I := I) g p) :
    ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p :=
  hx.trans_le (jacobi_radius_le_c2 (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem rm04Data_jacobi
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    Rm04DataAt (I := I) g p (Variation.jacobiVarRadius (I := I) g p) := by
  classical
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm
  have hdiff := Variation.jacobi_diff_of_lt (I := I) g p hx hw hb
  refine ⟨?_, ?_, ?_⟩
  · exact hdiff.1
  · exact hdiff.2
  · have hJacobian : ∀ t ∈ Ioo (0 : ℝ) b,
        Variation.Jacobi.IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t := by
      intro t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨ht.1, lt_of_lt_of_le ht.2 hb⟩
      exact Variation.radial_jacobi_of_lt (I := I) g p hx hw t ht01
    have hJacobian0 :
        Variation.Jacobi.IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) 0 := by
      exact Variation.jacobi_zero_of_lt (I := I) g p hx hw
    have hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p :=
      jacobiRadius_lt_exp (I := I) g p hx
    have hbasis :
        ∀ t : ℝ, t ∈ Ioo (0 : ℝ) b →
          ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
              (TangentSpace I (radialCurve (I := I) g p x t)),
            ∀ i j,
              g.inner (radialCurve (I := I) g p x t)
                  (basis i) (basis j) =
                if i = j then (1 : ℝ) else 0 := by
      intro t _ht
      have hfin : Module.finrank ℝ
          (TangentSpace I (radialCurve (I := I) g p x t)) =
            Module.finrank ℝ E := rfl
      rw [← hfin]
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
        (I := I) g (radialCurve (I := I) g p x t)
    choose basis hON using hbasis
    have hcurv : ∀ t ∈ Ioo (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
            ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
                (radialCurve (I := I) g p x t))
              (Variation.radialJacobiField (I := I) g p x w t)
              (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
              (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
            ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
                (radialCurve (I := I) g p x t))
              (Variation.radialJacobiField (I := I) g p x w t)
              (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
              (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤
          K ^ 2 * g.inner (radialCurve (I := I) g p x t)
            (Variation.radialJacobiField (I := I) g p x w t)
            (Variation.radialJacobiField (I := I) g p x w t) := by
      refine curvature_term_sq_le_on_Ioo_of_tensor_velocity_bound (I := I) g p x w hK hVb basis
        (fun t ht i j => hON t ht i j)
        (radial_speed_le (I := I) g p x hxrad hb hlaunch) ?_
      intro t ht
      set C : ℝ :=
        Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : ℝ))
      set A : ℝ := Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t)))
      have hCnn : 0 ≤ C := Real.sqrt_nonneg _
      have hVsq : 0 ≤ Vb ^ 2 := sq_nonneg Vb
      have hA_le_R : A ≤ R := hRm t ht
      have hmul : C * A * Vb ^ 2 ≤ C * R * Vb ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA_le_R hCnn) hVsq
      exact hmul.trans hKbound
    exact ode_Ico_of_Ioo_d2 (I := I) g p x w hJacobian hcurv
      (d2_zero_of_jacobian0 (I := I) g p x w hJacobian0)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem radialJacobi_one_le_of_curvature_bound
    (g : SmoothRiemannianMetric I M)
    (p : M) (x w : E)
    {a K R Vb b A B : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hVb : 0 ≤ Vb)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h1b : (1 : ℝ) ≤ b)
    (hx : ‖x‖ < Variation.jacobiVarRadius (I := I) g p)
    (hw : ‖a • w‖ < Variation.jacobiVarRadius (I := I) g p)
    (hlaunch : Real.sqrt (g.inner p x x) ≤ Vb)
    (hKbound :
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : ℝ)) *
          R * Vb ^ 2 ≤ K)
    (hRm : ∀ t (_ht : t ∈ Ioo (0 : ℝ) b),
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι =
        Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hinit : Real.sqrt (g.inner p (a • w) (a • w)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B) :
    Real.sqrt (g.inner
      (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B := by
  have hdata := rm04Data_jacobi (I := I) g p
  obtain ⟨hJdiff, hDJdiff, hODE⟩ :=
    hdata x (a • w) hx hw hK hVb hb1 hlaunch hKbound hRm
  have hderiv : ∀ y z : E,
      ‖y‖ < Variation.jacobiVarRadius (I := I) g p →
      ‖z‖ < Variation.jacobiVarRadius (I := I) g p →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p
          (show TangentSpace I p from (v • y)) : M))
        (Variation.radialJacobiField (I := I) g p y z) 0 : E) = z := by
    intro y z hy hz
    exact Variation.radial_deriv_of_lt (I := I) g p hy hz
  exact radialJacobi_one_le_of_scaled_radius_at (I := I) g p x w
    ha hK hb0 h1b hγ hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderiv hx hw hinit hmodel (jacobiRadius_lt_exp (I := I) g p hx)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem one_ge
    (g : SmoothRiemannianMetric I M)
    (p : M) (x w : E)
    {a K R Vb b B : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hVb : 0 ≤ Vb)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h1b : (1 : ℝ) ≤ b)
    (hx : ‖x‖ < Variation.jacobiVarRadius (I := I) g p)
    (hw : ‖a • w‖ < Variation.jacobiVarRadius (I := I) g p)
    (hlaunch : Real.sqrt (g.inner p x x) ≤ Vb)
    (hKbound :
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : ℝ)) *
          R * Vb ^ 2 ≤ K)
    (hRm : ∀ t (_ht : t ∈ Ioo (0 : ℝ) b),
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι =
        Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hmodel :
      a * B ≤ Real.sqrt (g.inner p (a • w) (a • w)) -
        gronwallBound 0 (max K 1)
          (K * (b * Real.sqrt (g.inner p (a • w) (a • w)))) 1) :
    B ≤ Real.sqrt (g.inner
      (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) := by
  have hdata := rm04Data_jacobi (I := I) g p
  obtain ⟨hJdiff, hDJdiff, hODE⟩ :=
    hdata x (a • w) hx hw hK hVb hb1 hlaunch hKbound hRm
  have hderiv : ∀ y z : E,
      ‖y‖ < Variation.jacobiVarRadius (I := I) g p →
      ‖z‖ < Variation.jacobiVarRadius (I := I) g p →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p
          (show TangentSpace I p from (v • y)) : M))
        (Variation.radialJacobiField (I := I) g p y z) 0 : E) = z := by
    intro y z hy hz
    exact Variation.radial_deriv_of_lt (I := I) g p hy hz
  exact radialJacobi_one_ge_of_scaled_radius_at (I := I) g p x w
    ha hK hb0 h1b hγ hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderiv hx hw hmodel (jacobiRadius_lt_exp (I := I) g p hx)

end Radial




end DifferentialGeometry.Geometry.Comparison.Volume.Radial
