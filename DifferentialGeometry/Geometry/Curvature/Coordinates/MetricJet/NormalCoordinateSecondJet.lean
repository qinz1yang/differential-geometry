module

public import DifferentialGeometry.Geometry.Comparison.Volume.PolarJacobianJets

public section

noncomputable section

open scoped _root_.Manifold ContDiff

open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
  rw [show minSmoothness ℝ 2 = (2 : ℕ∞ω) from by norm_num [minSmoothness_of_isRCLikeNormedField]]
  exact WithTop.coe_le_coe.mpr le_top

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_apply_add_left
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a a' b c d : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        ![a + a', b] c d =
      iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![a, b] c d +
        iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![a', b] c d := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, add_apply]

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_apply_add_right
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b b' c d : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        ![a, b + b'] c d =
      iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![a, b] c d +
        iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![a, b'] c d := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, add_apply]

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_apply_symm
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b c d : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![a, b] c d =
      iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
        ![b, a] c d := by
  have hsym : IsSymmSndFDerivAt ℝ (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 :=
    (intrinsicFrameMetric_contDiff (I := I) g hEnorm p).contDiffAt.isSymmSndFDerivAt
      minSmoothness_two_le_infty
  rw [IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hsym)]

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_apply_swap_last
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a c d : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![a, a] c d =
      iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![a, a] d c := by
  set F := Coordinates.intrinsicFrameMetric (I := I) g hEnorm p with hF
  have hG : ContDiff ℝ ∞ F :=
    intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hGc : ContDiff ℝ ∞ (fun z : E => F z c) :=
    hG.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : E => c))
  have h₁ := iteratedFDeriv_clm_apply_const_apply hGc (i := 2) (x := (0 : E))
    (u := d) (m := ![a, a]) (by norm_cast)
  have h₂ := iteratedFDeriv_clm_apply_const_apply hG (i := 2) (x := (0 : E))
    (u := c) (m := ![a, a]) (by norm_cast)
  have hcd : iteratedFDeriv ℝ 2
      (fun z : E => F z c d) 0 ![a, a] =
      (iteratedFDeriv ℝ 2 F 0 ![a, a]) c d :=
    h₁.trans (congrArg (fun A : E →L[ℝ] ℝ => A d) h₂)
  have hdc : iteratedFDeriv ℝ 2
      (fun z : E => F z d c) 0 ![a, a] =
      (iteratedFDeriv ℝ 2 F 0 ![a, a]) d c :=
    (iteratedFDeriv_clm_apply_const_apply
        (hG.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : E => d)))
        (i := 2) (x := (0 : E)) (u := c) (m := ![a, a]) (by norm_cast)).trans
      (congrArg (fun A : E →L[ℝ] ℝ => A c)
        (iteratedFDeriv_clm_apply_const_apply hG (i := 2) (x := (0 : E))
          (u := d) (m := ![a, a]) (by norm_cast)))
  have hfun : (fun z : E => F z c d) = (fun z : E => F z d c) := by
    funext z
    change Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z c d =
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z d c
    rw [intrinsicFrameMetric_apply (I := I) g hEnorm p z c d,
      intrinsicFrameMetric_apply (I := I) g hEnorm p z d c]
    exact g.symm _ _ _
  calc
    iteratedFDeriv ℝ 2 F 0 ![a, a] c d =
        iteratedFDeriv ℝ 2
          (fun z : E => F z c d) 0 ![a, a] :=
      hcd.symm
    _ = iteratedFDeriv ℝ 2
          (fun z : E => F z d c) 0 ![a, a] := by
      rw [hfun]
    _ = iteratedFDeriv ℝ 2 F 0 ![a, a] d c :=
      hdc

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_diag
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a c : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![a, a] c c =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p c) (normalFrame (I := I) g p a)
          (normalFrame (I := I) g p a))
        (normalFrame (I := I) g p c) := by
  have htuple : (fun _ : Fin 2 => a) = ![a, a] := by
    funext i
    fin_cases i <;> rfl
  have hlib := intrinsicFrameMetric_diag_jet (I := I) g hEnorm p 0 a c 2
  simp only [map_zero] at hlib
  rw [htuple] at hlib
  rw [hlib]
  have hone : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) : E) = 0 :=
    fun a b => congrArg (fun v => (v : E))
      (intrinsicLaunchJet_one_zero (I := I) g hEnorm p a b)
  have htwo : ∀ a b : E,
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
        -(1 / 3 : ℝ) •
          (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
            (b : E) (a : E) (a : E) : E) :=
    fun a b => congrArg (fun v => (v : E))
      (intrinsicLaunchJet_two_zero (I := I) g hEnorm p a b)
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using
    (intrinsicMetricJet_two_zero_of_launch_jets (I := I) g hEnorm p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p c)
      (hone _ _) (htwo _ _))

omit [T2Space (TangentBundle I M)] in
private theorem second_jet_diag_last
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a c d : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![a, a] c d =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p c) (normalFrame (I := I) g p a)
          (normalFrame (I := I) g p a))
        (normalFrame (I := I) g p d) := by
  set F := Coordinates.intrinsicFrameMetric (I := I) g hEnorm p with hF
  let B₁ : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun x y => iteratedFDeriv ℝ 2 F 0 ![a, a] x y)
      (by intro x y z; simp only [map_add, add_apply])
      (by intro x y z; simp only [map_smul, smul_apply])
      (by intro x y z; simp only [map_add])
      (by intro x y z; simp only [map_smul])
  let B₂ : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun x y => -(2 / 3 : ℝ) * g.inner p
      (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p a)
        (normalFrame (I := I) g p a))
      (normalFrame (I := I) g p y))
      (by intro x y z; simp only [map_add, add_apply]; ring)
      (by intro x y z; simp only [map_smul, smul_apply]; ring)
      (by intro x y z; simp only [map_add]; ring)
      (by intro x y z; simp only [map_smul]; ring)
  have hB₁ : B₁.IsSymm := by
    constructor
    intro x y
    exact second_jet_apply_swap_last (I := I) g hEnorm p a x y
  have hB₂ : B₂.IsSymm := by
    constructor
    intro x y
    simp only [B₂, LinearMap.mk₂_apply]
    have hsymm : g.inner p (riemannOp (leviCivitaConnection (I := I) g) p
        ((normalFrame (I := I) g p) x) ((normalFrame (I := I) g p) a) ((normalFrame (I := I) g p) a))
        ((normalFrame (I := I) g p) y) =
      g.inner p ((normalFrame (I := I) g p) x) (riemannOp (leviCivitaConnection (I := I) g) p
        ((normalFrame (I := I) g p) y) ((normalFrame (I := I) g p) a) ((normalFrame (I := I) g p) a)) := by
      exact
        riemannOp_diag_symm (I := I) g p ((normalFrame (I := I) g p) a)
          ((normalFrame (I := I) g p) x) ((normalFrame (I := I) g p) y)
    rw [hsymm, g.symm]
  have hdiag : ∀ x, B₁ x x = B₂ x x := by
    intro x
    exact second_jet_diag (I := I) g hEnorm p a x
  have h := LinearMap.BilinForm.ext_of_isSymm hB₁ hB₂ hdiag
  exact congrArg (fun B : LinearMap.BilinForm ℝ E => B c d) h

omit [T2Space (TangentBundle I M)] in
theorem iteratedFDeriv_two_intrinsicFrameMetric_eq_riemannOp
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (u v x y : E) :
    iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![u, v] x y =
      -(1 / 3 : ℝ) *
        (g.inner p
            (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
              (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
              (normalFrame (I := I) g p v))
            (normalFrame (I := I) g p y)
          + g.inner p
            (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
              (normalFrame (I := I) g p x) (normalFrame (I := I) g p v)
              (normalFrame (I := I) g p u))
            (normalFrame (I := I) g p y)) := by
  set F := Coordinates.intrinsicFrameMetric (I := I) g hEnorm p with hF
  let B₁ : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun a b => iteratedFDeriv ℝ 2 F 0 ![a, b] x y)
      (by
        intro a a' b
        exact second_jet_apply_add_left (I := I) g hEnorm p a a' b x y)
      (by
        intro c a b
        simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_smul, smul_apply, smul_eq_mul])
      (by
        intro a b b'
        exact second_jet_apply_add_right (I := I) g hEnorm p a b b' x y)
      (by
        intro c a b
        simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_smul, smul_apply, smul_eq_mul])
  let B₂ : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun a b => -(1 / 3 : ℝ) *
      (g.inner p
          (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
            (normalFrame (I := I) g p x) (normalFrame (I := I) g p a)
            (normalFrame (I := I) g p b))
          (normalFrame (I := I) g p y)
        + g.inner p
          (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
            (normalFrame (I := I) g p x) (normalFrame (I := I) g p b)
            (normalFrame (I := I) g p a))
          (normalFrame (I := I) g p y)))
      (by intro a a' b; simp only [map_add, add_apply]; ring)
      (by intro c a b; simp only [map_smul, smul_apply]; ring)
      (by intro a b b'; simp only [map_add, add_apply]; ring)
      (by intro c a b; simp only [map_smul, smul_apply]; ring)
  have hB₁ : B₁.IsSymm := by
    constructor
    intro a b
    exact second_jet_apply_symm (I := I) g hEnorm p a b x y
  have hB₂ : B₂.IsSymm := by
    constructor
    intro a b
    simp only [B₂, LinearMap.mk₂_apply]
    ring
  have hdiag : ∀ a, B₁ a a = B₂ a a := by
    intro a
    simp only [B₁, B₂, LinearMap.mk₂_apply]
    rw [second_jet_diag_last (I := I) g hEnorm p a x y]
    ring
  have h := LinearMap.BilinForm.ext_of_isSymm hB₁ hB₂ hdiag
  exact congrArg (fun B : LinearMap.BilinForm ℝ E => B u v) h

omit [T2Space (TangentBundle I M)] in
theorem metricRm04StandardAt_normalFrame_add_eq_second_jet
    [BoundarylessManifold I M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (u v x y : E) :
    metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p v) (normalFrame (I := I) g p y)
      + metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p v)
        (normalFrame (I := I) g p u) (normalFrame (I := I) g p y)
      = -3 * iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![u, v] x y := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp]
  simp only [g.symm p (normalFrame (I := I) g p y)]
  rw [iteratedFDeriv_two_intrinsicFrameMetric_eq_riemannOp (I := I) g hEnorm p u v x y]
  rw [show riemannOp (leviCivitaConnection (I := I) g) p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u) (normalFrame (I := I) g p v) =
      riemannOp (leviCivitaConnection (I := I) g) p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u) (normalFrame (I := I) g p v) from rfl,
    show riemannOp (leviCivitaConnection (I := I) g) p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p v) (normalFrame (I := I) g p u) =
      riemannOp (leviCivitaConnection (I := I) g) p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p v) (normalFrame (I := I) g p u) from rfl]
  ring

omit [T2Space (TangentBundle I M)] in
theorem metricRm04StandardAt_normalFrame_self_eq_second_jet
    [BoundarylessManifold I M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (u x : E) :
    metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) (normalFrame (I := I) g p x)
      = -(3 / 2 : ℝ) * iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![u, u] x x := by
  have h := metricRm04StandardAt_normalFrame_add_eq_second_jet (I := I) g hEnorm p u u x x
  rw [show metricRm04StandardAt (I := I) g p
      (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
      (normalFrame (I := I) g p u) (normalFrame (I := I) g p x)
      + metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) (normalFrame (I := I) g p x)
      = 2 * metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) (normalFrame (I := I) g p x) from by ring] at h
  linarith

omit [T2Space (TangentBundle I M)] in
theorem abs_metricRm04StandardAt_normalFrame_self_le_of_second_jet_bound
    [BoundarylessManifold I M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (C : ℝ) (u x : E)
    (hC : ‖iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0‖ ≤ C) :
    |metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p x) (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u) (normalFrame (I := I) g p x)|
      ≤ (3 / 2 : ℝ) * C * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [metricRm04StandardAt_normalFrame_self_eq_second_jet (I := I) g hEnorm p u x]
  set F := Coordinates.intrinsicFrameMetric (I := I) g hEnorm p with hF
  have hC' : ‖iteratedFDeriv ℝ 2 F 0‖ ≤ C := hC
  have hm : ‖iteratedFDeriv ℝ 2 F 0 ![u, u]‖
      ≤ C * (‖u‖ * ‖u‖) := by
    calc
      ‖iteratedFDeriv ℝ 2 F 0 ![u, u]‖
          ≤ ‖iteratedFDeriv ℝ 2 F 0‖ *
              ∏ j : Fin 2, ‖(![u, u] : Fin 2 → E) j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 F 0‖ *
            (‖u‖ * ‖u‖) := by
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      _ ≤ C * (‖u‖ * ‖u‖) := mul_le_mul_of_nonneg_right hC' (by positivity)
  have hx : |(iteratedFDeriv ℝ 2 F 0
        ![u, u]) x x| ≤ (C * (‖u‖ * ‖u‖)) * ‖x‖ * ‖x‖ := by
    calc
      |(iteratedFDeriv ℝ 2 F 0 ![u, u]) x x|
          = ‖(iteratedFDeriv ℝ 2 F 0
              ![u, u]) x x‖ := Real.norm_eq_abs _
      _ ≤ ‖(iteratedFDeriv ℝ 2 F 0
              ![u, u]) x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (‖u‖ * ‖u‖)) * ‖x‖ * ‖x‖ := by
        gcongr
        calc
          ‖(iteratedFDeriv ℝ 2 F 0
                ![u, u]) x‖
              ≤ ‖iteratedFDeriv ℝ 2 F 0
                  ![u, u]‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * (‖u‖ * ‖u‖)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hm (norm_nonneg x)
  have hsq : ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  calc
    |-(3 / 2 : ℝ) * (iteratedFDeriv ℝ 2 F 0
        ![u, u]) x x| = (3 / 2 : ℝ) * |(iteratedFDeriv ℝ 2
            F 0 ![u, u]) x x| := by
      rw [abs_mul]
      norm_num
    _ ≤ (3 / 2 : ℝ) * ((C * (‖u‖ * ‖u‖)) * ‖x‖ * ‖x‖) := by
      gcongr
    _ = (3 / 2 : ℝ) * C * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [hsq]
      ring

omit [T2Space (TangentBundle I M)] in
theorem iteratedDeriv_two_intrinsicFrameGram_eq_riemannOp
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (u : E)
    (i : Fin (Module.finrank ℝ E)) :
    iteratedDeriv 2 (fun t : ℝ =>
        intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) 0 =
      -(2 / 3 : ℝ) * g.inner p
        (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
          (normalFrame (I := I) g p u) (normalFrame (I := I) g p u))
        (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i)) := by
  let e : E := (stdOrthonormalBasis ℝ E) i
  let F : E → ℝ := fun z => Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z e e
  have hmetric := intrinsicFrameMetric_contDiff (I := I) g hEnorm p
  have hF : ContDiff ℝ ∞ F :=
    (hmetric.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : E => e))).clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E => e))
  have htuple : (fun _ : Fin 2 => u) = ![u, u] := by
    funext j
    fin_cases j <;> rfl
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ u
  have hcomp := L.iteratedFDeriv_comp_right hF 0 (i := 2) (by norm_cast)
  have happ := congrArg (fun A => A (fun _ : Fin 2 => (1 : ℝ))) hcomp
  have hFL : F ∘ L = (fun t : ℝ =>
      intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) := by
    funext t
    simp only [Function.comp_apply, F, L, ContinuousLinearMap.toSpanSingleton_apply,
      intrinsicFrameGram, e]
  rw [hFL] at happ
  have hrhs :
      ((iteratedFDeriv ℝ 2 F (L 0)).compContinuousLinearMap (fun _ : Fin 2 => L))
          (fun _ : Fin 2 => (1 : ℝ)) =
        iteratedFDeriv ℝ 2 F 0 (fun _ : Fin 2 => u) := by
    simp only [L, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  calc
    iteratedFDeriv ℝ 2 (fun t : ℝ =>
          intrinsicFrameGram (I := I) g hEnorm p (t • u) i i) 0
        (fun _ : Fin 2 => (1 : ℝ)) =
        iteratedFDeriv ℝ 2 F 0 (fun _ : Fin 2 => u) :=
      happ.trans hrhs
    _ = iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
          ![u, u] e e := by
      rw [show iteratedFDeriv ℝ 2 F 0 (fun _ : Fin 2 => u) =
          iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0
            (fun _ : Fin 2 => u) e e from ?_]
      · rw [htuple]
      · rw [iteratedFDeriv_clm_apply_const_apply
          (hmetric.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : E => e))) (by norm_cast),
          iteratedFDeriv_clm_apply_const_apply hmetric (by norm_cast)]
    _ = -(2 / 3 : ℝ) * g.inner p
        (riemannOp (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p
          (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i))
          (normalFrame (I := I) g p u) (normalFrame (I := I) g p u))
        (normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i)) := by
      rw [iteratedFDeriv_two_intrinsicFrameMetric_eq_riemannOp (I := I) g hEnorm p u u e e]
      simp only [e]
      ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space (TangentBundle I M)] in
private theorem firstBianchiAt_metricRm04At
    (g : SmoothRiemannianMetric I M) (p : M) :
    FirstBianchiAt (I := I) (metricRm04At (I := I) (M := M) g p) := by
  have hreal : rm04RealizesConnection (I := I) g (metricCov (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g) :=
    rm04Section_realizes (I := I) g (metricCov (I := I) (M := M) g)
      (metricCov_smooth (I := I) (M := M) g)
  simpa only [metricRm04_apply] using
    (DifferentialGeometry.Geometry.Connection.firstBianchiAt_of_leviCivita_realizes
      (I := I) g (metricRm04 (I := I) (M := M) g) hreal (x := p))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space (TangentBundle I M)] in
private theorem metricRm04StandardAt_pair_swap
    (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z W : TangentSpace I p) :
    metricRm04StandardAt (I := I) g p Z W X Y =
      metricRm04StandardAt (I := I) g p X Y Z W := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp]
  exact (g.symm p Y (riemannOp (leviCivitaConnection (I := I) g) p Z W X)).trans
    ((riemannOp_inner_pair_symm (I := I) g p Z W X Y).trans
      (g.symm p (riemannOp (leviCivitaConnection (I := I) g) p X Y Z) W))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space (TangentBundle I M)] in
private theorem metricRm04StandardAt_swap_last
    (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z W : TangentSpace I p) :
    metricRm04StandardAt (I := I) g p X Y W Z =
      -metricRm04StandardAt (I := I) g p X Y Z W := by
  have hskew := riemannOp_metric_skew (I := I) g p X Y Z W
  have hswap : g.inner p Z (riemannOp (leviCivitaConnection (I := I) g) p X Y W) =
      g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y W) Z := g.symm p Z _
  have hsum : g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y Z) W +
      g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y W) Z = 0 := by
    rw [← hswap]
    exact hskew
  have hmain : g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y Z) W =
      -g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y W) Z :=
    eq_neg_of_add_eq_zero_left hsum
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    hswap, g.symm p W (riemannOp (leviCivitaConnection (I := I) g) p X Y Z)]
  linarith only [hmain]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space (TangentBundle I M)] in
private theorem metricRm04StandardAt_swap_first
    (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z W : TangentSpace I p) :
    metricRm04StandardAt (I := I) g p Y X Z W =
      -metricRm04StandardAt (I := I) g p X Y Z W := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp]
  have h := riemannOp_swap (leviCivitaConnection (I := I) g) p X Y Z
  rw [h]
  simp only [map_neg, neg_neg]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space (TangentBundle I M)] in
private theorem inner_riemannOp_eq_metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (p : M)
    (X Y Z W : TangentSpace I p) :
    g.inner p (riemannOp (leviCivitaConnection (I := I) g) p X Y Z) W =
      metricRm04StandardAt (I := I) g p X Y Z W := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp]
  exact g.symm p (riemannOp (leviCivitaConnection (I := I) g) p X Y Z) W

omit [T2Space (TangentBundle I M)] in
theorem metricRm04StandardAt_normalFrame_eq_second_jet
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (a b c d : E) :
    metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
        (normalFrame (I := I) g p c) (normalFrame (I := I) g p d)
      = iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![b, d] a c
        - iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![b, c] a d := by
  have h1 := iteratedFDeriv_two_intrinsicFrameMetric_eq_riemannOp (I := I) g hEnorm p b c a d
  rw [inner_riemannOp_eq_metricRm04StandardAt, inner_riemannOp_eq_metricRm04StandardAt] at h1
  have h2 := iteratedFDeriv_two_intrinsicFrameMetric_eq_riemannOp (I := I) g hEnorm p d b a c
  rw [second_jet_apply_symm (I := I) g hEnorm p d b a c,
    inner_riemannOp_eq_metricRm04StandardAt, inner_riemannOp_eq_metricRm04StandardAt] at h2
  set A1 := metricRm04StandardAt (I := I) g p
    (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
    (normalFrame (I := I) g p c) (normalFrame (I := I) g p d) with hA1
  set A2 := metricRm04StandardAt (I := I) g p
    (normalFrame (I := I) g p a) (normalFrame (I := I) g p c)
    (normalFrame (I := I) g p d) (normalFrame (I := I) g p b) with hA2
  set A3 := metricRm04StandardAt (I := I) g p
    (normalFrame (I := I) g p a) (normalFrame (I := I) g p d)
    (normalFrame (I := I) g p b) (normalFrame (I := I) g p c) with hA3
  set H1 := iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![b, c] a d with hH1
  set H2 := iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0 ![b, d] a c with hH2
  have hBianchi : A2 + A1 + A3 = 0 := by
    have hF := firstBianchiAt_metricRm04At (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p c)
      (normalFrame (I := I) g p d) (normalFrame (I := I) g p b)
    rw [← metricRm04StandardAt_apply, ← metricRm04StandardAt_apply,
      ← metricRm04StandardAt_apply] at hF
    rw [metricRm04StandardAt_pair_swap (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
      (normalFrame (I := I) g p c) (normalFrame (I := I) g p d)] at hF
    rw [metricRm04StandardAt_swap_first (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p d)
      (normalFrame (I := I) g p c) (normalFrame (I := I) g p b)] at hF
    rw [metricRm04StandardAt_swap_last (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p d)
      (normalFrame (I := I) g p b) (normalFrame (I := I) g p c)] at hF
    simpa only [neg_neg] using hF
  have e2 : metricRm04StandardAt (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p c)
      (normalFrame (I := I) g p b) (normalFrame (I := I) g p d) = -A2 :=
    metricRm04StandardAt_swap_last (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p c)
      (normalFrame (I := I) g p d) (normalFrame (I := I) g p b)
  have e4 : metricRm04StandardAt (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
      (normalFrame (I := I) g p d) (normalFrame (I := I) g p c) = -A1 :=
    metricRm04StandardAt_swap_last (I := I) g p
      (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
      (normalFrame (I := I) g p c) (normalFrame (I := I) g p d)
  linarith only [h1, h2, hBianchi, e2, e4]

omit [T2Space (TangentBundle I M)] in
theorem abs_metricRm04StandardAt_normalFrame_le_of_second_jet_bound
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) {C : ℝ}
    (hC : ‖iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0‖ ≤ C)
    (a b c d : E) :
    |metricRm04StandardAt (I := I) g p
        (normalFrame (I := I) g p a) (normalFrame (I := I) g p b)
        (normalFrame (I := I) g p c) (normalFrame (I := I) g p d)|
      ≤ 2 * C * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  rw [metricRm04StandardAt_normalFrame_eq_second_jet (I := I) g hEnorm p a b c d]
  set F := Coordinates.intrinsicFrameMetric (I := I) g hEnorm p with hF
  have hC' : ‖iteratedFDeriv ℝ 2 F 0‖ ≤ C := hC
  have hb : ∀ u v x y : E,
      |iteratedFDeriv ℝ 2 F 0 ![u, v] x y|
        ≤ C * ‖u‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
    intro u v x y
    have hm : ‖iteratedFDeriv ℝ 2 F 0 ![u, v]‖
        ≤ C * (‖u‖ * ‖v‖) := by
      calc
        ‖iteratedFDeriv ℝ 2 F 0 ![u, v]‖
            ≤ ‖iteratedFDeriv ℝ 2 F 0‖ *
                ∏ j : Fin 2, ‖(![u, v] : Fin 2 → E) j‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 F 0‖ *
              (‖u‖ * ‖v‖) := by
          rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        _ ≤ C * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hC' (by positivity)
    calc
      |iteratedFDeriv ℝ 2 F 0 ![u, v] x y|
          = ‖iteratedFDeriv ℝ 2 F 0
              ![u, v] x y‖ := Real.norm_eq_abs _
      _ ≤ ‖iteratedFDeriv ℝ 2 F 0
              ![u, v] x‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (‖u‖ * ‖v‖)) * ‖x‖ * ‖y‖ := by
        gcongr
        calc
          ‖iteratedFDeriv ℝ 2 F 0
                ![u, v] x‖
              ≤ ‖iteratedFDeriv ℝ 2 F 0
                  ![u, v]‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * (‖u‖ * ‖v‖)) * ‖x‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg x)
      _ = C * ‖u‖ * ‖v‖ * ‖x‖ * ‖y‖ := by ring
  have hsplit : |iteratedFDeriv ℝ 2 F 0 ![b, d] a c
      - iteratedFDeriv ℝ 2 F 0 ![b, c] a d|
      ≤ |iteratedFDeriv ℝ 2 F 0 ![b, d] a c|
        + |iteratedFDeriv ℝ 2 F 0 ![b, c] a d| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (iteratedFDeriv ℝ 2 F 0 ![b, d] a c)
        (-(iteratedFDeriv ℝ 2 F 0 ![b, c] a d)))
  calc
    |iteratedFDeriv ℝ 2 F 0 ![b, d] a c
        - iteratedFDeriv ℝ 2 F 0 ![b, c] a d|
        ≤ (C * ‖b‖ * ‖d‖ * ‖a‖ * ‖c‖) +
          (C * ‖b‖ * ‖c‖ * ‖a‖ * ‖d‖) :=
      hsplit.trans (add_le_add (hb b d a c) (hb b c a d))
    _ = 2 * C * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
private theorem normalFrame_second_jet_vec4_eta (p : M) (v : Fin 4 → TangentSpace I p) :
    v = DifferentialGeometry.Geometry.Curvature.vec4 (v 0) (v 1) (v 2) (v 3) := by
  funext a
  fin_cases a <;> rfl

private theorem normalFrame_second_jet_sqrt_card (n : ℕ) (C : ℝ) :
    Real.sqrt (Fintype.card (Fin 4 → Fin n) : ℝ) * (2 * C) =
      2 * (n : ℝ) ^ 2 * C := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hroot : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 from pow_mul _ 2 2,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hroot]
  exact (mul_assoc _ _ _).symm.trans
    (congrArg (fun t : ℝ => t * C) (mul_comm _ _))

omit [T2Space (TangentBundle I M)] in
theorem curvDerivNorm_zero_le_of_normalFrame_second_jet_bound
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) {C : ℝ}
    (hC : ‖iteratedFDeriv ℝ 2 (Coordinates.intrinsicFrameMetric (I := I) g hEnorm p) 0‖ ≤ C) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) 0 g p ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 * C := by
  classical
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) hC
  let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := (stdOrthonormalBasis ℝ E).toBasis
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p) :=
    e.map (normalFrame (I := I) g p).toLinearEquiv
  have hbasis : ∀ i, basis i = normalFrame (I := I) g p ((stdOrthonormalBasis ℝ E) i) := by
    intro i
    rfl
  have horth : ∀ i j,
      g.inner p (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hbasis i, hbasis j, normalFrame_inner]
    exact OrthonormalBasis.inner_eq_ite (stdOrthonormalBasis ℝ E) i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g p basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ E))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [CurvatureOperator.Derivatives.curvDerivNorm, CurvatureOperator.Derivatives.curvDerivNormSq]
  refine (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_card_of_component_bound (I := I) g p 4
    basis hinv (CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g 0 p) (2 * C)
    (mul_nonneg zero_le_two hC0) ?_).trans_eq
      (normalFrame_second_jet_sqrt_card (Module.finrank ℝ E) C)
  intro slots
  rw [TensorField.Coordinates.component0S_apply,
    normalFrame_second_jet_vec4_eta (I := I) p (fun a => basis (slots a)),
    CurvatureOperator.Derivatives.curvZero_apply]
  simp only [hbasis]
  have h := abs_metricRm04StandardAt_normalFrame_le_of_second_jet_bound (I := I) g hEnorm p hC
    ((stdOrthonormalBasis ℝ E) (slots 0)) ((stdOrthonormalBasis ℝ E) (slots 1))
    ((stdOrthonormalBasis ℝ E) (slots 2)) ((stdOrthonormalBasis ℝ E) (slots 3))
  simpa only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricRm04StandardAt_eq_inner_riemannOp,
    OrthonormalBasis.norm_eq_one, mul_one] using h

end Curvature
end Geometry
end DifferentialGeometry
