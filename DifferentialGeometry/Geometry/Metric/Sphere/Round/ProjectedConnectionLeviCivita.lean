module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Geometry.Connection.Realization.Embedding
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnection
public import DifferentialGeometry.Analysis.Calculus.InnerProduct
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.LeviCivitaAgreement

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Metric Module VectorField
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

noncomputable def innerCoordFun (w : E) : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ :=
  ⟨fun p => ⟪w, (↑p : E)⟫, ((innerSL ℝ w).contMDiff).comp contMDiff_coe_sphere⟩

omit [FiniteDimensional ℝ E] in
theorem mfderiv_innerCoordFun (w : E) (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (innerCoordFun (E := E) (n := n) w) p v = ⟪w, dIncl (n := n) p v⟫ := by
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p :=
    contMDiff_coe_sphere.mdifferentiableAt one_ne_zero
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q : sphere (0 : E) 1 => ⟪w, (↑q : E)⟫) p v =
    ⟪w, (show E from mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p v)⟫
  exact DifferentialGeometry.Analysis.mfderiv_inner_left (I := 𝓡 n)
    (M := sphere (0 : E) 1) w hcoe v

omit [FiniteDimensional ℝ E] in
theorem mfderiv_inner_left (w : E) {F : sphere (0 : E) 1 → E} {x : sphere (0 : E) 1}
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) F x) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun p => ⟪w, F p⟫) x v
      = ⟪w, mfderiv (𝓡 n) 𝓘(ℝ, E) F x v⟫ := by
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun p => ⟪w, F p⟫) x v =
    ⟪w, (show E from mfderiv (𝓡 n) 𝓘(ℝ, E) F x v)⟫
  exact DifferentialGeometry.Analysis.mfderiv_inner_left (I := 𝓡 n) w hF v

omit [FiniteDimensional ℝ E] in
theorem mvfderiv_inner_left (w : E) {F : sphere (0 : E) 1 → E} {x : sphere (0 : E) 1}
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) F x) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun p => ⟪w, F p⟫) x v
      = ⟪w, mvfderiv (𝓡 n) F x v⟫ := by
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
  rw [mfderiv_inner_left w hF v]
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl

omit [FiniteDimensional ℝ E] in
theorem mfderiv_inner {F G : sphere (0 : E) 1 → E} {x : sphere (0 : E) 1}
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) F x) (hG : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) G x)
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun b => ⟪F b, G b⟫) x v
      = ⟪mfderiv (𝓡 n) 𝓘(ℝ, E) F x v, G x⟫ + ⟪F x, mfderiv (𝓡 n) 𝓘(ℝ, E) G x v⟫ := by
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun b => ⟪F b, G b⟫) x v =
    ⟪(show E from mfderiv (𝓡 n) 𝓘(ℝ, E) F x v), G x⟫ +
      ⟪F x, (show E from mfderiv (𝓡 n) 𝓘(ℝ, E) G x v)⟫
  exact DifferentialGeometry.Analysis.mfderiv_inner (I := 𝓡 n) hF hG v

omit [FiniteDimensional ℝ E] in
theorem dIncl_mlieBracket
    (X Y : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) :
    dIncl (n := n) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x)
      = ambDeriv (n := n) (⇑Y) x (X x) - ambDeriv (n := n) (⇑X) x (Y x) := by
  refine ext_inner_left ℝ fun w => ?_
  have hbr := embedDeriv_mlieBracket (I := 𝓡 n) (M := sphere (0 : E) 1) X Y (innerCoordFun w)
  have hact : ∀ (Z : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
    (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
      (p : sphere (0 : E) 1),
      (embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w) : sphere (0 : E) 1 → ℝ) p
        = ⟪w, dIncl (n := n) p (Z p)⟫ := by
    intro Z p
    change VectorField.smoothVectorFieldAction (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w) p = _
    simp only [VectorField.smoothVectorFieldAction]
    rw [show mvfderiv (I := 𝓡 n) (innerCoordFun w) p (Z p)
          = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (innerCoordFun (E := E) (n := n) w) p (Z p) from rfl,
      mfderiv_innerCoordFun]
  have hsecond : ∀ (Z W : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
    (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯),
      (embedDeriv (𝓡 n) (sphere (0 : E) 1) W
        (embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w))
        : sphere (0 : E) 1 → ℝ) x = ⟪w, ambDeriv (n := n) (⇑Z) x (W x)⟫ := by
    intro Z W
    have hZC : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
        (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Z y))) x := Z.contMDiff.contMDiffAt
    have hZdiff := hZC.mdifferentiableAt (by simp)
    have hg : (⇑(embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w)) : sphere (0 : E) 1 → ℝ)
        = fun p => ⟪w, dInclField (n := n) (⇑Z) p⟫ := by
      funext p; rw [hact Z p]; rfl
    change VectorField.smoothVectorFieldAction (𝓡 n) (sphere (0 : E) 1) W
      (embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w)) x = _
    simp only [VectorField.smoothVectorFieldAction]
    rw [show mvfderiv (I := 𝓡 n) (embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w)) x
      (W x)
          = mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
              (⇑(embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w))) x (W x) from rfl,
      hg, mfderiv_inner_left w (dInclField_mdifferentiableAt (n := n) hZdiff) (W x), ambDeriv_apply]
    simp [mvfderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [inner_sub_right]
  calc
    ⟪w, dIncl (n := n) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x)⟫
        = (embedDeriv (𝓡 n) (sphere (0 : E) 1)
            (mlieBracketSection (𝓡 n) (sphere (0 : E) 1) X Y) (innerCoordFun w)
            : sphere (0 : E) 1 → ℝ) x :=
      (hact (mlieBracketSection (𝓡 n) (sphere (0 : E) 1) X Y) x).symm
    _ = (embedDeriv (𝓡 n) (sphere (0 : E) 1) X
          (embedDeriv (𝓡 n) (sphere (0 : E) 1) Y (innerCoordFun w))
          : sphere (0 : E) 1 → ℝ) x
        - (embedDeriv (𝓡 n) (sphere (0 : E) 1) Y
            (embedDeriv (𝓡 n) (sphere (0 : E) 1) X (innerCoordFun w))
            : sphere (0 : E) 1 → ℝ) x :=
      DFunLike.congr_fun hbr x
    _ = ⟪w, ambDeriv (n := n) (⇑Y) x (X x)⟫
          - ⟪w, ambDeriv (n := n) (⇑X) x (Y x)⟫ :=
      congrArg₂ (fun a b : ℝ => a - b) (hsecond Y X) (hsecond X Y)

omit [FiniteDimensional ℝ E] in
theorem projConn_torsion :
    (projectedCovariantDerivative (E := E) (n := n)).torsion = 0 := by
  have : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
    EuclideanSpace.instIsManifoldSphere.of_le le_top
  funext x
  ext u v
  obtain ⟨X, hX⟩ : ∃ σ : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯, σ x = u :=
    ContMDiffSection.exists_eq_at x u
  obtain ⟨Y, hY⟩ : ∃ σ : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯, σ x = v :=
    ContMDiffSection.exists_eq_at x v
  have hXd : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (X y))) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Y y))) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  simp only [Pi.zero_apply, zero_apply]
  rw [← hX, ← hY, (projectedCovariantDerivative (E := E) (n := n)).torsion_apply hXd hYd, sub_eq_zero]
  refine injective_mvfderiv_subtypeVal_sphere x ?_
  change dIncl (n := n) x (projConn (n := n) (⇑Y) x (X x) - projConn (n := n) (⇑X) x (Y x))
    = dIncl (n := n) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x)
  rw [map_sub, dIncl_projConn, dIncl_projConn]
  have hmem : dIncl (n := n) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x) ∈ (ℝ ∙ (↑x : E))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) x]; exact ⟨_, rfl⟩
  rw [← Submodule.coe_sub, ← map_sub, ← dIncl_mlieBracket X Y x,
    ← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr hmem]

omit [FiniteDimensional ℝ E] in
theorem projConn_metricCompat :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (projectedCovariantDerivative (E := E) (n := n))
      (roundMetric (E := E) (n := n)) := by
  intro Y Z x hY hZ _ v
  have hYd := dInclField_mdifferentiableAt (n := n) hY
  have hZd := dInclField_mdifferentiableAt (n := n) hZ
  have hmemZ : dIncl (n := n) x (Z x) ∈ (ℝ ∙ (↑x : E))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) x]; exact ⟨Z x, rfl⟩
  have hmemY : dIncl (n := n) x (Y x) ∈ (ℝ ∙ (↑x : E))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) x]; exact ⟨Y x, rfl⟩
  have horth : ∀ (w u : E), u ∈ (ℝ ∙ (↑x : E))ᗮ →
      ⟪w, u⟫ = ⟪(↑(((ℝ ∙ (↑x : E))ᗮ).orthogonalProjectionOnto w) : E), u⟫ := by
    intro w u hu
    rw [← Submodule.starProjection_apply]
    have h0 := Submodule.starProjection_inner_eq_zero (K := (ℝ ∙ (↑x : E))ᗮ) w u hu
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0
  have horth_right : ∀ (w u : E), u ∈ (ℝ ∙ (↑x : E))ᗮ →
      ⟪u, w⟫ = ⟪u, (↑(((ℝ ∙ (↑x : E))ᗮ).orthogonalProjectionOnto w) : E)⟫ := by
    intro w u hu
    rw [← Submodule.starProjection_apply]
    have h0 := Submodule.starProjection_inner_eq_zero (K := (ℝ ∙ (↑x : E))ᗮ) w u hu
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h0
    exact h0
  have hfun : (fun b => (roundMetric (E := E) (n := n)).inner b (Y b) (Z b))
      = fun b => ⟪dInclField (n := n) Y b, dInclField (n := n) Z b⟫ := by
    funext b; rw [roundMetric_inner]; rfl
  have hmf := mfderiv_inner (n := n) hYd hZd v
  rw [hfun]
  erw [hmf]
  simp only [roundMetric_inner]
  erw [dIncl_projConn, dIncl_projConn]
  simp only [ambDeriv_apply, dInclField_apply]
  congr 1
  · exact horth _ _ hmemZ
  · exact horth_right _ _ hmemY

omit [FiniteDimensional ℝ E] in
theorem projConn_eq_metricCov
    {Y : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x} {x : sphere (0 : E) 1}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Y y))) x)
    (v : TangentSpace (𝓡 n) x) :
    projConn (n := n) Y x v
      = DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
        (n := n)) Y x v := by
  have : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
    EuclideanSpace.instIsManifoldSphere.of_le le_top
  have htor₂ : (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
    (n := n))).torsion = 0 :=
    funext fun y =>
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
        (roundMetric (E := E) (n := n)) y
  have hMC₂ : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E) (n := n)))
      (roundMetric (E := E) (n := n)) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
      (roundMetric (E := E) (n := n))
  let : RiemannianBundle (fun x : sphere (0 : E) 1 => TangentSpace (𝓡 n) x) :=
    ⟨(roundMetric (E := E) (n := n)).toRiemannianMetric⟩
  have hproj : (projectedCovariantDerivative (E := E) (n := n)).IsLeviCivitaConnection :=
    ⟨(isMetricCompatible_iff_covariantDerivative_isMetricCompatible
      (projectedCovariantDerivative (E := E) (n := n))
      (roundMetric (E := E) (n := n))).1 projConn_metricCompat, projConn_torsion⟩
  have hmetric : (DifferentialGeometry.Geometry.Curvature.metricCov
      (roundMetric (E := E) (n := n))).IsLeviCivitaConnection :=
    ⟨(isMetricCompatible_iff_covariantDerivative_isMetricCompatible
      (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E) (n := n)))
      (roundMetric (E := E) (n := n))).1 hMC₂, htor₂⟩
  exact CovariantDerivative.IsLeviCivitaConnection.uniqueness (𝓡 n) hproj hmetric hY v

end Geometry
end DifferentialGeometry
