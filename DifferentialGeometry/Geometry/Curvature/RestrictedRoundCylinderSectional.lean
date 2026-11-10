module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.Line
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Curvature.Stability.SectionalLowerBound

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness

private theorem isAlgCurvForm_linearMap_pullback
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V → V → V → V → ℝ) (hB : IsAlgCurvForm B) (f : W →ₗ[ℝ] V) :
    IsAlgCurvForm (fun u v w z => B (f u) (f v) (f w) (f z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v w z
    rw [f.map_add]
    exact hB.add_left _ _ _ _ _
  · intro a u v w z
    rw [f.map_smul]
    exact hB.smul_left _ _ _ _ _
  · exact fun u v w z => hB.anti_first _ _ _ _
  · exact fun u v w z => hB.anti_last _ _ _ _
  · exact fun u v w z => hB.bianchi _ _ _ _

private theorem continuousBilinear_toLinearMap_add
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    (B (u + v)).toLinearMap = (B u).toLinearMap + (B v).toLinearMap := by
  apply LinearMap.ext
  intro w
  exact congrArg (fun L => L w) (B.map_add u v)

private theorem continuousBilinear_toLinearMap_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ) (u : V) :
    (B (a • u)).toLinearMap = a • (B u).toLinearMap := by
  apply LinearMap.ext
  intro w
  exact congrArg (fun L => L w) (B.map_smul a u)

private theorem continuousBilinear_pullback_toLinearMap_add
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (f : W →L[ℝ] V) (u v : W) :
    ((B (f (u + v))).comp f).toLinearMap =
      ((B (f u)).comp f).toLinearMap + ((B (f v)).comp f).toLinearMap := by
  apply LinearMap.ext
  intro w
  change B (f (u + v)) (f w) = _
  rw [f.map_add, B.map_add]
  rfl

private theorem continuousBilinear_pullback_toLinearMap_smul
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (f : W →L[ℝ] V) (a : ℝ) (u : W) :
    ((B (f (a • u))).comp f).toLinearMap = a • ((B (f u)).comp f).toLinearMap := by
  apply LinearMap.ext
  intro w
  change B (f (a • u)) (f w) = _
  rw [f.map_smul, B.map_smul]
  rfl

local instance instLC017_DifferentialGeometry_Geometry_Curvature_RestrictedRoundCylinderSectional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff g

private theorem metricRm04_horizontal_pos_of_small_metric_derivatives
    {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g G : SmoothRiemannianMetric I M) (x : M) {ε : ℝ} (hε : ε < 1 / 1000)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g G G x ≤ ε)
    (u v : TangentSpace I x) (hu : G.inner x u u = 2) (hv : G.inner x v v = 2)
    (hr : riemannOp (leviCivitaConnection G) x u v v = u) :
    0 < metricRm04StandardAt g x u v v u := by
  have hRm : metricRm04StandardAt G x u v v u = 2 := by
    have hstd : metricRm04StandardAt G x u v v u =
        G.inner x u (riemannOp (leviCivitaConnection G) x u v v) :=
      metricRm04StandardAt_eq_inner_riemannOp G x u v v u
    rw [hstd, hr]
    exact hu
  have herr := abs_metricRm04_sub_le_of_small_metric_derivatives g G x
    (show ε ≤ 1 / 2 by linarith) hsmall u v v u
  rw [hRm, hu, hv, hr, hu] at herr
  have hs : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have he : ε * (360 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 + Real.sqrt 2) *
      Real.sqrt 2 = 1442 * ε := by
    calc
      _ = ε * (360 * (Real.sqrt 2 * Real.sqrt 2) ^ 2 +
        Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = _ := by rw [hs]; ring
  rw [he] at herr
  have hh := (abs_le.mp herr).1
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private theorem riemannOp_roundCylinder_horizontal
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (u v : TangentSpace (𝓡 n) x.1)
    (hv : (roundMetric (E := E) (n := n)).inner x.1 v v = 1)
    (huv : (roundMetric (E := E) (n := n)).inner x.1 u v = 0) :
    riemannOp (leviCivitaConnection (roundCylinderMetric (E := E) (n := n))) x
      (u, 0) (v, 0) (v, 0) = (u, 0) := by
  change EuclideanSpace ℝ (Fin n) at u v
  unfold roundCylinderMetric cylinderMetric
  erw [riemannOp_productMetric]
  erw [riemannOp_scaleMetric, round_riemann_one, riemannOp_line_eq_zero]
  rw [hv, huv]
  change ((1 : ℝ) • u - (0 : ℝ) • v, (0 : ℝ)) = (u, 0)
  simp only [one_smul, zero_smul, sub_zero]

theorem metricRm04_restricted_roundCylinder_horizontal_pos_of_small_metric_derivatives
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ)) U) (x : U)
    {ε : ℝ} (hε : ε < 1 / 1000)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((roundCylinderMetric (E := E) (n := n)).restrictOpen U)
      ((roundCylinderMetric (E := E) (n := n)).restrictOpen U) x ≤ ε)
    (u v : TangentSpace (𝓡 n) x.val.1)
    (hu : (roundMetric (E := E) (n := n)).inner x.val.1 u u = 1)
    (hv : (roundMetric (E := E) (n := n)).inner x.val.1 v v = 1)
    (huv : (roundMetric (E := E) (n := n)).inner x.val.1 u v = 0) :
    0 < metricRm04StandardAt g x (u, 0) (v, 0) (v, 0) (u, 0) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  change EuclideanSpace ℝ (Fin n) at u v
  let G := (roundCylinderMetric (E := E) (n := n)).restrictOpen U
  have hnormu : G.inner x (u, 0) (u, 0) = 2 := by
    change (roundCylinderMetric (E := E) (n := n)).inner x.val (u, 0) (u, 0) = 2
    unfold roundCylinderMetric
    erw [cylinderMetric_inner]
    change 2 * (roundMetric (E := E) (n := n)).inner x.val.1 u u + 0 * 0 = 2
    rw [hu]
    norm_num
  have hnormv : G.inner x (v, 0) (v, 0) = 2 := by
    change (roundCylinderMetric (E := E) (n := n)).inner x.val (v, 0) (v, 0) = 2
    unfold roundCylinderMetric
    erw [cylinderMetric_inner]
    change 2 * (roundMetric (E := E) (n := n)).inner x.val.1 v v + 0 * 0 = 2
    rw [hv]
    norm_num
  have hr : riemannOp (leviCivitaConnection G) x (u, 0) (v, 0) (v, 0) = (u, 0) := by
    have hh := riemannOp_restrictOpen (roundCylinderMetric (E := E) (n := n)) U x
      (u, 0) (v, 0) (v, 0)
    rw [mfderiv_subtype_val] at hh
    exact hh.trans (riemannOp_roundCylinder_horizontal x.val u v hv huv)
  exact metricRm04_horizontal_pos_of_small_metric_derivatives g G x hε hsmall
    (u, 0) (v, 0) hnormu hnormv hr

private theorem riemannOp_scaled_roundCylinder_horizontal_orthogonal
    (a : ℝ) (ha : 0 < a) (x : Metric.sphere (0 : E) 1 × ℝ)
    (u v : TangentSpace (𝓡 n) x.1)
    (huv : (roundMetric (E := E) (n := n)).inner x.1 u v = 0) :
    let G := cylinderMetric (scaleMetric a ha (roundMetric (E := E) (n := n)))
    riemannOp (leviCivitaConnection G) x (u, 0) (v, 0) (v, 0) =
      (a⁻¹ * G.inner x (v, 0) (v, 0)) • (u, 0) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  change EuclideanSpace ℝ (Fin n) at u v
  dsimp only
  have hinner :
      (cylinderMetric (scaleMetric a ha (roundMetric (E := E) (n := n)))).inner x
        (v, 0) (v, 0) = a * (roundMetric (E := E) (n := n)).inner x.1 v v := by
    erw [cylinderMetric_inner]
    change a * (roundMetric (E := E) (n := n)).inner x.1 v v + (0 : ℝ) * 0 = _
    ring
  rw [hinner]
  unfold cylinderMetric
  erw [riemannOp_productMetric, riemannOp_scaleMetric, round_riemann_one,
    riemannOp_line_eq_zero]
  rw [huv]
  change ((roundMetric (E := E) (n := n)).inner x.1 v v • u - (0 : ℝ) • v, (0 : ℝ)) =
    (a⁻¹ * (a * (roundMetric (E := E) (n := n)).inner x.1 v v)) • (u, 0)
  simp only [zero_smul, sub_zero, inv_mul_cancel_left₀ (ne_of_gt ha)]
  apply Prod.ext
  · rfl
  · change (0 : ℝ) = _ * 0
    ring

private theorem riemannOp_restricted_scaled_roundCylinder_horizontal_orthogonal
    (a : ℝ) (ha : 0 < a)
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ)) (x : U)
    (u v : TangentSpace (𝓡 n) x.val.1)
    (huv : (roundMetric (E := E) (n := n)).inner x.val.1 u v = 0) :
    let G := (cylinderMetric (scaleMetric a ha (roundMetric (E := E) (n := n)))).restrictOpen U
    riemannOp (leviCivitaConnection G) x (u, 0) (v, 0) (v, 0) =
      (a⁻¹ * G.inner x (v, 0) (v, 0)) • (u, 0) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  have hrestrict := riemannOp_restrictOpen
    (cylinderMetric (scaleMetric a ha (roundMetric (E := E) (n := n)))) U x
    (u, 0) (v, 0) (v, 0)
  rw [mfderiv_subtype_val] at hrestrict
  exact hrestrict.trans (riemannOp_scaled_roundCylinder_horizontal_orthogonal a ha x.val u v huv)

theorem metricRm04_restricted_scaled_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 2)
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ)) U) (x : U)
    {ε : ℝ} (hε : ε ≤ 1 / 1000)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((cylinderMetric (DifferentialGeometry.scaleMetric a ha (Geometry.roundMetric (E := E) (n := n)))).restrictOpen U)
      ((cylinderMetric (DifferentialGeometry.scaleMetric a ha (Geometry.roundMetric (E := E) (n := n)))).restrictOpen U) x ≤ ε)
    (u v : TangentSpace (𝓡 n) x.val.1) :
    (1 / 16 : ℝ) * (g.inner x (u, 0) (u, 0) * g.inner x (v, 0) (v, 0) -
      (g.inner x (u, 0) (v, 0)) ^ 2) ≤
      metricRm04StandardAt g x (u, 0) (v, 0) (v, 0) (u, 0) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  let A := fun u v w z : EuclideanSpace ℝ (Fin n) =>
    metricRm04StandardAt g x (u, 0) (v, 0) (w, 0) (z, 0)
  let lift : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hAlg : IsAlgCurvForm A := by
    have hbase : IsAlgCurvForm (fun u v w z : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x =>
        metricRm04StandardAt g x u v w z) :=
      mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    exact isAlgCurvForm_linearMap_pullback _ hbase lift.toLinearMap
  let G' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((Geometry.roundMetric (E := E) (n := n)).inner x.val.1 u).toLinearMap
      map_add' := continuousBilinear_toLinearMap_add
        ((Geometry.roundMetric (E := E) (n := n)).inner x.val.1)
      map_smul' := continuousBilinear_toLinearMap_smul
        ((Geometry.roundMetric (E := E) (n := n)).inner x.val.1) }
  let g' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((g.inner x (lift u)).comp lift).toLinearMap
      map_add' := continuousBilinear_pullback_toLinearMap_add (g.inner x) lift
      map_smul' := continuousBilinear_pullback_toLinearMap_smul (g.inner x) lift }
  apply hAlg.sectional_lower_bound_of_orthogonal G' g'
    (fun u hu => (Geometry.roundMetric (E := E) (n := n)).pos x.val.1 u hu)
    (fun u v => g.symm x (u, 0) (v, 0))
  intro v₀ w₀ hab
  have hk : 1 / 2 ≤ a⁻¹ := by
    simpa only [inv_eq_one_div] using inv_anti₀ ha ha2
  exact metricRm04_gram_le_of_curvatureOp_eq_smul g
    ((cylinderMetric (DifferentialGeometry.scaleMetric a ha (Geometry.roundMetric (E := E) (n := n)))).restrictOpen U) x hε hk hsmall (v₀, 0) (w₀, 0)
    (riemannOp_restricted_scaled_roundCylinder_horizontal_orthogonal a ha U x v₀ w₀ hab)

theorem metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ)) U) (x : U)
    {ε : ℝ} (hε : ε ≤ 1 / 1000)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((roundCylinderMetric (E := E) (n := n)).restrictOpen U)
      ((roundCylinderMetric (E := E) (n := n)).restrictOpen U) x ≤ ε)
    (u v : TangentSpace (𝓡 n) x.val.1) :
    (1 / 16 : ℝ) * (g.inner x (u, 0) (u, 0) * g.inner x (v, 0) (v, 0) -
      (g.inner x (u, 0) (v, 0)) ^ 2) ≤
      metricRm04StandardAt g x (u, 0) (v, 0) (v, 0) (u, 0) := by
  exact metricRm04_restricted_scaled_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    2 (by norm_num) le_rfl U g x hε hsmall u v

end DifferentialGeometry.Geometry.Curvature
