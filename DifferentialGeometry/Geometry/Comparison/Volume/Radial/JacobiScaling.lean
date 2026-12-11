module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticFormBounds
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Gronwall
public import DifferentialGeometry.Geometry.Comparison.Volume.Radial.Gronwall
public import DifferentialGeometry.Geometry.Exponential.Variation.Radial

@[expose] public section

section JacobiBoundsMerge

noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume.Radial

attribute [local instance] Fintype.ofFinite Classical.propDecidable




open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

private noncomputable def coeffModelCLM :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
  (toEuclidean (E := E)).symm.toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
private lemma coeffModelCLM_eq_sum
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    coeffModelCLM (E := E) v = ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
  have hvsum : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    let b := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    simpa [b, EuclideanSpace.basisFun_apply] using (b.sum_repr v).symm
  calc
    coeffModelCLM (E := E) v =
        (toEuclidean (E := E)).symm v := rfl
    _ = (toEuclidean (E := E)).symm (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) := by
          exact congrArg (toEuclidean (E := E)).symm hvsum
    _ = ∑ i, v i • (toEuclidean (E := E)).symm (EuclideanSpace.single i (1 : ℝ)) := by
          rw [map_sum]
          simp only [map_smul]
    _ = ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
          simp only [DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis_apply]

omit [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem exists_unitCoeff_ge
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ B : ℝ, 0 < B ∧
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B ≤ Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) := by
  have hfin : Module.finrank ℝ E ≠ 0 := NeZero.ne _
  have hfinpos : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero hfin
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)).toContinuousLinearMap
  let K : ℝ := ‖L‖ + 1
  have hK_pos : 0 < K := by
    have hL_nonneg : 0 ≤ ‖L‖ := norm_nonneg L
    linarith [hfinpos]
  obtain ⟨B, _, hB_pos, _, hbounds⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_sqrt_inner_bounds
      (b := g.inner p) (fun v hv => g.pos p v hv)
  refine ⟨B / K, div_pos hB_pos hK_pos, ?_⟩
  intro v hv
  have hanti :=
    (ContinuousLinearEquiv.antilipschitzWith ((toEuclidean (E := E)).symm)).le_mul_dist v 0
  have hunit_le : 1 ≤ K * ‖coeffModelCLM (E := E) v‖ := by
    simp only [map_zero, dist_zero_right] at hanti
    rw [hv] at hanti
    have hK0_le : (↑‖L‖₊ : ℝ) ≤ K := by
      simp [K, L]
    have hanti' : 1 ≤ (↑‖L‖₊ : ℝ) * ‖coeffModelCLM (E := E) v‖ := by
      simpa [L, coeffModelCLM] using hanti
    exact hanti'.trans
      (mul_le_mul_of_nonneg_right hK0_le (norm_nonneg _))
  have hnorm_lower : 1 / K ≤ ‖coeffModelCLM (E := E) v‖ :=
    (div_le_iff₀ hK_pos).2 (by rwa [mul_comm])
  have hB_le : B / K ≤ B * ‖coeffModelCLM (E := E) v‖ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hnorm_lower) hB_pos.le
  calc
    B / K ≤ B * ‖coeffModelCLM (E := E) v‖ := hB_le
    _ ≤ Real.sqrt (g.inner p (coeffModelCLM (E := E) v) (coeffModelCLM (E := E) v)) :=
        (hbounds (coeffModelCLM (E := E) v)).1
    _ = Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) := by
        rw [coeffModelCLM_eq_sum (E := E) v]
        rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem exists_unitCoeff_le
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) ≤ D := by
  let C : ℝ := ‖coeffModelCLM (E := E)‖
  obtain ⟨_, D, _, hD_pos, hbounds⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_sqrt_inner_bounds
      (b := g.inner p) (fun v hv => g.pos p v hv)
  refine ⟨D * C, mul_nonneg hD_pos.le (norm_nonneg _), ?_⟩
  intro v hv
  have hdir_le : ‖coeffModelCLM (E := E) v‖ ≤ C := by
    have hop := (coeffModelCLM (E := E)).le_opNorm v
    simpa [C, hv] using hop
  calc
    Real.sqrt
        (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
        = Real.sqrt (g.inner p (coeffModelCLM (E := E) v) (coeffModelCLM (E := E) v)) := by
          rw [coeffModelCLM_eq_sum (E := E) v]
          rfl
    _ ≤ D * ‖coeffModelCLM (E := E) v‖ := (hbounds (coeffModelCLM (E := E) v)).2
    _ ≤ D * C := mul_le_mul_of_nonneg_left hdir_le hD_pos.le

omit [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem exists_unitCoeff_bounds
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ B₀ D : ℝ, 0 < B₀ ∧ 0 ≤ D ∧
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B₀ ≤ Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) ∧
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) ≤ D) := by
  rcases exists_unitCoeff_ge (I := I) g p with ⟨B₀, hB₀_pos, hB₀⟩
  rcases exists_unitCoeff_le (I := I) g p with ⟨D, hD_nonneg, hD⟩
  exact ⟨B₀, D, hB₀_pos, hD_nonneg, hB₀, hD⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma unitDirScaleSmall {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r := by
  set C : ℝ := ‖coeffModelCLM (E := E)‖ with hC
  have hC_nonneg : 0 ≤ C := by
    simp [hC]
  have hden_pos : 0 < C + 1 := by linarith
  refine ⟨r / (C + 1), div_pos hr hden_pos, ?_⟩
  intro v hv
  have ha_pos : 0 < r / (C + 1) := div_pos hr hden_pos
  have hdir_le : ‖∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ ≤ C := by
    have hop := (coeffModelCLM (E := E)).le_opNorm v
    rw [hv, mul_one] at hop
    rw [← coeffModelCLM_eq_sum (E := E) v]
    simpa [hC] using hop
  have hdir_lt : ‖∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ < C + 1 := by
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
  calc
    r / (C + 1) * ‖∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖
        < r / (C + 1) * (C + 1) :=
          mul_lt_mul_of_pos_left hdir_lt ha_pos
    _ = r := by field_simp [ne_of_gt hden_pos]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma dir_deriv_radius
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (x : E)
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hdirSmall : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ‖∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i‖ < r) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0 : E) =
        ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
  intro v hv
  have hcurve :
      radialCurve (I := I) g p x =
        fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • x) :=
    rfl
  rw [hcurve]
  exact hderivRadius x (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) hx (hdirSmall v hv)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma dir_initial_ge
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {B : ℝ}
    (hB : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt
        (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))
    (hderiv : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0 : E) =
        ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt
        (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)) := by
  intro v hv
  rw [radialCurve_zero (I := I) g p x]
  rw [hderiv v hv]
  exact hB v hv

omit [T2Space M] [SigmaCompactSpace M] in
theorem exists_dirInitial_ge
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hderiv : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0 : E) =
        ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) :
    ∃ B : ℝ, 0 < B ∧
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B ≤ Real.sqrt
          (g.inner (radialCurve (I := I) g p x 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)) := by
  rcases exists_unitCoeff_ge (I := I) g p with ⟨B, hBpos, hB⟩
  exact ⟨B, hBpos, dir_initial_ge (I := I) g p x hB hderiv⟩

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_bounds_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) :
    (∀ t ∈ Icc (0 : ℝ) b,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) ≤
        t * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) t) ∧
    (∀ t ∈ Icc (0 : ℝ) b,
      t * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) t ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x w t)
          (Variation.radialJacobiField (I := I) g p x w t))) := by
  simpa [radialCurve] using
    covGronwall_bounds_at (I := I) g (radialCurve (I := I) g p x) hγ hcard F
      (Variation.radialJacobiField (I := I) g p x w) hK hb hpar hON hFdiff hJdiff
      hDJdiff hODE (Variation.radialJacobiField_zero (I := I) g p x w) rfl

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_bounds
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) :
    (∀ t ∈ Icc (0 : ℝ) b,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) ≤
        t * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) t) ∧
    (∀ t ∈ Icc (0 : ℝ) b,
      t * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) t ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x w t)
          (Variation.radialJacobiField (I := I) g p x w t))) := by
  refine radialJacobi_bounds_at (I := I) g p x w hK hb (fun t _ => ?_) hcard F
    hpar hON hFdiff hJdiff hDJdiff hODE
  exact hγ.contMDiffAt

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_bounds_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) :
    (Real.sqrt (g.inner (radialCurve (I := I) g p x 1)
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) ∧
    (Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x 1)
          (Variation.radialJacobiField (I := I) g p x w 1)
          (Variation.radialJacobiField (I := I) g p x w 1))) := by
  have hbounds := radialJacobi_bounds_at (I := I) g p x w hK hb hγ hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) b := ⟨by norm_num, h1b⟩
  constructor
  · simpa using hbounds.1 1 h1
  · simpa using hbounds.2 1 h1

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_bounds
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t)) :
    (Real.sqrt (g.inner (radialCurve (I := I) g p x 1)
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) ∧
    (Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤
        Real.sqrt (g.inner (radialCurve (I := I) g p x 1)
          (Variation.radialJacobiField (I := I) g p x w 1)
          (Variation.radialJacobiField (I := I) g p x w 1))) := by
  refine radialJacobi_one_bounds_at (I := I) g p x w hK hb h1b
    (fun t _ => ?_) hcard F hpar hON hFdiff hJdiff hDJdiff hODE
  exact hγ.contMDiffAt

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_le_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤ B) :
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B := by
  have hbounds := radialJacobi_one_bounds_at (I := I) g p x w hK hb h1b hγ hcard F
    hpar hON hFdiff hJdiff hDJdiff hODE
  have hupper :
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x w 1)
        (Variation.radialJacobiField (I := I) g p x w 1)) ≤
          Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x w) 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x w) 0)) +
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
                (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                  (Variation.radialJacobiField (I := I) g p x w) 0)
                (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                  (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 := by
    rw [← radialCurve_one (I := I) g p x]
    exact hbounds.1
  exact hupper.trans hB

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_le
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤ B) :
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B := by
  have hbounds := radialJacobi_one_bounds (I := I) g p x w hK hb h1b hγ hcard F
    hpar hON hFdiff hJdiff hDJdiff hODE
  have hupper :
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x w 1)
        (Variation.radialJacobiField (I := I) g p x w 1)) ≤
          Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x w) 0)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x w) 0)) +
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
                (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                  (Variation.radialJacobiField (I := I) g p x w) 0)
                (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                  (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 := by
    rw [← radialCurve_one (I := I) g p x]
    exact hbounds.1
  exact hupper.trans hB

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_ge_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) :
    B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) := by
  have hbounds := radialJacobi_one_bounds_at (I := I) g p x w hK hb h1b hγ hcard F
    hpar hON hFdiff hJdiff hDJdiff hODE
  have hlower :
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x w 1)
          (Variation.radialJacobiField (I := I) g p x w 1)) := by
    rw [← radialCurve_one (I := I) g p x]
    exact hbounds.2
  exact hB.trans hlower

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_one_ge
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) :
    B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) := by
  have hbounds := radialJacobi_one_bounds (I := I) g p x w hK hb h1b hγ hcard F
    hpar hON hFdiff hJdiff hDJdiff hODE
  have hlower :
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1 ≤
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x w 1)
          (Variation.radialJacobiField (I := I) g p x w 1)) := by
    rw [← radialCurve_one (I := I) g p x]
    exact hbounds.2
  exact hB.trans hlower

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_sq_ge_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) :
    B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1) := by
  have hsqrt :=
    radialJacobi_one_ge_at (I := I) g p x w hK hb h1b hγ hcard F hpar hON
      hFdiff hJdiff hDJdiff hODE hB
  have hsq :=
    (sq_le_sq₀ hB_nonneg (Real.sqrt_nonneg _)).2 hsqrt
  have hpoint :
      expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) =
        expMap (I := I) g p (show TangentSpace I p from x) := by
    rw [one_smul]
  have hJ_nonneg :
      0 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x w 1)
        (Variation.radialJacobiField (I := I) g p x w 1) := by
    exact metric_inner_self_nonneg (I := I) g _ _
  exact hsq.trans_eq (Real.sq_sqrt hJ_nonneg)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_sq_ge
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K b B : ℝ} (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x w t)
        (Variation.radialJacobiField (I := I) g p x w t))
    (hB :
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x w) 0)))) 1) :
    B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1) := by
  have hsqrt :=
    radialJacobi_one_ge (I := I) g p x w hK hb h1b hγ hcard F hpar hON
      hFdiff hJdiff hDJdiff hODE hB
  have hsq :=
    (sq_le_sq₀ hB_nonneg (Real.sqrt_nonneg _)).2 hsqrt
  have hpoint :
      expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) =
        expMap (I := I) g p (show TangentSpace I p from x) := by
    rw [one_smul]
  have hJ_nonneg :
      0 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x w 1)
        (Variation.radialJacobiField (I := I) g p x w 1) := by
    exact metric_inner_self_nonneg (I := I) g _ _
  exact hsq.trans_eq (Real.sq_sqrt hJ_nonneg)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_dir_ge_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b B : ℝ} (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t) t)
    (hDJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t) t)
    (hODE : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Ico (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) t)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) t))
    (hB : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x
                  (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x
                  (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)))) 1) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  intro v hv
  exact radialJacobi_sq_ge_at (I := I) g p x (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
    hB_nonneg hK hb h1b hγ hcard F hpar hON hFdiff (hJdiff v hv)
    (hDJdiff v hv) (hODE v hv) (hB v hv)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_dir_ge
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b B : ℝ} (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t) t)
    (hDJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t) t)
    (hODE : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Ico (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) t)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) t))
    (hB : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x
                  (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x
                  (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) 0)))) 1) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  intro v hv
  exact radialJacobi_sq_ge (I := I) g p x (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
    hB_nonneg hK hb h1b hγ hcard F hpar hON hFdiff (hJdiff v hv)
    (hDJdiff v hv) (hODE v hv) (hB v hv)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_fin_le_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hB : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)))) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  intro k
  exact radialJacobi_one_le_at (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) hK hb h1b hγ
    hcard F hpar hON hFdiff (hJdiff k) (hDJdiff k) (hODE k) (hB k)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_fin_le
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hB : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) +
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)))) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  intro k
  exact radialJacobi_one_le (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) hK hb h1b hγ
    hcard F hpar hON hFdiff (hJdiff k) (hDJdiff k) (hODE k) (hB k)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_fin_le_of_initial_bound_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  refine radialJacobi_fin_le_at (I := I) g p x hK hb h1b hγ hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE ?_
  intro k
  exact (add_le_add (hinit k)
    (gronwallBound_zero_mono_eps (le_max_of_le_left hK) zero_le_one
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hinit k) hb) hK))).trans hmodel

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space (TangentBundle I M)] in
theorem radialJacobi_fin_le_of_initial_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  refine radialJacobi_fin_le (I := I) g p x hK hb h1b hγ hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE ?_
  intro k
  set vnorm : ℝ :=
    Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0))
  have hvA : vnorm ≤ A := by
    simpa [vnorm] using hinit k
  have heps :
      K * (b * vnorm) ≤ K * (b * A) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvA hb) hK
  have hmax : 0 ≤ max K 1 := le_max_of_le_right (by norm_num : (0 : ℝ) ≤ 1)
  have hgb :
      gronwallBound 0 (max K 1) (K * (b * vnorm)) 1 ≤
        gronwallBound 0 (max K 1) (K * (b * A)) 1 :=
    gronwallBound_zero_mono_eps hmax (by norm_num) heps
  calc
    vnorm + gronwallBound 0 (max K 1) (K * (b * vnorm)) 1
        ≤ A + gronwallBound 0 (max K 1) (K * (b * A)) 1 :=
          add_le_add hvA hgb
    _ ≤ B := hmodel

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_initial_le_of_deriv_eq
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {A : ℝ}
    (hderiv : ∀ k : Fin (Module.finrank ℝ E),
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 : E) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0)) ≤ A := by
  intro k
  rw [radialCurve_zero (I := I) g p x]
  rw [hderiv k]
  exact hbasis k

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma fin_deriv_radius
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (x : E)
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hbasisSmall : ∀ k : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) :
    ∀ k : Fin (Module.finrank ℝ E),
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 : E) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
  intro k
  have hcurve :
      radialCurve (I := I) g p x =
        fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • x) :=
    rfl
  rw [hcurve]
  exact hderivRadius x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) hx (hbasisSmall k)

end Radial




end DifferentialGeometry.Geometry.Comparison.Volume.Radial

end

end JacobiBoundsMerge


noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume.Radial

attribute [local instance] Fintype.ofFinite Classical.propDecidable




open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private lemma sqrt_inner_le_of_smul_le
    (g : SmoothRiemannianMetric I M) (q : M) (v : TangentSpace I q)
    {a B : ℝ} (ha : 0 < a)
    (h : Real.sqrt (g.inner q (a • v) (a • v)) ≤ a * B) :
    Real.sqrt (g.inner q v v) ≤ B := by
  have hscale :
      g.inner q (a • v) (a • v) = a ^ 2 * g.inner q v v := by
    rw [map_smul (g.inner q), smul_apply,
      ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsqrt :
      Real.sqrt (a ^ 2 * g.inner q v v) =
        a * Real.sqrt (g.inner q v v) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  rw [hscale, hsqrt] at h
  exact (le_of_mul_le_mul_left h ha)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private lemma le_sqrt_inner_of_smul_ge
    (g : SmoothRiemannianMetric I M) (q : M) (v : TangentSpace I q)
    {a B : ℝ} (ha : 0 < a)
    (h : a * B ≤ Real.sqrt (g.inner q (a • v) (a • v))) :
    B ≤ Real.sqrt (g.inner q v v) := by
  have hscale :
      g.inner q (a • v) (a • v) = a ^ 2 * g.inner q v v := by
    rw [map_smul (g.inner q), smul_apply,
      ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsqrt :
      Real.sqrt (a ^ 2 * g.inner q v v) =
        a * Real.sqrt (g.inner q v v) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  rw [hscale, hsqrt] at h
  exact le_of_mul_le_mul_left h ha

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma radialJacobi_one_le_of_smul
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a B : ℝ} (ha : 0 < a)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hscaled :
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)) ≤ a * B) :
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B := by
  have hsmul := radialJacobi_one_smul (I := I) g p x w a hxrad
  rw [hsmul] at hscaled
  exact sqrt_inner_le_of_smul_le (I := I) g
    (expMap (I := I) g p (show TangentSpace I p from x))
    (Variation.radialJacobiField (I := I) g p x w 1) ha hscaled

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma radialJacobi_one_ge_of_smul
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a B : ℝ} (ha : 0 < a)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p)
    (hscaled :
      a * B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)
        (Variation.radialJacobiField (I := I) g p x (a • w) 1))) :
    B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) := by
  have hsmul := radialJacobi_one_smul (I := I) g p x w a hxrad
  rw [hsmul] at hscaled
  exact le_sqrt_inner_of_smul_ge (I := I) g
    (expMap (I := I) g p (show TangentSpace I p from x))
    (Variation.radialJacobiField (I := I) g p x w 1) ha hscaled

private noncomputable def basisNormSup : ℝ :=
  (Finset.univ : Finset (Fin (Module.finrank ℝ E))).sup'
    (by
      refine Finset.univ_nonempty_iff.mpr ?_
      exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩)
    (fun k => ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖)

private lemma basisNormSup_nonneg : 0 ≤ basisNormSup (E := E) := by
  classical
  unfold basisNormSup
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
    refine Finset.univ_nonempty_iff.mpr ?_
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  obtain ⟨k₀, hk₀⟩ := hne
  have hnn : (0 : ℝ) ≤ ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k₀‖ := norm_nonneg _
  exact hnn.trans (Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖) hk₀)

private lemma norm_basis_le_sup
    (k : Fin (Module.finrank ℝ E)) :
    ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ ≤ basisNormSup (E := E) := by
  classical
  unfold basisNormSup
  exact Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖)
    (Finset.mem_univ _)

lemma basisScaleSmall {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧
      ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r := by
  classical
  set C : ℝ := basisNormSup (E := E) with hC
  have hC_nonneg : 0 ≤ C := by
    simpa [hC] using basisNormSup_nonneg (E := E)
  have hden_pos : 0 < C + 1 := by linarith
  refine ⟨r / (C + 1), div_pos hr hden_pos, ?_⟩
  intro k
  have hscale_pos : 0 < r / (C + 1) := div_pos hr hden_pos
  have hk_le : ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ ≤ C := by
    simpa [hC] using norm_basis_le_sup (E := E) k
  have hk_lt : ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < C + 1 := lt_of_le_of_lt hk_le (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
  calc
    r / (C + 1) * ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖
        < r / (C + 1) * (C + 1) :=
          mul_lt_mul_of_pos_left hk_lt hscale_pos
    _ = r := by field_simp [ne_of_gt hden_pos]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma scaleSmall_of_le {a b r : ℝ} {v : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (hsmall : ‖b • v‖ < r) :
    ‖a • v‖ < r := by
  rw [norm_smul] at hsmall
  rw [norm_smul]
  have habs : ‖a‖ ≤ ‖b‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact hab
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right habs (norm_nonneg v)) hsmall

lemma basisUnitScaleSmall {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) ∧
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) := by
  obtain ⟨ab, hab_pos, hbasis⟩ := basisScaleSmall (E := E) hr
  obtain ⟨ad, had_pos, hdir⟩ := unitDirScaleSmall (E := E) hr
  refine ⟨min ab ad, lt_min hab_pos had_pos, ?_, ?_⟩
  · intro k
    exact scaleSmall_of_le
      (v := (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
      (le_of_lt (lt_min hab_pos had_pos))
      (le_of_lt hab_pos)
      (min_le_left ab ad)
      (hbasis k)
  · intro v hv
    exact scaleSmall_of_le
      (v := ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
      (le_of_lt (lt_min hab_pos had_pos))
      (le_of_lt had_pos)
      (min_le_right ab ad)
      (hdir v hv)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma basisInitial_smul_le
    (g : SmoothRiemannianMetric I M) (p : M) {a A : ℝ} (ha : 0 < a)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤
        a * A := by
  intro k
  let v : TangentSpace I p := (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k
  have hscale :
      g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) =
        a ^ 2 * g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
    have hscale_v : g.inner p (a • v) (a • v) = a ^ 2 * g.inner p v v := by
      rw [map_smul (g.inner p), smul_apply,
        ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    change g.inner p (a • v) (a • v) = a ^ 2 * g.inner p v v
    exact hscale_v
  have hsqrt :
      Real.sqrt (a ^ 2 * g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) =
        a * Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  rw [hscale, hsqrt]
  exact mul_le_mul_of_nonneg_left (hbasis k) ha.le

lemma model_le_smul {a K b A B : ℝ} (ha : 0 < a)
    (hmodel : A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    a * A + gronwallBound 0 (max K 1) (K * (b * (a * A))) 1 ≤ a * B := by
  have herr :
      gronwallBound 0 (max K 1) (K * (b * (a * A))) 1 =
        a * gronwallBound 0 (max K 1) (K * (b * A)) 1 := by
    have heps : K * (b * (a * A)) = a * (K * (b * A)) := by ring
    rw [heps, gronwallBound_zero_mul_eps]
  rw [herr]
  have hmul := mul_le_mul_of_nonneg_left hmodel ha.le
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma basisModel_le_smul
    (g : SmoothRiemannianMetric I M) (p : M) {a K b A B : ℝ} (ha : 0 < a)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel : A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    (∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤
        a * A) ∧
    a * A + gronwallBound 0 (max K 1) (K * (b * (a * A))) 1 ≤ a * B := by
  exact ⟨basisInitial_smul_le (I := I) g p ha hbasis, model_le_smul ha hmodel⟩

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialJacobi_fin_le_of_deriv_eq_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderiv : ∀ k : Fin (Module.finrank ℝ E),
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 : E) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B :=
  radialJacobi_fin_le_of_initial_bound_at (I := I) g p x hK hb h1b hγ hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE
    (radialJacobi_initial_le_of_deriv_eq (I := I) g p x hderiv hbasis) hmodel

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialJacobi_fin_le_of_deriv_eq
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderiv : ∀ k : Fin (Module.finrank ℝ E),
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 : E) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B :=
  radialJacobi_fin_le_of_deriv_eq_at (I := I) g p x hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE
    hderiv hbasis hmodel

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialJacobi_fin_le_of_radius_deriv_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {r K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hbasisSmall : ∀ k : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B :=
  radialJacobi_fin_le_of_deriv_eq_at (I := I) g p x hK hb h1b hγ hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE
    (fin_deriv_radius (I := I) g p x hderivRadius hx hbasisSmall)
    hbasis hmodel

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialJacobi_fin_le_of_radius_deriv
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {r K b A B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hbasisSmall : ∀ k : Fin (Module.finrank ℝ E), ‖(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hbasis : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ B) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B :=
  radialJacobi_fin_le_of_radius_deriv_at (I := I) g p x hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON
    hFdiff hJdiff hDJdiff hODE
    hderivRadius hx hbasisSmall hbasis hmodel

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_one_le_of_scaled_radius_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a r K b A B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r) (hwsmall : ‖a • w‖ < r)
    (hinit : Real.sqrt (g.inner p (a • w) (a • w)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B := by
  have hderiv :
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x (a • w)) 0 : E) = a • w := by
    exact hderivRadius x (a • w) hx hwsmall
  have hscaled :
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)) ≤ a * B := by
    refine radialJacobi_one_le_at (I := I) g p x (a • w) hK hb h1b hγ hcard F hpar hON
      hFdiff hJdiff hDJdiff hODE ?_
    set vnorm : ℝ :=
      Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) 0))
    have hvA : vnorm ≤ A := by
      have hraw :
          Real.sqrt (g.inner (radialCurve (I := I) g p x 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x (a • w)) 0)
              (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (Variation.radialJacobiField (I := I) g p x (a • w)) 0)) ≤ A := by
        rw [radialCurve_zero (I := I) g p x]
        rw [hderiv]
        exact hinit
      simpa [vnorm] using hraw
    have heps :
        K * (b * vnorm) ≤ K * (b * A) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvA hb) hK
    have hmax : 0 ≤ max K 1 := le_max_of_le_right (by norm_num : (0 : ℝ) ≤ 1)
    have hgb :
        gronwallBound 0 (max K 1) (K * (b * vnorm)) 1 ≤
          gronwallBound 0 (max K 1) (K * (b * A)) 1 :=
      gronwallBound_zero_mono_eps hmax (by norm_num) heps
    calc
      vnorm + gronwallBound 0 (max K 1) (K * (b * vnorm)) 1
          ≤ A + gronwallBound 0 (max K 1) (K * (b * A)) 1 :=
            add_le_add hvA hgb
      _ ≤ a * B := hmodel
  exact radialJacobi_one_le_of_smul (I := I) g p x w ha hxrad hscaled

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_one_le_of_scaled_radius
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a r K b A B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r) (hwsmall : ‖a • w‖ < r)
    (hinit : Real.sqrt (g.inner p (a • w) (a • w)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) ≤ B :=
  radialJacobi_one_le_of_scaled_radius_at (I := I) g p x w ha hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderivRadius hx hwsmall hinit hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_one_ge_of_scaled_radius_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a r K b B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r) (hwsmall : ‖a • w‖ < r)
    (hmodel :
      a * B ≤ Real.sqrt (g.inner p (a • w) (a • w)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner p (a • w) (a • w)))) 1)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) := by
  have hderiv :
      (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x (a • w)) 0 : E) = a • w := by
    exact hderivRadius x (a • w) hx hwsmall
  have hscaled :
      a * B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)
        (Variation.radialJacobiField (I := I) g p x (a • w) 1)) := by
    refine radialJacobi_one_ge_at (I := I) g p x (a • w) hK hb h1b hγ hcard F hpar hON
      hFdiff hJdiff hDJdiff hODE ?_
    rw [radialCurve_zero (I := I) g p x]
    rw [hderiv]
    exact hmodel
  exact radialJacobi_one_ge_of_smul (I := I) g p x w ha hxrad hscaled

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_one_ge_of_scaled_radius
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {a r K b B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • w)) s) t) t)
    (hODE : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • w)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t)
        (Variation.radialJacobiField (I := I) g p x (a • w) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r) (hwsmall : ‖a • w‖ < r)
    (hmodel :
      a * B ≤ Real.sqrt (g.inner p (a • w) (a • w)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner p (a • w) (a • w)))) 1)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (Variation.radialJacobiField (I := I) g p x w 1)
      (Variation.radialJacobiField (I := I) g p x w 1)) :=
  radialJacobi_one_ge_of_scaled_radius_at (I := I) g p x w ha hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderivRadius hx hwsmall hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_dir_ge_of_scaled_radius_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {a r K b B : ℝ} (ha : 0 < a) (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) t) t)
    (hDJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t) t)
    (hODE : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Ico (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t)
          (Variation.radialJacobiField (I := I) g p x
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hscaledSmall : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r)
    (hmodel : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a * B ≤ Real.sqrt
          (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt
              (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  intro v hv
  let w : E := ∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i
  have hsqrt :
      B ≤ Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x w 1)
        (Variation.radialJacobiField (I := I) g p x w 1)) := by
    exact radialJacobi_one_ge_of_scaled_radius_at (I := I) g p x w ha hK hb h1b hγ
      hcard F hpar hON hFdiff (hJdiff v hv) (hDJdiff v hv) (hODE v hv)
      hderivRadius hx (hscaledSmall v hv) (hmodel v hv) hxrad
  let q := expMap (I := I) g p (show TangentSpace I p from x)
  let J : TangentSpace I q := Variation.radialJacobiField (I := I) g p x w 1
  have hsq : B ^ 2 ≤ (Real.sqrt (g.inner q J J)) ^ 2 := by
    exact (sq_le_sq₀ hB_nonneg (Real.sqrt_nonneg _)).2 hsqrt
  have hJ_nonneg : 0 ≤ g.inner q J J := by
    rcases eq_or_ne J 0 with hJ | hJ
    · rw [hJ]
      have hzero :
          (g.inner q) (0 : TangentSpace I q) = (0 : TangentSpace I q →L[ℝ] ℝ) :=
        map_zero (g.inner q)
      rw [hzero]
      rfl
    · exact (g.pos q J hJ).le
  exact hsq.trans_eq (Real.sq_sqrt hJ_nonneg)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_dir_ge_of_scaled_radius
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {a r K b B : ℝ} (ha : 0 < a) (hB_nonneg : 0 ≤ B)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) t) t)
    (hDJdiff : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t) t)
    (hODE : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ∀ t ∈ Ico (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (Variation.radialJacobiField (I := I) g p x
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t)
          (Variation.radialJacobiField (I := I) g p x
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hscaledSmall : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r)
    (hmodel : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a * B ≤ Real.sqrt
          (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt
              (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
        (Variation.radialJacobiField (I := I) g p x
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) :=
  radialJacobi_dir_ge_of_scaled_radius_at (I := I) g p x ha hB_nonneg hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderivRadius hx hscaledSmall hmodel hxrad

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
lemma model_ge_of_smul
    (g : SmoothRiemannianMetric I M) (p : M) (w : E)
    {a K b B : ℝ} (ha : 0 < a)
    (hmodel :
      B ≤ Real.sqrt (g.inner p w w) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt (g.inner p w w))) 1) :
    a * B ≤ Real.sqrt (g.inner p (a • w) (a • w)) -
        gronwallBound 0 (max K 1)
          (K * (b * Real.sqrt (g.inner p (a • w) (a • w)))) 1 := by
  set s : ℝ := Real.sqrt (g.inner p w w) with hs
  have hsqrt :
      Real.sqrt (g.inner p (a • w) (a • w)) = a * s := by
    have hscale :
        g.inner p (a • w) (a • w) = a ^ 2 * g.inner p w w := by
      let v : TangentSpace I p := w
      have hscale_v : g.inner p (a • v) (a • v) = a ^ 2 * g.inner p v v := by
        rw [map_smul (g.inner p), smul_apply,
          ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
        ring
      change g.inner p (a • v) (a • v) = a ^ 2 * g.inner p v v
      exact hscale_v
    rw [hscale, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha, hs]
  have herr :
      gronwallBound 0 (max K 1) (K * (b * (a * s))) 1 =
        a * gronwallBound 0 (max K 1) (K * (b * s)) 1 := by
    have heps : K * (b * (a * s)) = a * (K * (b * s)) := by ring
    rw [heps, gronwallBound_zero_mul_eps]
  rw [hsqrt, herr]
  have hmul := mul_le_mul_of_nonneg_left hmodel ha.le
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma dirModel_ge_smul
    (g : SmoothRiemannianMetric I M) (p : M)
    {a K b B : ℝ} (ha : 0 < a)
    (hmodel : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt
              (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) 1) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      a * B ≤ Real.sqrt
          (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
            (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt
              (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1 := by
  intro v hv
  exact model_ge_of_smul (I := I) g p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) ha
    (hmodel v hv)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
lemma dirModel_ge_of_bounds
    (g : SmoothRiemannianMetric I M) (p : M)
    {K b B₀ D B : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B₀ ≤ Real.sqrt
        (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))
    (hhi : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      Real.sqrt
        (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) ≤ D)
    (hsmall :
      B ≤ B₀ - gronwallBound 0 (max K 1) (K * (b * D)) 1) :
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
      B ≤ Real.sqrt
          (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) -
          gronwallBound 0 (max K 1)
            (K * (b * Real.sqrt
              (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) 1 := by
  intro v hv
  set s : ℝ := Real.sqrt
    (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
      (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) with hs
  have hslo : B₀ ≤ s := by
    simpa [s] using hlo v hv
  have hshi : s ≤ D := by
    simpa [s] using hhi v hv
  have heps : K * (b * s) ≤ K * (b * D) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshi hb) hK
  have hmax : 0 ≤ max K 1 := le_max_of_le_right (by norm_num : (0 : ℝ) ≤ 1)
  have hgb :
      gronwallBound 0 (max K 1) (K * (b * s)) 1 ≤
        gronwallBound 0 (max K 1) (K * (b * D)) 1 :=
    gronwallBound_zero_mono_eps hmax (by norm_num) heps
  nlinarith

omit [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
lemma exists_dirModel_ge
    (g : SmoothRiemannianMetric I M) (p : M)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B ≤ Real.sqrt
            (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
              (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
                  (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))) 1 := by
  rcases exists_unitCoeff_bounds (I := I) g p with
    ⟨B₀, D, hB₀_pos, hD_nonneg, hlo, hhi⟩
  rcases exists_gron_small hB₀_pos hK hD_nonneg with ⟨b, B, hb_pos, hB_pos, hsmall⟩
  refine ⟨b, B, hb_pos, hB_pos, ?_⟩
  exact dirModel_ge_of_bounds (I := I) g p hK hb_pos.le hlo hhi hsmall

omit [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
lemma exists_dirModel_ge1
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ {k : ℝ}, 0 ≤ k → k ≤ K →
        ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
          B ≤ Real.sqrt
              (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
                (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) -
              gronwallBound 0 (max k 1)
                (k * Real.sqrt
                  (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
                    (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) 1 := by
  rcases exists_unitCoeff_bounds (I := I) g p with
    ⟨B₀, D, hB₀_pos, hD_nonneg, hlo, hhi⟩
  rcases exists_gron_smallK hB₀_pos hD_nonneg with ⟨K, B, hK_pos, hB_pos, hsmall⟩
  refine ⟨K, B, hK_pos, hB_pos, ?_⟩
  intro k hk_nonneg hk_le v hv
  set s : ℝ := Real.sqrt
    (g.inner p (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
      (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) with hs
  have hslo : B₀ ≤ s := by
    simpa [s] using hlo v hv
  have hshi : s ≤ D := by
    simpa [s] using hhi v hv
  have hsmall' :
      B ≤ B₀ - gronwallBound 0 (max k 1) (k * D) 1 :=
    hsmall hk_nonneg hk_le
  have heps : k * s ≤ k * D := mul_le_mul_of_nonneg_left hshi hk_nonneg
  have hmax : 0 ≤ max k 1 := le_max_of_le_right (by norm_num : (0 : ℝ) ≤ 1)
  have hgb :
      gronwallBound 0 (max k 1) (k * s) 1 ≤
        gronwallBound 0 (max k 1) (k * D) 1 :=
    gronwallBound_zero_mono_eps hmax (by norm_num) heps
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_fin_le_of_scaled_radius_at
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {a r K b A B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hscaledSmall : ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  intro k
  exact radialJacobi_one_le_of_scaled_radius_at (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    ha hK hb h1b hγ hcard F hpar hON hFdiff (hJdiff k) (hDJdiff k) (hODE k)
    hderivRadius hx (hscaledSmall k) (hinit k) hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem radialJacobi_fin_le_of_scaled_radius
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {a r K b A B : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (h1b : (1 : ℝ) ≤ b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard : ∀ t : ℝ,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)))
    (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
        if i = j then (1 : ℝ) else 0)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t)
    (hJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) t) t)
    (hDJdiff : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t) t)
    (hODE : ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t)
        (Variation.radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) t))
    (hderivRadius : ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w)
    (hx : ‖x‖ < r)
    (hscaledSmall : ∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r)
    (hinit : ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A)
    (hmodel :
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B)
    (hxrad : ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ∀ k : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B :=
  radialJacobi_fin_le_of_scaled_radius_at (I := I) g p x ha hK hb h1b
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderivRadius hx hscaledSmall hinit hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_radius_radialJacobi_basis_sqrt_inner_le_at_one
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b → b ≤ 1 →
      (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  obtain ⟨r₀, hr₀, hdata⟩ :=
    exists_radial_jacobi_regularity_and_second_derivative_bound (I := I) g p
  obtain ⟨r₁, hr₁, hderiv⟩ := exists_radialJacobi_deriv_radius (I := I) g p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro x hx a K R Vb b A B ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hγ ι _ _ _ hcard F hpar hON hFdiff hinit hmodel hxrad
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  intro k
  have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₁ : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hw₀ : ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r₀ :=
    lt_of_lt_of_le (hsmall k) (min_le_left _ _)
  have hw₁ : ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r₁ :=
    lt_of_lt_of_le (hsmall k) (min_le_right _ _)
  obtain ⟨hJdiff, hDJdiff, hODE⟩ :=
    hdata x (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
      hx₀ hw₀ hK hVb hb1 hlaunch hKbound hRm
  exact radialJacobi_one_le_of_scaled_radius_at (I := I) g p x
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
    ha hK hb0 h1b hγ hcard F hpar hON hFdiff hJdiff hDJdiff hODE
    hderiv hx₁ hw₁ (hinit k) hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_fin_le_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b A B : ℝ}, 0 < a → 0 ≤ K → 0 ≤ Vb → 0 ≤ b → b ≤ 1 →
      (1 : ℝ) ≤ b →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner p (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) (a • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) ≤ A) →
      A + gronwallBound 0 (max K 1) (K * (b * A)) 1 ≤ a * B →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ∀ k : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
          (Variation.radialJacobiField (I := I) g p x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)) ≤ B := by
  obtain ⟨r, hr, h⟩ := exists_radius_radialJacobi_basis_sqrt_inner_le_at_one (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b A B ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hγ ι _ _ _ hcard F hpar hON hFdiff hinit hmodel hxrad
  exact h x hx ha hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hinit hmodel hxrad

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_radius_radialJacobi_directional_inner_ge_at_one
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b B : ℝ}, 0 < a → 0 ≤ B → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) b,
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  obtain ⟨r₀, hr₀, hdata⟩ :=
    exists_radial_jacobi_regularity_and_second_derivative_bound (I := I) g p
  obtain ⟨r₁, hr₁, hderiv⟩ := exists_radialJacobi_deriv_radius (I := I) g p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro x hx a K R Vb b B ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hγ ι _ _ _ hcard F hpar hON hFdiff hmodel hxrad
  let : Fintype ι := ‹Fintype ι›
  let : DecidableEq ι := ‹DecidableEq ι›
  let : Nonempty ι := ‹Nonempty ι›
  have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₁ : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hscaledData :=
    fun (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hv : ‖v‖ = 1) =>
      hdata x (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
        hx₀ (lt_of_lt_of_le (hsmall v hv) (min_le_left _ _))
        hK hVb hb1 hlaunch hKbound hRm
  have hderiv' : ∀ x w : E, ‖x‖ < min r₀ r₁ → ‖w‖ < min r₀ r₁ →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w := by
    intro y z hy hz
    exact hderiv y z (lt_of_lt_of_le hy (min_le_right _ _))
      (lt_of_lt_of_le hz (min_le_right _ _))
  refine radialJacobi_dir_ge_of_scaled_radius_at (I := I) g p x ha hB hK hb0 h1b hγ
    hcard F hpar hON hFdiff ?_ ?_ ?_ hderiv' hx hsmall hmodel hxrad
  · exact fun v hv => (hscaledData v hv).1
  · exact fun v hv => (hscaledData v hv).2.1
  · exact fun v hv => (hscaledData v hv).2.2

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_dir_ge_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b B : ℝ}, 0 < a → 0 ≤ B → 0 ≤ K → 0 ≤ Vb → 0 ≤ b →
      b ≤ 1 → (1 : ℝ) ≤ b →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        ‖a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      ContMDiff 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) →
      ∀ {ι : Type*}, [Fintype ι] → [DecidableEq ι] → [Nonempty ι] →
      (∀ t : ℝ,
        Fintype.card ι = Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) →
      (F : ι → ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t)) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) →
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        a * B ≤ Real.sqrt
            (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
              (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) -
            gronwallBound 0 (max K 1)
              (K * (b * Real.sqrt
                (g.inner p (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
                  (a • (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))))) 1) →
      ‖x‖ < GaussLemma.expMapC2Radius (I := I) g p →
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ = 1 →
        B ^ 2 ≤ g.inner (expMap (I := I) g p (show TangentSpace I p from x))
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1)
          (Variation.radialJacobiField (I := I) g p x
            (∑ i, v i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) 1) := by
  obtain ⟨r, hr, h⟩ := exists_radius_radialJacobi_directional_inner_ge_at_one (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b B ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    hγ ι _ _ _ hcard F hpar hON hFdiff hmodel hxrad
  exact h x hx ha hB hK hVb hb0 hb1 h1b hsmall hlaunch hKbound hRm
    (fun _ _ => hγ.contMDiffAt) hcard F hpar hON hFdiff hmodel hxrad

end Radial




end DifferentialGeometry.Geometry.Comparison.Volume.Radial
