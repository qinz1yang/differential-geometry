module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Gronwall
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.PairPositivity
public import DifferentialGeometry.Geometry.Comparison.Volume.Radial.Gronwall
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.Frame
public import DifferentialGeometry.Geometry.Exponential.Smoothness.Framed

public section

open Bundle Manifold
open scoped ContDiff

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Exponential.ConjugatePoint

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section

open DifferentialGeometry.Geometry.Connection.ParallelTransport DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong DifferentialGeometry.Geometry.Connection.ParallelTransport DifferentialGeometry.Geometry.Exponential.Variation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem injective_mfderiv_expMap_of_curvature_upper_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    {κ : ℝ} (hκ : κ < (Real.pi / 2) ^ 2)
    (hcurv : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ v : TangentSpace I (radialCurve (I := I) g p x t),
        g.inner (radialCurve (I := I) g p x t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
              (radialCurve (I := I) g p x t)) v
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) v ≤
          κ * g.inner (radialCurve (I := I) g p x t) v v) :
    Function.Injective
      (mfderiv 𝓘(ℝ, E) I
        (fun u : E => expMap (I := I) g p (show TangentSpace I p from u)) x) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  let γ := radialCurve (I := I) g p x
  let J : ∀ t, TangentSpace I (γ t) := radialJacobiField (I := I) g p x w
  let U : Set ℝ := {t | (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p}
  have hU : IsOpen U :=
    (Smoothness.isOpen_expDomain (I := I) g p).preimage
      (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => x)))
  have hdom t (ht : t ∈ Icc (0 : ℝ) 1) := smul_mem_expDomain hx ht
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U := by
    intro t ht
    exact ((Smoothness.contMDiffAt_expMap (I := I) g p ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hdiff t (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t :=
    differentiableAt_chartRep_radialJacobiField (I := I) g p x w (hdom t ht)
  have hJ1 : J 1 = 0 :=
    (radialJacobiField_one (I := I) g p x w hx).trans hw
  have hzero := Comparison.Variation.Jacobi.jacobi_eq_zero_of_endpoints_eq_zero (I := I) g γ J
    (a := 0) (b := 1) zero_le_one hU (fun t ht => hdom t ht) hγ hdiff
    (fun t ht => differentiableAt_chartRep_covDerivAlong_radialJacobiField
      (I := I) g p x w (hdom t ht))
    (fun t ht => isJacobiAt_radialJacobiField (I := I) g p x w (hdom t ht))
    (radialJacobiField_zero (I := I) g p x w) hJ1
    (κ := κ) (by simpa only [sub_zero, one_pow, mul_one] using hκ)
    (fun t ht => hcurv t ht (J t))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrep : EqOn (chartRepAt (I := I) γ J 0) (fun _ => (0 : E)) (Icc 0 1) := by
    intro t ht
    simp only [chartRepAt_apply, hzero t ht, map_zero]
  have hderiv : deriv (chartRepAt (I := I) γ J 0) 0 = 0 := by
    have hc := (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : E)).congr_of_mem
      hrep h0
    exact ((hdiff 0 h0).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0)).symm.trans
      (hc.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0))
  have hD : covDerivAlong (I := I) g γ J 0 = 0 := by
    apply (Derivative.covDerivAlong_eq_zero_iff (I := I) g γ J 0).mpr
    rw [chartCovDerivAlong_def, hderiv, hrep h0]
    rw [Connection.ParallelTransport.contraction_zero_right, add_zero]
  exact (covDerivAlong_radialJacobiField_zero (I := I) g p x w).symm.trans hD

end

section

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong DifferentialGeometry.Geometry.Exponential.Smoothness DifferentialGeometry.Geometry.Connection.ParallelTransport

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem radialJacobiField_ne_zero_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    {K R Vb : ℝ}
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb)
    (hRm : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R)
    (hcoef : Real.sqrt (Module.finrank ℝ E) * R * Vb ^ 2 ≤ K)
    (hw : w ≠ 0)
    (hsmall : gronwallBound 0 (max K 1) K 1 < 1) :
    Variation.radialJacobiField (I := I) g p x w 1 ≠ 0 := by
  classical
  have hVb : 0 ≤ Vb :=
    (Real.sqrt_nonneg _).trans (hV (1 / 2) (by constructor <;> norm_num))
  have hR : 0 ≤ R :=
    (Real.sqrt_nonneg _).trans (hRm (1 / 2) (by constructor <;> norm_num))
  have hK : 0 ≤ K :=
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) (sq_nonneg Vb)).trans hcoef
  have hcoef' : Real.sqrt ((Fintype.card
      (Fin 1 → Fin (Module.finrank ℝ E)) : ℝ)) * R * Vb ^ 2 ≤ K := by
    simpa only [Fintype.card_fun, Fintype.card_fin, pow_one] using hcoef
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := smul_mem_expDomain hx ht
  have hdim : Module.finrank ℝ E ≠ 0 := by
    intro hzero
    let _ : Subsingleton E := Module.finrank_zero_iff.1 hzero
    exact hw (Subsingleton.elim w 0)
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 (radialCurve (I := I) g p x) t := by
    intro t ht
    have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun s : ℝ => s • x) t :=
      (contMDiff_id.smul contMDiff_const).contMDiffAt
    have hexp := contMDiffAt_expMap (I := I) g p (hdom t ht)
    exact (hexp.comp t hline).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨F, hFdiff, hpar, hON⟩ :=
    Radial.exists_parallel_orthonormal_frame_expMap_smul (I := I) g p x zero_le_one
      (hdom 1 ⟨zero_le_one, le_rfl⟩)
  have hcard : ∀ t : ℝ, Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t)) :=
    fun _ => (Fintype.card_fin _).trans rfl
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (Variation.radialJacobiField (I := I) g p x w) t) t ∧
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (fun u => covDerivAlong (I := I) g
              (radialCurve (I := I) g p x)
              (Variation.radialJacobiField (I := I) g p x w) u) t) t := by
    intro t ht
    exact ⟨Variation.differentiableAt_chartRep_radialJacobiField (I := I) g p x w (hdom t ht),
      Variation.differentiableAt_chartRep_covDerivAlong_radialJacobiField
        (I := I) g p x w (hdom t ht)⟩
  have hJac : ∀ t ∈ Ioo (0 : ℝ) 1,
      Comparison.Variation.Jacobi.IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (Variation.radialJacobiField (I := I) g p x w) t := by
    intro t ht
    exact Variation.isJacobiAt_radialJacobiField (I := I) g p x w (hdom t ⟨ht.1.le, ht.2.le⟩)
  have hbasis : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
          (TangentSpace I (radialCurve (I := I) g p x t)),
        ∀ i j,
          g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
            if i = j then (1 : ℝ) else 0 := by
    intro t _ht
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (I := I) g (radialCurve (I := I) g p x t)
  choose basis hBasisON using hbasis
  have hcurv := by
    refine Comparison.Volume.Radial.curvature_term_sq_le_on_Ioo_of_tensor_velocity_bound (I := I) g p x w hK hVb basis
      (fun t ht i j => hBasisON t ht i j) hV ?_
    intro t ht
    set C : ℝ :=
      Real.sqrt ((Fintype.card (Fin 1 → Fin (Module.finrank ℝ E)) : ℝ))
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    have hV2 : 0 ≤ Vb ^ 2 := sq_nonneg Vb
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRm t ht) hC) hV2).trans hcoef'
  have hD2 :
      covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g
          (radialCurve (I := I) g p x)
          (Variation.radialJacobiField (I := I) g p x w) s) 0 = 0 := by
    apply Comparison.Volume.Radial.d2_zero_of_jacobian0 (I := I) g p x w
    exact Variation.isJacobiAt_radialJacobiField_zero (I := I) g p x w
  have hODE := Comparison.Volume.Radial.ode_Ico_of_Ioo_d2 (I := I) g p x w hJac hcurv hD2
  have hDJ0 : covDerivAlong (I := I) g
      (radialCurve (I := I) g p x)
      (Variation.radialJacobiField (I := I) g p x w) 0 =
        (show TangentSpace I (radialCurve (I := I) g p x 0) from w) := by
    change (covDerivAlong (I := I) g
      (radialCurve (I := I) g p x)
      (Variation.radialJacobiField (I := I) g p x w) 0 : E) = w
    exact Variation.covDerivAlong_radialJacobiField_zero (I := I) g p x w
  have hs : 0 < Real.sqrt (g.inner p w w) :=
    Real.sqrt_pos.2 (g.pos p w hw)
  have hsmall' :
      gronwallBound 0 (max K 1)
          (K * ((1 : ℝ) * Real.sqrt (g.inner p w w))) 1 <
        (1 : ℝ) * Real.sqrt (g.inner p w w) := by
    have hscaled := mul_lt_mul_of_pos_left hsmall hs
    have herr :
        gronwallBound 0 (max K 1)
            (K * ((1 : ℝ) * Real.sqrt (g.inner p w w))) 1 =
          Real.sqrt (g.inner p w w) * gronwallBound 0 (max K 1) K 1 := by
      have heps : K * ((1 : ℝ) * Real.sqrt (g.inner p w w)) =
          Real.sqrt (g.inner p w w) * K := by ring
      rw [heps, gronwallBound_zero_mul_eps]
    rw [herr]
    simpa only [one_mul, mul_one] using hscaled
  have hγ0 : radialCurve (I := I) g p x 0 = p := by
    simp only [radialCurve, zero_smul]
    exact expMap_zero (I := I) g p
  apply Comparison.Variation.Covariant.covGronwall_ne_zero_at (I := I) g
    (radialCurve (I := I) g p x) hγ hcard F
    (Variation.radialJacobiField (I := I) g p x w) hK zero_lt_one
    hpar hON hFdiff (fun t ht => (hreg t ht).1)
    (fun t ht => (hreg t ht).2) hODE
    (Variation.radialJacobiField_zero (I := I) g p x w) hDJ0
  rw [hγ0]
  exact hsmall'

end



open DifferentialGeometry.Geometry.Exponential.Variation DifferentialGeometry.Geometry.Connection.ParallelTransport

theorem injective_mfderiv_expMap_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {K R Vb : ℝ}
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb)
    (hRm : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R)
    (hcoef : Real.sqrt (Module.finrank ℝ E) * R * Vb ^ 2 ≤ K)
    (hsmall : gronwallBound 0 (max K 1) K 1 < 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, E) I
        (fun u : E => expMap (I := I) g p
          (show TangentSpace I p from u)) x) := by
  rw [injective_iff_map_eq_zero]
  intro w hzero
  by_contra hw
  have hne := radialJacobiField_ne_zero_of_curvature_bound (I := I) g p x w hx
    hV hRm hcoef hw hsmall
  exact hne ((radialJacobiField_one (I := I) g p x w hx).trans hzero)



end Normed



open DifferentialGeometry.Geometry.Exponential.Variation DifferentialGeometry.Geometry.Exponential.Smoothness DifferentialGeometry.Geometry.Connection.ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem injective_mfderiv_framedExpMap_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (p : M) (z : E)
    {K R Vb : ℝ}
    (hz : NormalCoordinates.normalFrame (I := I) (E := E) g p z ∈ expDomain (I := I) g p)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (g.inner
        (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t)
        (curveVelocity (I := I)
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z)) t)
        (curveVelocity (I := I)
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z)) t)) ≤ Vb)
    (hRm : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t))) ≤ R)
    (hcoef : Real.sqrt (Module.finrank ℝ E) * R * Vb ^ 2 ≤ K)
    (hsmall : gronwallBound 0 (max K 1) K 1 < 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, E) I (NormalCoordinates.framedExpMap (I := I) (E := E) g p) z) := by
  have hinj := injective_mfderiv_expMap_of_curvature_bound (I := I) g p
    (NormalCoordinates.normalFrame (I := I) (E := E) g p z) hz hV hRm hcoef hsmall
  rw [mfderiv_framedExpMap (I := I) g p hz]
  exact hinj.comp (NormalCoordinates.normalFrame (I := I) (E := E) g p).injective

theorem isLocalDiffeomorphOn_framedExpMap_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (p : M) {U : Set E}
    (hU : IsOpen U) {K R Vb : ℝ}
    (hdom : ∀ z ∈ U, NormalCoordinates.normalFrame (I := I) (E := E) g p z ∈ expDomain (I := I) g p)
    (hV : ∀ z ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (g.inner
        (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t)
        (curveVelocity (I := I)
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z)) t)
        (curveVelocity (I := I)
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z)) t)) ≤ Vb)
    (hRm : ∀ z ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
        (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g
          (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) (E := E) g p z) t))) ≤ R)
    (hcoef : Real.sqrt (Module.finrank ℝ E) * R * Vb ^ 2 ≤ K)
    (hsmall : gronwallBound 0 (max K 1) K 1 < 1) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (NormalCoordinates.framedExpMap (I := I) (E := E) g p) U := by
  apply isLocalDiffeomorphOn_framedExpMap (I := I) g p hU hdom
  intro z hz
  exact injective_mfderiv_framedExpMap_of_curvature_bound (I := I) g p z (hdom z hz)
    (hV z hz) (hRm z hz) hcoef hsmall



end DifferentialGeometry.Geometry.Exponential.ConjugatePoint
