module

public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.MeanCurvature

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set Matrix
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma hyperbolicDensity_div_tendsto (q : Real) (d : ℕ) :
    Tendsto (fun t => HyperbolicModel.hyperbolicDensity q d t / t ^ d) (𝓝[>] (0 : Real)) (𝓝 1) := by
  have hpow := (hyperbolicSnRatio_tendsto q).pow d
  rw [one_pow] at hpow
  have hfun : (fun t : Real => HyperbolicModel.hyperbolicDensity q d t / t ^ d)
      = fun t : Real => (HyperbolicModel.hyperbolicSn q t / t) ^ d := by
    funext t
    simp only [HyperbolicModel.hyperbolicDensity, div_pow]
  rw [hfun]
  exact hpow

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem curveDensity_pole
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        t ^ (Module.finrank Real E - 1))
      (𝓝[>] (0 : Real)) (𝓝 1) := by
  classical
  let ιp : TangentSpace I p ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) p
  let uE : E := ιp u
  let vE : Fin (Module.finrank Real E - 1) → E := fun i => ιp (v i)
  let C : Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E - 1)) Real :=
    fun k i => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (vE i) k
  let A : Real → Matrix (Fin (Module.finrank Real E - 1))
      (Fin (Module.finrank Real E - 1)) Real :=
    fun t => Cᵀ * normalGramMatrix (I := I) g p (t • uE) * C
  have hvE (i : Fin (Module.finrank Real E - 1)) :
      vE i = ∑ k, C k i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    dsimp only [C, vE]
    exact ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr (ιp (v i))).symm
  have hv (i : Fin (Module.finrank Real E - 1)) :
      v i = ∑ k, C k i • ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
    apply ιp.injective
    simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using hvE i
  have hG0 (k l : Fin (Module.finrank Real E)) :
      normalGramMatrix (I := I) g p (0 : E) k l =
        g.inner p (ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
          (ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)) := by
    rw [normalGram_apply, expMapDiffeo_zero]
    change
      g.inner p
          (mfderiv 𝓘(Real, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
          (mfderiv 𝓘(Real, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)) =
        g.inner p (ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
          (ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))
    simpa only [ιp, tangentSpaceModelContinuousLinearEquiv_symm_apply] using
      normalChartAt_metric_pullback_at_origin (I := I) g p
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)
  have hC0 :
      Cᵀ * normalGramMatrix (I := I) g p (0 : E) * C =
        (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real) := by
    have hbase0 :
        curveGram (I := I) g (fun _ : Real => p)
            (fun k (_ : Real) => ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) 0 =
          normalGramMatrix (I := I) g p (0 : E) := by
      ext k l
      simpa only [curveGram, Matrix.of_apply] using (hG0 k l).symm
    have hrect0 :=
      Variation.Jacobi.curveGram_rect (I := I) g (fun _ : Real => p)
        (fun k (_ : Real) => ιp.symm ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
        (fun i (_ : Real) => v i) 0 C hv
    rw [← hbase0, ← hrect0]
    ext i j
    simpa only [curveGram, Matrix.of_apply, Matrix.one_apply] using hON i j
  have hA0 :
      A 0 =
        (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real) := by
    with_unfolding_all
      simpa only [A, zero_smul] using hC0
  have htx :
      Tendsto (fun t : Real => t • uE) (𝓝[>] (0 : Real)) (𝓝 (0 : E)) := by
    have hcont : Continuous fun t : Real => t • uE :=
      continuous_id.smul continuous_const
    have hzero :
        Tendsto (fun t : Real => t • uE) (𝓝 (0 : Real)) (𝓝 (0 : E)) := by
      simpa using (hcont.continuousAt (x := (0 : Real))).tendsto
    exact hzero.mono_left inf_le_left
  have hnormal :
      Tendsto
        (fun t : Real => normalGramMatrix (I := I) g p (t • uE))
        (𝓝[>] (0 : Real))
        (𝓝 (normalGramMatrix (I := I) g p (0 : E))) :=
    (normalGram_contAt (I := I) g p).tendsto.comp htx
  have hA :
      Tendsto A (𝓝[>] (0 : Real))
        (𝓝 (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real)) := by
    rw [← hA0]
    have hmul : ContinuousAt
        (fun G : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real =>
          Cᵀ * G * C)
        (normalGramMatrix (I := I) g p (0 : E)) := by
      have hleft : Continuous
          (fun G : Matrix (Fin (Module.finrank Real E))
              (Fin (Module.finrank Real E)) Real => Cᵀ * G) :=
        continuous_const.matrix_mul continuous_id
      have hright : Continuous
          (fun G : Matrix (Fin (Module.finrank Real E))
              (Fin (Module.finrank Real E)) Real => C) :=
        continuous_const
      exact (hleft.matrix_mul hright).continuousAt
    dsimp only [A]
    convert hmul.tendsto.comp hnormal using 1
    all_goals first | rfl | simp only [zero_smul]
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : Real),
      t • uE ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : Real),
      ‖t • uE‖ < Exponential.GaussLemma.expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (Exponential.GaussLemma.expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hraw0 :=
    Bishop.intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p uE (0 : E)
  have hraw : ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
      intrinsicGeodesic (I := I) g hEnorm p u t =
          Exponential.radialCurve (I := I) g p uE t ∧
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) t : E) =
          (Exponential.Variation.radialJacobiField (I := I) g p uE (vE i) t : E) :=
    Filter.eventually_all.mpr fun i =>
      Bishop.intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p uE (vE i)
  have hgram : ∀ᶠ t in 𝓝[>] (0 : Real),
      curveGram (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
        (t ^ 2) • A t := by
    filter_upwards [hraw0, hraw, hsrc, hrad] with t hraw0t hrawt hsrct hradt
    have hγ :
        intrinsicGeodesic (I := I) g hEnorm p u t =
          Exponential.radialCurve (I := I) g p uE t :=
      hraw0t.1
    have hrecomb (i : Fin (Module.finrank Real E - 1)) :
        Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1 =
          ∑ k, C k i • Exponential.Variation.radialJacobiField (I := I) g p (t • uE)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1 := by
      calc
        Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1 =
            Exponential.Variation.radialJacobiField (I := I) g p (t • uE)
              (∑ k, C k i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1 := by rw [hvE i]
        _ = _ := radialJacobi_sum (I := I) g p (t • uE)
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (fun k => C k i) hradt
    have hbase :
        curveGram (I := I) g (Exponential.radialCurve (I := I) g p uE)
            (fun k t => Exponential.Variation.radialJacobiField (I := I) g p (t • uE)
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1) t =
          normalGramMatrix (I := I) g p (t • uE) := by
      rw [normalGram_radialMat (I := I) g p hsrct hradt]
      rfl
    have hrect :
        curveGram (I := I) g (Exponential.radialCurve (I := I) g p uE)
            (fun i t => Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1) t =
          A t := by
      rw [Variation.Jacobi.curveGram_rect (I := I) g (Exponential.radialCurve (I := I) g p uE)
        (fun k t => Exponential.Variation.radialJacobiField (I := I) g p (t • uE)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) 1)
        (fun i t => Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1)
        t C hrecomb, hbase]
    calc
      curveGram (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
          (t ^ 2) •
            curveGram (I := I) g (Exponential.radialCurve (I := I) g p uE)
              (fun i t => Exponential.Variation.radialJacobiField (I := I) g p (t • uE)
                (vE i) 1) t := by
        ext i j
        simp only [curveGram, Matrix.of_apply, Matrix.smul_apply]
        rw [hγ]
        change
          g.inner (Exponential.radialCurve (I := I) g p uE t)
              (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i) t : E)
              (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v j) t : E) =
            t ^ 2 *
              g.inner (Exponential.radialCurve (I := I) g p uE t)
                (Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1)
                (Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE j) 1)
        have hi :
            Exponential.Variation.radialJacobiField (I := I) g p uE (vE i) t =
              t • Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1 := by
          rw [radialJacobi_scale (I := I) g p uE (vE i) t]
          convert radialJacobi_one_smul (I := I) g p (t • uE) (vE i) t hradt using 1
          rfl
        have hj :
            Exponential.Variation.radialJacobiField (I := I) g p uE (vE j) t =
              t • Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE j) 1 := by
          rw [radialJacobi_scale (I := I) g p uE (vE j) t]
          convert radialJacobi_one_smul (I := I) g p (t • uE) (vE j) t hradt using 1
          rfl
        rw [(hrawt i).2, (hrawt j).2, hi, hj]
        let β : E →L[Real] E →L[Real] Real :=
          g.inner (Exponential.radialCurve (I := I) g p uE t)
        let X : E :=
          (Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE i) 1 : E)
        let Y : E :=
          (Exponential.Variation.radialJacobiField (I := I) g p (t • uE) (vE j) 1 : E)
        change β (t • X) (t • Y) = t ^ 2 * β X Y
        have hleft : β (t • X) (t • Y) = t * β X (t • Y) := by
          have h := congrArg (fun L : _ →L[Real] Real => L (t • Y)) (β.map_smul t X)
          with_unfolding_all
            simpa only [_root_.smul_apply, smul_eq_mul] using h
        have hright : β X (t • Y) = t * β X Y := by
          simpa only [smul_eq_mul] using (β X).map_smul t Y
        rw [hleft, hright, pow_two]
        ring
      _ = (t ^ 2) • A t := congrArg ((t ^ 2) • ·) hrect
  have hdet :
      Tendsto (fun t => (A t).det) (𝓝[>] (0 : Real)) (𝓝 1) := by
    change Tendsto ((fun G : Matrix (Fin (Module.finrank Real E - 1))
      (Fin (Module.finrank Real E - 1)) Real => G.det) ∘ A)
      (𝓝[>] (0 : Real)) (𝓝 1)
    simpa only [id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hA
  have hsqrt :
      Tendsto (fun t => Real.sqrt (A t).det) (𝓝[>] (0 : Real)) (𝓝 1) := by
    change Tendsto ((fun x : Real => Real.sqrt x) ∘ fun t => (A t).det)
      (𝓝[>] (0 : Real)) (𝓝 1)
    simpa only [Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdet
  refine hsqrt.congr' ?_
  filter_upwards [hgram, self_mem_nhdsWithin] with t hgramt ht
  have ht0 : (0 : Real) < t := ht
  have htpow : 0 < t ^ (Module.finrank Real E - 1) := pow_pos ht0 _
  simp only [curveDensity]
  rw [hgramt, Matrix.det_smul, Fintype.card_fin]
  have hpow :
      (t ^ 2) ^ (Module.finrank Real E - 1) =
        (t ^ (Module.finrank Real E - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (sq_nonneg (t ^ (Module.finrank Real E - 1))),
    Real.sqrt_sq_eq_abs, abs_of_pos htpow,
    mul_div_cancel_left₀ _ htpow.ne']

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem poleLimit
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real) (hq : 0 ≤ q)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank Real E - 1) t)
      (𝓝[>] (0 : Real)) (𝓝 1) := by
  have hcd := curveDensity_pole (I := I) g hEnorm p u v hON
  have hmd := hyperbolicDensity_div_tendsto (q * Real.sqrt (g.inner p u u))
    (Module.finrank Real E - 1)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : Real) < t := ht
  have hpow : (0 : Real) < t ^ (Module.finrank Real E - 1) := pow_pos ht0 _
  have hmdpos : 0 < HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u))
      (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht0
  simp only [Pi.div_apply]
  field_simp [hpow.ne', hmdpos.ne']

omit [CompleteSpace E] in
theorem transDens_le_hyperbolic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∀ t ∈ Set.Ioo (0 : Real) b,
        curveDensity (I := I) g γ V t ≤
          HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p u hu
  have hperp : ∀ i, g.inner p u (v i) = 0 := by
    intro i; rw [g.symm p u (v i)]; exact hperp' i
  have hanti := Bishop.intrinsicRatioOfFrame (I := I) g hEnorm p u q b hq hd hu v hON hperp hno hRic
  have hlim := poleLimit (I := I) g hEnorm p u q hq v hON
  refine ⟨v, hON, hperp, ?_⟩
  intro γ V ell t ht
  have hpos : 0 < HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1
  have hRatioLE :
      curveDensity (I := I) g γ V t /
        HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : Real),
        curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤
          curveDensity (I := I) g γ V s /
            HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Set.Ioo (0 : Real) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

omit [CompleteSpace E] in
theorem transDens_le_one
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) 1,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      curveDensity (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) 1 ≤
        HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u))
          (Module.finrank Real E - 1) 1 := by
  obtain ⟨v, hON, hperp, hbound⟩ :=
    transDens_le_hyperbolic (I := I) g hEnorm p u q 1 hq hd hu hno hRic
  refine ⟨v, hON, hperp, ?_⟩
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin (Module.finrank Real E - 1) →
      ∀ t, TangentSpace I (γ t) :=
    fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hγ :
      ContMDiffAt 𝓘(Real, Real) I (1 : WithTop ℕ∞) γ 1 := by
    simpa only [γ] using
      (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
        Filter.univ_mem
  have hVdiff : ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) 1) 1 := by
    intro i
    simpa only [γ, V] using
      (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) 1).1
  have hcurve :
      Tendsto (curveDensity (I := I) g γ V) (𝓝[<] (1 : Real))
        (𝓝 (curveDensity (I := I) g γ V 1)) :=
    (Variation.Jacobi.curveDensity_cont (I := I) (n := (1 : WithTop ℕ∞)) le_rfl
      g γ V 1 hγ hVdiff).tendsto.mono_left inf_le_left
  have hmodel :
      Tendsto (HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1))
        (𝓝[<] (1 : Real))
        (𝓝 (HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) 1)) :=
    (hyperbolicDen_continuous (q * ell) (Module.finrank Real E - 1)).continuousAt.tendsto
      |>.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto hcurve hmodel
  filter_upwards [Ioo_mem_nhdsLT (show (0 : Real) < 1 by norm_num)] with t ht
  simpa only [γ, V, ell] using hbound t ht

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem transDens_le_hyperbolic_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : ∀ t ∈ Set.Ioo (0 : Real) b,
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
          g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t) ≤
        ricciTensor (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t)
          (Connection.ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (Connection.ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∀ t ∈ Set.Ioo (0 : Real) b,
        curveDensity (I := I) g γ V t ≤
          HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hON, hperp'⟩ := Variation.PerpendicularFrame.exists_perp_pos (I := I) g p u hu
  have hperp : ∀ i, g.inner p u (v i) = 0 := by
    intro i; rw [g.symm p u (v i)]; exact hperp' i
  have hanti := Bishop.intrinsicRatioOfFrame_on (I := I) g hEnorm p u q b hq hd hu v hON hperp hno hRic
  have hlim := poleLimit (I := I) g hEnorm p u q hq v hON
  refine ⟨v, hON, hperp, ?_⟩
  intro γ V ell t ht
  have hpos : 0 < HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1
  have hRatioLE :
      curveDensity (I := I) g γ V t /
        HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : Real),
        curveDensity (I := I) g γ V t /
            HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤
          curveDensity (I := I) g γ V s /
            HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Set.Ioo (0 : Real) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem transDens_le_one_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) 1,
      ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : ∀ t ∈ Set.Ioo (0 : Real) 1,
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
          g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t) ≤
        ricciTensor (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t)
          (Connection.ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (Connection.ParallelTransport.curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      curveDensity (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)) 1 ≤
        HyperbolicModel.hyperbolicDensity (q * Real.sqrt (g.inner p u u))
          (Module.finrank Real E - 1) 1 := by
  obtain ⟨v, hON, hperp, hbound⟩ :=
    transDens_le_hyperbolic_on (I := I) g hEnorm p u q 1 hq hd hu hno hRic
  refine ⟨v, hON, hperp, ?_⟩
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin (Module.finrank Real E - 1) →
      ∀ t, TangentSpace I (γ t) :=
    fun i => Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hγ :
      ContMDiffAt 𝓘(Real, Real) I (1 : WithTop ℕ∞) γ 1 := by
    simpa only [γ] using
      (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
        Filter.univ_mem
  have hVdiff : ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) 1) 1 := by
    intro i
    simpa only [γ, V] using
      (Exponential.Variation.intrinsicJacobi_diff (I := I) g hEnorm p u (v i) 1).1
  have hcurve :
      Tendsto (curveDensity (I := I) g γ V) (𝓝[<] (1 : Real))
        (𝓝 (curveDensity (I := I) g γ V 1)) :=
    (Variation.Jacobi.curveDensity_cont (I := I) (n := (1 : WithTop ℕ∞)) le_rfl
      g γ V 1 hγ hVdiff).tendsto.mono_left inf_le_left
  have hmodel :
      Tendsto (HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1))
        (𝓝[<] (1 : Real))
        (𝓝 (HyperbolicModel.hyperbolicDensity (q * ell) (Module.finrank Real E - 1) 1)) :=
    (hyperbolicDen_continuous (q * ell) (Module.finrank Real E - 1)).continuousAt.tendsto
      |>.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto hcurve hmodel
  filter_upwards [Ioo_mem_nhdsLT (show (0 : Real) < 1 by norm_num)] with t ht
  simpa only [γ, V, ell] using hbound t ht

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem linIndep_of_ortho
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent Real e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hpair := congrArg (fun z : TangentSpace I x => g.inner x z (e j)) hc
  change g.inner x (∑ i, c i • e i) (e j) = g.inner x 0 (e j) at hpair
  rw [JacobiRiccati.map_sum_apply, map_zero, _root_.zero_apply] at hpair
  rw [Finset.sum_eq_single j] at hpair
  · calc
      c j = c j * 1 := by rw [mul_one]
      _ = c j * g.inner x (e j) (e j) := by rw [hON j j, ite_eq_left rfl]
      _ = g.inner x (c j • e j) (e j) :=
        (JacobiRiccati.bilin_smul_left (g.inner x) (c j) (e j) (e j)).symm
      _ = 0 := hpair
  · intro i _ hij
    calc
      g.inner x (c i • e i) (e j) = c i * g.inner x (e i) (e j) :=
        JacobiRiccati.bilin_smul_left (g.inner x) (c i) (e i) (e j)
      _ = c i * (if i = j then 1 else 0) := by rw [hON i j]
      _ = c i * 0 := by rw [ite_eq_right (by simpa using hij)]
      _ = 0 := mul_zero _
  · intro hj
    exact (hj (Finset.mem_univ j)).elim




end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar

end
