module

public import DifferentialGeometry.Geometry.Exponential.NormalBall.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

open Set Bundle _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Exponential.NormalBall



variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [T2Space (TangentBundle I M)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompleteSpace E] in
theorem dist_join_le
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {p : M} (c : NormalBallChart (I := I) p) {U : Set E}
    (h : c.MetricEquivOn g U) {x y : M} {t : Real}
    (ht : t ∈ Set.Icc (0 : Real) 1)
    (hjoin : Set.MapsTo (Comparison.Convexity.minJoin (I := I) g hEnorm x y)
      (Set.Icc (0 : Real) t) (c.hom.target ∩ c.inv ⁻¹' U)) :
    dist (c.inv x) (c.inv (Comparison.Convexity.minJoin (I := I) g hEnorm x y t)) ≤
      Real.sqrt 2 * (riemannianEDist I x y).toReal * t := by
  let w : TangentSpace I x := Comparison.Convexity.minimizingVec (I := I) g hEnorm x y
  let gamma : Real → M := Comparison.Convexity.minJoin (I := I) g hEnorm x y
  let eta : Real → E := c.inv ∘ gamma
  let d : Real := (riemannianEDist I x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using Comparison.Convexity.minJoin_cont (I := I) g hEnorm x y
  have hdiff : ∀ s ∈ Set.Icc (0 : Real) t, DifferentiableAt Real eta s := by
    intro s hs
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma s := by
      have hsmooth := intrinsicGeodesic_contMDiffOn (I := I) g hEnorm x w
      have hm := hsmooth.mdifferentiableOn one_ne_zero s (Set.mem_univ s)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) g hEnorm x w) s
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ s))
    have hinvDiff : MDifferentiableAt I 𝓘(Real, E) c.inv (gamma s) :=
      (c.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin hs).1).mdifferentiableAt
          (c.hom.open_target.mem_nhds (hjoin hs).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hinvDiff.comp s hgammaDiff)
  have hbound : ∀ s ∈ Set.Icc (0 : Real) t,
      ‖deriv eta s‖ ≤ Real.sqrt 2 * d := by
    intro s hs
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma s := by
      have hsmooth := intrinsicGeodesic_contMDiffOn (I := I) g hEnorm x w
      have hm := hsmooth.mdifferentiableOn one_ne_zero s (Set.mem_univ s)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) g hEnorm x w) s
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ s))
    have hinvDiff : MDifferentiableAt I 𝓘(Real, E) c.inv (gamma s) :=
      (c.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin hs).1).mdifferentiableAt
          (c.hom.open_target.mem_nhds (hjoin hs).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta s := by
      simpa only [eta] using hinvDiff.comp s hgammaDiff
    have hetaSource : eta s ∈ c.hom.source :=
      c.hom.map_target (hjoin hs).1
    have hhomDiff : MDifferentiableAt 𝓘(Real, E) I c.hom (eta s) :=
      (c.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource)
        |>.mdifferentiableAt (c.hom.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ q in nhds s, gamma q ∈ c.hom.target :=
      hgammaCont.continuousAt.eventually
        (c.hom.open_target.mem_nhds (hjoin hs).1)
    have heq : c.hom ∘ eta =ᶠ[nhds s] gamma := by
      filter_upwards [hnear] with q hq
      change c.hom (c.hom.symm (gamma q)) = gamma q
      exact c.hom.right_inv hq
    have hcomp :
        (mfderiv 𝓘(Real, E) I c.hom (eta s)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s) =
          mfderiv 𝓘(Real, Real) I gamma s := by
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := I) heq
      rw [mfderiv_comp s hhomDiff hetaDiff] at hderiv
      refine hderiv.trans ?_
      ext
      rfl
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s 1 =
        deriv eta s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, E) I c.hom (eta s) (deriv eta s) =
        mfderiv 𝓘(Real, Real) I gamma s 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, E) I c.hom (eta s))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta s 1) =
        mfderiv 𝓘(Real, Real) I gamma s 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : g.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ g.inner x w w := DifferentialGeometry.metric_inner_self_nonneg (I := I) g x w
      calc
        g.inner x w w = (Real.sqrt (g.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [Comparison.Convexity.minimizingVec_len (I := I) g hEnorm x y]
    have hspeed : g.inner (gamma s)
          (mfderiv 𝓘(Real, Real) I gamma s 1)
          (mfderiv 𝓘(Real, Real) I gamma s 1) = d ^ 2 := by
      calc
        _ = g.inner x w w := by
          change g.inner
            (intrinsicGeodesic (I := I) g hEnorm x w s)
            (mfderiv 𝓘(Real, Real) I
              (intrinsicGeodesic (I := I) g hEnorm x w) s 1)
            (mfderiv 𝓘(Real, Real) I
              (intrinsicGeodesic (I := I) g hEnorm x w) s 1) =
                g.inner x w w
          exact intrinsicGeodesic_speedSq_eq (I := I) g hEnorm x w s
        _ = d ^ 2 := hlaunch
    have hbase : c.hom (eta s) = gamma s := heq.self_of_nhds
    have hmetric : c.metric g (eta s)
          (deriv eta s) (deriv eta s) = d ^ 2 := by
      rw [c.metric_apply, hbase]
      exact (congrArg
        (fun v => g.inner (gamma s) v v) hvel).trans hspeed
    have hlower := (h (eta s) (hjoin hs).2 (deriv eta s)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta s‖ ^ 2 ≤ (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) t)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  have hend : dist (c.inv x) (c.inv (gamma t)) =
      ‖eta t - eta 0‖ := by
    rw [dist_eq_norm]
    dsimp only [eta, Function.comp_apply]
    have hgammaZero : gamma 0 = x := by
      dsimp only [gamma]
      exact Comparison.Convexity.minJoin_zero (I := I) g hEnorm x y
    rw [hgammaZero]
    exact norm_sub_rev _ _
  rw [hend]
  have ht_abs : |t| = t := abs_of_nonneg ht.1
  simpa only [Real.norm_eq_abs, sub_zero, ht_abs, d, mul_assoc] using hmean



end DifferentialGeometry.Geometry.Exponential.NormalBall
