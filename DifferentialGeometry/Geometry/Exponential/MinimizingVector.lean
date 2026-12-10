module

public import Mathlib.Topology.Compactness.Compact
public import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic
public import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import DifferentialGeometry.Topology.Order.Argmin

public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

theorem tendsto_minimizingVec_of_unique
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {p q : M} {u : TangentSpace I p}
    (huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic g hEnorm p v = q →
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal → v = u) :
    Tendsto (Comparison.Convexity.minimizingVec g hEnorm p) (𝓝 q) (𝓝 u) := by
  let d : M → ℝ := fun z => (riemannianEDist I p z).toReal
  have hd : Continuous d := by
    have hed : Continuous (fun z : M => riemannianEDist I p z) :=
      (Exponential.continuous_riemannianEDist_to (I := I) p).congr
        (fun _ => Manifold.riemannianEDist_comm)
    exact continuousOn_univ.mp (ENNReal.continuousOn_toReal.comp'
      hed.continuousOn (fun z _ => Exponential.riemannianEDist_ne_top (I := I) p z))
  let dq : M → ℝ := fun z => (riemannianEDist I z q).toReal
  have hdq : Continuous dq :=
    continuousOn_univ.mp (ENNReal.continuousOn_toReal.comp'
      (Exponential.continuous_riemannianEDist_to (I := I) q).continuousOn
      (fun z _ => Exponential.riemannianEDist_ne_top (I := I) z q))
  let C : ℝ := d q + 1
  let K : Set E := {v : E | Real.sqrt (g.inner p v v) ≤ C}
  let F : M → E → ℝ := fun z v =>
    |(riemannianEDist (I := I) (expMapIntrinsic (I := I) g hEnorm p v) q).toReal - dq z| +
      |Real.sqrt (g.inner p v v) - d z|
  have hK : IsCompact K := Exponential.gLenBall_isCompact g p C
  have hF : Continuous (Function.uncurry F) := by
    have hexp : Continuous (fun v : E =>
        expMapIntrinsic (I := I) g hEnorm p v) :=
      expMapIntrinsic_continuous (I := I) g hEnorm p
    have hfirst : Continuous (fun w : M × E =>
        (riemannianEDist (I := I) (expMapIntrinsic (I := I) g hEnorm p w.2) q).toReal) :=
      hdq.comp (hexp.comp continuous_snd)
    have hsecond : Continuous (fun w : M × E =>
        Real.sqrt (g.inner p w.2 w.2) - d w.1) :=
      ((Exponential.continuous_sqrt_gInner_self g p).comp continuous_snd).sub
        (hd.comp continuous_fst)
    change Continuous (fun w : M × E =>
      |(riemannianEDist (I := I) (expMapIntrinsic (I := I) g hEnorm p w.2) q).toReal -
        dq w.1| + |Real.sqrt (g.inner p w.2 w.2) - d w.1|)
    exact (hfirst.sub (hdq.comp continuous_fst)).abs.add hsecond.abs
  have hFc (z : M) : F z (Comparison.Convexity.minimizingVec g hEnorm p z) = 0 := by
    dsimp only [F, dq, d]
    rw [Comparison.Convexity.minimizingVec_exp, Comparison.Convexity.minimizingVec_len]
    simp only [sub_self, abs_zero, add_zero]
  have hmem : ∀ᶠ z in 𝓝 q, Comparison.Convexity.minimizingVec g hEnorm p z ∈ K := by
    filter_upwards [hd.continuousAt (Iio_mem_nhds (lt_add_one _))] with z hz
    change Real.sqrt (g.inner p (Comparison.Convexity.minimizingVec g hEnorm p z)
      (Comparison.Convexity.minimizingVec g hEnorm p z)) ≤ C
    rw [Comparison.Convexity.minimizingVec_len]
    exact hz.le
  have hmin : ∀ᶠ z in 𝓝 q,
      IsMinOn (F z) K (Comparison.Convexity.minimizingVec g hEnorm p z) := by
    filter_upwards with z
    refine isMinOn_iff.mpr fun y _ => ?_
    rw [hFc z]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc0 : Comparison.Convexity.minimizingVec g hEnorm p q ∈ K := by
    change Real.sqrt (g.inner p (Comparison.Convexity.minimizingVec g hEnorm p q)
      (Comparison.Convexity.minimizingVec g hEnorm p q)) ≤ C
    rw [Comparison.Convexity.minimizingVec_len]
    dsimp only [C]
    linarith
  have hmin0 : IsMinOn (F q) K (Comparison.Convexity.minimizingVec g hEnorm p q) := by
    refine isMinOn_iff.mpr fun y _ => ?_
    rw [hFc q]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcq : Comparison.Convexity.minimizingVec g hEnorm p q = u :=
    huniq _ (Comparison.Convexity.minimizingVec_exp g hEnorm p q) (Comparison.Convexity.minimizingVec_len g hEnorm p q)
  have huniqF : ∀ y ∈ K, F q y = F q (Comparison.Convexity.minimizingVec g hEnorm p q) →
      y = Comparison.Convexity.minimizingVec g hEnorm p q := by
    intro y hy hEq
    have hzero : F q y = 0 := by rw [hEq, hFc q]
    have hfirst : |(riemannianEDist (I := I)
        (expMapIntrinsic (I := I) g hEnorm p y) q).toReal - dq q| = 0 := by
      have h1 : 0 ≤ |(riemannianEDist (I := I)
          (expMapIntrinsic (I := I) g hEnorm p y) q).toReal - dq q| := abs_nonneg _
      have h2 : 0 ≤ |Real.sqrt (g.inner p y y) - d q| := abs_nonneg _
      dsimp only [F] at hzero
      linarith
    have hsecond : |Real.sqrt (g.inner p y y) - d q| = 0 := by
      have h1 : 0 ≤ |Real.sqrt (g.inner p y y) - d q| := abs_nonneg _
      have h2 : 0 ≤ |(riemannianEDist (I := I)
          (expMapIntrinsic (I := I) g hEnorm p y) q).toReal - dq q| := abs_nonneg _
      dsimp only [F] at hzero
      linarith
    have hdq0 : dq q = 0 := by
      dsimp only [dq]
      rw [Manifold.riemannianEDist_self]
      simp
    have hterm : (riemannianEDist (I := I)
        (expMapIntrinsic (I := I) g hEnorm p y) q).toReal = 0 := by
      have h := sub_eq_zero.mp (abs_eq_zero.mp hfirst)
      rwa [hdq0] at h
    have hdist : riemannianEDist (I := I)
        (expMapIntrinsic (I := I) g hEnorm p y) q = 0 := by
      by_contra hne
      exact (ne_of_gt (ENNReal.toReal_pos hne
        (Exponential.riemannianEDist_ne_top (I := I) _ _))) hterm
    have hexp : expMapIntrinsic (I := I) g hEnorm p y = q :=
      Exponential.riemannianEDist_eq_zero_imp_eq _ _ hdist
    have hlen : Real.sqrt (g.inner p y y) = d q :=
      sub_eq_zero.mp (abs_eq_zero.mp hsecond)
    exact (huniq y hexp hlen).trans hcq.symm
  have h := DifferentialGeometry.Topology.Order.IsCompact.tendsto_of_unique_isMinOn hK hF hc0 hmem hmin hmin0 huniqF
  rwa [hcq] at h

theorem Exponential.branchEnergy_min_germ
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    {pt q : M} (B : Inverse.Branch.ExponentialInverseBranch g hEnorm pt)
    (hmem : ∀ᶠ z in 𝓝 q, (Comparison.Convexity.minimizingVec g hEnorm pt z : E) ∈ B.hom.source) :
    Inverse.branchEnergy g B =ᶠ[𝓝 q]
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I pt z).toReal ^ 2) := by
  filter_upwards [hmem] with z hz
  let v : E := (Comparison.Convexity.minimizingVec g hEnorm pt z : E)
  have hvexp : expMapIntrinsic (I := I) g hEnorm pt v = z := Comparison.Convexity.minimizingVec_exp g hEnorm pt z
  have henergy : Inverse.branchEnergy g B z = (1 / 2 : ℝ) * g.inner pt v v := by
    rw [← hvexp]
    exact Inverse.branchEnergy_exp B hz
  have hlen : Real.sqrt (g.inner pt v v) = (riemannianEDist I pt z).toReal :=
    Comparison.Convexity.minimizingVec_len g hEnorm pt z
  rw [henergy, ← hlen]
  congr 1
  exact (Real.sq_sqrt (metric_inner_self_nonneg g pt v)).symm

end DifferentialGeometry.Geometry
