module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.Metric.Path.Composition

@[expose] public section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RegularSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
noncomputable def riemDistTent
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) (x : M) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  ((thickenedIndicator (show 0 < r / 4 by positivity)
    (Metric.closedEBall a (ENNReal.ofReal (r / 2))) x : ℝ≥0) : ℝ)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_mem_Icc
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) (x : M) :
    riemDistTent g a hr x ∈ Set.Icc (0 : ℝ) 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  constructor
  · change 0 ≤ ((thickenedIndicator (show 0 < r / 4 by positivity)
      (Metric.closedEBall a (ENNReal.ofReal (r / 2))) x : ℝ≥0) : ℝ)
    exact NNReal.coe_nonneg _
  · exact_mod_cast thickenedIndicator_le_one (show 0 < r / 4 by positivity)
      (Metric.closedEBall a (ENNReal.ofReal (r / 2))) x

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_eq_one
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) {x : M}
    (hx : riemannianEDistOf (I := I) g a x ≤ ENNReal.ofReal (r / 2)) :
    riemDistTent g a hr x = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hx' : x ∈ Metric.closedEBall a (ENNReal.ofReal (r / 2)) := by
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) a x]
    simpa only [riemannianEDistOf] using hx
  change ((thickenedIndicator (show 0 < r / 4 by positivity)
    (Metric.closedEBall a (ENNReal.ofReal (r / 2))) x : ℝ≥0) : ℝ) = 1
  rw [thickenedIndicator_one (show 0 < r / 4 by positivity)
    (Metric.closedEBall a (ENNReal.ofReal (r / 2))) hx']
  norm_num

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_eq_zero
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) {x : M}
    (hx : ENNReal.ofReal (3 * r / 4) ≤ riemannianEDistOf (I := I) g a x) :
    riemDistTent g a hr x = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let S : Set M := Metric.closedEBall a (ENNReal.ofReal (r / 2))
  have hx' : ENNReal.ofReal (3 * r / 4) ≤ edist a x := by
    rw [IsRiemannianManifold.out (I := I) a x]
    simpa only [riemannianEDistOf] using hx
  have hout : x ∉ Metric.thickening (r / 4) S := by
    intro hxin
    obtain ⟨z, hzS, hxz⟩ :=
      (Metric.mem_thickening_iff_exists_edist_lt S x).1 hxin
    have haz : edist a z ≤ ENNReal.ofReal (r / 2) :=
      Metric.mem_closedEBall'.1 hzS
    have hzx : edist z x < ENNReal.ofReal (r / 4) := by
      simpa only [edist_comm] using hxz
    have hax : edist a x < ENNReal.ofReal (3 * r / 4) := by
      calc
        edist a x ≤ edist a z + edist z x := edist_triangle _ _ _
        _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 4) :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top haz) haz hzx
        _ = ENNReal.ofReal (3 * r / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
    exact (not_lt_of_ge hx') hax
  change ((thickenedIndicator (show 0 < r / 4 by positivity) S x : ℝ≥0) : ℝ) = 0
  rw [thickenedIndicator_zero (show 0 < r / 4 by positivity) S hout]
  norm_num

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_support
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) :
    Function.support (riemDistTent g a hr) ⊆
      {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal (3 * r / 4)} := by
  intro x hx
  simp only [Set.mem_ofPred_eq]
  by_contra hdist
  exact hx (riemTent_eq_zero g a hr (not_lt.1 hdist))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_tsupport
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) :
    tsupport (riemDistTent g a hr) ⊆
      {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r} := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hsupp : Function.support (riemDistTent g a hr) ⊆
      Metric.closedEBall a (ENNReal.ofReal (3 * r / 4)) := by
    intro x hx
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) a x]
    exact (riemTent_support g a hr hx).le
  have hclose : tsupport (riemDistTent g a hr) ⊆
      Metric.closedEBall a (ENNReal.ofReal (3 * r / 4)) :=
    closure_minimal hsupp Metric.isClosed_closedEBall
  intro x hx
  have hxle : edist a x ≤ ENNReal.ofReal (3 * r / 4) :=
    Metric.mem_closedEBall'.1 (hclose hx)
  have hrad : ENNReal.ofReal (3 * r / 4) < ENNReal.ofReal r :=
    ENNReal.ofReal_lt_ofReal_iff hr |>.2 (by linarith)
  rw [IsRiemannianManifold.out (I := I) a x] at hxle
  exact hxle.trans_lt hrad

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemTent_lip
    (g : SmoothRiemannianMetric I M) (a : M) {r : ℝ} (hr : 0 < r) (x y : M) :
    edist (riemDistTent g a hr x) (riemDistTent g a hr y) ≤
      ENNReal.ofNNReal (⟨4 / r, div_nonneg (by norm_num) hr.le⟩ : ℝ≥0) *
        riemannianEDistOf (I := I) g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let hδ : 0 < r / 4 := by positivity
  let S : Set M := Metric.closedEBall a (ENNReal.ofReal (r / 2))
  have hreal : LipschitzWith (r / 4).toNNReal⁻¹
      (fun z : M => ((thickenedIndicator hδ S z : ℝ≥0) : ℝ)) :=
    by
      have h := NNReal.isometry_coe.lipschitzWith.comp
        (lipschitzWith_thickenedIndicator hδ S)
      intro x y
      simpa only [Function.comp_apply, one_mul] using h x y
  have hconst : (r / 4).toNNReal⁻¹ =
      (⟨4 / r, div_nonneg (by norm_num) hr.le⟩ : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_inv, Real.coe_toNNReal (r / 4) (by positivity)]
    change (r / 4)⁻¹ = 4 / r
    field_simp [hr.ne']
  have hxy := hreal x y
  rw [hconst] at hxy
  rw [IsRiemannianManifold.out (I := I) x y] at hxy
  change edist
      (((thickenedIndicator hδ S x : ℝ≥0) : ℝ))
      (((thickenedIndicator hδ S y : ℝ≥0) : ℝ)) ≤
    ENNReal.ofNNReal (⟨4 / r, div_nonneg (by norm_num) hr.le⟩ : ℝ≥0) *
      riemannianEDistOf (I := I) g x y
  simpa only [riemannianEDistOf] using hxy

end DifferentialGeometry
