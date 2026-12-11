module

public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardFieldDirection
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.OutwardPatch
public import DifferentialGeometry.Geometry.Comparison.Soul.OutwardFieldTwoTargets
public import DifferentialGeometry.Geometry.Metric.UniformCollar
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Soul

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem mem_union_finiteMinimizingDirectionsTo_of_tendsto
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) {S : Set M} (hS : IsClosed S) (pk : ℕ → TangentBundle I M) (pInf : TangentBundle I M)
    (hk : ∀ k, (pk k).snd ∈ g.finiteMinimizingDirectionsTo {p} (pk k).proj ∪
      g.finiteMinimizingDirectionsTo S (pk k).proj)
    (hlim : Tendsto pk atTop (𝓝 pInf)) :
    pInf.snd ∈ g.finiteMinimizingDirectionsTo {p} pInf.proj ∪
      g.finiteMinimizingDirectionsTo S pInf.proj := by
  by_cases h1 : ∃ᶠ k in atTop, (pk k).snd ∈ g.finiteMinimizingDirectionsTo {p} (pk k).proj
  · obtain ⟨φ, hφ, hφk⟩ := extraction_of_frequently_atTop h1
    exact Or.inl (g.mem_finiteMinimizingDirectionsTo_of_tendsto hr hnorm isClosed_singleton hφk
      (hlim.comp hφ.tendsto_atTop))
  · have h2 : ∀ᶠ k in atTop, (pk k).snd ∈ g.finiteMinimizingDirectionsTo S (pk k).proj := by
      rw [not_frequently] at h1
      filter_upwards [h1] with k hk'
      exact (hk k).resolve_left hk'
    obtain ⟨φ, hφ, hφk⟩ := extraction_of_eventually_atTop h2
    exact Or.inr (g.mem_finiteMinimizingDirectionsTo_of_tendsto hr hnorm hS hφk
      (hlim.comp hφ.tendsto_atTop))

theorem exists_outward_field_two_targets_finite [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (p : M) {S : Set M} (hSc : IsCompact S) :
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ A₀ < A₁ ∧ S ⊆ ball p A₀ ∧ ∃ Xf : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Xf x⟩ : TangentBundle I M)) ∧
      (∀ q, g.inner q (Xf q) (Xf q) < 4) ∧ (∀ q, dist p q ≤ A₀ → Xf q = 0) ∧
      ∀ q, A₁ ≤ dist p q →
        ∀ v ∈ g.finiteMinimizingDirectionsTo {p} q ∪ g.finiteMinimizingDirectionsTo S q,
          g.inner q (Xf q) v ≤ -(1 / 4) := by
  classical
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨A, hA, hout⟩ := exists_common_outward_direction_finite g hr hnorm hsec p hSc
  obtain ⟨D, hD⟩ := hSc.isBounded.subset_closedBall p
  set A₀ : ℝ := max A (D + 1) with hA₀def
  set A₁ : ℝ := A₀ + 1 with hA₁def
  have hA₀ : 0 < A₀ := lt_max_of_lt_left hA
  have hAA₀ : A ≤ A₀ := le_max_left _ _
  have hA₀₁ : A₀ < A₁ := by rw [hA₁def]; linarith
  have hSball : S ⊆ ball p A₀ := by
    intro s hs
    have := hD hs
    rw [mem_closedBall] at this
    rw [mem_ball]
    linarith [le_max_right A (D + 1)]
  set Afar : Set M := {q | A₁ ≤ dist p q} with hAfar
  have hAfarc : IsClosed Afar := isClosed_le continuous_const (continuous_const.dist continuous_id)
  set v : (x : M) → TangentSpace I x := fun x =>
    if h : A ≤ dist p x then Classical.choose (hout x h) else 0 with hvdef
  have hvspec : ∀ x, A ≤ dist p x → g.inner x (v x) (v x) = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo {p} x ∪ g.finiteMinimizingDirectionsTo S x,
        g.inner x (v x) u < -(1 / 2) := by
    intro x hx
    have h := Classical.choose_spec (hout x hx)
    have hv : v x = Classical.choose (hout x hx) := by
      rw [hvdef]
      simp only [hx, ↓reduceDIte]
      rfl
    rw [hv]
    exact h
  have hfar : ∀ x ∈ Afar, A ≤ dist p x := fun x hx =>
    hAA₀.trans (hA₀₁.le.trans hx)
  obtain ⟨V, hVs, hVR, O, -, hAO, hVout⟩ := exists_contMDiff_outward_field g
    (fun x => g.finiteMinimizingDirectionsTo {p} x ∪ g.finiteMinimizingDirectionsTo S x)
    (fun x u hu => by rcases hu with hu | hu <;> exact hu.1.le)
    (mem_union_finiteMinimizingDirectionsTo_of_tendsto g hr hnorm p hSc.isClosed)
    hAfarc (R := 2) (c := 1 / 4) two_pos v
    (fun x hx => by rw [(hvspec x (hfar x hx)).1]; norm_num)
    (fun x hx u hu => ((hvspec x (hfar x hx)).2 u hu).trans (by norm_num))
  have hdisj : Disjoint (closedBall p A₀) Afar := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_closedBall, dist_comm] at hx
    change A₁ ≤ dist p x at hx'
    linarith
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    isClosed_closedBall hAfarc hdisj
  set Xf : (x : M) → TangentSpace I x := fun x => χ x • V x with hXf
  refine ⟨A₀, A₁, hA₀, hA₀₁, hSball, Xf, ?_, fun q => ?_, fun q hq => ?_, fun q hq u hu => ?_⟩
  · exact ContMDiff.smul_section (f := fun x => χ x) (s := V) χ.contMDiff hVs
  · change g.inner q (χ q • V q) (χ q • V q) < 4
    rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finite_inner_smul_self]
    have h0 := DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg g q (V q)
    have hR := hVR q
    obtain ⟨hc0, hc1⟩ := hχI q
    have hsq : χ q ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h : χ q = 0 := hχ0 (by rw [mem_closedBall, dist_comm]; exact hq)
    change χ q • V q = 0
    rw [h, zero_smul]
  · have h : χ q = 1 := hχ1 hq
    change g.inner q (χ q • V q) u ≤ -(1 / 4)
    rw [h, one_smul]
    exact (hVout q (hAO hq) u hu).le

section TwoTargetBallCollar

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [MetricSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [RiemannianBundle (fun x : M' => TangentSpace I' x)] [IsRiemannianManifold I' M'] [CompleteSpace M']

variable [NeZero (Module.finrank ℝ E')] [SigmaCompactSpace M'] [ConnectedSpace M']
  [IsContinuousRiemannianBundle E' (fun x : M' => TangentSpace I' x)]

theorem exists_two_target_outward_field
    (g : SmoothRiemannianMetric I' M') (hEnorm : IsMetricNorm (I := I') (M := M') g)
    (hsec : ∀ y : M', metricRm04At (I := I') g y ∈
      tensor04SectionalNonnegativeCone (I := I') (M := M'))
    (p : M') :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∃ X : Cₛ^∞⟮I'; E', TangentSpace I'⟯,
      (∀ q ∈ closedBall p 1, X q = 0) ∧
      (∀ q, A₁ ≤ dist p q → ∀ v ∈ minimizingDirectionsTo (I := I') g hEnorm (closedBall p 1) q,
        g.inner q (X q) v ≤ -(1 / 4)) ∧
      ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set M', IsOpen U ∧
        {q | A₁ ≤ dist p q ∧ dist p q ≤ A₁ + 1} ⊆ U ∧ IsCompact (closure U) ∧
        ∀ q ∈ closure U, g.inner q (X q) (X q) ≤ B ^ 2 ∧
          ∀ v ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections (I := I') g hEnorm p q, g.inner q (X q) v ≤ -(2 * α) := by
  obtain ⟨A₀, A₁, hA₀, hA₀₁, hSball, X, -, hX0, hX⟩ :=
    DifferentialGeometry.Geometry.Comparison.Soul.exists_smooth_outward_field_two_targets
      (I := I') g hEnorm hsec p
      (DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall (I := I') g hEnorm p 1)
  have hA₁ : 0 < A₁ := hA₀.trans hA₀₁
  let C₀ : Set M' := {q | A₁ ≤ dist p q ∧ dist p q ≤ A₁ + 1}
  have hC₀closed : IsClosed C₀ :=
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  have hC₀ : IsCompact C₀ :=
    (DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall (I := I') g hEnorm p (A₁ + 1)).of_isClosed_subset hC₀closed
      (fun q hq => by rw [mem_closedBall, dist_comm]; exact hq.2)
  have hC₀n : C₀ ⊆ ball p (A₁ + 2) \ {p} := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_comm]; linarith only [hq.2]
    · intro hqp
      rw [mem_singleton_iff] at hqp
      subst hqp
      have := hq.1
      rw [dist_self] at this
      exact absurd this (not_le_of_gt hA₁)
  obtain ⟨α, B, hα, hB, U, hU, hC₀U, hUc, -, hbounds⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_uniform_collar_of_strict_point_directions
      (I := I') g hEnorm p hC₀ hC₀n
      isOpen_univ (subset_univ _) (fun y => X y) X.contMDiff.continuous.continuousOn
      (fun q hq v hv => (hX q hq.1 v (Or.inl hv)).trans_lt (by norm_num1))
  refine ⟨A₁, hA₁, X, fun q hq => hX0 q ?_, fun q hq v hv => hX q hq v (Or.inr hv),
    α, B, hα, hB, U, hU, hC₀U, hUc, hbounds⟩
  have := hSball hq
  rw [mem_ball, dist_comm] at this
  exact this.le

end TwoTargetBallCollar

theorem exists_outward_field_point_margin_finite [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (p : M) {S : Set M} (hSc : IsCompact S) :
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ A₀ < A₁ ∧ S ⊆ ball p A₀ ∧ ∃ Xf : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Xf x⟩ : TangentBundle I M)) ∧
      (∀ q, Real.sqrt (g.inner q (Xf q) (Xf q)) ≤ 2) ∧ (∀ q, dist p q ≤ A₀ → Xf q = 0) ∧
      ∀ q, A₁ ≤ dist p q → ∀ u ∈ g.finiteMinimizingDirectionsTo {p} q,
        g.inner q (Xf q) u ≤ -(1 / 4) := by
  obtain ⟨A₀, A₁, hA₀, hA₀₁, hS, Xf, hXs, hX4, hX0, hXout⟩ :=
    exists_outward_field_two_targets_finite g hr hnorm hsec p hSc
  refine ⟨A₀, A₁, hA₀, hA₀₁, hS, Xf, hXs, fun q => ?_, hX0, fun q hq u hu =>
    hXout q hq u (Or.inl hu)⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (hX4 q).le

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
