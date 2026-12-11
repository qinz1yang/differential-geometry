module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Operator.GradientEstimate

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem scalar_le_four_mul_max_of_gradient_bound (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w, qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |Evolution.Curvature.scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.metric t).inner w v v))
    (hx : 0 < S.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  refine DifferentialGeometry.Geometry.Operator.le_four_mul_max_of_gradient_bound
    (S.metric t) (fun w => S.scalar t w)
    (scalarSmoothOfSolution (I := I) S t) Cgrad.coe_nonneg ?_ ?_ hr hy
  · intro w hw v
    exact hgrad w hw v
  · exact hx.trans_le (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_four_mul_max_of_gradient_bound_at_time
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ v : TangentSpace ThreeManifold.CapCore.ThreeSpaceModel w,
      |Evolution.Curvature.scalarDifferential G.flow t w v| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.metric t).inner w v v))
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan := by
  have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  exact Surgery.Topology.scalar_le_four_mul_max_of_gradient_bound G.flow hgrad hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundBefore
    {Cgrad : ℝ≥0} {qcan t₀ t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (ht : t ∈ Ioo a t₀)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time (fun w hw => hG w t ht hw) hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundOn
    {Cgrad : ℝ≥0} {qcan t₀ η t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundOn Cgrad qcan t₀ η) (hat : a < t) (ht₀ : t₀ ≤ t)
    (htη : t < t₀ + η) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time
    (fun w hw => hG w t hat ht₀ htη hts hw) hx hr hy

private theorem scalar_le_two_mul_of_derivativeBoundBefore_at
    {Ctime : ℝ≥0} {qcan K t v : ℝ} (y : P.Carrier)
    (hG : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hav : a ≤ v) (hvt : v ≤ t) (hK : 0 < K) (hqcan : qcan ≤ K)
    (hscalar : G.flow.scalar t y ≤ K) (htime : Ctime * K * (t - v) ≤ 1 / 2) :
    G.flow.scalar v y ≤ 2 * K := by
  have hsub : Icc a t ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier :=
    fun _ hw => ⟨hw.1, hw.2.trans_lt hts⟩
  have hlip : LipschitzOnWith Ctime (fun w => (max K (G.flow.scalar w y))⁻¹) (Icc a t) := by
    apply DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
      (r' := fun w => derivWithin (fun z => G.flow.scalar z y) (Iic w) w) hK
    · intro w hw
      exact (G.equation.scalarTime hw hsub y).continuousWithinAt
    · intro w hw _
      have hd : DifferentiableAt ℝ (fun z => G.flow.scalar z y) w :=
        (G.equation.scalarTime (K := Ioo a t) hw (Ioo_subset_Icc_self.trans hsub)
          y).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
      rw [hd.derivWithin (uniqueDiffWithinAt_Iic w)]
      exact hd.hasDerivAt
    · exact fun w hw hR => hG y w hw (hqcan.trans_lt hR)
  have hd := hlip.dist_le_mul v ⟨hav, hvt⟩ t ⟨hav.trans hvt, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v t, abs_of_nonneg (sub_nonneg.mpr hvt),
    max_eq_left hscalar] at hd
  have hlow := (abs_le.mp hd).1
  have hhalf : (Ctime : ℝ) * (t - v) ≤ (2 * K)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * K)]
    nlinarith
  have htwo : K⁻¹ = 2 * (2 * K)⁻¹ := by field_simp
  have hinv : (2 * K)⁻¹ ≤ (max K (G.flow.scalar v y))⁻¹ := by linarith
  exact (le_max_right K _).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * K) (hK.trans_le (le_max_left K _))).mp hinv)

theorem scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t r v : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ e : TangentSpace ThreeManifold.CapCore.ThreeSpaceModel w,
      |Evolution.Curvature.scalarDifferential G.flow t w e| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.metric t).inner w e e))
    (hderiv : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan := by
  have hN : 0 < max (G.flow.scalar t x) qcan := hx.trans_le (le_max_left _ _)
  have hspace := G.scalar_le_four_mul_max_of_gradient_bound_at_time hgrad hx hr hy
  have h := scalar_le_two_mul_of_derivativeBoundBefore_at G y hderiv hts hav hvt
    (by positivity : 0 < 4 * max (G.flow.scalar t x) qcan)
    (by linarith [le_max_right (G.flow.scalar t x) qcan]) hspace (by nlinarith)
  linarith

theorem scalar_le_eight_mul_max_of_gradientBoundBefore_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t₀ t r v : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (hD : G.DerivativeBoundBefore Ctime qcan t₀)
    (ht : t ∈ Ioo a t₀) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    (fun w hw => hG w t ht hw) (G.derivativeBoundBefore_mono ht.2.le hD) hts hx hr hy hav hvt
    htime



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
