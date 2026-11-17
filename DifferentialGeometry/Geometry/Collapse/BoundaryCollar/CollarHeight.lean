module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeightGeometry
public import DifferentialGeometry.Geometry.Hyperbolic.CuspMetric
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarSublevel
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightHessian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.abs_hessian_height_le (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (a b : TangentSpace halfCollarModel p) :
    |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
        (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p a)
        (mfderiv halfCollarModel W.model e.toFun p b)| ≤
      (1 / 2 + 2 * δ) * Real.sqrt (e.cusp.metric.inner p a a) *
        Real.sqrt (e.cusp.metric.inner p b b) := by
  have hZ := e.abs_hessian_height_add_le hK hδ0 hδ hp a b
  have hm := HyperbolicCusp.abs_exp_mul_torusMetric_inner_le e.cusp p a b
  set h := (CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
    (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
    (mfderiv halfCollarModel W.model e.toFun p a)
    (mfderiv halfCollarModel W.model e.toFun p b) with hh
  set m := Real.exp (-(p.2.val 0)) * e.cusp.torusMetric.inner p.1 a.1 b.1 with hmdef
  set A := Real.sqrt (e.cusp.metric.inner p a a) with hA
  set B := Real.sqrt (e.cusp.metric.inner p b b) with hB
  have hAB : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have key : ∀ x : ℝ, |x + 1 / 2 * m| ≤ 2 * δ * A * B → |x| ≤ (1 / 2 + 2 * δ) * A * B := by
    intro x hx
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp hm
    rw [abs_le]
    constructor <;> nlinarith
  exact key _ hZ

theorem CuspEmbedding.exists_smooth_height_and_sublevel_diffeomorph_with_c2_bounds (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ (η F : W.Carrier → ℝ) (a : ℝ) (har : a < 90), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        |η (e.toFun p) - p.2.val 0| < ε ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0)
              (e.toFun p) u| ≤ ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
              (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w| ≤
            ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
              Real.sqrt (g.inner (e.toFun p) w w)) ∧
        (∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model η (e.toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner (e.toFun p) u u)) ∧
        (∃ u : TangentSpace W.model (e.toFun p), 0 < mvfderiv W.model η (e.toFun p) u ∧
          199 / 200 * Real.sqrt (g.inner (e.toFun p) u u) ≤ mvfderiv W.model η (e.toFun p) u) ∧
        (∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
              (e.toFun p) u w| ≤
            3 / 2 * Real.sqrt (g.inner (e.toFun p) u u) * Real.sqrt (g.inner (e.toFun p) w w)) ∧
        99 / 100 < (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) ∧
          (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
            ((0, 0), EuclideanSpace.single 0 1)) < 101 / 100) ∧
      (∀ p : CuspHalfSpace, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 95 → F (e.toFun p) = η (e.toFun p)) ∧
      (∀ y, F y ≤ 90 ↔ ∃ p ∈ cuspDomain, e.toFun p = y ∧
        (p.2.val 0 ≤ 2 ∨ (p.2.val 0 ≤ 98 ∧ η y ≤ 90))) ∧
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // F x ≤ 90},
        letI := cs
        IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // F x ≤ 90} ∧
        ContMDiff (𝓡∂ 3) W.model ∞ (fun x : {x : W.Carrier // F x ≤ 90} => x.1) ∧
        (∀ y : {x : W.Carrier // F x ≤ 90}, (𝓡∂ 3).IsBoundaryPoint y ↔
          (y.1 ∈ X ∨ F y.1 = 90)) ∧
        haveI : Fact (a < 90) := ⟨har⟩
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc a 90)
            {x : W.Carrier // F x ≤ 90} ∞,
          (∀ p, F (D p).1 = p.2.1) ∧ ∀ p, (D p).1 ∈ X ↔ p.2.1 = a := by
  obtain ⟨η, F, a, har, hη, hF, hZ, hmid, hchar, hprod⟩ :=
    e.exists_innerCollar_diffeomorph_torus_Icc hK hε
  refine ⟨η, F, a, har, hη, hF, fun p hp h2 h98 => ?_, hmid, hchar, hprod⟩
  obtain ⟨h0, h1, h2'⟩ := hZ p hp h2 h98
  obtain ⟨ha1, ha2⟩ := e.sub_height_derivative_bounds_of_contract hδ0 (by linarith) hη hε.le hp h1 h2'
  obtain ⟨hb1, hb2, hb3⟩ := e.smooth_height_differential_bounds_of_contract hδ hη hε.le hε1 hp h1
  have hz : 0 < p.2.val 0 := by linarith
  have hH := e.abs_hessian_smooth_height_le_three_halves_of_contract hK hδ hη hε.le hε1 (by linarith) (by linarith) hp hz
    h2' (e.abs_hessian_height_le hK hδ0 (by linarith) hp)
  exact ⟨h0, ha1, ha2, hb1, hb2, hH, hb3⟩

theorem NearlyCuspidalBoundary.exists_collar_height_with_c2_bounds (B : NearlyCuspidalBoundary W g K δ)
    (i : Fin B.count) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) :
    ∃ η : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        |η ((B.collar i).toFun p) - p.2.val 0| < ε ∧
        (∀ u : TangentSpace W.model ((B.collar i).toFun p),
          |mvfderiv W.model η ((B.collar i).toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar i).toFun p) u u)) ∧
        ∀ u w : TangentSpace W.model ((B.collar i).toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
              ((B.collar i).toFun p) u w| ≤
            3 / 2 * Real.sqrt (g.inner ((B.collar i).toFun p) u u) *
              Real.sqrt (g.inner ((B.collar i).toFun p) w w) := by
  obtain ⟨η, -, -, -, hη, -, hb, -⟩ := (B.collar i).exists_smooth_height_and_sublevel_diffeomorph_with_c2_bounds hK hδ0 hδ hε hε1
  exact ⟨η, hη, fun p hp h2 h98 =>
    ⟨(hb p hp h2 h98).1, (hb p hp h2 h98).2.2.2.1, (hb p hp h2 h98).2.2.2.2.2.1⟩⟩

end DifferentialGeometry.Geometry.Collapse
