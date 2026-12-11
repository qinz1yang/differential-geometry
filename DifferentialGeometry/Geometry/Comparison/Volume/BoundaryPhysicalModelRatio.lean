module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryUnitPhysicalFrame
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import Mathlib.Algebra.Order.Star.Real

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

omit ambientFinite modelBoundary manifoldT2 in
private theorem density_positive_linearIndependent (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (J : Fin 2 → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hpositive : 0 < curveDensity g γ J t) :
    LinearIndependent ℝ (fun i => J i t) := by
  classical
  have hPSD : (curveGram g γ J t).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Variation.Jacobi.curveGram_herm g γ J t) ?_
    intro c
    rw [Variation.Jacobi.curveGram_dotVec]
    by_cases hz : (∑ i, c i • J i t) = 0
    · simp only [hz, map_zero]
      exact le_rfl
    · exact (g.pos (γ t) _ hz).le
  change 0 < Real.sqrt (curveGram g γ J t).det at hpositive
  have hPD := hPSD.posDef_iff_det_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mp hpositive))
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  by_contra hi
  have hc0 : c ≠ 0 := by
    intro hz
    exact hi (congrFun hz i)
  have hgt := hPD.dotProduct_mulVec_pos hc0
  rw [Variation.Jacobi.curveGram_dotVec, hc] at hgt
  have hzero : (0 : ℝ) < 0 := by simpa only [map_zero] using hgt
  exact (lt_irrefl (0 : ℝ)) hzero

theorem exists_boundary_physical_birth_rank (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            G.inner (extChartAt I p p) v v = 1 →
            ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ioo 0 δ,
              ∃ σ : E → TangentBundle 𝓘(ℝ, E) U, ∃ W : Opens E,
                v ∈ W ∧ ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ t ∈ Ioo 0 δ, (v, t) ∈ V ∧ (σ v, t - a) ∈ k.geodesicFlowDomain) ∧
                Tendsto (fun t : ℝ => ((boundaryPhasePoint k σ v (t - a) : U) : M))
                  (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
                (∀ e : Fin 2 → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  Tendsto (fun t : ℝ => curveDensity k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2)
                    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
                  ∃ η ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 η,
                    (σ v, t - a) ∈ k.geodesicFlowDomain ∧
                    0 < curveDensity k (fun r => boundaryPhasePoint k σ v (r - a))
                      (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t ∧
                    LinearIndependent ℝ (fun i : Fin 2 =>
                      boundaryPhaseJacobiLinear k σ v (t - a) (e i))) ∧
                ∀ t : ℝ, (σ v, t - a) ∈ k.geodesicFlowDomain →
                  ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
                    (fun r => boundaryPhasePoint k σ v (r - a)) t ∧
                  HasGeodesicEquationAt k (fun r => boundaryPhasePoint k σ v (r - a)) t ∧
                  k.inner (boundaryPhasePoint k σ v (t - a))
                    (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                      (fun r => boundaryPhasePoint k σ v (r - a)) t)
                    (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                      (fun r => boundaryPhasePoint k σ v (r - a)) t) = 1 ∧
                  (∀ w : E, G.inner (extChartAt I p p) w v = 0 →
                    k.inner (boundaryPhasePoint k σ v (t - a))
                      (boundaryPhaseJacobiLinear k σ v (t - a) w)
                      (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                        (fun r => boundaryPhasePoint k σ v (r - a)) t) = 0 ∧
                    k.inner (boundaryPhasePoint k σ v (t - a))
                      (covDerivAlong k (fun r => boundaryPhasePoint k σ v (r - a))
                        (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w) t)
                      (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                        (fun r => boundaryPhasePoint k σ v (r - a)) t) = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w)
                    (fun r => boundaryPhaseJacobiLinear k σ v (r - a) z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ v (r - a))
                      (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ v (r - a),
                        boundaryPhaseJacobiLinear k σ v (r - a) w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, hlaunch⟩ :=
    exists_boundary_unit_physical_frame g p b hb
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hin hunit
  obtain ⟨δ, hδ, a, ha, σ, W, hv, hσ, hbirth, hPole, hlimit, hframe⟩ :=
    hlaunch v hin hunit
  refine ⟨δ, hδ, a, ha, σ, W, hv, hσ, hbirth, hPole, ?_, hframe⟩
  intro e he
  have hlim := hlimit e he
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 <
      curveDensity k (fun r => boundaryPhasePoint k σ v (r - a))
        (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2 :=
    Filter.Tendsto.eventually_const_lt (by norm_num : (0 : ℝ) < 1) hlim
  obtain ⟨η, hη, hηsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let β := min δ η / 2
  have hmin : 0 < min δ η := lt_min hδ hη
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβδ : β < δ := by dsimp [β]; linarith [min_le_left δ η]
  have hβη : β ≤ η :=
    (half_le_self hmin.le).trans (min_le_right δ η)
  refine ⟨hlim, β, ⟨hβ0, hβδ⟩, ?_⟩
  intro t ht
  have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans hβδ⟩
  have hratio : 0 < curveDensity k (fun r => boundaryPhasePoint k σ v (r - a))
      (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t / t ^ 2 :=
    hηsub ⟨ht.1, ht.2.trans_le hβη⟩
  have hdensity : 0 < curveDensity k (fun r => boundaryPhasePoint k σ v (r - a))
      (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t := by
    rcases div_pos_iff.mp hratio with hpos | hneg
    · exact hpos.1
    · exact False.elim ((not_lt_of_ge (sq_nonneg t)) hneg.2)
  exact ⟨(hbirth t htδ).2, hdensity, density_positive_linearIndependent k
    (fun r => boundaryPhasePoint k σ v (r - a))
    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t hdensity⟩

end DifferentialGeometry.Geometry.Comparison.Volume
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Boundary.Model
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundary : HasSmoothBoundary E H I]
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem exists_boundary_physical_model_ratio (g : SmoothRiemannianMetric I M) (p : M)
    (b : modelBoundary.boundaryE) (hb : extChartAt I p p = modelBoundaryParam I b) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∃ O : Opens E, extChartAt I p p ∈ O ∧
        (∀ y ∈ (O : Set E) ∩ range I, ∀ z w : E,
          G.inner y z w = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
            g p y z w) ∧
        ∃ V : Opens (E × ℝ), ∃ ρ : E × ℝ → U,
          ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ ρ V ∧
          (∀ q ∈ V,
            ((⟨extChartAt I p p, q.1⟩ : TangentBundle 𝓘(ℝ, E) E), q.2) ∈
              G.geodesicFlowDomain ∧
            boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2 ∈
              (O : Set E) ∩ interior (extChartAt I p).target ∧
            (ρ q : M) = (extChartAt I p).symm
              (boundaryPoleFlowFamily G (extChartAt I p p) q.1 q.2) ∧
            HasGeodesicEquationAt k (fun t => ρ (q.1, t)) q.2) ∧
          ∀ v : E, (∃ w : modelBoundary.boundaryE, ∃ c : ℝ, 0 < c ∧
            v = fderiv ℝ (modelBoundaryParam I) b w + c • modelBoundary.inwardCoordE) →
            G.inner (extChartAt I p p) v v = 1 →
            ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ioo 0 δ,
              ∃ σ : E → TangentBundle 𝓘(ℝ, E) U, ∃ W : Opens E,
                v ∈ W ∧ ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ σ W ∧
                (∀ t ∈ Ioo 0 δ, (v, t) ∈ V ∧ (σ v, t - a) ∈ k.geodesicFlowDomain) ∧
                Tendsto (fun t : ℝ => ((boundaryPhasePoint k σ v (t - a) : U) : M))
                  (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
                (∀ e : Fin 2 → E,
                  (∀ i j, G.inner (extChartAt I p p) (e i) (e j) = if i = j then 1 else 0) →
                  ∀ κ : ℝ,
                    Tendsto (fun t : ℝ => curveDensity k
                      (fun r => boundaryPhasePoint k σ v (r - a))
                      (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t /
                        Volume.Model.modelRadius (-κ ^ 2) t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
                    ∃ η ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 η,
                      (σ v, t - a) ∈ k.geodesicFlowDomain ∧
                      LinearIndependent ℝ (fun i : Fin 2 =>
                        boundaryPhaseJacobiLinear k σ v (t - a) (e i)) ∧
                      (1 : ℝ) / 2 ≤ curveDensity k
                        (fun r => boundaryPhasePoint k σ v (r - a))
                        (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t /
                          Volume.Model.modelRadius (-κ ^ 2) t ^ 2) ∧
                ∀ t : ℝ, (σ v, t - a) ∈ k.geodesicFlowDomain →
                  ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞
                    (fun r => boundaryPhasePoint k σ v (r - a)) t ∧
                  HasGeodesicEquationAt k (fun r => boundaryPhasePoint k σ v (r - a)) t ∧
                  k.inner (boundaryPhasePoint k σ v (t - a))
                    (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                      (fun r => boundaryPhasePoint k σ v (r - a)) t)
                    (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                      (fun r => boundaryPhasePoint k σ v (r - a)) t) = 1 ∧
                  (∀ w : E, G.inner (extChartAt I p p) w v = 0 →
                    k.inner (boundaryPhasePoint k σ v (t - a))
                      (boundaryPhaseJacobiLinear k σ v (t - a) w)
                      (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                        (fun r => boundaryPhasePoint k σ v (r - a)) t) = 0 ∧
                    k.inner (boundaryPhasePoint k σ v (t - a))
                      (covDerivAlong k (fun r => boundaryPhasePoint k σ v (r - a))
                        (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w) t)
                      (Connection.ParallelTransport.curveVelocity (I := 𝓘(ℝ, E))
                        (fun r => boundaryPhasePoint k σ v (r - a)) t) = 0) ∧
                  (∀ w z : E, Variation.Jacobi.jacobiWronskian k
                    (fun r => boundaryPhasePoint k σ v (r - a))
                    (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w)
                    (fun r => boundaryPhaseJacobiLinear k σ v (r - a) z) t = 0) ∧
                  ∀ w : E, Variation.Jacobi.IsJacobiAt k (fun r => boundaryPhasePoint k σ v (r - a))
                      (fun r => boundaryPhaseJacobiLinear k σ v (r - a) w) t ∧
                    ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E)).tangent ∞
                      (fun r => (⟨boundaryPhasePoint k σ v (r - a),
                        boundaryPhaseJacobiLinear k σ v (r - a) w⟩ :
                        TangentBundle 𝓘(ℝ, E) U)) t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  obtain ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, hlaunch⟩ :=
    exists_boundary_physical_birth_rank g p b hb
  refine ⟨G, hcomplete, O, hpO, hG, V, ρ, hρ, hall, ?_⟩
  intro v hin hunit
  obtain ⟨δ, hδ, a, ha, σ, W, hv, hσ, hbirth, hPole, hrank, hframe⟩ :=
    hlaunch v hin hunit
  refine ⟨δ, hδ, a, ha, σ, W, hv, hσ, hbirth, hPole, ?_, hframe⟩
  intro e he κ
  obtain ⟨hdensity, η₀, hη₀, hborn⟩ := hrank e he
  let D : ℝ → ℝ := fun t => curveDensity k
    (fun r => boundaryPhasePoint k σ v (r - a))
    (fun i r => boundaryPhaseJacobiLinear k σ v (r - a) (e i)) t
  have hmodel : Tendsto (fun t : ℝ => (Volume.Model.modelRadius (-κ ^ 2) t / t) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using (Volume.Model.modelRadiusRatio_tendsto (-κ ^ 2)).pow 2
  have hD : Tendsto (fun t : ℝ => D t / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := hdensity
  have hraw := hD.div hmodel (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun t : ℝ => D t / t ^ 2 / (Volume.Model.modelRadius (-κ ^ 2) t / t) ^ 2) =ᶠ[
      𝓝[>] (0 : ℝ)] (fun t => D t / Volume.Model.modelRadius (-κ ^ 2) t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt ht))]
  have hratio : Tendsto (fun t : ℝ => D t / Volume.Model.modelRadius (-κ ^ 2) t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hraw' : Tendsto (fun t : ℝ => D t / t ^ 2 /
        (Volume.Model.modelRadius (-κ ^ 2) t / t) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hpoint : Tendsto (fun t : ℝ => D t / t ^ 2 /
          (Volume.Model.modelRadius (-κ ^ 2) t / t) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) / 1)) :=
        hraw.congr' (Eventually.of_forall (fun t : ℝ => rfl))
      simpa only [div_one] using hpoint
    exact hraw'.congr' heq
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 : ℝ) / 2 <
      D t / Volume.Model.modelRadius (-κ ^ 2) t ^ 2 :=
    Filter.Tendsto.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1) hratio
  obtain ⟨η₁, hη₁, hηsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let η := min η₀ η₁ / 2
  have hmin : 0 < min η₀ η₁ := lt_min hη₀.1 hη₁
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hηη₀ : η ≤ η₀ := (half_le_self hmin.le).trans (min_le_left η₀ η₁)
  have hηη₁ : η ≤ η₁ := (half_le_self hmin.le).trans (min_le_right η₀ η₁)
  refine ⟨hratio, η, ⟨hη0, hηη₀.trans_lt hη₀.2⟩, ?_⟩
  intro t ht
  have hdata := hborn t ⟨ht.1, ht.2.trans_le hηη₀⟩
  exact ⟨hdata.1, hdata.2.2, (hηsub ⟨ht.1, ht.2.trans_le hηη₁⟩).le⟩

end DifferentialGeometry.Geometry.Comparison.Volume
