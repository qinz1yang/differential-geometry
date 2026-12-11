module

public import DifferentialGeometry.Analysis.Calculus.TerminalSlope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceBallSandwich
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalCurvatureBounds

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (K : ℝ) : ℝ :=
  max (9 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1|)
    (3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| + 2 * 3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2) + 1

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (K : ℝ) : 0 < windowedGoodPointConstant K := by
  have hh := le_max_left (9 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1|)
    (3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| + 2 * 3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2)
  have ha := abs_nonneg (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1)
  dsimp [windowedGoodPointConstant]
  linarith

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.scalar_gradient_bound
    (hS : IsSolutionOn S D) {eps kappa K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S D x t) (heps4 : eps ≤ 1 / 4) (hK : 0 ≤ K)
    (hregular : Ioo (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular)
    (hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    |Evolution.Curvature.scalarDifferential S t x v| ≤
      2 * windowedGoodPointConstant K * S.scalar t x * Real.sqrt (S.scalar t x) *
        Real.sqrt ((S.metric t).inner x v v) := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Q := S.scalar t x
  have hQ : 0 < Q := W.scalar_pos
  let B := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1
  have hjet := W.terminal_curvature_derivative_bound hS heps4 hK hregular hmodel 1
  have hroot : Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x) ≤ Q * Real.sqrt Q * |B| := by
    have hh := Real.sqrt_le_sqrt hjet
    have hsq : Q ^ (2 + 1) * B ^ 2 = (Q * Real.sqrt Q * |B|) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt W.scalar_pos.le, sq_abs]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)] at hh
    exact hh
  have hc : 9 * |B| ≤ 2 * windowedGoodPointConstant K := by
    have hh := le_max_left (9 * |B|)
      (3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| + 2 * 3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2)
    have hp := windowedGoodPointConstant_pos K
    dsimp [windowedGoodPointConstant, B] at *
    linarith
  have hg := abs_scalarDifferential_le S t x v
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 = 9 := by norm_num [ThreeSpace]
  rw [hdim] at hg
  calc
    _ ≤ 9 * Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x) *
        Real.sqrt ((S.metric t).inner x v v) := hg
    _ ≤ 9 * (Q * Real.sqrt Q * |B|) * Real.sqrt ((S.metric t).inner x v v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num))
        (Real.sqrt_nonneg _)
    _ = (9 * |B|) * (Q * Real.sqrt Q) * Real.sqrt ((S.metric t).inner x v v) := by ring
    _ ≤ (2 * windowedGoodPointConstant K) * (Q * Real.sqrt Q) *
        Real.sqrt ((S.metric t).inner x v v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem WindowedModelWitness.normalized_interior_scalar_derivative_bound
    (hS : IsSolutionOn S D) {eps kappa K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S D x t) (heps4 : eps ≤ 1 / 4) (hK : 0 ≤ K)
    (hregular : Ioo (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular)
    (hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 0) :
    |deriv (fun s => (parabolicSolution S t (S.scalar t x) W.scalar_pos).scalar s x) r| ≤
      windowedGoodPointConstant K := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P := parabolicSolution S t (S.scalar t x) W.scalar_pos
  have hP : IsSolutionOn P (DifferentialGeometry.RicciFlow.parabolicInterval D t (S.scalar t x) W.time_mem) := parabolicSolution_isSolutionOn S hS t _ W.scalar_pos W.time_mem
  have hreg : r ∈ (parabolicInterval D t (S.scalar t x) W.time_mem).regular :=
    (W.normalized_fixed_window heps4 hregular).2 ⟨by linarith [hr.1], hr.2⟩
  have hd := (scalar_curvature_evolution P hP ⟨r, hreg⟩ x).hasDerivAt
    ((parabolicInterval D t (S.scalar t x) W.time_mem).regular_mem_nhds hreg)
  have h2 := W.normalized_interior_curvature_derivative_bound hS heps4 hK hregular hmodel 2 hr
  have h0 := Analysis.le_sq_of_sqrt_le (normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) _ _ _ _)
    (W.normalized_interior_curvature_derivative_bound hS heps4 hK hregular hmodel 0 hr)
  have hlap := Estimates.abs_laplacian_scalar_le_second_curvature P r x
  have hric := ricciSq_le_riemannCurvature04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (P.metric r) (P.metric r) x
  have hric0 := normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (P.metric r) x 2 (P.ricci r x)
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hlap hric
  have hlap' : |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG P) r (P.scalar r) x| ≤
      3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| :=
    hlap.trans (mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (by norm_num))
  have hric' : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (P.metric r) x 2 (P.ricci r x) ≤
      3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2 :=
    hric.trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
  have hc := le_max_right (9 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1|)
    (3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| + 2 * 3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2)
  rw [hd.deriv]
  calc
    _ ≤ |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.Geometry.Metric.Family.flowG P) r (P.scalar r) x| +
        |2 * normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (P.metric r) x 2 (P.ricci r x)| := abs_add_le _ _
    _ ≤ 3 ^ 6 * |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2| + 2 * 3 ^ 4 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hric0)]
      linarith
    _ ≤ windowedGoodPointConstant K := by
      dsimp [windowedGoodPointConstant]
      linarith

theorem WindowedModelWitness.scalar_left_derivative_bound
    (hS : IsSolutionOn S D) {eps kappa K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S D x t) (heps4 : eps ≤ 1 / 4) (hK : 0 ≤ K)
    (hregular : Ioo (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular)
    (hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2) :
    |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤
      windowedGoodPointConstant K * S.scalar t x ^ 2 := by
  let P := parabolicSolution S t (S.scalar t x) W.scalar_pos
  have hP : IsSolutionOn P (DifferentialGeometry.RicciFlow.parabolicInterval D t (S.scalar t x) W.time_mem) := parabolicSolution_isSolutionOn S hS t _ W.scalar_pos W.time_mem
  obtain ⟨hslab, hreg⟩ := W.normalized_fixed_window heps4 hregular
  have hcont : ContinuousOn (fun s => P.scalar s x) (Icc (-1 : ℝ) 0) := by
    have hmap : Continuous (fun s : ℝ => (s, x)) := continuous_id.prodMk continuous_const
    have hmaps : MapsTo (fun s : ℝ => (s, x)) (Icc (-1 : ℝ) 0)
        ((parabolicInterval D t (S.scalar t x) W.time_mem).carrier ×ˢ (univ : Set M)) :=
      fun s hs => ⟨hslab ⟨by linarith [hs.1], hs.2⟩, mem_univ x⟩
    exact ContinuousOn.comp (f := fun s : ℝ => (s, x))
      (g := fun q : ℝ × M => P.scalar q.1 q.2) hP.scalarCont hmap.continuousOn hmaps
  have hdiff : ∀ r ∈ Ioo (-1 : ℝ) 0, DifferentiableAt ℝ (fun s => P.scalar s x) r := by
    intro r hr
    have hrt := hreg ⟨by linarith [hr.1], hr.2⟩
    exact (hP.scalarTime ((parabolicInterval D t (S.scalar t x) W.time_mem).regular_subset hrt) Subset.rfl x).differentiableAt
      ((parabolicInterval D t (S.scalar t x) W.time_mem).regular_mem_nhds hrt)
  have hb := abs_derivWithin_Iic_le_of_interior_bound (fun s => P.scalar s x)
    (a := -1) (b := 0) (by norm_num) (windowedGoodPointConstant_pos K).le hcont hdiff
    (fun _ hr => W.normalized_interior_scalar_derivative_bound hS heps4 hK hregular hmodel hr)
  have hlo : t - (eps * S.scalar t x)⁻¹ < t := by
    have hp : 0 < (eps * S.scalar t x)⁻¹ := inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos)
    linarith
  have hf : DifferentiableWithinAt ℝ (fun s => S.scalar s x) (Iic t) t :=
    ((hS.scalarTime (K := Icc (t - (eps * S.scalar t x)⁻¹) t)
      ⟨hlo.le, le_rfl⟩ W.window_mem x).hasDerivWithinAt.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hlo)).differentiableWithinAt
  have hscale := derivWithin_parabolic_scalar_Iic (fun s => S.scalar s x) t
    (S.scalar t x) W.scalar_pos hf
  have heq : derivWithin (fun s => P.scalar s x) (Iic 0) 0 =
      (S.scalar t x)⁻¹ ^ 2 * derivWithin (fun s => S.scalar s x) (Iic t) t := by
    simpa only [P, parabolicSolution_scalar, parabolicTime] using hscale
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)] at hb
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (S.scalar t x))
  have hc : S.scalar t x ^ 2 * ((S.scalar t x)⁻¹ ^ 2 *
      |derivWithin (fun s => S.scalar s x) (Iic t) t|) =
      |derivWithin (fun s => S.scalar s x) (Iic t) t| := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ W.scalar_pos.ne', one_pow, one_mul]
  rw [hc] at hh
  simpa only [mul_comm] using hh

theorem good_point_derivatives_of_modelCurvatureBound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → interior D.carrier ⊆ D.regular →
          ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
            ∀ x t, Nonempty (WindowedModelWitness eps kappa S D x t) →
              (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, |Evolution.Curvature.scalarDifferential S t x v| ≤
                2 * C * S.scalar t x * Real.sqrt (S.scalar t x) *
                  Real.sqrt ((S.metric t).inner x v v)) ∧
              |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤ C * S.scalar t x ^ 2 := by
  obtain ⟨K, hK, hmodel⟩ := hmod
  refine ⟨1 / 4, windowedGoodPointConstant K, by norm_num,
    windowedGoodPointConstant_pos K, ?_⟩
  intro M _ _ _ _ _ D S hS hregular eps _ heps x t hW
  obtain ⟨W⟩ := hW
  have hwindow : Ioo (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular := by
    simpa only [interior_Icc] using (interior_mono W.window_mem).trans hregular
  have hmodel' : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2 := by
    intro s hs y hy
    exact hmodel W.model W.model_ancient W.model_scalar_base s hs y
      (riemannianClosedBallOf_mono (W.model.S.metric 0) W.model.basepoint
        (by norm_num : (2 : ℝ) ≤ 3) hy)
  exact ⟨fun v => W.scalar_gradient_bound hS heps hK hwindow hmodel' v,
    W.scalar_left_derivative_bound hS heps hK hwindow hmodel'⟩

theorem good_point_derivatives_closed_interval
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (a b : ℝ) (hab : a ≤ b)
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a b hab) → ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ x t, Nonempty (WindowedModelWitness eps kappa S (Analysis.TimeInterval.RealTimeInterval.closed a b hab) x t) →
            (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, |Evolution.Curvature.scalarDifferential S t x v| ≤
              2 * C * S.scalar t x * Real.sqrt (S.scalar t x) *
                Real.sqrt ((S.metric t).inner x v v)) ∧
            |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤ C * S.scalar t x ^ 2 := by
  obtain ⟨epsStar, C, heps, hC, hbound⟩ := good_point_derivatives_of_modelCurvatureBound hmod
  refine ⟨epsStar, C, heps, hC, ?_⟩
  intro M _ _ _ _ _ a b hab S hS
  exact hbound M (Analysis.TimeInterval.RealTimeInterval.closed a b hab) S hS
    (by simp only [Analysis.TimeInterval.RealTimeInterval.closed, interior_Icc, Subset.rfl])

theorem exists_windowedModelWitness_scalar_derivative_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)},
        IsSolutionOn S D → ∀ {eps kappa : ℝ} {x : M} {t : ℝ},
        WindowedModelWitness eps kappa S D x t → eps ≤ 1 / 4 →
        Ioo (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular →
          (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, |Evolution.Curvature.scalarDifferential S t x v| ≤
            2 * C * S.scalar t x * Real.sqrt (S.scalar t x) *
              Real.sqrt ((S.metric t).inner x v v)) ∧
          |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤ C * S.scalar t x ^ 2 := by
  obtain ⟨B, hB, hmodel⟩ := KappaSolutions.exists_universal_normalized_ancient_curvature_bounds.{u}
  let K := Real.sqrt (B 2)
  refine ⟨windowedGoodPointConstant K, windowedGoodPointConstant_pos K, ?_⟩
  intro M _ _ _ _ _ D S hS eps kappa x t W heps hregular
  have hbound : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2 := by
    intro s hs y hy
    dsimp only [K]
    rw [Real.sq_sqrt (hB 2).le]
    exact hmodel kappa W.model W.model_ancient W.model_scalar_base 2 y hy s hs.2
  exact ⟨fun v => W.scalar_gradient_bound hS heps (Real.sqrt_nonneg _) hregular hbound v,
    W.scalar_left_derivative_bound hS heps (Real.sqrt_nonneg _) hregular hbound⟩

theorem canonical_neighborhood_good_point_derivatives {kappa : ℝ} :
    ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (a b : ℝ) (hab : a ≤ b)
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a b hab) → ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
          ∀ x t, Nonempty (WindowedModelWitness eps kappa S (Analysis.TimeInterval.RealTimeInterval.closed a b hab) x t) →
            (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, |Evolution.Curvature.scalarDifferential S t x v| ≤
              2 * C * S.scalar t x * Real.sqrt (S.scalar t x) *
                Real.sqrt ((S.metric t).inner x v v)) ∧
            |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤ C * S.scalar t x ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_windowedModelWitness_scalar_derivative_bounds.{u}
  refine ⟨1 / 4, C, by norm_num, hC, ?_⟩
  intro M _ _ _ _ _ a b hab S hS eps _ heps x t hW
  obtain ⟨W⟩ := hW
  apply hbound hS W heps
  simpa only [Analysis.TimeInterval.RealTimeInterval.closed, interior_Icc] using interior_mono W.window_mem

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

section x_descaf_design_111_24

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_windowedModelWitness_canonicalWitness_of_model_neck_of_radial_reserve
    {C1 C2 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps < 1 / 16 →
      ∀ a b margin : ℝ, 5 / 4 < a → a ≤ max C1 2 → 0 < margin →
        b < (2 - margin) * a → ∃ delta0 : ℝ, 0 < delta0 ∧
          ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
            {delta kappa : ℝ} {x : M} {t : ℝ}
            (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta0 →
            IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            ∀ K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (Geometry.Neck.neckModelTolerance (eps / 2))
              C1 C2 W.model.basepoint 0,
            (∃ N, K.alternative = CanonicalAlternative.neck N) →
            riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint a ⊆ K.domain.carrier →
            K.domain.carrier ⊆ riemannianBallOf (W.model.S.metric 0) W.model.basepoint b →
            Nonempty (CanonicalWitness S D eps (max C1 2) C x t) := by
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (2 * C2) ≤ C := by
    linarith only [hCgrad, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (2 * C2)]
  refine ⟨C, (by linarith only [hC2, hC4]), ?_⟩
  intro eps heps hepssmall a b margin ha haC hmargin hreserve
  obtain ⟨d, hd, hneck⟩ := exists_windowed_neck_transfer_threshold.{u}
    (by linarith only [heps] : 0 < eps / 2) (by linarith only [hepssmall] : eps / 2 < 1 / 32)
  let B := max (2 * C1) b + 1
  have hB : 0 < B := by dsimp only [B]; linarith [le_max_left (2 * C1) b]
  let E := 486 * C2 * (1 + 3 * C2)
  have hE : 0 < E := by dsimp only [E]; positivity
  let delta0 := min d (min (1 / 8) (min (margin / 8) (min E⁻¹ (B⁻¹ ^ 2))))
  refine ⟨delta0, lt_min hd (lt_min (by norm_num)
    (lt_min (by positivity) (lt_min (inv_pos.mpr hE) (sq_pos_of_pos (inv_pos.mpr hB))))), ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta hS hregular K hKneck hinner houter
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hdd : delta ≤ d := hdelta.trans (min_le_left _ _)
  have hdrest := hdelta.trans (min_le_right _ _)
  have hd8 : delta ≤ 1 / 8 := hdrest.trans (min_le_left _ _)
  have hdrest' := hdrest.trans (min_le_right _ _)
  have hdmargin : delta ≤ margin / 8 := hdrest'.trans (min_le_left _ _)
  have hdrest'' := hdrest'.trans (min_le_right _ _)
  have hdE : delta ≤ E⁻¹ := hdrest''.trans (min_le_left _ _)
  have hdB : delta ≤ B⁻¹ ^ 2 := hdrest''.trans (min_le_right _ _)
  have hd4 : delta ≤ 1 / 4 := by linarith only [hd8]
  have hrad : B ≤ modelRadius delta := by
    have hh := modelRadius_anti W.eps_pos hdB
    rwa [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hB.le), inv_inv] at hh
  have hbuffer : 2 * C1 ≤ modelRadius delta := by
    have hmax := le_max_left (2 * C1) b
    dsimp only [B] at hrad
    linarith only [hmax, hrad]
  have hb : b ≤ modelRadius delta := by
    have hmax := le_max_right (2 * C1) b
    dsimp only [B] at hrad
    linarith only [hmax, hrad]
  have hsmall : 486 * C2 * (1 + 3 * C2) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdE hE.le
    rwa [mul_inv_cancel₀ hE.ne'] at hh
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := W.exists_source_image_radius_of_reserve K
    hd8 hdmargin ha haC hb hinner houter hreserve
  let U := W.canonicalDomainImage K hbuffer
  obtain ⟨N, hN⟩ := hKneck
  have htransport := hneck M D S hS delta kappa x t W hdd
    (fun s hs => (W.normalized_window hregular).2 hs) N.strong
  rw [show 2 * (eps / 2) = eps by ring] at htransport
  obtain ⟨nk, hnk⟩ := htransport
  have hregion : nk.region = U.carrier := by
    calc
      nk.region = W.embedding '' (N.strong.map '' (univ ×ˢ Icc (-10 : ℝ) 10)) := by
        rw [StrongNeck.region, hnk, Set.image_image]
        rfl
      _ = U.carrier := congrArg (fun X => W.embedding '' X) N.region_eq.symm
  have hv : K.alternative.requiresVolume := by rw [hN]; trivial
  have hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ (2 * C2) ^ 2 := by
    intro s hs y hy
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    have hlim := ancientKappaThree_toKLim W.model W.model_ancient hdim
    have hyK := K.closedBall_two_subset_of_scalar_one W.model_scalar_base hy
    have hscalar := (K.scalar_bounds y hyK).2
    rw [show W.model.S.scalar 0 W.model.basepoint = 1 from W.model_scalar_base, mul_one] at hscalar
    have hh := hlim.rmNormSq_le_of_terminal_scalar_le W.model hdim hs.2 y hscalar
    nlinarith only [hh, sq_nonneg C2]
  have hCpos : 0 < C := by linarith only [hC2, hC4]
  have hC2pos : 0 < C2 := by linarith only [hC2]
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith only [hC2, hC4])
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := inv_anti₀ (by positivity) hC4
  refine ⟨{
    Q_pos := W.scalar_pos
    time_mem := W.time_mem
    eps_pos := heps
    eps_lt_one := by linarith only [hepssmall]
    domain := U
    center_inside := W.mem_interior_canonicalDomainImage K hbuffer
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.neck (hregion ▸ nk.toLocalNeck)
    volume := ?_
    gradient := ?_
    time_derivative := ?_ }⟩
  · rintro y ⟨z, hz, rfl⟩
    have hb := W.scalar_bounds_on_canonical_domain K hd4 hbuffer hsmall hz
    exact ⟨(mul_le_mul_of_nonneg_right hCinv2 W.scalar_pos.le).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC2, hC4] : 2 * C2 ≤ C) W.scalar_pos.le)⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (W.curvature_bound_on_canonical_domain K hd4 hbuffer hz).trans
      (mul_le_mul_of_nonneg_right hCcurv W.scalar_pos.le)
  · intro _
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
      (mul_nonneg W.scalar_pos.le (Real.sqrt_nonneg _)))).trans
        (W.volume_lower_bound_on_canonical_domain_of_le_half K (by linarith only [hd4]) hbuffer hv)
  · intro v
    have hb := W.scalar_gradient_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel v
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCgrad W.scalar_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact (W.scalar_left_derivative_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel).trans
      (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _))

theorem exists_windowedModelWitness_canonicalWitness_of_model_neck
    {C2 : ℝ} (hC2 : 1 ≤ C2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps < 1 / 16 →
      ∃ delta0 : ℝ, 0 < delta0 ∧
        ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
          {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
          {delta kappa C1 : ℝ} {x : M} {t : ℝ}
          (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta0 →
          IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (Geometry.Neck.neckModelTolerance (eps / 2))
            C1 C2 W.model.basepoint 0,
          (∃ N, K.alternative = CanonicalAlternative.neck N) →
          Nonempty (CanonicalWitness S D eps 9 C x t) := by
  obtain ⟨C, hC, htransfer⟩ :=
    exists_windowedModelWitness_canonicalWitness_of_model_neck_of_radial_reserve.{u}
      (C1 := 9) (by norm_num) hC2
  refine ⟨C, hC, ?_⟩
  intro eps heps hsmall
  obtain ⟨delta0, hdelta0, hdelta⟩ := htransfer eps heps hsmall 9 17 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨delta0, hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa C1 x t W hd hS hregular K hneck
  obtain ⟨N, hN⟩ := hneck
  have hscalar : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hinner := K.closedBall_nine_subset_of_scalar_one hscalar
  have houter : K.domain.carrier ⊆
      riemannianBallOf (W.model.S.metric 0) W.model.basepoint 17 := by
    simpa only [StrongNeck.region, ← N.region_eq, hscalar, Real.sqrt_one, div_one] using
      N.strong.region_subset_ball
  let K' : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (Geometry.Neck.neckModelTolerance (eps / 2))
      9 C2 W.model.basepoint 0 := {
    K with
    radius := 9
    radius_lower := by simp only [hscalar, Real.sqrt_one, inv_one]; norm_num
    radius_upper := by simp only [hscalar, Real.sqrt_one, div_one, le_refl]
    ball_inside := by
      intro y hy
      apply hinner
      change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint y <
        ENNReal.ofReal (9 : ℝ) at hy
      exact hy.le
    inside_ball := houter.trans (riemannianBallOf_mono _ _ (by norm_num : (17 : ℝ) ≤ 2 * 9)) }
  have hneck' : ∃ N, K'.alternative = CanonicalAlternative.neck N := ⟨N, hN⟩
  have hh := hdelta W hd hS hregular K' hneck' hinner houter
  norm_num only [max_eq_left (by norm_num : (2 : ℝ) ≤ 9)] at hh
  exact hh

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end x_descaf_design_111_24
