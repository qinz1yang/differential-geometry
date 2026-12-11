module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Curvature.EinsteinRigidity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.GlobalizedMetricConvergence
public import DifferentialGeometry.Geometry.Curvature.RoundMetricPinching
public import DifferentialGeometry.Geometry.Curvature.RoundPinchingTransport
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceMetricEvolution
public import DifferentialGeometry.Analysis.ODE.Comparison
public import DifferentialGeometry.Analysis.ODE.Linear.Reciprocal
public import DifferentialGeometry.Analysis.ODE.Riccati
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm.Defs

@[expose] public section

set_option autoImplicit false

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem nonnegative_at_right_endpoint
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt f (Iic b) b)
    (hnonneg : ∀ s ∈ Ioo a b, 0 ≤ f s) : 0 ≤ f b := by
  have hlim : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    hcont.mono Iio_subset_Iic_self
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hab] with s hs
  exact hnonneg s hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private theorem ancient_ricci_pinching_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (hab : a ≤ b) (hb : b < 0) (hc : c < 1 / 3)
    (hinit : ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar a x * (S.metric a).inner x v v ≤
        S.ricciAt a x (vec2 v v)) :
    ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar b x * (S.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
  let St := S.timeShift a
  have hSt : IsSolutionOn St (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.timeShift a) := isSolutionOn_timeShift hS a
  have hcarrier : Icc 0 (b - a) ⊆ (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.timeShift a).carrier := by
    intro s hs
    change s + a ≤ 0
    linarith [hs.2]
  have hregular : Ioc 0 (b - a) ⊆ (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.timeShift a).regular := by
    intro s hs
    change s + a < 0
    linarith [hs.2]
  have hstart : TwoTensorFamilyNonnegativeAtTime
      (pinchTensor (fun t => St.metric t)
        (twoTensorSecToFamily St.ricci) St.scalar c) 0 := by
    intro x v
    change 0 ≤ S.ricciAt (0 + a) x (vec2 v v) -
      c * S.scalar (0 + a) x * (S.metric (0 + a)).inner x v v
    simpa only [zero_add] using sub_nonneg.mpr (hinit x v)
  have hp := pinch_solution_closed (smoothOfSolution St hSt) (sub_nonneg.mpr hab) hc
    (fun _x => hdim) hcarrier hregular hstart
  intro x v
  have h := hp (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩ x v
  change 0 ≤ S.ricciAt ((b - a) + a) x (vec2 v v) -
    c * S.scalar ((b - a) + a) x * (S.metric ((b - a) + a)).inner x v v at h
  simpa only [sub_add_cancel] using sub_nonneg.mp h

omit [I.Boundaryless] [CompactSpace M] [SigmaCompactSpace M] in
private theorem ancient_ricci_pinch_gap_continuous
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (c : ℝ) (x : M) (v : TangentSpace I x) :
    ContinuousOn (fun s => S.ricciAt s x (vec2 v v) -
      c * S.scalar s x * (S.metric s).inner x v v) (Iic 0) := by
  have h := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.continuousOn_eval_vec2
    (pinchSecFamilyContinuousOnSet S hS c) x v v
  change ContinuousOn
    (fun s => twoTensorSecToFamily (pinchSec S c) s x v v) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier at h
  rw [pinchSec_eq S c] at h
  exact h

private theorem ancient_ricci_pinching_preserved
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (hc : c < 1 / 3)
    (hinit : ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar a x * (S.metric a).inner x v v ≤
        S.ricciAt a x (vec2 v v)) :
    ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar b x * (S.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
  rcases hab.eq_or_lt with hab | hab
  · subst b
    exact hinit
  intro x v
  apply sub_nonneg.mp
  apply nonnegative_at_right_endpoint (a := a) hab
  · exact (ancient_ricci_pinch_gap_continuous S hS c x v b hb).mono
      (fun s hs => hs.trans hb)
  · intro s hs
    exact sub_nonneg.mpr
      (ancient_ricci_pinching_regular S hS hdim hs.1.le (hs.2.trans_le hb) hc hinit x v)

private theorem ancient_ricci_lower_bound_of_backward_pinching
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3)))
    (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∀ x : M, ∀ v : TangentSpace I x,
      (S.scalar b x / 3) * (S.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
  intro b hb x v
  have hle : ∀ᶠ i in atTop,
      c i * S.scalar b x * (S.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
    filter_upwards [ha.eventually (eventually_le_atBot b)] with i hi
    exact ancient_ricci_pinching_preserved S hS hdim hi hb (hcUpper i) (hinit i) x v
  have h := le_of_tendsto
    ((hc.mul_const (S.scalar b x)).mul_const ((S.metric b).inner x v v)) hle
  have hcoef : (1 / 3 : ℝ) * S.scalar b x = S.scalar b x / 3 := by ring
  rwa [hcoef] at h

omit [I.Boundaryless] [CompactSpace M] [SigmaCompactSpace M] in
private theorem ricci_einstein_of_sharp_lower_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (b : ℝ) (x : M)
    (hlower : ∀ v : TangentSpace I x,
      (S.scalar b x / 3) * (S.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v)) :
    ∀ v w : TangentSpace I x, S.ricciAt b x (vec2 v w) =
      (S.scalar b x / 3) * (S.metric b).inner x v w := by
  classical
  let g : SmoothRiemannianMetric I M := S.metric b
  let Ric : Tensor02At (I := I) (M := M) x := S.ricciAt b x
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x := ricciEndAt g Ric
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg : ∀ a b : TangentSpace I x, g.inner x a b = Inner.inner ℝ a b := by
    intro a b
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := I) g x) a b]
    change D.inner a b = Inner.inner ℝ a b
    exact (DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D a b).symm
  have hfr : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  have htr : LinearMap.trace ℝ (TangentSpace I x) T = S.scalar b x := by
    change LinearMap.trace ℝ (TangentSpace I x) (ricciEndAt g Ric) = S.scalar b x
    rw [← metricTrace_eq_ricciEnd g Ric]
    exact (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply S b x).symm
  have hself : IsSelfAdjoint T := by
    rw [← LinearMap.isSymmetric_iff_isSelfAdjoint]
    intro u v
    rw [← hg (T u) v, ← hg u (T v)]
    change g.inner x (ricciEndAt g Ric u) v = g.inner x u (ricciEndAt g Ric v)
    rw [ricciEnd_inner, g.symm x u (ricciEndAt g Ric v), ricciEnd_inner]
    exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm S b x u v
  have hhyp : ∀ v : TangentSpace I x,
      (Module.finrank ℝ (TangentSpace I x) : ℝ)⁻¹ *
        LinearMap.trace ℝ (TangentSpace I x) T * Inner.inner ℝ v v ≤
        Inner.inner ℝ (T v) v := by
    intro v
    rw [hfr, htr, ← hg v v, ← hg (T v) v]
    change (3 : ℝ)⁻¹ * S.scalar b x * g.inner x v v ≤
      g.inner x (ricciEndAt g Ric v) v
    rw [ricciEnd_inner]
    have hv := hlower v
    have hcoef : (3 : ℝ)⁻¹ * S.scalar b x = S.scalar b x / 3 := by ring
    rw [hcoef]
    exact hv
  have hT := eq_smul_id_of_trace_div_finrank_le_inner hself hhyp
  have hTv : ∀ v : TangentSpace I x, T v = (S.scalar b x / 3) • v := by
    intro v
    have happ := congrArg (fun (f : TangentSpace I x →ₗ[ℝ] TangentSpace I x) => f v) hT
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at happ
    rw [happ, htr, hfr]
    congr 1
    ring
  intro v w
  calc S.ricciAt b x (vec2 v w) = g.inner x (T v) w := (ricciEnd_inner g Ric v w).symm
    _ = g.inner x ((S.scalar b x / 3) • v) w := by rw [hTv]
    _ = (S.scalar b x / 3) * g.inner x v w := by
      rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]

theorem ancient_ricci_einstein_of_backward_pinching
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∀ x : M, ∀ v w : TangentSpace I x,
      S.ricciAt b x (vec2 v w) =
        (S.scalar b x / 3) * (S.metric b).inner x v w := by
  intro b hb x
  exact ricci_einstein_of_sharp_lower_bound S hdim b x
    (ancient_ricci_lower_bound_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb x)

theorem ancient_scalar_constant_of_backward_pinching [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∃ R : ℝ, ∀ x : M, S.scalar b x = R := by
  intro b hb
  have hEin := ancient_ricci_einstein_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  let g := S.metric b
  have hEinStatic : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRicciAt g x (vec2 v w) = (metricScalarAt g x / 3) * g.inner x v w := hEin
  apply metricScalar_const_of_dScalar_zero g
  intro x X
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (S.ricciAt b x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm S b x)
  exact dScalar_zero_ein3_at g basis delta3 (orthonormal_invBasis3 g basis horth) hEinStatic X

private theorem ancient_constant_sectional_of_backward_pinching [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∃ K : ℝ, ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (S.metric b) x X Y Y X =
        K * ((S.metric b).inner x X X * (S.metric b).inner x Y Y -
          (S.metric b).inner x X Y * (S.metric b).inner x X Y) := by
  intro b hb
  obtain ⟨R, hR⟩ := ancient_scalar_constant_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  have hEin := ancient_ricci_einstein_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  refine ⟨R / 6, fun x X Y => ?_⟩
  let g := S.metric b
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (S.ricciAt b x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm S b x)
  have htrace := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt S (t := b) (x := x) (basis := basis) horth
  have hneg (i j : Fin 3) : ricciCompAt basis (-(S.ricciAt b x)) i j =
      ((-S.scalar b x) / 3) * delta3 i j := by
    rw [ricciCompAt_apply]
    change -(S.ricciAt b x (vec2 (basis i) (basis j))) = _
    rw [hEin x (basis i) (basis j)]
    change -((S.scalar b x / 3) * g.inner x (basis i) (basis j)) = _
    rw [horth i j]
    ring
  have hRm := riemannTensor_apply_eq_neg_scalar_div_six_of_einstein htrace hneg X Y
  calc
    _ = -((-S.scalar b x) / 6) *
        (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y) := hRm
    _ = _ := by rw [hR x]; ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

private theorem continuousOn_timeSlice {P : Type*} [TopologicalSpace P]
    {f : ℝ → P → ℝ}
    (h : ContinuousOn (fun q : ℝ × P => f q.1 q.2) (Iic 0 ×ˢ univ)) (x : P) :
    ContinuousOn (fun t => f t x) (Iic 0) := by
  have hmap : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
  exact h.comp hmap.continuousOn (fun _ ht => ⟨ht, mem_univ x⟩)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance roundBackwardTopology : TopologicalSpace F.M := F.topology
local instance roundBackwardCharted : ChartedSpace H F.M := F.charted
local instance roundBackwardSmooth : IsManifold I ∞ F.M := F.smooth
local instance roundBackwardC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundBackwardT2 : T2Space F.M := F.t2
local instance roundBackwardSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance roundBackwardLimitTopology : TopologicalSpace L.M := L.topology
local instance roundBackwardLimitCharted : ChartedSpace H L.M := L.charted
local instance roundBackwardLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance roundBackwardLimitC1 : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundBackwardLimitT2 : T2Space L.M := L.t2
local instance roundBackwardLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

private theorem exists_backward_ricci_pinching_of_round_limit
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) {phi : ℕ → ℕ} (hphi : StrictMono phi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x : L.M, metricScalarAt L.metric x = R)
    (hEin : ∀ x : L.M, ∀ v : TangentSpace I x,
      ricciTensor L.metric x v v = (R / 3) * L.metric.inner x v v) :
    ∃ rho c : ℕ → ℝ, (∀ i, 0 < rho i) ∧ Tendsto rho atTop atTop ∧
      Tendsto c atTop (𝓝 (1 / 3)) ∧ (∀ i, c i < 1 / 3) ∧
      ∀ i, ∀ x : F.M, 0 < F.S.scalar (-rho i) x ∧ ∀ v : TangentSpace I x,
        c i * F.S.scalar (-rho i) x * (F.S.metric (-rho i)).inner x v v ≤
          F.S.ricciAt (-rho i) x (vec2 v v) := by
  classical
  let _ : CompactSpace L.M := hcompact
  have hconnected : ∀ k : ℕ,
      @ConnectedSpace ((backwardSliceSequence F tau htau q).obj (phi k)).M
        ((backwardSliceSequence F tau htau q).obj (phi k)).topology := fun _ => hconn
  obtain ⟨k0, e, _, hconv⟩ :=
    compactLimit_global_pullback_metric_convergence Phi C hcanonical hcompact hconnected
  let G : ℕ → SmoothRiemannianMetric I L.M := fun k => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
    ((backwardSliceSequence F tau htau q).obj (phi (k0 + k))).metric (e k)
  have hGconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G L.metric L.metric := hconv
  let c : ℕ → ℝ := fun i => 1 / 3 - (1 / 3) / ((i : ℝ) + 1)
  have hc0 (i : ℕ) : 0 ≤ c i := by
    have hdiv : (1 / 3 : ℝ) / ((i : ℝ) + 1) ≤ 1 / 3 := by
      apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    exact sub_nonneg.mpr hdiv
  have hcUpper (i : ℕ) : c i < 1 / 3 := by
    have hp : 0 < (1 / 3 : ℝ) / ((i : ℝ) + 1) := by positivity
    dsimp only [c]
    linarith
  have hplus : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto c atTop (𝓝 (1 / 3)) := by
    have hz := tendsto_inv_atTop_zero.comp hplus
    have h : Tendsto (fun i : ℕ => (1 / 3 : ℝ) - (1 / 3) * ((i : ℝ) + 1)⁻¹)
        atTop (𝓝 ((1 / 3 : ℝ) - (1 / 3) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)
    simpa only [c, div_eq_mul_inv, mul_zero, sub_zero] using h
  choose kPinch hkPinch using fun i =>
    metric_ricci_pinching_eventually_of_round_convergence G L.metric hdim hR hscalar hEin hGconv
      (hc0 i) (hcUpper i)
  let j : ℕ → ℕ := fun i => max (kPinch i) i
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun i => le_max_right _ _) tendsto_id
  have hshift : Tendsto (fun k : ℕ => k0 + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k0
  let rho : ℕ → ℝ := fun i => tau (phi (k0 + j i))
  have hrho (i : ℕ) : 0 < rho i := htau _
  have hrhoEscape : Tendsto rho atTop atTop :=
    hescape.comp (hphi.tendsto_atTop.comp (hshift.comp hj))
  refine ⟨rho, c, hrho, hrhoEscape, hc, hcUpper, ?_⟩
  intro i
  have hg := hkPinch i (j i) (le_max_left _ _)
  have hpinch := (DifferentialGeometry.Geometry.ricci_trace_pinching_pullback_iff
    ((backwardSliceSequence F tau htau q).obj (phi (k0 + j i))).metric (e (j i)) (c i)).mp
      (fun x v => (hg x).2 v)
  have hsource := (DifferentialGeometry.Geometry.ricci_trace_pinching_scaleMetric_pullback_iff (F.S.metric (-rho i))
    (rho i)⁻¹ (inv_pos.mpr (hrho i)) (c i)).mp hpinch
  have hpositive := DifferentialGeometry.Geometry.scalar_pos_of_pullback_scaleMetric (F.S.metric (-rho i))
    (e (j i)) (rho i)⁻¹ (inv_pos.mpr (hrho i)) (fun x => (hg x).1)
  intro x
  refine ⟨hpositive x, fun v => ?_⟩
  have h := hsource x v
  change c i * metricScalarAt (F.S.metric (-rho i)) x *
    (F.S.metric (-rho i)).inner x v v ≤
      metricRicciAt (F.S.metric (-rho i)) x (vec2 v v)
  rw [metricRicciAt_apply_eq_ricciTensor]
  exact h

private theorem ancient_constant_sectional_of_round_backward_convergence
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (hcompactF : CompactSpace F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) {phi : ℕ → ℕ} (hphi : StrictMono phi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x : L.M, metricScalarAt L.metric x = R)
    (hEin : ∀ x : L.M, ∀ v : TangentSpace I x,
      ricciTensor L.metric x v v = (R / 3) * L.metric.inner x v v) :
    ∀ b : ℝ, b ≤ 0 → ∃ K : ℝ, ∀ x : F.M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (F.S.metric b) x X Y Y X =
        K * ((F.S.metric b).inner x X X * (F.S.metric b).inner x Y Y -
          (F.S.metric b).inner x X Y * (F.S.metric b).inner x X Y) := by
  let _ : CompactSpace F.M := hcompactF
  let _ : ConnectedSpace F.M := hconn
  obtain ⟨rho, c, _, hrho, hc, hcUpper, hpinch⟩ :=
    exists_backward_ricci_pinching_of_round_limit F hdim hconn tau htau hescape q hphi Phi C
      hcanonical hcompact hR hscalar hEin
  have ha : Tendsto (fun i => -rho i) atTop atBot := tendsto_neg_atTop_atBot.comp hrho
  exact ancient_constant_sectional_of_backward_pinching F.S F.isSolution hdim ha hc hcUpper
    (fun i x v => (hpinch i x).2 v)

theorem ancient_scalar_monotone_of_spatially_constant
    (hconstant : ∀ t : ℝ, t ≤ 0 → ∃ R : ℝ, ∀ x : F.M, F.S.scalar t x = R)
    (x : F.M) : MonotoneOn (fun t => F.S.scalar t x) (Iic 0) := by
  have hcont : ContinuousOn (fun t => F.S.scalar t x) (Iic 0) :=
    continuousOn_timeSlice (P := F.M) (f := F.S.scalar) F.isSolution.scalarCont x
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) hcont
    (f' := fun t => 2 * normSq0S (F.S.metric t) x 2 (F.S.ricci t x))
  · intro t ht
    have ht' : t < 0 := by simpa only [interior_Iic, mem_Iio] using ht
    have h := (smoothOfSolution F.S F.isSolution).scalarEvolution (DifferentialGeometry.Geometry.Metric.Family.flowG F.S)
      (fun _ => rfl) (fun _ => rfl) ⟨t, ht'⟩ x
    obtain ⟨R, hR⟩ := hconstant t ht'.le
    have hf : F.S.scalar t = fun _ => R := funext hR
    simp only [hf, Family.laplacianAt, laplacian_const, zero_add] at h
    exact h.mono interior_subset
  · intro t _ht
    exact mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)

private theorem ancient_positive_constant_sectional_of_round_backward_convergence
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (hcompactF : CompactSpace F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) {phi : ℕ → ℕ} (hphi : StrictMono phi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x : L.M, metricScalarAt L.metric x = R)
    (hEin : ∀ x : L.M, ∀ v : TangentSpace I x,
      ricciTensor L.metric x v v = (R / 3) * L.metric.inner x v v) :
    ∀ b : ℝ, b ≤ 0 → ∃ K : ℝ, 0 < K ∧ ∀ x : F.M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (F.S.metric b) x X Y Y X =
        K * ((F.S.metric b).inner x X X * (F.S.metric b).inner x Y Y -
          (F.S.metric b).inner x X Y * (F.S.metric b).inner x X Y) := by
  let _ : CompactSpace F.M := hcompactF
  let _ : ConnectedSpace F.M := hconn
  obtain ⟨rho, c, hrhoPos, hrho, hc, hcUpper, hpinch⟩ :=
    exists_backward_ricci_pinching_of_round_limit F hdim hconn tau htau hescape q hphi Phi C
      hcanonical hcompact hR hscalar hEin
  have ha : Tendsto (fun i => -rho i) atTop atBot := tendsto_neg_atTop_atBot.comp hrho
  have hinitial := fun i x v => (hpinch i x).2 v
  have hconstant := ancient_scalar_constant_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hinitial
  have hpositive (b : ℝ) (hb : b ≤ 0) (x : F.M) : 0 < F.S.scalar b x := by
    obtain ⟨i, hi⟩ := (hrho.eventually (eventually_ge_atTop (-b))).exists
    have hab : -rho i ≤ b := by linarith
    have hm := ancient_scalar_monotone_of_spatially_constant F hconstant x
      (neg_nonpos.mpr (hrhoPos i).le) hb hab
    exact (hpinch i x).1.trans_le hm
  intro b hb
  obtain ⟨Rb, hRb⟩ := hconstant b hb
  have hRbPos : 0 < Rb := by
    rw [← hRb F.basepoint]
    exact hpositive b hb F.basepoint
  have hEinSlice := ancient_ricci_einstein_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hinitial b hb
  refine ⟨Rb / 6, div_pos hRbPos (by norm_num), fun x X Y => ?_⟩
  let g := F.S.metric b
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (F.S.ricciAt b x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm F.S b x)
  have htrace := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt F.S (t := b) (x := x) (basis := basis) horth
  have hneg (i j : Fin 3) : ricciCompAt basis (-(F.S.ricciAt b x)) i j =
      ((-F.S.scalar b x) / 3) * delta3 i j := by
    rw [ricciCompAt_apply]
    change -(F.S.ricciAt b x (vec2 (basis i) (basis j))) = _
    rw [hEinSlice x (basis i) (basis j)]
    change -((F.S.scalar b x / 3) * g.inner x (basis i) (basis j)) = _
    rw [horth i j]
    ring
  have hRm := riemannTensor_apply_eq_neg_scalar_div_six_of_einstein htrace hneg X Y
  calc
    _ = -((-F.S.scalar b x) / 6) *
        (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y) := hRm
    _ = _ := by rw [hRb x]; ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem ancient_eq_terminal_of_deriv_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Iic 0))
    (hderiv : ∀ s < 0, HasDerivAt f 0 s) {t : ℝ} (ht : t ≤ 0) : f t = f 0 := by
  have hdiff : DifferentiableOn ℝ f (interior (Iic 0)) := by
    intro s hs
    exact (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).differentiableAt.differentiableWithinAt
  have hzero (s : ℝ) (hs : s ∈ interior (Iic 0)) : deriv f s = 0 :=
    (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  have ha := antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  exact le_antisymm (hm ht (by simp) ht) (ha ht (by simp) ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem einstein3_ricci_reaction
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (x : M)
    (hEin : ∀ v w : TangentSpace I x, metricRicciAt g x (vec2 v w) =
      (metricScalarAt g x / 3) * g.inner x v w) :
    2 * normSq0S g x 2 (metricRicciAt g x) = (2 / 3) * metricScalarAt g x ^ 2 := by
  have hRic : metricRicciAt g x = (metricScalarAt g x / 3) • metricTensor0S g x := by
    ext v
    have hv : v = vec2 (v 0) (v 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, metricTensor0S_apply]
    exact hEin _ _
  have hmetric : normSq0S g x 2 (metricTensor0S g x) = 3 := by
    change metricTracePair0SAt g (metricTensor0S g x) = 3
    simpa only [hdim, Nat.cast_ofNat] using metricTracePair0SAt_metric g x
  rw [hRic, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, hmetric]
  ring

private theorem ancient_einstein3_scalar_hasDerivAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3) {t : ℝ} (ht : t < 0)
    (hconstant : ∃ R : ℝ, ∀ x : M, S.scalar t x = R)
    (hEin : ∀ x : M, ∀ v w : TangentSpace I x,
      S.ricciAt t x (vec2 v w) = (S.scalar t x / 3) * (S.metric t).inner x v w)
    (x : M) :
    HasDerivAt (fun s => S.scalar s x) ((2 / 3) * S.scalar t x ^ 2) t := by
  have he := (smoothOfSolution S hS).scalarEvolution (DifferentialGeometry.Geometry.Metric.Family.flowG S)
    (fun _ => rfl) (fun _ => rfl) ⟨t, ht⟩ x
  obtain ⟨R, hR⟩ := hconstant
  have hf : S.scalar t = fun _ => R := funext hR
  have hricci : S.ricci t x = metricRicciAt (S.metric t) x := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply S t x
  have hreaction : 2 * normSq0S (S.metric t) x 2 (S.ricci t x) =
      (2 / 3) * S.scalar t x ^ 2 := by
    rw [hricci]
    exact einstein3_ricci_reaction (S.metric t) hdim x (hEin x)
  rw [hreaction] at he
  simp only [hf, Family.laplacianAt, laplacian_const, zero_add] at he
  simpa only [hR x] using he.hasDerivAt (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds ht)

private theorem ancient_einstein3_scalar_profile
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3)
    (hpositive : ∀ t ≤ 0, ∀ x : M, 0 < S.scalar t x)
    (hconstant : ∀ t ≤ 0, ∃ R : ℝ, ∀ x : M, S.scalar t x = R)
    (hEin : ∀ t ≤ 0, ∀ x : M, ∀ v w : TangentSpace I x,
      S.ricciAt t x (vec2 v w) = (S.scalar t x / 3) * (S.metric t).inner x v w)
    (x₀ : M) :
    let T := 3 / (2 * S.scalar 0 x₀)
    0 < T ∧ ∀ t ≤ 0, ∀ x : M, S.scalar t x = 3 / (2 * (T - t)) := by
  have hcont : ContinuousOn (fun t => S.scalar t x₀) (Iic 0) :=
    continuousOn_timeSlice hS.scalarCont x₀
  obtain ⟨hT, hprofile⟩ := DifferentialGeometry.Analysis.ODE.ancient_positive_quadratic_ode_profile hcont
    (fun t ht => hpositive t ht x₀)
    (fun t ht => ancient_einstein3_scalar_hasDerivAt S hS hdim ht
      (hconstant t ht.le) (hEin t ht.le) x₀)
  refine ⟨hT, fun t ht x => ?_⟩
  obtain ⟨R, hR⟩ := hconstant t ht
  exact ((hR x).trans (hR x₀).symm).trans (hprofile t ht)

theorem ancient_einstein3_roundScaling
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3)
    (hpositive : ∀ t ≤ 0, ∀ x : M, 0 < S.scalar t x)
    (hconstant : ∀ t ≤ 0, ∃ R : ℝ, ∀ x : M, S.scalar t x = R)
    (hEin : ∀ t ≤ 0, ∀ x : M, ∀ v w : TangentSpace I x,
      S.ricciAt t x (vec2 v w) = (S.scalar t x / 3) * (S.metric t).inner x v w)
    (x₀ : M) :
    let T := 3 / (2 * S.scalar 0 x₀)
    ∃ hT : 0 < T,
      (∀ t ≤ 0, ∀ x : M, S.scalar t x = 3 / (2 * (T - t))) ∧
      ∀ (t : ℝ) (ht : t ≤ 0), S.metric t =
        scaleMetric ((T - t) / T) (div_pos (by linarith) hT) (S.metric 0) := by
  obtain ⟨hT, hscalar⟩ := ancient_einstein3_scalar_profile S hS hdim
    hpositive hconstant hEin x₀
  refine ⟨hT, hscalar, fun t ht => ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  refine DifferentialGeometry.Analysis.ODE.eq_linear_scale_of_deriv_eq_neg_div hT (hS.smoothMetric.coeff_cont x v w) ?_ ht
  intro s hs
  have hd := metricDerivAt S hS ⟨s, hs⟩ x v w
  change HasDerivAt (fun r => (S.metric r).inner x v w)
    ((-2 : ℝ) * S.ricciAt s x (vec2 v w)) s at hd
  rw [hEin s hs.le x v w, hscalar s hs.le x] at hd
  exact hd.congr_deriv (by simp only [div_mul_eq_div_div]; ring)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance roundFlowTopology : TopologicalSpace F.M := F.topology
local instance roundFlowCharted : ChartedSpace H F.M := F.charted
local instance roundFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance roundFlowC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundFlowT2 : T2Space F.M := F.t2
local instance roundFlowSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance roundFlowLimitTopology : TopologicalSpace L.M := L.topology
local instance roundFlowLimitCharted : ChartedSpace H L.M := L.charted
local instance roundFlowLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance roundFlowLimitC1 : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundFlowLimitT2 : T2Space L.M := L.t2
local instance roundFlowLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

private theorem ancient_roundScaling_of_round_backward_convergence
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (hcompactF : CompactSpace F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) {phi : ℕ → ℕ} (hphi : StrictMono phi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x : L.M, metricScalarAt L.metric x = R)
    (hEin : ∀ x : L.M, ∀ v : TangentSpace I x,
      ricciTensor L.metric x v v = (R / 3) * L.metric.inner x v v) :
    let T := 3 / (2 * F.S.scalar 0 F.basepoint)
    ∃ hT : 0 < T,
      (∀ t ≤ 0, ∀ x : F.M, F.S.scalar t x = 3 / (2 * (T - t))) ∧
      (∀ (t : ℝ) (ht : t ≤ 0), F.S.metric t =
        scaleMetric ((T - t) / T) (div_pos (by linarith) hT) (F.S.metric 0)) ∧
      ∀ t ≤ 0, ∀ x : F.M, ∀ X Y : TangentSpace I x,
        metricRm04StandardAt (F.S.metric t) x X Y Y X =
          (1 / (4 * (T - t))) * ((F.S.metric t).inner x X X *
            (F.S.metric t).inner x Y Y -
            (F.S.metric t).inner x X Y * (F.S.metric t).inner x X Y) := by
  let _ : CompactSpace F.M := hcompactF
  let _ : ConnectedSpace F.M := hconn
  obtain ⟨rho, c, hrhoPos, hrho, hc, hcUpper, hpinch⟩ :=
    exists_backward_ricci_pinching_of_round_limit F hdim hconn tau htau hescape q hphi Phi C
      hcanonical hcompact hR hscalar hEin
  have ha : Tendsto (fun i => -rho i) atTop atBot := tendsto_neg_atTop_atBot.comp hrho
  have hinitial := fun i x v => (hpinch i x).2 v
  have hconstant := ancient_scalar_constant_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hinitial
  have hEinstein := ancient_ricci_einstein_of_backward_pinching F.S F.isSolution hdim
    ha hc hcUpper hinitial
  have hpositive (b : ℝ) (hb : b ≤ 0) (x : F.M) : 0 < F.S.scalar b x := by
    obtain ⟨i, hi⟩ := (hrho.eventually (eventually_ge_atTop (-b))).exists
    have hab : -rho i ≤ b := by linarith
    exact (hpinch i x).1.trans_le (ancient_scalar_monotone_of_spatially_constant F
      hconstant x (neg_nonpos.mpr (hrhoPos i).le) hb hab)
  obtain ⟨hT, hprofile, hmetric⟩ := ancient_einstein3_roundScaling F.S F.isSolution hdim
    hpositive hconstant hEinstein F.basepoint
  refine ⟨hT, hprofile, hmetric, fun t ht x X Y => ?_⟩
  let g := F.S.metric t
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (F.S.ricciAt t x) hdim (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm F.S t x)
  have htrace := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt F.S (t := t) (x := x) (basis := basis) horth
  have hneg (i j : Fin 3) : ricciCompAt basis (-(F.S.ricciAt t x)) i j =
      ((-F.S.scalar t x) / 3) * delta3 i j := by
    rw [ricciCompAt_apply]
    change -(F.S.ricciAt t x (vec2 (basis i) (basis j))) = _
    rw [hEinstein t ht x (basis i) (basis j)]
    change -((F.S.scalar t x / 3) * g.inner x (basis i) (basis j)) = _
    rw [horth i j]
    ring
  have hRm := riemannTensor_apply_eq_neg_scalar_div_six_of_einstein htrace hneg X Y
  rw [hprofile t ht x] at hRm
  calc
    _ = -(-(3 / (2 * (3 / (2 * F.S.scalar 0 F.basepoint) - t))) / 6) *
        ((F.S.metric t).inner x X X * (F.S.metric t).inner x Y Y -
          (F.S.metric t).inner x X Y * (F.S.metric t).inner x X Y) := hRm
    _ = _ := by simp only [div_mul_eq_div_div]; ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance roundSpaceFormTopology : TopologicalSpace F.M := F.topology
local instance roundSpaceFormCharted : ChartedSpace H F.M := F.charted
local instance roundSpaceFormSmooth : IsManifold I ∞ F.M := F.smooth
local instance roundSpaceFormC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundSpaceFormT2 : T2Space F.M := F.t2
local instance roundSpaceFormSigma : SigmaCompactSpace F.M := F.sigmaCompact


variable {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance roundSpaceFormLimitTopology : TopologicalSpace L.M := L.topology
local instance roundSpaceFormLimitCharted : ChartedSpace H L.M := L.charted
local instance roundSpaceFormLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance roundSpaceFormLimitC1 : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
local instance roundSpaceFormLimitT2 : T2Space L.M := L.t2
local instance roundSpaceFormLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

theorem ancient_sphericalSpaceFormFlow_of_round_backward_convergence
    (hdim : Module.finrank ℝ E = 3) (hconn : ConnectedSpace F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) {phi : ℕ → ℕ} (hphi : StrictMono phi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcompact : CompactSpace L.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x : L.M, metricScalarAt L.metric x = R)
    (hEin : ∀ x : L.M, ∀ v : TangentSpace I x,
      ricciTensor L.metric x v v = (R / 3) * L.metric.inner x v v) :
    let T := 3 / (2 * F.S.scalar 0 F.basepoint)
    ∃ hT : 0 < T, ∃ D : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3,
      ∃ e : F.M ≃ₘ⟮I, 𝓡 3⟯ D.Q,
        ∀ (t : ℝ) (ht : t ≤ 0), F.S.metric t =
          scaleMetric (4 * (T - t)) (mul_pos (by norm_num) (by linarith))
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross D.gQuot e) := by
  have hconnected : ∀ k : ℕ,
      @ConnectedSpace ((backwardSliceSequence F tau htau q).obj (phi k)).M
        ((backwardSliceSequence F tau htau q).obj (phi k)).topology := fun _ => hconn
  obtain ⟨k0, hk0⟩ := compactLimit_eventually_globalizes Phi hcompact hconnected
  obtain ⟨_hsource, _htarget, _e, _hmap, _hinv, _hpoint, hcompactF⟩ := hk0 k0 le_rfl
  obtain ⟨hT, _hprofile, hmetric, hsection⟩ :=
    ancient_roundScaling_of_round_backward_convergence F hdim hconn hcompactF
      tau htau hescape q hphi Phi C hcanonical hcompact hR hscalar hEin
  let T := 3 / (2 * F.S.scalar 0 F.basepoint)
  let c := 1 / (4 * T)
  have hc : 0 < c := one_div_pos.mpr (mul_pos (by norm_num) hT)
  have hsec : ∀ x : F.M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (F.S.metric 0) x X Y Y X = c *
        ((F.S.metric 0).inner x X X * (F.S.metric 0).inner x Y Y -
          (F.S.metric 0).inner x X Y * (F.S.metric 0).inner x X Y) := by
    simpa only [sub_zero] using hsection 0 le_rfl
  obtain ⟨D, e, hQ⟩ := Metric.exists_roundSphereQuotient_metric hcompactF hconn
    (inferInstance : I.Boundaryless) hdim (F.S.metric 0) c hc hsec
  refine ⟨hT, D, e, fun t ht => ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [hmetric t ht, scaleMetric_inner, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rw [hQ x v w]
  change ((T - t) / T) * (F.S.metric 0).inner x v w =
    (4 * (T - t)) * (c * (F.S.metric 0).inner x v w)
  dsimp only [c]
  simp only [div_mul_eq_div_div]
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end
