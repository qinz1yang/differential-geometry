module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Curvature.EinsteinRigidity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open CanonicalNeighborhood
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
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (hab : a ≤ b) (hb : b < 0) (hc : c < 1 / 3)
    (hinit : ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar a x * (S.family.metric a).inner x v v ≤
        S.ricciAt a x (vec2 v v)) :
    ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar b x * (S.family.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
  let St := S.timeShift a
  have hSt : IsSolutionOn St := isSolutionOn_timeShift hS a
  have hcarrier : Icc 0 (b - a) ⊆ (ancientTimeInterval.timeShift a).carrier := by
    intro s hs
    change s + a ≤ 0
    linarith [hs.2]
  have hregular : Ioc 0 (b - a) ⊆ (ancientTimeInterval.timeShift a).regular := by
    intro s hs
    change s + a < 0
    linarith [hs.2]
  have hstart : TwoTensorFamilyNonnegativeAtTime
      (pinchTensor (fun t => St.base.metric t)
        (twoTensorSecToFamily St.ricci) St.scalar c) 0 := by
    intro x v
    change 0 ≤ S.ricciAt (0 + a) x (vec2 v v) -
      c * S.scalar (0 + a) x * (S.family.metric (0 + a)).inner x v v
    simpa only [zero_add] using sub_nonneg.mpr (hinit x v)
  have hp := pinch_solution_closed (smoothOfSolution St hSt) (sub_nonneg.mpr hab) hc
    (fun _x => hdim) hcarrier hregular hstart
  intro x v
  have h := hp (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩ x v
  change 0 ≤ S.ricciAt ((b - a) + a) x (vec2 v v) -
    c * S.scalar ((b - a) + a) x * (S.family.metric ((b - a) + a)).inner x v v at h
  simpa only [sub_add_cancel] using sub_nonneg.mp h

omit [I.Boundaryless] [CompactSpace M] [SigmaCompactSpace M] in
private theorem ancient_ricci_pinch_gap_continuous
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (c : ℝ) (x : M) (v : TangentSpace I x) :
    ContinuousOn (fun s => S.ricciAt s x (vec2 v v) -
      c * S.scalar s x * (S.family.metric s).inner x v v) (Iic 0) := by
  have h := tensor0SFamilyContinuousOnSet.continuousOn_eval_vec2
    (pinchSecFamilyContinuousOnSet S hS c) x v v
  change ContinuousOn
    (fun s => twoTensorSecToFamily (pinchSec S c) s x v v) ancientTimeInterval.carrier at h
  rw [pinchSec_eq S c] at h
  exact h

theorem ancient_ricci_pinching_preserved
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (hc : c < 1 / 3)
    (hinit : ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar a x * (S.family.metric a).inner x v v ≤
        S.ricciAt a x (vec2 v v)) :
    ∀ x : M, ∀ v : TangentSpace I x,
      c * S.scalar b x * (S.family.metric b).inner x v v ≤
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

theorem ancient_ricci_lower_bound_of_backward_pinching
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3)))
    (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.family.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∀ x : M, ∀ v : TangentSpace I x,
      (S.scalar b x / 3) * (S.family.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
  intro b hb x v
  have hle : ∀ᶠ i in atTop,
      c i * S.scalar b x * (S.family.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v) := by
    filter_upwards [ha.eventually (eventually_le_atBot b)] with i hi
    exact ancient_ricci_pinching_preserved S hS hdim hi hb (hcUpper i) (hinit i) x v
  have h := le_of_tendsto
    ((hc.mul_const (S.scalar b x)).mul_const ((S.family.metric b).inner x v v)) hle
  have hcoef : (1 / 3 : ℝ) * S.scalar b x = S.scalar b x / 3 := by ring
  rwa [hcoef] at h

omit [I.Boundaryless] [CompactSpace M] [SigmaCompactSpace M] in
private theorem ricci_einstein_of_sharp_lower_bound
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3) (b : ℝ) (x : M)
    (hlower : ∀ v : TangentSpace I x,
      (S.scalar b x / 3) * (S.family.metric b).inner x v v ≤
        S.ricciAt b x (vec2 v v)) :
    ∀ v w : TangentSpace I x, S.ricciAt b x (vec2 v w) =
      (S.scalar b x / 3) * (S.family.metric b).inner x v w := by
  classical
  let g : SmoothRiemannianMetric I M := S.family.metric b
  let Ric : Tensor02At (I := I) (M := M) x := S.ricciAt b x
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x := ricciEndAt g Ric
  let D := (Tensor0SBundle.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hg : ∀ a b : TangentSpace I x, g.inner x a b = Inner.inner ℝ a b := by
    intro a b
    rw [← Tensor0SBundle.TangentMetricData.inner_eq
      (Tensor0SBundle.tangentMetricData (I := I) g x) a b]
    change D.inner a b = Inner.inner ℝ a b
    exact (Tensor0SBundle.MetricFiberData.toCore_inner D a b).symm
  have hfr : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  have htr : LinearMap.trace ℝ (TangentSpace I x) T = S.scalar b x := by
    change LinearMap.trace ℝ (TangentSpace I x) (ricciEndAt g Ric) = S.scalar b x
    rw [← metricTrace_eq_ricciEnd g Ric]
    exact (SolutionOn.scalar_eq_metricTrace S b x).symm
  have hself : IsSelfAdjoint T := by
    rw [← LinearMap.isSymmetric_iff_isSelfAdjoint]
    intro u v
    rw [← hg (T u) v, ← hg u (T v)]
    change g.inner x (ricciEndAt g Ric u) v = g.inner x u (ricciEndAt g Ric v)
    rw [ricciEnd_inner, g.symm x u (ricciEndAt g Ric v), ricciEnd_inner]
    exact ricci_is_symmetric S b x u v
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
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.family.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∀ x : M, ∀ v w : TangentSpace I x,
      S.ricciAt b x (vec2 v w) =
        (S.scalar b x / 3) * (S.family.metric b).inner x v w := by
  intro b hb x
  exact ricci_einstein_of_sharp_lower_bound S hdim b x
    (ancient_ricci_lower_bound_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb x)

theorem ancient_scalar_constant_of_backward_pinching [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.family.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∃ R : ℝ, ∀ x : M, S.scalar b x = R := by
  intro b hb
  have hEin := ancient_ricci_einstein_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  let g := S.family.metric b
  have hEinStatic : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRicciAt g x (vec2 v w) = (metricScalarAt g x / 3) * g.inner x v w := hEin
  apply metricScalar_const_of_dScalar_zero g
  intro x X
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (S.ricciAt b x) hdim (ricci_is_symmetric S b x)
  exact dScalar_zero_ein3_at g basis delta3 (orthonormal_invBasis3 g basis horth) hEinStatic X

theorem ancient_constant_sectional_of_backward_pinching [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    {a c : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 (1 / 3))) (hcUpper : ∀ i, c i < 1 / 3)
    (hinit : ∀ i, ∀ x : M, ∀ v : TangentSpace I x,
      c i * S.scalar (a i) x * (S.family.metric (a i)).inner x v v ≤
        S.ricciAt (a i) x (vec2 v v)) :
    ∀ b : ℝ, b ≤ 0 → ∃ K : ℝ, ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (S.family.metric b) x X Y Y X =
        K * ((S.family.metric b).inner x X X * (S.family.metric b).inner x Y Y -
          (S.family.metric b).inner x X Y * (S.family.metric b).inner x X Y) := by
  intro b hb
  obtain ⟨R, hR⟩ := ancient_scalar_constant_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  have hEin := ancient_ricci_einstein_of_backward_pinching S hS hdim ha hc hcUpper hinit b hb
  refine ⟨R / 6, fun x X Y => ?_⟩
  let g := S.family.metric b
  obtain ⟨basis, _l1, _l2, _l3, horth, _hdiag⟩ :=
    ricciEigen3 g (S.ricciAt b x) hdim (ricci_is_symmetric S b x)
  have htrace := riemann_from_ricci_trace S (t := b) (x := x) (basis := basis) horth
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
