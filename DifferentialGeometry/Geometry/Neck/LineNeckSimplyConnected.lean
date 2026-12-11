module

public import DifferentialGeometry.Geometry.Neck.ProductCapExclusion
public import DifferentialGeometry.Geometry.Comparison.Splitting.IntrinsicLine
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal ContinuousMap

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open TopologicalSpace (Opens)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [ConnectedSpace N] [SigmaCompactSpace N]

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
private def _root_.DifferentialGeometry.Geometry.Neck.diffeomorphOfOpensEq {U₁ U₂ : Opens M} (h : U₁ = U₂) : U₁ ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ U₂ :=
  h ▸ Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U₁ ∞

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Neck.diffeomorphOfOpensEq_val {U₁ U₂ : Opens M} (h : U₁ = U₂) (x : U₁) :
    ((diffeomorphOfOpensEq h x : U₂) : M) = x := by
  subst h
  rfl

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Neck.mfderiv_diffeomorphOfOpensEq {U₁ U₂ : Opens M} (h : U₁ = U₂) (x : U₁)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (diffeomorphOfOpensEq h) x v = v := by
  subst h
  change mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U₁ ∞) x v = v
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_diffeomorph_sphere_of_product_structure
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (heps : eps ≤ 1 / 1000) (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (Phi : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hemetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi = h.prod (euclideanMetric (E := ℝ))) :
    Nonempty (N ≃ₘ⟮J, SphereModel⟯ Sphere 2) := by
  let O : Opens (N × ℝ) := ⟨Set.univ, isOpen_univ⟩
  let VO : Opens M := ⟨Set.univ, isOpen_univ⟩
  have hOsrc : (O : Set (N × ℝ)) ⊆ Phi.toPartialDiffeomorph.source := Set.subset_univ _
  let d₁ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi.toPartialDiffeomorph hOsrc
  have himgO : (⟨(Phi.toPartialDiffeomorph : N × ℝ → M) '' (O : Set (N × ℝ)),
      image_opens_isOpen Phi.toPartialDiffeomorph hOsrc⟩ : Opens M) = VO := by
    apply Opens.ext
    change (Phi : N × ℝ → M) '' univ = univ
    rw [image_univ]
    exact Phi.surjective.range_eq
  let ι : O ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ VO := d₁.trans (diffeomorphOfOpensEq himgO)
  have hιval : ∀ o : O, ((ι o : VO) : M) = Phi o.val := by
    intro o
    change ((diffeomorphOfOpensEq himgO (d₁ o) : VO) : M) = Phi o.val
    rw [diffeomorphOfOpensEq_val]
    rfl
  have hιmfd : ∀ (o : O) (v : TangentSpace (J.prod 𝓘(ℝ)) o),
      mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ι o v = mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi o.val v := by
    intro o v
    have hcomp : mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ι o v =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (diffeomorphOfOpensEq himgO) (d₁ o)
          (mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel d₁ o v) := by
      have h1 := mfderiv_comp o ((diffeomorphOfOpensEq himgO).mdifferentiable (by decide) (d₁ o))
        (d₁.mdifferentiable (by decide) o)
      rw [show ((diffeomorphOfOpensEq himgO) ∘ d₁ : O → VO) = ι from
        (Diffeomorph.coe_trans d₁ (diffeomorphOfOpensEq himgO)).symm] at h1
      exact DFunLike.congr_fun h1 v
    rw [hcomp, mfderiv_diffeomorphOfOpensEq, DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rfl
  have hpull : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen VO) ι =
      (h.prod (euclideanMetric (E := ℝ))).restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro o v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (g.restrictOpen VO) ι,
      SmoothRiemannianMetric.restrictOpen_inner (h.prod (euclideanMetric (E := ℝ))) O,
      ← hemetric]
    refine Eq.trans ?_ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g Phi o.val v w).symm
    rw [SmoothRiemannianMetric.restrictOpen_inner, hιmfd, hιmfd]
    exact congrArg (fun q => g.inner q (mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi o.val v)
      (mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi o.val w)) (hιval o)
  have heps0 : 0 < eps := nk.eps_pos
  have hs : (0 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr heps0), inv_pos.mpr heps0⟩
  obtain ⟨ψ, -, -, -⟩ := DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_diffeomorph_graph_in_product_chart nk heps hs h hdim O VO ι
    (fun _ => Set.mem_univ _) (η := 0) (by norm_num) (by simpa using nk.Q_pos)
    (fun y _ m _ => by simp only [hpull, metricDerivNorm_self, le_refl])
  exact ⟨ψ⟩

section LineNotCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I ∞ X] [T2Space X]
  [ConnectedSpace X]

theorem _root_.DifferentialGeometry.Geometry.Neck.not_compactSpace_of_line (g : SmoothRiemannianMetric I X) {gamma : ℝ → X}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) :
    ¬ CompactSpace X := by
  intro hc
  obtain ⟨w₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g (gamma 0)).continuousOn
  have hfin : riemannianEDistOf g (gamma 0) w₀ ≠ ⊤ := riemannianEDistOf_ne_top g _ _
  set D := (riemannianEDistOf g (gamma 0) w₀).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have h1 : riemannianEDistOf g (gamma 0) (gamma (D + 1)) ≤ riemannianEDistOf g (gamma 0) w₀ :=
    hmax (mem_univ (gamma (D + 1)))
  have h2 : riemannianEDistOf g (gamma 0) (gamma (D + 1)) = ENNReal.ofReal (D + 1) := by
    rw [hline, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have h3 : riemannianEDistOf g (gamma 0) w₀ = ENNReal.ofReal D := by
    rw [hD, ENNReal.ofReal_toReal hfin]
  have h4 : ENNReal.ofReal (D + 1) ≤ ENNReal.ofReal D := by
    rw [← h2, ← h3]
    exact h1
  have h5 : D + 1 ≤ D := (ENNReal.ofReal_le_ofReal_iff hD0).mp h4
  linarith

end LineNotCompact

section LineSimplyConnected


theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line [ConnectedSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ (x : M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x), 0 ≤ ricciTensor g x v v)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000) :
    SimplyConnectedSpace M := by
  obtain ⟨V, hV, N, topN, chartsN, smoothN, t2N, sigmaN, connN, h, -, Phi, hinner, -⟩ :=
    DifferentialGeometry.Geometry.Comparison.Splitting.cheeger_gromoll_splitting g hg hRic hline
  let _ : TopologicalSpace N := topN
  let _ : ChartedSpace V N := chartsN
  let _ : IsManifold 𝓘(ℝ, V) ∞ N := smoothN
  let _ : T2Space N := t2N
  let _ : SigmaCompactSpace N := sigmaN
  let _ : ConnectedSpace N := connN
  have hdimV : Module.finrank ℝ V = 2 := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    omega
  have hemetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi = h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g Phi, SmoothRiemannianMetric.prod_inner]
    refine (hinner x.1 v.1 w.1 x.2 v.2 w.2).trans ?_
    change h.inner x.1 v.1 w.1 + v.2 * w.2 = h.inner x.1 v.1 w.1 + inner ℝ v.2 w.2
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  obtain ⟨ψ⟩ := nk.exists_diffeomorph_sphere_of_product_structure heps h hdimV Phi hemetric
  have hS2 : SimplyConnectedSpace (Sphere 2) := Topology.sphereTwoSimplyConnectedSpace
  have hN : SimplyConnectedSpace N := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hNR : SimplyConnectedSpace (N × ℝ) := by
    let e : N × ℝ ≃ₕ N :=
      ((ContinuousMap.HomotopyEquiv.refl N).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique N Unit).toHomotopyEquiv
    exact e.simplyConnectedSpace
  exact Phi.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line_of_scaleMetric [ConnectedSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ (x : M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x), 0 ≤ ricciTensor g x v v)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    {c : ℝ} (hc : 0 < c) {eps : ℝ} {p : M}
    (nk : SpatialNeck (DifferentialGeometry.scaleMetric c hc g) eps p)
    (heps : eps ≤ 1 / 1000) : SimplyConnectedSpace M := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line (DifferentialGeometry.scaleMetric c hc g) ?_ ?_
    (gamma := fun t => gamma (t / Real.sqrt c)) ?_ nk heps
  · exact RiemannianMetricComplete.of_lower hg hc fun x v =>
      le_of_eq (scaleMetric_inner _ _ _ _ _ _).symm
  · intro x v
    rw [ricciTensor_scaleMetric]
    exact hRic x v
  · intro s t
    rw [edistOf_scale, hline, ← ENNReal.ofReal_mul hsc.le, ← sub_div, abs_div,
      abs_of_pos hsc, mul_div_cancel₀ _ hsc.ne']

end LineSimplyConnected

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
