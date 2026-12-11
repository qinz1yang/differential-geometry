module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannDifferentiability
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Exponential.BranchEnergyBounds
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional

public section
section

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem branch_source_tube
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g}
    {p : M} (B : Exponential.DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p) :
    ∃ A ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ A, ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) < r → (⟨y, v⟩ : TangentBundle I M) ∈ B.hom.source := by
  let e := trivializationAt E (TangentSpace I) p
  let O : Set (M × E) := e '' (e.source ∩ B.hom.source)
  have hpbase : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hO : IsOpen O := e.toOpenPartialHomeomorph.isOpen_image_source_inter B.hom.open_source
  have hpO : (p, (0 : E)) ∈ O := by
    refine ⟨⟨p, 0⟩, ⟨?_, B.zero_mem⟩, e.zeroSection ℝ hpbase⟩
    rwa [e.mem_source]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hpO)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt E (fun x : M => TangentSpace I x) p
  change ∀ᶠ y in 𝓝 p, ‖e.continuousLinearMapAt ℝ y‖ < C at hbound
  let A := (U ∩ {y | ‖e.continuousLinearMapAt ℝ y‖ < C}) ∩ e.baseSet
  have hA : A ∈ 𝓝 p := inter_mem (inter_mem hU hbound) (e.open_baseSet.mem_nhds hpbase)
  refine ⟨A, hA, r / C, div_pos hr hC, ?_⟩
  intro y hy v hv
  have hnorm : ‖v‖ = Real.sqrt (g.inner y v v) := by
    have h := hEnorm y v
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).1 h
  let w := e.continuousLinearMapAt ℝ y v
  have hw : ‖w‖ < r := by
    calc
      ‖w‖ ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hy.1.2.le (norm_nonneg v)
      _ < C * (r / C) := mul_lt_mul_of_pos_left (by rwa [hnorm]) hC
      _ = r := mul_div_cancel₀ r hC.ne'
  have hwV : w ∈ V := hrV (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  obtain ⟨z, hz, hez⟩ := hUV (Set.mk_mem_prod hy.1.1 hwV)
  have hvsource : (⟨y, v⟩ : TangentBundle I M) ∈ e.source := by
    rw [e.mem_source]
    exact hy.2
  have hev : e (⟨y, v⟩ : TangentBundle I M) = (y, w) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hy.2 v]
    exact congrArg (fun a : E => (y, a)) (congrFun (e.coe_continuousLinearEquivAt_eq hy.2) v)
  have hzv := e.toOpenPartialHomeomorph.injOn hz.1 hvsource (hez.trans hev.symm)
  exact hzv ▸ hz.2

private theorem diagonalInverseBranch_eventually_branchEnergy_eq_half_dist_sq
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g}
    {p : M} (B : Exponential.DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p) :
    ∀ᶠ yz : M × M in 𝓝 (p, p), (yz ∈ B.dom) ∧
      Exponential.Inverse.branchEnergy g (B.fixed yz.1) yz.2 = (1 / 2 : ℝ) * (riemannianEDist I yz.1 yz.2).toReal ^ 2 := by
  obtain ⟨A, hA, r, hr, hsource⟩ := branch_source_tube B
  have hdist : {yz : M × M | edist yz.1 yz.2 < ENNReal.ofReal r} ∈ 𝓝 (p, p) :=
    (isOpen_lt (continuous_fst.edist continuous_snd) continuous_const).mem_nhds
      (by simpa using ENNReal.ofReal_pos.mpr hr)
  filter_upwards [continuous_fst.continuousAt hA, hdist] with yz hyA hyd
  have hyd' : riemannianEDist I yz.1 yz.2 < ENNReal.ofReal r := by
    rwa [← IsRiemannianManifold.out (I := I)]
  have hfin : riemannianEDist I yz.1 yz.2 ≠ ⊤ := ne_top_of_lt hyd'
  have hydreal : (riemannianEDist I yz.1 yz.2).toReal < r := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hyd'
  obtain ⟨v, hvexp, hvlen⟩ := Exponential.minExp_of_ne_top (I := I) g hEnorm yz.1 yz.2 hfin
  have hvdist : Real.sqrt (g.inner yz.1 v v) = (riemannianEDist I yz.1 yz.2).toReal := by
    exact hvlen
  have hvsource : (⟨yz.1, v⟩ : TangentBundle I M) ∈ B.hom.source :=
    hsource yz.1 hyA v (hvdist.trans_lt hydreal)
  have hvfixed : tangentSpaceModelContinuousLinearEquiv (I := I) yz.1 v ∈
      (B.fixed yz.1).hom.source := by
    change (⟨yz.1, v⟩ : TangentBundle I M) ∈ B.hom.source
    exact hvsource
  have henergy : Exponential.Inverse.branchEnergy g (B.fixed yz.1) yz.2 =
      (1 / 2 : ℝ) * g.inner yz.1 v v := by
    rw [← hvexp]
    exact Exponential.Inverse.branchEnergy_exp (B.fixed yz.1) hvfixed
  have htarget : yz ∈ B.dom := by
    have hh := B.hom.map_source hvsource
    have heq : B.hom (⟨yz.1, v⟩ : TangentBundle I M) = yz := by
      exact (B.hom_eq hvsource).trans (by simp only [Exponential.Variation.Smoothness.diagExp, hvexp, Prod.mk.eta])
    exact heq ▸ hh
  have hsq : (riemannianEDist I yz.1 yz.2).toReal ^ 2 = g.inner yz.1 v v := by
    rw [← hvdist]
    exact Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g yz.1 v)
  exact ⟨htarget, henergy.trans (congrArg (fun a : ℝ => (1 / 2 : ℝ) * a) hsq.symm)⟩

private theorem exists_open_contMDiff_riemannianEDist_sq_of_complete_on_nhds
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (x : M) :
    ∃ U : Set (M × M), IsOpen U ∧ (x, x) ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDist I yz.1 yz.2).toReal ^ 2) U := by
  let B := Exponential.DiagonalExponential.standardDiagonalInverseBranch (I := I) g hEnorm x
  have hnear := diagonalInverseBranch_eventually_branchEnergy_eq_half_dist_sq B
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnear
  have hUB : U ⊆ B.dom := fun yz hyz => (hUsub hyz).1
  have he : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun yz : M × M => 2 * Exponential.Inverse.branchEnergy g (B.fixed yz.1) yz.2) U :=
    contMDiffOn_const.mul (B.contMDiffOn_branchEnergy_fixed.mono hUB)
  refine ⟨U, hU, hxU, he.congr ?_⟩
  intro yz hyz
  rw [(hUsub hyz).2]
  ring

end DifferentialGeometry.Geometry.Comparison.Distance

namespace DifferentialGeometry.Geometry.Comparison.Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_riemannianMetricComplete_local_distance_eq
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (g' : SmoothRiemannianMetric I M) (U : Set M),
      RiemannianMetricComplete g' ∧ IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U, g'.inner x = g.inner x) ∧
      ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g' x y = riemannianEDistOf g x y ∧
        riemannianEDistOf g x y ≠ ⊤ := by
  obtain ⟨g', W, hcomplete, hW, hpW, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g (isCompact_singleton (x := p))
  have hpW' : p ∈ W := hpW (mem_singleton p)
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  have hlocal : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, g'.inner x = g.inner x ∧
        riemannianEDistOf g' x y = riemannianEDistOf g x y ∧
        riemannianEDistOf g x y ≠ ⊤ := by
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    obtain ⟨ε, hε, hεW⟩ := EMetric.mem_nhds_iff.mp (hW.mem_nhds hpW')
    obtain ⟨R, hR, hR0, hRε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hRpos : 0 < R := ENNReal.ofReal_pos.mp hR0
    refine ⟨Metric.eball p (ENNReal.ofReal (R / 4)), Metric.isOpen_eball,
      Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (by positivity)), ?_⟩
    intro x hx y hy
    have hxp : edist x p < ENNReal.ofReal (R / 4) := hx
    have hyp : edist y p < ENNReal.ofReal (R / 4) := hy
    have hxy : edist x y < ENNReal.ofReal (R / 2) := by
      calc
        edist x y ≤ edist x p + edist p y := edist_triangle _ _ _
        _ < ENNReal.ofReal (R / 4) + ENNReal.ofReal (R / 4) :=
          ENNReal.add_lt_add hxp (by simpa only [edist_comm p y] using hyp)
        _ = ENNReal.ofReal (R / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hball : {z : M | riemannianEDistOf g x z ≤ ENNReal.ofReal (R / 2)} ⊆ W := by
      intro z hz
      apply hεW
      change edist z p < ε
      have hxz : edist x z ≤ ENNReal.ofReal (R / 2) := hz
      calc
        edist z p ≤ edist z x + edist x p := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 4) :=
          add_le_add (by simpa only [edist_comm z x] using hxz) hxp.le
        _ ≤ ENNReal.ofReal R := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        _ < ε := hRε
    have hxW : x ∈ W := hball (by
      change riemannianEDistOf g x x ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    exact ⟨heq x hxW, riemannianEDistOf_eq_of_eqOn_ball g g' hball heq hle hxy,
      ne_top_of_lt hxy⟩
  obtain ⟨V, hV, hpV, hdV⟩ := hlocal
  exact ⟨g', V, hcomplete, hV, hpV, fun x hx => (hdV x hx x hx).1,
    fun x hx y hy => (hdV x hx y hy).2⟩
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_open_contMDiff_riemannianEDistOf_sq
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDistOf g yz.1 yz.2).toReal ^ 2) (U ×ˢ U) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    exact ⟨univ, isOpen_univ, mem_univ p, contMDiff_of_discreteTopology.contMDiffOn⟩
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    obtain ⟨g', V, hcomplete, hV, hpV, _heq, hdV⟩ :=
      exists_riemannianMetricComplete_local_distance_eq g p
    let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : CompleteSpace M := hcomplete.complete
    have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g' :=
      fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
    obtain ⟨Z, hZ, hpZ, hdZ⟩ := exists_open_contMDiff_riemannianEDist_sq_of_complete_on_nhds g' hEnorm p
    obtain ⟨A, B, hA, hpA, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.mp (hZ.mem_nhds hpZ)
    let U : Set M := (A ∩ B) ∩ V
    have hUZ : U ×ˢ U ⊆ Z := fun yz hyz => hAB ⟨hyz.1.1.1, hyz.2.1.2⟩
    refine ⟨U, (hA.inter hB).inter hV, ⟨⟨hpA, hpB⟩, hpV⟩, (hdZ.mono hUZ).congr ?_⟩
    intro yz hyz
    rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdV yz.1 hyz.1.2 yz.2 hyz.2.2).1]

section CompleteSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] [IsRiemannianManifold I M] [CompleteSpace M] in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem exists_open_contMDiff_riemannianEDist_sq_of_complete
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (x : M) :
    ∃ U : Set (M × M), IsOpen U ∧ (x, x) ∈ U ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun yz : M × M => (riemannianEDist I yz.1 yz.2).toReal ^ 2) U := by
  obtain ⟨U, hU, hx, hcont⟩ := exists_open_contMDiff_riemannianEDistOf_sq (I := I) g x
  refine ⟨U ×ˢ U, hU.prod hU, ⟨hx, hx⟩, ?_⟩
  simpa only [← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] using hcont

end CompleteSpecialization

end DifferentialGeometry.Geometry.Comparison.Distance
end
end

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport (curveVelocity)
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.Distance

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem gradient_dist_of_minimizing_exp
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q : M) (v : TangentSpace I q) (hv : 0 < g.inner q v v)
    (hmin : Real.sqrt (g.inner q v v) =
      (riemannianEDist I q (intrinsicGeodesic (I := I) g hEnorm q v 1)).toReal)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal)
      (intrinsicGeodesic (I := I) g hEnorm q v 1)) :
    gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal)
        (intrinsicGeodesic (I := I) g hEnorm q v 1) =
      (Real.sqrt (g.inner q v v))⁻¹ •
        curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1 := by
  obtain ⟨rho, hrho, hcontact, hbound, hgrad⟩ :=
    smooth_distance_upper_support_of_minimizing_exp (I := I) g hEnorm q v hv
      hmin
  have heq := DifferentialGeometry.Geometry.Comparison.Busemann.Ray.gradientFun_eq_of_differentiable_lower_support (I := I) g
    (hrho.mdifferentiableAt (by simp)) hd
    (hmin.symm.trans hcontact.symm)
    hbound
  exact heq.symm.trans hgrad

theorem gradient_riemannianEDist_normSq_eq_one_of_complete
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (q x : M) (hqx : q ≠ x) (hfin : riemannianEDist I q x ≠ ⊤)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal) x) :
    g.inner x (gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal) x)
      (gradientFun (I := I) g (fun y => (riemannianEDist I q y).toReal) x) = 1 := by
  obtain ⟨v, hexp, hlen⟩ :=
    Exponential.minExp_of_ne_top (I := I) g hEnorm q x hfin
  have hpos : 0 < (riemannianEDist I q x).toReal := ENNReal.toReal_pos (by
    rw [← IsRiemannianManifold.out (I := I)]
    exact fun hz => hqx (edist_eq_zero.mp hz)) hfin
  have hv : 0 < g.inner q v v := Real.sqrt_pos.mp (hlen.symm ▸ hpos)
  have hend : intrinsicGeodesic (I := I) g hEnorm q v 1 = x := hexp
  have hmin : Real.sqrt (g.inner q v v) =
      (riemannianEDist I q (intrinsicGeodesic (I := I) g hEnorm q v 1)).toReal := by
    rw [hend]
    exact hlen
  rw [← hend] at hd ⊢
  rw [gradient_dist_of_minimizing_exp (I := I) g hEnorm q v hv hmin hd,
    SmoothRiemannianMetric.metric_inner_smul_self (I := I) g]
  have hspeed : g.inner (intrinsicGeodesic (I := I) g hEnorm q v 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm q v) 1) =
        g.inner q v v := Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q v 1
  rw [hspeed]
  simp only [inv_pow, Real.sq_sqrt hv.le]
  exact inv_mul_cancel₀ hv.ne'

end DifferentialGeometry.Geometry.Comparison.Distance

namespace DifferentialGeometry.Geometry.Comparison.Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem exists_open_gradient_riemannianEDistOf_normSq_eq_one_of_nonzero_finrank
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ x ∈ U, q ≠ x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDistOf g q y).toReal) x →
      g.inner x (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x)
        (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x) = 1 := by
  obtain ⟨g', U, hcomplete, hU, hpU, heq, hdU⟩ :=
    exists_riemannianMetricComplete_local_distance_eq g p
  refine ⟨U, hU, hpU, ?_⟩
  intro q hq x hx hqx hd
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g' :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
  have hfun : (fun y => (riemannianEDist I q y).toReal) =ᶠ[𝓝 x]
      (fun y => (riemannianEDistOf g q y).toReal) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdU q hq y hy).1]
  have hfin : riemannianEDist I q x ≠ ⊤ := by
    rw [← riemannianEDistOf_eq_riemannianEDist g' hEnorm, (hdU q hq x hx).1]
    exact (hdU q hq x hx).2
  have hd' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDist I q y).toReal) x :=
    hd.congr_of_eventuallyEq hfun
  have hgrad : gradientFun g' (fun y => (riemannianEDist I q y).toReal) x =
      gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x := by
    rw [gradientFun_congr_metric g g' _ (heq x hx)]
    apply Connection.LeviCivita.Koszul.eq_of_inner_eq g
    intro w
    rw [inner_gradientFun, inner_gradientFun, mvfderiv_real_eq_mfderiv,
      mvfderiv_real_eq_mfderiv, hfun.mfderiv_eq]
    rfl
  have h := gradient_riemannianEDist_normSq_eq_one_of_complete g' hEnorm q x hqx hfin hd'
  rw [hgrad, heq x hx] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_open_gradient_riemannianEDistOf_normSq_eq_one
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ x ∈ U, q ≠ x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (riemannianEDistOf g q y).toReal) x →
      g.inner x (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x)
        (gradientFun g (fun y => (riemannianEDistOf g q y).toReal) x) = 1 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    refine ⟨{p}, isOpen_discrete _, mem_singleton p, ?_⟩
    intro q hq x hx hqx _
    exact (hqx ((mem_singleton_iff.mp hq).trans (mem_singleton_iff.mp hx).symm)).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact exists_open_gradient_riemannianEDistOf_normSq_eq_one_of_nonzero_finrank g p

end DifferentialGeometry.Geometry.Comparison.Distance
