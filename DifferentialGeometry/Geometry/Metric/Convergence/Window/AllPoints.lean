module

public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders

public section

open DifferentialGeometry.RicciFlow


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.Window


open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

open Filter _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem derivNorm_le_cov_add
    [Module.Finite ℝ E]
    (a : Nat) (g h gRef : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) a g h gRef x <=
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a g gRef x + Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a h gRef x := by
  simp only [metricDerivNorm, metricDiffCovDerivAt, Convergence.CovariantDerivative.Bounds.metricCovDerivNorm]
  have hsplit : Convergence.CovariantDerivative.metricCovDeriv (I := I) g gRef a x - Convergence.CovariantDerivative.metricCovDeriv (I := I) h gRef a x
      = Convergence.CovariantDerivative.metricCovDeriv (I := I) g gRef a x + -(Convergence.CovariantDerivative.metricCovDeriv (I := I) h gRef a x) :=
    sub_eq_add_neg _ _
  rw [hsplit]
  have hneg : TensorInner.FiberMetric.normSq0S (I := I) gRef x (a + 2)
        (-(Convergence.CovariantDerivative.metricCovDeriv (I := I) h gRef a x))
      = TensorInner.FiberMetric.normSq0S (I := I) gRef x (a + 2)
        (Convergence.CovariantDerivative.metricCovDeriv (I := I) h gRef a x) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg (I := I) gRef x (a + 2)
      (Convergence.CovariantDerivative.metricCovDeriv (I := I) h gRef a x)
  refine le_trans (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le (I := I) gRef x (a + 2) _ _) ?_
  rw [hneg]

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem derivNorm_le_sup_sing
    [Module.Finite ℝ E]
    (p : Nat) (gk gInf gRef : SmoothRiemannianMetric I M) (z : M)
    (a : Nat) (ha : a <= p) :
    metricDerivNorm (I := I) a gk gInf gRef z <=
      metricDerivNormSupOn (I := I) {z} p gk gInf gRef := by
  have heq : {r : Real | exists b : Nat, b <= p ∧ exists x : M, x ∈ ({z} : Set M) ∧
        metricDerivNorm (I := I) b gk gInf gRef x = r}
      = (fun b => metricDerivNorm (I := I) b gk gInf gRef z) '' Set.Iic p := by
    ext r
    constructor
    · rintro ⟨b, hb, x, hx, hr⟩
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨b, Set.mem_Iic.2 hb, hr⟩
    · rintro ⟨b, hb, hr⟩
      exact ⟨b, Set.mem_Iic.1 hb, z, Set.mem_singleton z, hr⟩
  have hbdd : BddAbove {r : Real | exists b : Nat, b <= p ∧ exists x : M, x ∈ ({z} : Set M) ∧
      metricDerivNorm (I := I) b gk gInf gRef x = r} := by
    rw [heq]
    exact ((Set.finite_Iic p).image _).bddAbove
  exact le_csSup hbdd ⟨a, ha, z, Set.mem_singleton z, rfl⟩

omit [Module.Finite ℝ E] in
theorem exists_metric_subsequence_tendsto_in_derivative_norm_on_compacts_uniformly_on_time_interval
    [Module.Finite ℝ E]
    [WeaklyLocallyCompactSpace M]
    (hne : Nonempty M)
    (beta psiT : Real)
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (e : Nat -> Real) (he : forall n : Nat, e n ∈ Set.Icc beta psiT)
    (hdense : forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
      exists n : Nat, |t - e n| < delta)
    (hgLip : forall K' : Set M, IsCompact K' -> forall p : Nat,
      exists L : Real, 0 <= L /\
        forall k : Nat, forall s, s ∈ Set.Icc beta psiT -> forall t, t ∈ Set.Icc beta psiT ->
          forall a : Nat, a <= p -> forall x, x ∈ K' ->
            metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x <= L * |s - t|)
    (hbdd : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq (rho k) t) gRef z <= C)
    (hlow : forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
        c * gRef.inner x v v <= (gSeq (rho k) t).inner x v v) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists gInf : Real -> SmoothRiemannianMetric I M,
        forall K : Set M, IsCompact K -> forall p : Nat, forall eps : Real, 0 < eps ->
          exists k0 : Nat, forall k : Nat, k0 <= k ->
            forall t, t ∈ Set.Icc beta psiT -> forall a : Nat, a <= p -> forall x, x ∈ K ->
              metricDerivNorm (I := I) a (gSeq (phi k) t) (gInf t) gRef x < eps := by
  classical
  obtain ⟨phi, hphi, gInf, hsup⟩ :=
    exists_metric_subsequence_tendsto_in_derivative_sup_norm_on_compacts_uniformly_on_time_interval (I := I) hne beta psiT gRef gSeq e he hdense hgLip hbdd hlow
  refine ⟨phi, hphi, gInf, ?_⟩
  intro K hK p eps heps
  obtain ⟨k0, hk0⟩ := hsup K hK p eps heps
  refine ⟨k0, fun k hk t ht a hap x hx => ?_⟩
  choose Cf hCf using fun q : Nat => hbdd phi hphi t ht q K hK
  have hbddAbove : BddAbove {r : Real | exists b : Nat, b <= p ∧ exists z : M, z ∈ K ∧
      metricDerivNorm (I := I) b (gSeq (phi k) t) (gInf t) gRef z = r} := by
    refine ⟨(Finset.range (p + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
      (fun b => Cf b + Cf b + 1), ?_⟩
    rintro r ⟨b, hbp, z, hzK, rfl⟩
    obtain ⟨m0, hm0⟩ := hsup {z} isCompact_singleton p 1 zero_lt_one
    have hz : metricDerivNorm (I := I) b (gSeq (phi m0) t) (gInf t) gRef z < 1 :=
      lt_of_le_of_lt
        (derivNorm_le_sup_sing (I := I) p (gSeq (phi m0) t) (gInf t) gRef z b hbp)
        (hm0 m0 le_rfl t ht)
    have htri := Convergence.CovariantDerivative.metricDerivNorm_triangle (I := I) b (gSeq (phi k) t) (gSeq (phi m0) t)
      (gInf t) gRef z
    have hcov : metricDerivNorm (I := I) b (gSeq (phi k) t) (gSeq (phi m0) t) gRef z
        <= Cf b + Cf b :=
      le_trans (derivNorm_le_cov_add (I := I) b (gSeq (phi k) t) (gSeq (phi m0) t) gRef z)
        (add_le_add (hCf b k z hzK) (hCf b m0 z hzK))
    have hle : metricDerivNorm (I := I) b (gSeq (phi k) t) (gInf t) gRef z
        <= Cf b + Cf b + 1 := by linarith
    exact le_trans hle
      (Finset.le_sup' (fun b => Cf b + Cf b + 1) (Finset.mem_range.2 (Nat.lt_succ_of_le hbp)))
  exact lt_of_le_of_lt (le_csSup hbddAbove ⟨a, hap, x, hx, rfl⟩) (hk0 k hk t ht)


end DifferentialGeometry.Geometry.Metric.Convergence.Window
