module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution


open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Bundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem evolutionNorm_bound_of_ricBound
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hN : 1 ≤ N)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax) (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : Bounds.Ricci.MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (CN : Real) (hCN0 : 0 ≤ CN)
    (hboundN : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N CN) :
    ∃ L : Real, 0 ≤ L ∧
      ∀ i : Nat, ∀ x ∈ K, ∀ s : Real, s ∈ Set.Icc β ψ ->
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (N + 2)
          (((-2 : Real) • Bounds.Ricci.nablaRicReal (I := I) gSeq gRef N i s x))) ≤ L := by
  obtain ⟨Cpp, Cppp, hpp0, hppp0, hb⟩ := Bounds.Ricci.ric_bound_field (I := I) hKc hU hKU
    N hN B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi
  refine ⟨2 * (Cpp * CN + Cppp), by positivity, fun i x hx s hs => ?_⟩
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul]
  have hsqrt := hb i s hs x hx
  have hmcd := hboundN i s hs x hx
  have habs : |(-2 : Real)| = 2 := by norm_num
  rw [habs]
  calc 2 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (N + 2)
          (Bounds.Ricci.nablaRicReal (I := I) gSeq gRef N i s x))
      ≤ 2 * (Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ ≤ 2 * (Cpp * CN + Cppp) := by
        have : Cpp * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i s) gRef x ≤ Cpp * CN :=
          mul_le_mul_of_nonneg_left hmcd hpp0
        linarith

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hgLip_orderN_of_solutions
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hN : 1 ≤ N)
    (B : Real -> Real)
    (hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax) (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : Bounds.Ricci.MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (CN : Real) (hCN0 : 0 ≤ CN)
    (hboundN : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N CN)
    (D : Nat -> Analysis.TimeInterval.RealTimeInterval)
    (S : (i : Nat) -> DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i) (D i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (hswap : ∀ i : Nat, ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) (D i).carrier (D i).regular
        ({x₀} : Set M)
        (fun r p' => (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (solutionMetricField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))) :
    ∃ L : Real, 0 ≤ L ∧
      ∀ i : Nat, ∀ s : Real, s ∈ Set.Icc β ψ -> ∀ t : Real, t ∈ Set.Icc β ψ ->
        ∀ x : M, x ∈ K ->
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) N (gSeq i s) (gSeq i t) gRef x ≤ L * |s - t| := by
  obtain ⟨L, hL0, hLbound⟩ := evolutionNorm_bound_of_ricBound (I := I) hKc hU hKU hN
    B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi CN hCN0 hboundN
  have hev := Bounds.Ricci.hevComp_of_solutions (I := I) (β := β) (ψ := ψ)
    (gSeq := gSeq) (gRef := gRef) (N := N) D S hS hmet hreg hswap
  refine ⟨L, hL0, fun i s hs t ht x hx => ?_⟩
  exact DifferentialGeometry.Geometry.Metric.Convergence.Time.timeLipschitz_of_hasDerivAt (I := I) gRef N (gSeq i)
    (fun s' x' => (-2 : Real) • Bounds.Ricci.nablaRicReal (I := I) gSeq gRef N i s' x')
    K β ψ L
    (fun x' _hx' s' hs' v => hev i x' s' hs' v)
    (fun x' hx' s' hs' => hLbound i x' hx' s' hs')
    s hs t ht x hx


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution
