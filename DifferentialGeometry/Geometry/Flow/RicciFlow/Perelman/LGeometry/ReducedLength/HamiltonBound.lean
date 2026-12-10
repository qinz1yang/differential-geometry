module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.Hessian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.TraceIntegral
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Basic
public import DifferentialGeometry.Geometry.Operator.Laplacian.Trace

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem laplacian_lRegularizedAction_endpointBranch_le_index_sum
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) (ha0 : 0 < a) (hab : a < b)
    {gamma : Real → M} {x : M} {Z : TangentSpace I x}
    (hgeo : IsLRegularizedCurveOn S D T gamma (uIcc (0 : Real) b) x Z)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = gamma 0 → delta b = gamma b →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (h0K : 0 ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      ((modelWithCornersSelf Real E).prod
        (modelWithCornersSelf Real Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ A ∈ V, ∀ s ∈ K,
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A, r))
          (fun r : Real ↦
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z : Real ↦ alpha (A, z)) r) s =
        lRegularizedAccel S T s (alpha (A, s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real ↦ alpha (A, r)) s))
    (hcenter : ∀ s ∈ Icc (0 : Real) b,
      (fun r ↦ alpha (A0, r)) =ᶠ[nhds s] gamma)
    (hinj : Function.Injective fun B : E ↦
      mfderiv (modelWithCornersSelf Real E) I
        (fun A : E ↦ alpha (A, b)) A0 B)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (alpha (A0, s)))
    {Omega : Set Real} (hOmega : IsOpen Omega)
    (hOmegaSegment : Icc (0 : Real) b ⊆ Omega)
    (hW : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real)
      I.tangent (8 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha (A0, s)) (((s - a) / (b - a)) • P i s) :
            TangentBundle I M)) Omega)
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (alpha (A0, b))
          (P i b) (P j b) = if i = j then 1 else 0) :
    let hloc := DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj
    let beta : Real → M := fun s ↦ alpha (A0, s)
    let branch : M → Real := fun y ↦
      lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse y, s)) a b
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - b ^ 2))) (S.metric (T - b ^ 2))
        branch (alpha (A0, b)) ≤
      2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T beta (fun s ↦ ((s - a) / (b - a)) • P i s)
          (fun s ↦ ((s - a) / (b - a)) • P i s) a b := by
  classical
  dsimp only
  let beta : Real → M := fun s ↦ alpha (A0, s)
  let y : M := beta b
  let g : SmoothRiemannianMetric I M := S.metric (T - b ^ 2)
  let hloc := DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj
  let branch : M → Real := fun q ↦
    lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse q, s)) a b
  let W : Fin (Module.finrank Real E) →
      (s : Real) → TangentSpace I (beta s) := fun i s ↦
    ((s - a) / (b - a)) • P i s
  have hb0 : 0 < b := ha0.trans hab
  have hsegK : Icc (0 : Real) b ⊆ K :=
    hKconn.ordConnected.out h0K hbK
  have haK : a ∈ K := hsegK ⟨ha0.le, hab.le⟩
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_basis_of_metric_orthonormal
      (I := I) g y (fun i ↦ P i b) (by
      simpa only [g, y, beta] using hON)
  have hONbasis : ∀ i j,
      g.inner y (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    simpa only [g, y, beta] using hON i j
  obtain ⟨U, hUopen, hyU, F, hFsmooth, hFeq⟩ :=
    exists_contMDiffOn_lRegularizedAction_endpointBranch
      S hS T a b hab hVopen hA0V hKopen hKconn
      haK hbK halpha hreg hinj
  have hsmooth : ContMDiffOn I (modelWithCornersSelf Real Real) ∞
      branch U := by
    exact hFsmooth.congr (fun q hq ↦ (hFeq q hq).symm)
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g branch y =
        ∑ i : Fin (Module.finrank Real E),
          hessFun (I := I) g branch y (P i b) (P i b) := by
    have h := DifferentialGeometry.Geometry.Operator.laplacian_eq_sum_hess_of_orthonormal
      (I := I) g hUopen hsmooth hyU basis hONbasis
    simpa only [hbasis] using h
  have hfield (i : Fin (Module.finrank Real E)) :
      hessFun (I := I) g branch y (P i b) (P i b) ≤
        2 * lRegularizedIndex S T beta (W i) (W i) a b := by
    have hWa : W i a = 0 := by
      simp only [W, sub_self, zero_div, zero_smul]
    have hWb : W i b = P i b := by
      change ((b - a) / (b - a)) • P i b = P i b
      rw [div_self (sub_ne_zero.mpr hab.ne'), one_smul]
    simpa only [g, branch, y, beta, hloc, W] using
      hessFun_lRegularizedAction_endpointBranch_le_index
        S hS T a b ha0 hab hgeo hmin hVopen hA0V hKopen
        hKconn h0K hbK hstart halpha hreg hEuler hcenter hinj
        (P i b) (W i) hOmega hOmegaSegment (by
          simpa only [W, beta] using hW i) hWa hWb
  rw [show S.metric (T - b ^ 2) = g from rfl,
    show alpha (A0, b) = y from rfl, hlap]
  calc
    (∑ i : Fin (Module.finrank Real E),
        hessFun (I := I) g branch y (P i b) (P i b)) ≤
        ∑ i : Fin (Module.finrank Real E),
          2 * lRegularizedIndex S T beta (W i) (W i) a b :=
      Finset.sum_le_sum fun i _ ↦ hfield i
    _ = 2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T beta (W i) (W i) a b := by
      rw [Finset.mul_sum]
    _ = 2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T beta
          (fun s ↦ ((s - a) / (b - a)) • P i s)
          (fun s ↦ ((s - a) / (b - a)) • P i s) a b := rfl

end DifferentialGeometry.RicciFlow.Perelman
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem redLength_lap_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau) (hZ : Z ∈ lInjDomain S D T x tau)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    {Ω : Set Real} (hΩ : IsOpen Ω)
    (hΩsegment : Set.Icc (0 : Real) (Real.sqrt tau) ⊆ Ω)
    (hW : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real) I.tangent
      (8 : Nat)
      (fun s : Real ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _))
        (lRegularizedCurve S D T x Z s) ((s / Real.sqrt tau) • P i s) :
          TangentBundle I M)) Ω)
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
          (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / Real.sqrt tau) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 (Real.sqrt tau))
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
        S.ricciAt (T - s ^ 2) (lRegularizedCurve S D T x Z s)
          (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 (Real.sqrt tau)) :
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - tau))) (S.metric (T - tau))
        (fun y : M ↦ redLength S T x y tau) (lExp S D T x Z tau) ≤
      (Module.finrank Real E : Real) / (2 * tau) +
        (1 / Real.sqrt tau) *
          ∫ s in (0 : Real)..Real.sqrt tau,
            ((s / Real.sqrt tau) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s) -
              (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
                S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s) := by
  classical
  let b : Real := Real.sqrt tau
  let alpha : Real → M := lRegularizedCurve S D T x Z
  let y : M := lExp S D T x Z tau
  let g : SmoothRiemannianMetric I M := S.metric (T - tau)
  rcases hZ with ⟨sigma, hsigma, hmin⟩
  have hZinj : Z ∈ lInjDomain S D T x tau := ⟨sigma, hsigma, hmin⟩
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hb : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htau
  have hbdom : b ∈ lRegularizedDomain S D T x Z := by
    simpa only [b] using
      ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).1
  have halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).2.1
  have hb_sq : b ^ 2 = tau := by
    simpa only [b] using Real.sq_sqrt htau.le
  have hONb : ∀ i j,
      (S.metric (T - b ^ 2)).inner (alpha b) (P i b) (P j b) =
        if i = j then 1 else 0 := by
    intro i j
    rw [hb_sq]
    change (S.metric (T - tau)).inner (lExp S D T x Z tau)
      (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = _
    exact hON i j
  have hgb : g = S.metric (T - b ^ 2) := by
    dsimp only [g]
    rw [hb_sq]
  have hyb : y = alpha b := by
    rfl
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_basis_of_metric_orthonormal (I := I) g y (fun i ↦ P i b) (by
      intro i j
      rw [hgb, hyb]
      exact hONb i j)
  have hONbasis : ∀ i j,
      g.inner y (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    rw [hgb, hyb]
    exact hONb i j
  obtain ⟨U, hUopen, hyU, hsmooth⟩ :=
    redLength_smooth S hS T x htau hZinj
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (fun q : M ↦ redLength S T x q tau) y =
        ∑ i : Fin (Module.finrank Real E),
          hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
            (P i b) (P i b) := by
    have hlap0 := lap_eq_hess_on (I := I) g hUopen hsmooth hyU
    have htrace :
        metricTracePair0SAt (I := I) g
            (hessTensorAt (I := I) g
              (fun q : M ↦ redLength S T x q tau) y) =
          ∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
              (P i b) (P i b) := by
      rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
        (fun i j ↦ if i = j then (1 : Real) else 0)
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis)
        (hessTensorAt (I := I) g
          (fun q : M ↦ redLength S T x q tau) y)]
      simp only [hessTensorAt_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, one_mul, hbasis i]
      · intro j _ hji
        rw [ite_eq_right (fun hij ↦ hji hij.symm), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hlap0.trans htrace
  have hfield (i : Fin (Module.finrank Real E)) :
      hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
          (P i b) (P i b) ≤
        lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b / b := by
    have hW0 : (fun s ↦ (s / b) • P i s) 0 = 0 := by
      simp only [zero_div, zero_smul]
    have hWb : (fun s ↦ (s / b) • P i s) b = P i b := by
      change (b / b) • P i b = P i b
      rw [div_self hb.ne', one_smul]
    simpa only [g, y, alpha, b] using
      redLength_hess_le S hS T x htau hZinj (P i b)
        (fun s ↦ (s / b) • P i s) hΩ
        (by simpa only [b] using hΩsegment)
        (by simpa only [alpha, b] using hW i) hW0 hWb
  have htrace := lRegularizedIndex_trace_linear_cutoff_zero (I := I) S hS T alpha P b hb
    (by simpa only [alpha] using ht)
    (by simpa only [alpha] using halpha)
    (by simpa only [alpha, b] using hP)
    (by simpa only [alpha, b, IsLAdapted, IsLAdaptedAt] using hDP) hONb
    (by simpa only [alpha, b] using hIint)
    (by simpa only [alpha, b] using hRint)
  rw [show S.metric (T - tau) = g from rfl,
    show lExp S D T x Z tau = y from rfl, hlap]
  calc
    (∑ i : Fin (Module.finrank Real E),
        hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
          (P i b) (P i b)) ≤
        ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b / b :=
      Finset.sum_le_sum fun i _ ↦ hfield i
    _ = (∑ i : Fin (Module.finrank Real E),
          lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b) / b := by
      rw [Finset.sum_div]
    _ = (Module.finrank Real E : Real) / (2 * tau) +
        (1 / Real.sqrt tau) *
          ∫ s in (0 : Real)..Real.sqrt tau,
            ((s / Real.sqrt tau) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s) -
              (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
                S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s) := by
      rw [htrace]
      let A : Real :=
        ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
            (2 * s ^ 2 / b ^ 2) * S.scalar (T - s ^ 2) (alpha s)
      change ((Module.finrank Real E : Real) / (2 * b) + A) / b =
        (Module.finrank Real E : Real) / (2 * tau) + (1 / b) * A
      rw [← hb_sq]
      field_simp [hb.ne']

end DifferentialGeometry.RicciFlow.Perelman
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

variable [CompactSpace M] in
theorem redLength_lap_K
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau) (hZ : Z ∈ lInjDomain S D T x tau)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    {Ω : Set Real} (hΩ : IsOpen Ω)
    (hΩsegment : Set.Icc (0 : Real) (Real.sqrt tau) ⊆ Ω)
    (hW : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real) I.tangent
      (8 : Nat)
      (fun s : Real ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _))
        (lRegularizedCurve S D T x Z s) ((s / Real.sqrt tau) • P i s) :
          TangentBundle I M)) Ω)
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S D T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (lRegularizedCurve S D T x Z s) (P i s))
    (hON : ∀ i j,
      (S.metric (T - tau)).inner (lExp S D T x Z tau)
          (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / Real.sqrt tau) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 (Real.sqrt tau))
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
        S.ricciAt (T - s ^ 2) (lRegularizedCurve S D T x Z s)
          (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 (Real.sqrt tau)) :
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - tau))) (S.metric (T - tau))
        (fun y : M ↦ redLength S T x y tau) (lExp S D T x Z tau) ≤
      (Module.finrank Real E : Real) / (2 * tau) -
        S.scalar (T - tau) (lExp S D T x Z tau) -
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (2 * tau * Real.sqrt tau) := by
  let b : Real := Real.sqrt tau
  have hb : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htau
  have hb_sq : b ^ 2 = tau := by
    simpa only [b] using Real.sq_sqrt htau.le
  have hZinj : Z ∈ lInjDomain S D T x tau := hZ
  rcases hZ with ⟨sigma, hsigma, hmin⟩
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hbdom : b ∈ lRegularizedDomain S D T x Z := by
    simpa only [b] using ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  have hONb : ∀ i j,
      (S.metric (T - b ^ 2)).inner (lRegularizedCurve S D T x Z b)
          (P i b) (P j b) = if i = j then 1 else 0 := by
    intro i j
    rw [hb_sq]
    change (S.metric (T - tau)).inner (lExp S D T x Z tau)
      (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = _
    exact hON i j
  have hIintb : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 b := by
    simpa only [b] using hIint
  have htrace := lTraceInt_eq (I := I) S hS T x Z hb hbdom P
    (by simpa only [b] using hP)
    (by simpa only [b] using hDP) hONb hIintb
  have hlap := redLength_lap_le (I := I) S hS T x htau hZinj P
    hΩ hΩsegment hW hP hDP hON hIint hRint
  calc
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - tau))) (S.metric (T - tau))
        (fun y : M ↦ redLength S T x y tau) (lExp S D T x Z tau) ≤
      (Module.finrank Real E : Real) / (2 * tau) +
        (1 / b) *
          ∫ s in (0 : Real)..b,
            ((s / b) ^ 2 * ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T (lRegularizedCurve S D T x Z) (P i) (P i) s) -
              (2 * s ^ 2 / b ^ 2) *
                S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s) := by
        simpa only [b] using hlap
    _ = (Module.finrank Real E : Real) / (2 * tau) -
        S.scalar (T - tau) (lExp S D T x Z tau) -
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (2 * tau * Real.sqrt tau) := by
      rw [htrace]
      simp only [b, hb_sq, lExp]
      field_simp [hb.ne']
      ring

private noncomputable def tangentFieldCast
     {alpha beta : Real → M} (Y : ∀ s, TangentSpace I (alpha s)) :
     ∀ s, TangentSpace I (beta s) := by
  exact fun s ↦ (Y s : E)

variable [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem laplacian_lRegularizedAction_endpointBranch_le_hamilton
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) (ha0 : 0 < a) (hab : a < b)
    (x : M) (Z : TangentSpace I x)
    (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = lRegularizedCurve S D T x Z 0 →
      delta b = lRegularizedCurve S D T x Z b →
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b ≤
        lRegularizedAction S T delta 0 b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (h0K : 0 ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      ((modelWithCornersSelf Real E).prod (modelWithCornersSelf Real Real))
        I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ A ∈ V, ∀ s ∈ K,
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A, r))
          (fun r : Real ↦
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun z : Real ↦ alpha (A, z)) r) s =
        lRegularizedAccel S T s (alpha (A, s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r : Real ↦ alpha (A, r)) s))
    (hcenter : ∀ s ∈ Icc (0 : Real) b,
      (fun r ↦ alpha (A0, r)) =ᶠ[nhds s] lRegularizedCurve S D T x Z)
    (hinj : Function.Injective fun B : E ↦
      mfderiv (modelWithCornersSelf Real E) I
        (fun A : E ↦ alpha (A, b)) A0 B)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (alpha (A0, s)))
    {Omega : Set Real} (hOmega : IsOpen Omega)
    (hOmegaSegment : Icc (0 : Real) b ⊆ Omega)
    (hPsm : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real) I.tangent
      (8 : Nat)
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha (A0, s)) (P i s) : TangentBundle I M)) Omega)
    (hDP : ∀ i s, s ∈ Icc a b →
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A0, r)) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (alpha (A0, s)) (P i s))
    (hON : ∀ i j,
      (S.metric (T - b ^ 2)).inner (alpha (A0, b))
          (P i b) (P j b) = if i = j then 1 else 0) :
    let hloc := DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj
    let branch : M → Real := fun y ↦
      lRegularizedAction S T (fun s ↦ alpha (hloc.localInverse y, s)) a b
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - b ^ 2))) (S.metric (T - b ^ 2))
        branch (alpha (A0, b)) ≤
      (Module.finrank Real E : Real) / (b - a) -
        2 * b * S.scalar (T - b ^ 2) (alpha (A0, b)) -
        lKTail S T (fun s ↦ alpha (A0, s)) a b / (b - a) ^ 2 := by
  classical
  dsimp only
  let beta : Real → M := fun s ↦ alpha (A0, s)
  let gamma : Real → M := lRegularizedCurve S D T x Z
  let c : Real → Real := fun s ↦ (s - a) / (b - a)
  let Pc : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (gamma s) := fun i ↦
    tangentFieldCast (I := I) (beta := gamma) (P i)
  have hb0 : 0 < b := ha0.trans hab
  have hsegK : Icc (0 : Real) b ⊆ K :=
    hKconn.ordConnected.out h0K hbK
  have hregIcc : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg (A0, s) ⟨hA0V, hsegK ⟨ha0.le.trans hs.1, hs.2⟩⟩
  have hcurve (s : Real) (hs : s ∈ Icc a b) :
      beta =ᶠ[nhds s] gamma :=
    hcenter s ⟨ha0.le.trans hs.1, hs.2⟩
  have hPcGerm (i : Fin (Module.finrank Real E)) (s : Real)
      (hs : s ∈ Icc a b) :
      ∀ᶠ r in nhds s, (P i r : E) = (Pc i r : E) := by
    refine Filter.Eventually.of_forall (fun r ↦ ?_)
    rfl
  have hPdiff (i : Fin (Module.finrank Real E)) (s : Real)
      (hs : s ∈ Icc a b) :
      DifferentiableAt Real (chartRepAt (I := I) beta (P i) s) s := by
    apply ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
    exact (((hPsm i s (hOmegaSegment ⟨ha0.le.trans hs.1,
      hs.2⟩)).contMDiffAt
        (hOmega.mem_nhds (hOmegaSegment ⟨ha0.le.trans hs.1,
          hs.2⟩))).of_le (by decide :
            (2 : WithTop ℕ∞) ≤ (8 : WithTop ℕ∞)))
  have hPcanDiff (i : Fin (Module.finrank Real E)) (s : Real)
      (hs : s ∈ Icc a b) :
      DifferentiableAt Real (chartRepAt (I := I) gamma (Pc i) s) s := by
    exact (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartRep_congr_curve
      (I := I) (P i) (Pc i)
      (hcurve s hs) (hPcGerm i s hs)).differentiableAt_iff.mp (hPdiff i s hs)
  have hDPcan (i : Fin (Module.finrank Real E)) (s : Real)
      (hs : s ∈ Icc a b) :
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma (Pc i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (gamma s) (Pc i s) := by
    have hc := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve
      (I := I)
      (S.metric (T - s ^ 2)) (P i) (Pc i)
      (hcurve s hs) (hPcGerm i s hs)
    have hbase := (hcurve s hs).self_of_nhds
    have hfield := (hPcGerm i s hs).self_of_nhds
    have hfield' : P i s = Pc i s := hfield
    change (covDerivAlong (I := I) (S.metric (T - s ^ 2))
        gamma (Pc i) s : E) =
      ((-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
        (gamma s) (Pc i s) : E)
    rw [← hc]
    calc
      (covDerivAlong (I := I) (S.metric (T - s ^ 2))
          beta (P i) s : E) =
        ((-2 * s) • ricciSharp (I := I)
          (S.metric (T - s ^ 2)) (beta s) (P i s) : E) :=
        congrArg (fun v : TangentSpace I (beta s) ↦ (v : E)) (hDP i s hs)
      _ = _ := by rw [hbase, hfield']
  have hONcan : ∀ i j,
      (S.metric (T - b ^ 2)).inner (gamma b)
          (Pc i b) (Pc j b) = if i = j then 1 else 0 := by
    intro i j
    have hsb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hbase := (hcurve b hsb).self_of_nhds
    have hi := (hPcGerm i b hsb).self_of_nhds
    have hj := (hPcGerm j b hsb).self_of_nhds
    have hi' : P i b = Pc i b := hi
    have hj' : P j b = Pc j b := hj
    rw [← hbase, ← hi', ← hj']
    exact hON i j
  have hPtwo (i : Fin (Module.finrank Real E)) :
      ContMDiffOn (modelWithCornersSelf Real Real) I.tangent 2
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta s) (P i s) : TangentBundle I M)) Omega :=
    (hPsm i).of_le (by decide :
      (2 : WithTop ℕ∞) ≤ (8 : WithTop ℕ∞))
  have hraw (i : Fin (Module.finrank Real E)) :
      IntervalIntegrable (lRegularizedIndexIntegrand S T beta (P i) (P i))
        MeasureTheory.volume a b := by
    have hsegOmega : uIcc a b ⊆ Omega := by
      intro s hs
      have hs' : s ∈ Icc a b := by
        simpa only [uIcc_of_le hab.le] using hs
      exact hOmegaSegment ⟨ha0.le.trans hs'.1, hs'.2⟩
    exact intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn S hS T a b beta (P i) (P i) hOmega hsegOmega
      (hPtwo i) (hPtwo i) (by
        intro s hs
        exact hregIcc s (by simpa only [uIcc_of_le hab.le] using hs))
  have hrawCan (i : Fin (Module.finrank Real E)) :
      IntervalIntegrable (lRegularizedIndexIntegrand S T gamma (Pc i) (Pc i))
        MeasureTheory.volume a b := by
    apply (intervalIntegrable_lRegularizedIndexIntegrand_congr_of_eventuallyEq (I := I) S T (P i) (P i) (Pc i) (Pc i)
      a b hab.le
      (fun s hs ↦ hcurve s ⟨hs.1.le, hs.2.le⟩)
      (fun s hs ↦ hPcGerm i s ⟨hs.1.le, hs.2.le⟩)
      (fun s hs ↦ hPcGerm i s ⟨hs.1.le, hs.2.le⟩)).mp
    exact hraw i
  have hIintCan (i : Fin (Module.finrank Real E)) : IntervalIntegrable
      (fun s : Real ↦ c s ^ 2 * lRegularizedIndexIntegrand S T gamma (Pc i) (Pc i) s)
      MeasureTheory.volume a b :=
    (hrawCan i).continuousOn_mul
      (((continuous_id.sub continuous_const).div_const (b - a)).pow 2).continuousOn
  have hRintBeta (i : Fin (Module.finrank Real E)) : IntervalIntegrable
      (fun s : Real ↦ (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (beta s) (vec2 (P i s) (P i s)))
      MeasureTheory.volume a b := by
    let L := Icc a b
    have hsec : Continuous (L.domRestrict fun u : Real ↦
        (TotalSpace.mk' E (beta u) (P i u) : TangentBundle I M)) := by
      simpa only [L, beta] using
        ((hPsm i).continuousOn.mono (fun s (hs : s ∈ L) ↦
          hOmegaSegment ⟨ha0.le.trans hs.1, hs.2⟩)).domRestrict
    have hbase : Continuous (fun u : L ↦ beta u) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp hsec
    have htime : Continuous (fun u : L ↦ T - (u : Real) ^ 2) :=
      continuous_const.sub (continuous_subtype_val.pow 2)
    have heval := hS.ricciCont.eval_continuous
      (P := L) htime (fun u ↦ D.regular_subset (hregIcc u u.2)) hbase
      (v := fun k u ↦ vec2 (P i u) (P i u) k) (by
        intro k
        fin_cases k
        · change Continuous (fun u : L ↦
            (TotalSpace.mk' E (beta u) (P i u) : TangentBundle I M))
          exact hsec
        · change Continuous (fun u : L ↦
            (TotalSpace.mk' E (beta u) (P i u) : TangentBundle I M))
          exact hsec)
    have hric : ContinuousOn
        (fun s : Real ↦ S.ricciAt (T - s ^ 2) (beta s)
          (vec2 (P i s) (P i s))) L := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : L.domRestrict (fun s : Real ↦
          S.ricciAt (T - s ^ 2) (beta s) (vec2 (P i s) (P i s))) =
          fun u : L ↦ S.ricciAt (T - (u : Real) ^ 2) (beta u)
            (vec2 (P i u) (P i u)) := by
        funext u
        rfl
      rw [heq]
      simpa only [L, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using heval
    have hc : Continuous
        (fun s : Real ↦ 2 * s * (s - a) / (b - a) ^ 2) :=
      ((continuous_const.mul continuous_id).mul
        (continuous_id.sub continuous_const)).div_const _
    exact (hc.continuousOn.mul hric).intervalIntegrable_of_Icc hab.le
  have hRintCan (i : Fin (Module.finrank Real E)) : IntervalIntegrable
      (fun s : Real ↦ (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (gamma s) (vec2 (Pc i s) (Pc i s)))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_congr (f := fun s : Real ↦
      (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (gamma s) (vec2 (Pc i s) (Pc i s)))
      (g := fun s : Real ↦
      (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (beta s) (vec2 (P i s) (P i s))) (by
        intro s hs
        have hsIoc : s ∈ Ioc a b := by
          simpa only [uIoc_of_le hab.le] using hs
        have hs' : s ∈ Icc a b := ⟨hsIoc.1.le, hsIoc.2⟩
        have hbase := (hcurve s hs').self_of_nhds
        have hfield := (hPcGerm i s hs').self_of_nhds
        have hfield' : P i s = Pc i s := hfield
        change (2 * s * (s - a) / (b - a) ^ 2) *
            S.ricciAt (T - s ^ 2) (gamma s) (vec2 (Pc i s) (Pc i s)) =
          (2 * s * (s - a) / (b - a) ^ 2) *
            S.ricciAt (T - s ^ 2) (beta s) (vec2 (P i s) (P i s))
        rw [← hbase, ← hfield'])]
    exact hRintBeta i
  have htrace := lRegularizedIndex_trace_linear_cutoff (I := I) S hS T gamma Pc a b hab
    (by
      intro s hs
      exact lRegularizedDomain_regularity S T x Z
        (lRegularizedDomain_segment S T x Z hbdom (ha0.le.trans hs.1) hs.2))
    (by
      intro s hs
      have hs' : s ∈ uIcc (0 : Real) b := by
        simpa only [uIcc_of_le hb0.le] using
          (show s ∈ Icc (0 : Real) b from ⟨ha0.le.trans hs.1, hs.2⟩)
      exact (lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb0 hbdom).2.2 s hs' |>.2.1)
    hPcanDiff hDPcan hONcan
    (by simpa only [c] using hIintCan) hRintCan
  have htraceInt := lTraceInt_pos (I := I) S hS T x Z ha0 hab hbdom Pc
    hPcanDiff hDPcan hONcan (by simpa only [c] using hIintCan)
  have hW (i : Fin (Module.finrank Real E)) :
      ContMDiffOn (modelWithCornersSelf Real Real) I.tangent (8 : Nat)
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta s) (c s • P i s) : TangentBundle I M)) Omega := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    have hsec := (hPsm i s hs).contMDiffAt (hOmega.mem_nhds hs)
    have hc : ContMDiffAt (modelWithCornersSelf Real Real)
        (modelWithCornersSelf Real Real) 8 c s :=
      ((contMDiff_id.sub contMDiff_const).div_const (b - a)).contMDiffAt
    rw [Bundle.contMDiffAt_totalSpace_iff] at hsec ⊢
    refine ⟨hsec.1, ?_⟩
    let e := trivializationAt E (TangentSpace I) (beta s)
    apply (hc.smul hsec.2).congr_of_eventuallyEq
    have he : ∀ᶠ r in nhds s, beta r ∈ e.baseSet := by
      apply hsec.1.continuousAt
      exact e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (beta s))
    filter_upwards [he] with r hr
    change (e ⟨beta r, c r • P i r⟩).2 = c r • (e ⟨beta r, P i r⟩).2
    exact (e.linear Real hr).map_smul (c r) (P i r)
  have hgeo : IsLRegularizedCurveOn S D T gamma (uIcc (0 : Real) b) x Z := by
    simpa only [gamma] using lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb0 hbdom
  have hlap := laplacian_lRegularizedAction_endpointBranch_le_index_sum
    (I := I) S hS T a b ha0 hab hgeo
    (by simpa only [gamma] using hmin) hVopen hA0V hKopen hKconn h0K hbK
    hstart halpha hreg hEuler (by simpa only [beta, gamma] using hcenter)
    hinj P hOmega hOmegaSegment (by simpa only [beta, c] using hW) hON
  have hsum :
      (∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T beta (fun s ↦ c s • P i s)
          (fun s ↦ c s • P i s) a b) =
      ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T gamma (fun s ↦ c s • Pc i s)
          (fun s ↦ c s • Pc i s) a b := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T _ _ _ _ a b
    · intro s hs
      have hs' : s ∈ Ioo a b := by simpa only [uIoo_of_le hab.le] using hs
      exact hcurve s ⟨hs'.1.le, hs'.2.le⟩
    · intro s hs
      have hs' : s ∈ Icc a b := by
        have hs'' : s ∈ Ioo a b := by simpa only [uIoo_of_le hab.le] using hs
        exact ⟨hs''.1.le, hs''.2.le⟩
      filter_upwards [hPcGerm i s hs'] with r hr
      change c r • (P i r : E) = c r • (Pc i r : E)
      rw [hr]
      rfl
    · intro s hs
      have hs' : s ∈ Icc a b := by
        have hs'' : s ∈ Ioo a b := by simpa only [uIoo_of_le hab.le] using hs
        exact ⟨hs''.1.le, hs''.2.le⟩
      filter_upwards [hPcGerm i s hs'] with r hr
      change c r • (P i r : E) = c r • (Pc i r : E)
      rw [hr]
      rfl
  have hbaseB : beta b = gamma b :=
    (hcenter b ⟨hb0.le, le_rfl⟩).self_of_nhds
  have hK : lKTail S T beta a b = lKTail S T gamma a b := by
    unfold lKTail
    apply congrArg (fun q : Real ↦ 2 * q)
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hs
    have heq := hcurve s hs'
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta s =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s := by
      unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [heq.mfderiv_eq (I := modelWithCornersSelf Real Real) (I' := I)]
      rfl
    have hpt := heq.self_of_nhds
    unfold lHamSq
    dsimp only
    rw [hpt] at hvel ⊢
    rw [hvel]
  have hbaseB' : alpha (A0, b) = lRegularizedCurve S D T x Z b := by
    simpa only [beta, gamma] using hbaseB
  have hK' : lKTail S T beta a b =
      lKTail S T (lRegularizedCurve S D T x Z) a b := by
    simpa only [gamma] using hK
  calc
    laplacian (I := I) (leviCivitaConnection (I := I)
        (S.metric (T - b ^ 2))) (S.metric (T - b ^ 2))
        (fun y ↦ lRegularizedAction S T
          (fun s ↦ alpha
            ((DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj).localInverse y, s))
          a b) (alpha (A0, b)) ≤
      2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T beta (fun s ↦ c s • P i s)
          (fun s ↦ c s • P i s) a b := by
      simpa only [beta, c] using hlap
    _ = 2 * ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T gamma (fun s ↦ c s • Pc i s)
          (fun s ↦ c s • Pc i s) a b := by rw [hsum]
    _ = (Module.finrank Real E : Real) / (b - a) -
        2 * b * S.scalar (T - b ^ 2) (alpha (A0, b)) -
        lKTail S T beta a b / (b - a) ^ 2 := by
      rw [htrace, htraceInt]
      rw [← hbaseB']
      rw [← hK']
      simp only [beta]
      field_simp [sub_ne_zero.mpr hab.ne']
      ring

end DifferentialGeometry.RicciFlow.Perelman
