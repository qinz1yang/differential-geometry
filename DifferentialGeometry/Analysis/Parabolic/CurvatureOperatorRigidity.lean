module

public import DifferentialGeometry.Analysis.Parabolic.CurvatureOperatorRank

@[expose] public section

set_option autoImplicit false

noncomputable section

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open CovariantDerivative
open PositiveSystem
open scoped ContDiff _root_.Manifold InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

universe uE uH uM uF uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace Real (V x)]
  [∀ x, FiniteDimensional Real (V x)]
  [FiberBundle F V] [VectorBundle Real F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [CompleteSpace E] in
theorem positive_time_rank_spreading
    [I.Boundaryless] [ConnectedSpace M] [Nonempty M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : Real} (hT : 0 < T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    (hAsymm : ∀ t x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank Real F →
      ContinuousOn (fun p : Real × M =>
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Set.prod (Icc 0 T) (Set.univ : Set M)))
    (hA_bound : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hreactionLip : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[Real] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        IsConnected (interior Kset) →
        HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc 0 T,
      G.connection q = DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) (G.metric q))
    (hAt : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank Real (A t x).range =
        Module.finrank Real (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t => Module.finrank Real (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank Real (A s x).range =
            Module.finrank Real (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank Real (A t x).range = q := by
  exact PositiveSystem.finrank_range_spatially_constant_and_locally_constant_of_local_dirichlet_solution_exists
    (I := I) G cov hcov hT A hAsymm hApos hphiCont hA_bound X reaction
    hreactionNull hreactionLip hdirichlet hGconn hAt hevolution

omit [CompleteSpace E] [∀ x, FiniteDimensional Real (V x)] in
theorem positive_time_kernel_rigidity
    (g : Real → SmoothRiemannianMetric I M)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    {a b : Real}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) (Set.prod (Ioo a b) (Set.univ : Set M)))
    (q : Nat) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank Real (A t x).range = q)
    (hAsymm : ∀ t ∈ Ioo a b, ∀ x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hAt : ∀ t ∈ Ioo a b, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    And
      (∀ p ∈ Set.prod (Ioo a b) (Set.univ : Set M),
        ∃ (U : Set (Real × M)) (w : Fin (Module.finrank Real F - q) →
          (p : Real × M) → V p.2),
          And (IsOpen U)
            (And (p ∈ U)
              (And (U ⊆ Set.prod (Ioo a b) (Set.univ : Set M))
                (And (∀ z ∈ U, LinearIndependent Real (w · z))
                  (And (∀ z ∈ U,
                    Submodule.span Real (Set.range (w · z)) = (A z.1 z.2).ker)
                    (∀ i, ContMDiffOn (𝓘(Real, Real).prod I)
                      ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                      (fun z => TotalSpace.mk' F z (w i z) : Real × M →
                        TotalSpace F ((ContMDiffMap.snd :
                          C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U))))))
      (And
        (∀ t ∈ Ioo a b,
          IsCovariantlyInvariantSubmoduleFamily (cov t)
            (fun x => (A t x).ker))
        (And
          (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
            inner Real (reaction t x (A t x) v) v = 0)
          (And
            (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
              deriv (fun s => A s x) t v = reaction t x (A t x) v)
            (∀ t ∈ Ioo a b,
              ∀ (w : (p : Real × M) → V p.2) {U : Set (Real × M)},
                IsOpen U → ∀ {x}, (t, x) ∈ U →
                ContMDiffOn (𝓘(Real, Real).prod I)
                  ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                  (fun p => TotalSpace.mk' F p (w p) : Real × M →
                    TotalSpace F ((ContMDiffMap.snd :
                      C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U →
                (∀ p ∈ U, A p.1 p.2 (w p) = 0) →
                And (A t x (deriv (fun s => w (s, x)) t) =
                    -reaction t x (A t x) (w (t, x)))
                  (deriv (fun s => A s x) t (w (t, x)) =
                    reaction t x (A t x) (w (t, x))))))) := by
  exact PositiveSystem.kernel_rigidity_of_constant_range_rank
    (I := I) g cov hcov A hAspace q hrange hAsymm hApos X reaction
      hreactionNull hAt hevolution

end DifferentialGeometry.Analysis.Parabolic
