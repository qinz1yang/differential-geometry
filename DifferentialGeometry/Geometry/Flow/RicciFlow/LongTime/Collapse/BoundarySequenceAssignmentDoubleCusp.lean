import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtConsequences
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInstApplications
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtDoubleCusp
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseZeroSublevelThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterExt

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_boundarySequenceAssignmentX_doubleCusp (K : ℕ) (hK : 10 ≤ K) (Kj : ℕ) {cadj : ℝ}
    (hcadj : 0 < cadj) :
    ∃ A : ℝ → ℝ, ∃ hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w,
    ∃ (Ξ : Fin 3 → ℝ → ℝ) (c Γ Sg cw : Fin 3 → ℝ) (χ : BoundaryChainThresholds),
      c 2 < cadj ∧ ∃ E : BoundaryEarlyChoicesX K hK A hA χ,
      ∃ S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar,
        (∀ n, (S.B n).count = 2) ∧
        ∃ V : ℝ, ∃ R : BoundaryRegisterOverX E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
          Nonempty (BoundaryMemberOutputX S n R) ∧
          BoundaryRegisterPremisesX E R (n + 1) ∧
          ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
            [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
            {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
            {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Kf : ℕ}
            (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ E.Λ E.β E.Δ E.σs Kf E.σc E.μ E.b E.s E.b'
              E.s' E.ε E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz) (x₀ : X),
            ∃ C : StageChainWithPlanes P Kj (fun j => Ξ j (Γ j)) Γ Sg χ.eg c cw, C.x₀ = x₀ := by
  obtain ⟨A, hApos, hseq⟩ := exists_doubleCusp_standing_sequence_ratio K
  have hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w := fun w _ _ => hApos w
  obtain ⟨Ξ, c, Γ, Sg, cw, χ, hc2, hchain⟩ := exists_chainThresholds_chainE Kj hcadj
  obtain ⟨E⟩ := nonempty_boundaryEarlyChoicesX K hK A hA χ
  have hδ := (bdryThresholds K hK A hA).δStar_pos
  obtain ⟨W, hW, g, B, hc, hvol, hder⟩ := hseq _ hδ
  let S : BoundaryStandingSequence K A (bdryThresholds K hK A hA).δStar :=
    ⟨_, hδ, le_rfl, W, hW, g, B, hvol, hder⟩
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignmentX E S
  refine ⟨A, hA, Ξ, c, Γ, Sg, cw, χ, hc2, E, S, hc, V, R, n₀, ?_⟩
  intro n hn
  refine ⟨hR n hn, ?_, ?_⟩
  · obtain ⟨h⟩ := hR n hn
    exact h.premises
  · exact hchain E R

end DifferentialGeometry.Geometry.Collapse
