module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtConsequences
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundarySequenceRegister

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

structure BoundaryEarlyWithChoice (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) : Type where
  choice : Ch
  χ : Collapse.BoundaryChainThresholds
  eg_eq : χ.eg = egOf choice
  θ : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1 / 100
  θ_le : θ ≤ χ.ϑ₀
  splittingMargin : ℝ
  splittingMargin_pos : 0 < splittingMargin
  splittingMargin_lt : splittingMargin < 1 / 1000000
  early : Collapse.BoundaryEarlyChainScale (bdryThresholdsAugmented K hK A hA θ splittingMargin) θ splittingMargin χ
  ϑmin_eq : early.ϑmin = θ

theorem exists_boundary_early_choice (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : Collapse.BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ Collapse.threeSplittingExclusionThreshold.{0, 0})
    (Rq : Collapse.LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ ∃ P : Collapse.LocalChartFamilyParameters, Rq.toStagedRequests.Meets P ∧
        EW.early.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨E, hEϑ, P, hM, hEP⟩ := Collapse.exists_boundaryEarlyChainScale_of_requests
    (bdryThresholdsAugmented K hK A hA θ νBA) hθ hθ1 hν3 χ hθχ Rq
  exact ⟨⟨c, χ, heg, θ, hθ, hθ1, hθχ, νBA, hν, hν1, E, hEϑ⟩, rfl, rfl, rfl, rfl, P, hM, hEP⟩

theorem exists_boundaryEarlyWithChoice (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : Collapse.BoundaryChainThresholds) (heg : χ.eg = egOf c) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ := by
  have hν3 : 3 * min χ.ν (1 / 2000000) ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} := by
    linarith [χ.three_ν_le, min_le_left χ.ν (1 / 2000000)]
  obtain ⟨EW, hc, hχ, -, -, -⟩ := exists_boundary_early_choice K hK A hA egOf c χ heg
    (θ := min (1 / 200) χ.ϑ₀) (νBA := min χ.ν (1 / 2000000)) (lt_min (by norm_num) χ.ϑ₀_pos)
    ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _)
    (lt_min χ.ν_pos (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num)) hν3
    Collapse.LocalChartFamilyCollarScaleToleranceBounds.trivial
  exact ⟨EW, hc, hχ⟩

theorem exists_boundarySequenceAssignment_of_early_choice_satisfying_late_requests {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar)
    (Rq : Collapse.BoundaryLateRequests) :
    ∃ V : ℝ, EW.early.T ≤ V ∧ ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V,
      Rq.Lmax V R.δlocal ≤ R.Lmax ∧ R.βd ≤ Rq.βd V R.δlocal R.Lmax ∧
      R.εN ≤ Rq.εN V R.δlocal R.Lmax ∧ Rq.H V R.δlocal R.Lmax R.βd R.εN ≤ R.Hd ∧
      R.rd ≤ Rq.rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → Collapse.BoundaryMemberOutputWithChainScale Sq m R :=
  exists_boundarySequenceAssignmentX_of_augmented_thresholds_satisfying_late_requests EW.θ_pos (EW.θ_lt.trans (by norm_num))
    EW.splittingMargin_pos EW.splittingMargin_lt EW.early Sq Rq

theorem exists_boundarySequenceAssignment_of_early_choice {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V, ∃ n₀ : ℕ, ∀ m, n₀ ≤ m →
      Collapse.BoundaryMemberOutputWithChainScale Sq m R :=
  exists_boundarySequenceAssignmentX_of_augmented_thresholds EW.θ_pos (EW.θ_lt.trans (by norm_num)) EW.splittingMargin_pos
    EW.splittingMargin_lt EW.early Sq

theorem exists_boundarySequenceAssignment_of_early_choice_and_supply {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V, ∃ n₀ : ℕ, ∀ m, n₀ ≤ m →
      (Collapse.BoundaryMemberOutputX Sq m R.toBoundaryRegisterOverX ∧
        Collapse.BoundaryCollarLinearCompletion (Sq.W m) (Sq.g m) K A (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1))
          (Sq.B m) ((m + 1 : ℕ) : ℝ) EW.early.Λ EW.early.w EW.early.β EW.early.Δ EW.early.σs
          EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε
          EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e
          EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz R.βd R.εN EW.θ) ∧
      (∀ oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3,
        Nonempty (Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ
          EW.early.σs EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s'
          EW.early.ε EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr
          EW.early.e EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
          (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM)) ∧
      Collapse.BoundaryRegisterPremisesX EW.early.toBoundaryEarlyOverX
        R.toBoundaryRegisterOverX (m + 1) ∧
      EW.θ < 1 / 100 ∧ EW.early.ϑmin = EW.θ := by
  obtain ⟨V, R, n₀, hR⟩ := exists_boundarySequenceAssignment_of_early_choice EW Sq
  exact ⟨V, R, n₀, fun m hm => ⟨hR m hm, fun oM => (hR m hm).supply oM,
    (hR m hm).premises, EW.θ_lt, EW.ϑmin_eq⟩⟩

theorem nonempty_boundaryEarlyWithChoice_closedChi (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (Kj : ℕ) {cadj : ℝ}
    (hcadj : 0 < cadj) :
    ∃ χ : Collapse.BoundaryChainThresholds,
      ∃ EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => e),
        EW.choice = χ.eg ∧ EW.χ = χ := by
  obtain ⟨-, -, -, -, -, χ, -, -⟩ := Collapse.exists_chainThresholds_chainE Kj hcadj
  obtain ⟨EW, hc, hχ⟩ :=
    exists_boundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => e) χ.eg χ rfl
  exact ⟨χ, EW, hc, hχ⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
