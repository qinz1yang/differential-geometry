module

public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateLowerBound
public import DifferentialGeometry.Geometry.Fibration.StageChainRoughData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem clm_fderiv_of_left_inverse {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (pr : H →L[ℝ] E) {Φ : E → H} {a : E}
    (hΦ : DifferentiableAt ℝ Φ a) (hid : ∀ b, pr (Φ b) = b) (y : E) :
    pr (fderiv ℝ Φ a y) = y := by
  let g : E → E := fun b => pr (Φ b)
  have hg : ContinuousAt g a := pr.continuous.continuousAt.comp (hΦ.continuousAt)
  have hleft : HasFDerivAt g (ContinuousLinearMap.id ℝ E) a := by
    simpa using (HasFDerivAt.of_comp_of_leftInverse
      (f := fun x : E => x) (f' := ContinuousLinearMap.id ℝ E)
      (g := g) (h := fun x : E => x) (h' := ContinuousLinearMap.id ℝ E)
      hg (hasFDerivAt_id (g a)) (hasFDerivAt_id a)
      (by filter_upwards with b; exact hid b) (fun x => rfl))
  have hchain : HasFDerivAt g (pr.comp (fderiv ℝ Φ a)) a :=
    pr.hasFDerivAt.comp a hΦ.hasFDerivAt
  have hEq : pr.comp (fderiv ℝ Φ a) = ContinuousLinearMap.id ℝ E :=
    hchain.unique hleft
  exact congrArg (fun L : E →L[ℝ] E => L y) hEq

theorem retained_coordinate_of_pp_rescaled {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : V →L[ℝ] H) (Bf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (L : Submodule ℝ H) {ci cj e Ω : ℝ} (hci : 0 < ci) (hcj : 0 < cj) (he : 0 ≤ e)
    (hsurj : Surjective (L.orthogonalProjectionOnto.comp (ci⁻¹ • A)))
    (hnorm : ∀ v, ‖ci⁻¹ • A v - (L.orthogonalProjectionOnto.comp (ci⁻¹ • A) v : H)‖ ≤
      e * Real.sqrt (ci⁻¹ ^ 2 * Bf v v))
    (hlow : ∀ v, (∀ k, L.orthogonalProjectionOnto.comp (ci⁻¹ • A) k = 0 → Bf v k = 0) →
      1 / 2 * Real.sqrt (ci⁻¹ ^ 2 * Bf v v) ≤ ‖L.orthogonalProjectionOnto.comp (ci⁻¹ • A) v‖)
    (pr : H →L[ℝ] E) (hpr : ‖pr‖ ≤ 1) (Tm : E →L[ℝ] H) (hprT : ∀ y, pr (Tm y) = y)
    (hT : ∀ y, ‖Tm y‖ ≤ Ω * ‖y‖) (Aη : V →L[ℝ] E)
    (hrough : ∀ w, ‖cj⁻¹ • A w - Tm (Aη w)‖ ≤ e * Real.sqrt (cj⁻¹ ^ 2 * Bf w w))
    (hΩ : 1 ≤ Ω) (hsmall : 8 * e * (1 + Ω) ≤ 1) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖pr v‖ :=
  DifferentialGeometry.Analysis.retained_coordinate_of_pp_rescaled
    (A := A) (Bf := Bf) hBpos L hci hcj he hsurj hnorm hlow pr hpr Tm hprT hT Aη hrough hΩ hsmall

theorem exists_ball_extension {E Y : Type*} [NormedAddCommGroup E] [TopologicalSpace Y]
    {r : ℝ} (y₀ : Y) (sec : ball (0 : E) r → Y) (hsec : Continuous sec) :
    ∃ secE : E → Y, ContinuousOn secE (ball 0 r) ∧
      ∀ b (hb : b ∈ ball (0 : E) r), secE b = sec ⟨b, hb⟩ := by
  classical
  refine ⟨fun b => if hb : b ∈ ball (0 : E) r then sec ⟨b, hb⟩ else y₀, ?_, fun b hb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hsec using 1
    funext b
    exact dite_eq_left b.2
  · exact dite_eq_left hb

theorem hgraph {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ}
    {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P) (u : H →L[ℝ] E) (x : S)
    {m : ℝ} (hm : ∀ v ∈ P x, m * ‖v‖ ≤ ‖u v‖) (hεm : ε / 3 < m)
    (hdim : Module.finrank ℝ (P x) = Module.finrank ℝ E) :
    ∃ (R₀ m' sl : ℝ) (L : Submodule ℝ H) (g : L → Lᗮ), (∀ v' ∈ L, m' * ‖v'‖ ≤ ‖u v'‖) ∧
      sl < m' ∧ Module.finrank ℝ L = Module.finrank ℝ E ∧ ContDiffOn ℝ ∞ g (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ sl) ∧
      O.zeroSet ∩ ball (x : H) (3 * ε⁻¹ * r x) =
        {z | ∃ t ∈ ball (0 : L) R₀, z = (x : H) + orthogonalCoordinateSum L (t, g t)} ∩
          ball (x : H) (3 * ε⁻¹ * r x) := by
  have hr : 0 < r x := O.radius_pos x x.2
  refine ⟨4 * ε⁻¹ * r x, m, ε / 3, P x, O.g x, hm, hεm, hdim, O.graph_smooth x,
    fun t ht => norm_fderiv_le_of_iteratedFDeriv_one (O.g x) hr
      (O.graph_jets x t ht 1 (by omega)), O.graph_eq x⟩

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem os_small {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}
    (R : RoughStratumCharts C) (st : Fin 3) : 8 * eg st * (1 + gafGraphOmega) ≤ 1 := by
  have hΩ := one_le_gafGraphOmega
  have he : 0 ≤ eg st := (C.numbers.1 st).2.2.2
  have h := (R.os st).2.2
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg he (sub_nonneg.mpr hΩ)]

end StageChain

end DifferentialGeometry.Geometry.Collapse
