import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCappedZeroModel
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyZeroCurvatureEdgeSections

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem exists_c14_assignment (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (Rq : LocalChartRequests) :
    ∃ P : LocalChartFamilyParameterAssignment Rq,
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
        ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, firstVolumeScale (g i) p P.w / 2 < ρ p ∧
          ρ p < 2 * firstVolumeScale (g i) p (P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3))) ∧
        Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (max 1 (Rq.Lmax P.β₂ P.Δ V)) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz) := by
  have hthr := threeSplittingExclusionThreshold_pos.{0, 0}
  obtain ⟨a₂, ha₂, h⟩ := eventually_nonempty_localChartFamily_with_zero_curvature_and_edge_sections K hK A hA
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = min Rq.γ (1 / 20) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγd]; exact lt_min Rq.γ_pos (by norm_num)
  have hγ1 : γ < 1 / 10 := by rw [hγd]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨β₀, hβ₀, -, h⟩ := h γ hγ hγ1
  obtain ⟨γc, hγcd⟩ : ∃ γc : ℝ, γc = min Rq.γc (1 / 200) := ⟨_, rfl⟩
  have hγc : 0 < γc := by rw [hγcd]; exact lt_min Rq.γc_pos (by norm_num)
  have hγc1 : γc < 1 / 100 := by rw [hγcd]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hβc : 0 < γc / 2000 := by positivity
  have hβcγ : γc / 2000 < γc / 1000 := by linarith
  obtain ⟨σ₀, hσ₀, Δ₀, -, h⟩ := h (γc / 2000) γc hβc hβcγ hγc hγc1
  obtain ⟨β₂, hβ₂d⟩ : ∃ β₂ : ℝ, β₂ = min (min β₀ Rq.β₂) (1 / 200) := ⟨_, rfl⟩
  have hβ₂ : 0 < β₂ := by rw [hβ₂d]; exact lt_min (lt_min hβ₀ Rq.β₂_pos) (by norm_num)
  have hβ₂β₀ : β₂ ≤ β₀ := by rw [hβ₂d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hβ₂R : β₂ ≤ Rq.β₂ := by rw [hβ₂d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hβ₂1 : β₂ < 1 / 100 := by rw [hβ₂d]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : ℝ,
      Δ = max (max Δ₀ Rq.Δ) (max (100 / β₂ + 1) (1008000 / (γc / 2000) ^ 2)) := ⟨_, rfl⟩
  have hΔβ₂ : 100 / β₂ < Δ := by
    rw [hΔd]
    exact (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hΔ₀Δ : Δ₀ ≤ Δ := by rw [hΔd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hΔR : Rq.Δ ≤ Δ := by rw [hΔd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hΔK : 1008000 / (γc / 2000) ^ 2 ≤ Δ := by
    rw [hΔd]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hΔpos : 0 < Δ := (by positivity : (0 : ℝ) < 100 / β₂).trans hΔβ₂
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, h⟩ := h β₂ Δ hβ₂ hβ₂β₀ hβ₂1 hΔβ₂ hΔ₀Δ
  obtain ⟨σc, hσcd⟩ : ∃ σc : ℝ, σc = min (min σ₀ (Rq.σc β₂ Δ)) (1 / 2) := ⟨_, rfl⟩
  have hσc : 0 < σc := by rw [hσcd]; exact lt_min (lt_min hσ₀ (Rq.σc_pos _ _)) (by norm_num)
  have hσcσ₀ : σc ≤ σ₀ := by rw [hσcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hσcR : σc ≤ Rq.σc β₂ Δ := by rw [hσcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσc1 : σc < 1 := by rw [hσcd]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min (Rq.ε β₂ Δ) (min (1 / 10 ^ 8) (γc / 16000)) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεd]; exact lt_min (Rq.ε_pos _ _) (lt_min (by norm_num) (by positivity))
  have hεR : ε ≤ Rq.ε β₂ Δ := by rw [hεd]; exact min_le_left _ _
  have hε8 : ε ≤ 1 / 10 ^ 8 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεγ : ε ≤ γc / 16000 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε < 1 / 100 := hε8.trans_lt (by norm_num)
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = min (Rq.μ β₂ Δ) (1 / 10 ^ 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμd]; exact lt_min (Rq.μ_pos _ _) (by norm_num)
  have hμR : μ ≤ Rq.μ β₂ Δ := by rw [hμd]; exact min_le_left _ _
  have hμ8 : μ ≤ 1 / 10 ^ 8 := by rw [hμd]; exact min_le_right _ _
  have hμ1 : μ ≤ 1 / 1000000 := hμ8.trans (by norm_num)
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = min τ₀ (min (Rq.τ β₂ Δ)
      (min ((ε ^ 2 / 5600) ^ 2) ((γc / 2000) ^ 2 / 10000))) := ⟨_, rfl⟩
  have hτ : 0 < τ := by
    rw [hτd]
    exact lt_min hτ₀ (lt_min (Rq.τ_pos _ _) (lt_min (by positivity) (by positivity)))
  have hττ₀ : τ ≤ τ₀ := by rw [hτd]; exact min_le_left _ _
  have hτR : τ ≤ Rq.τ β₂ Δ := by rw [hτd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτε : τ ≤ (ε ^ 2 / 5600) ^ 2 := by
    rw [hτd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτK : τ ≤ (γc / 2000) ^ 2 / 10000 := by
    rw [hτd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ := c14_tau_sqrt hε hτε
  obtain ⟨b', hb'd⟩ : ∃ b' : ℝ, b' = min (Rq.b' β₂ Δ)
      (min (1 / (2 * 1000000 * Δ)) (τ * Δ / (2 * 1000000000))) := ⟨_, rfl⟩
  have hb' : 0 < b' := by
    rw [hb'd]; exact lt_min (Rq.b'_pos _ _) (lt_min (by positivity) (by positivity))
  have hb'R : b' ≤ Rq.b' β₂ Δ := by rw [hb'd]; exact min_le_left _ _
  have hb'D : b' < 1 / (1000000 * Δ) := by
    refine c14_half_lt one_pos (by positivity) ?_
    rw [hb'd, ← mul_assoc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hb'E : b' < τ * Δ / 1000000000 := by
    refine c14_half_lt (by positivity) (by norm_num) ?_
    rw [hb'd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s', hs'd⟩ : ∃ s' : ℝ, s' = min (Rq.s' β₂ Δ)
      (min (1 / (2 * 1000000 * Δ)) (τ * Δ / (2 * 1000000000))) := ⟨_, rfl⟩
  have hs' : 0 < s' := by
    rw [hs'd]; exact lt_min (Rq.s'_pos _ _) (lt_min (by positivity) (by positivity))
  have hs'R : s' ≤ Rq.s' β₂ Δ := by rw [hs'd]; exact min_le_left _ _
  have hs'D : s' < 1 / (1000000 * Δ) := by
    refine c14_half_lt one_pos (by positivity) ?_
    rw [hs'd, ← mul_assoc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs'E : s' < τ * Δ / 1000000000 := by
    refine c14_half_lt (by positivity) (by norm_num) ?_
    rw [hs'd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = min (Rq.s β₂ Δ) (min (1 / 200) (min b' s' / (2 * 100000))) :=
    ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsd]
    exact lt_min (Rq.s_pos _ _) (lt_min (by norm_num) (div_pos (lt_min hb' hs') (by norm_num)))
  have hsR : s ≤ Rq.s β₂ Δ := by rw [hsd]; exact min_le_left _ _
  have hs1 : s < 1 / 100 := by
    rw [hsd]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hsm : s ≤ min b' s' / (2 * 100000) := by
    rw [hsd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hsb' : s < b' / 100000 :=
    c14_half_lt hb' (by norm_num) (hsm.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (by norm_num)))
  have hss' : s < s' / 100000 :=
    c14_half_lt hs' (by norm_num) (hsm.trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num)))
  obtain ⟨a₀, b₁, ha₀, hb₁, h⟩ := h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ1 hτ hττ₀ hθ hε8 hμ8 s b'
    s' hs hs1 hsb' hss' hb'D hs'D hb'E hs'E
  have hσ : 0 < min (min a₂ threeSplittingExclusionThreshold.{0, 0}) a₀ :=
    lt_min (lt_min ha₂ hthr) ha₀
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = min (Rq.Λ β₂ Δ) (min (1 / (10 ^ 12 * Δ))
      (min (γc / (4800000 * Δ)) (s' / (200000000 * Δ ^ 2)))) := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by
    rw [hΛd]
    exact lt_min (Rq.Λ_pos _ _) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hΛR : Λ ≤ Rq.Λ β₂ Δ := by rw [hΛd]; exact min_le_left _ _
  obtain ⟨hΛ1, hΛ2, hΛ3, hΛ4, hΛ5, hΛ6⟩ := c14_lambda (γc := γc) (Λ := Λ) (s' := s') hΔpos
    (by rw [hΛd]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [hΛd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [hΛd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hs'
  have hbudget := c14_sqrt_budget hγc hεγ hΔpos hΔK hΛ6 hτ.le hτK
  obtain ⟨w₀, hw₀, h⟩ := h _ hσ ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) Λ hΛ hΛ1 hΛ2 hΛ3 hbudget hΛ4
    hΛ5
  have hw : 0 < min (w₀ / 2) 1 := lt_min (by positivity) one_pos
  have hww : min (w₀ / 2) 1 < w₀ := (min_le_left _ _).trans_lt (by linarith)
  have hwπ : min (w₀ / 2) 1 < 4 * Real.pi / 3 :=
    (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  obtain ⟨bd₀, hbd₀, h⟩ := h _ hw hww hwπ
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = min (Rq.b β₂ Δ) (min (s / (2 * 100000)) (min (bc₀ / 2)
      (min (b₁ / 2) (min (bd₀ / 2) (1 / (200 * Δ)))))) := ⟨_, rfl⟩
  have hb : 0 < b := by
    rw [hbd]
    exact lt_min (Rq.b_pos _ _) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hbR : b ≤ Rq.b β₂ Δ := by rw [hbd]; exact min_le_left _ _
  have hbs : b < s / 100000 := by
    refine c14_half_lt hs (by norm_num) ?_
    rw [hbd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hbc : b < bc₀ := by
    rw [hbd]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (by linarith)
  have hbb₁ : b < b₁ := by
    rw [hbd]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))).trans_lt (by linarith)
  have hbbd : b < bd₀ := by
    rw [hbd]
    exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans_lt (by linarith)
  have hsource : 100 * Δ < b⁻¹ := by
    refine c14_b_inv hb hΔpos ?_
    rw [hbd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨σs, hσsd⟩ : ∃ σs : ℝ, σs = min (Rq.σs β₂ Δ) (1 / 100) := ⟨_, rfl⟩
  have hσs : 0 < σs := by rw [hσsd]; exact lt_min (Rq.σs_pos _ _) (by norm_num)
  have hσsR : σs ≤ Rq.σs β₂ Δ := by rw [hσsd]; exact min_le_left _ _
  have hσs1 : σs ≤ 1 / 100 := by rw [hσsd]; exact min_le_right _ _
  obtain ⟨b₀, hb₀, h⟩ := h b hb hbs hbc hbb₁ hsource hbbd σs (Rq.vs β₂ Δ) hσs hσs1
    (Rq.vs_pos _ _)
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min (Rq.ζ β₂ Δ) (1 / 2) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; exact lt_min (Rq.ζ_pos _ _) (by norm_num)
  have hζR : ζ ≤ Rq.ζ β₂ Δ := by rw [hζd]; exact min_le_left _ _
  have hζ1 : ζ < 1 := by rw [hζd]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨β₁, hβ₁d⟩ : ∃ β₁ : ℝ, β₁ = min (b₀ / 2) (min (ζ / 2) (Rq.β₁ β₂ Δ)) := ⟨_, rfl⟩
  have hβ₁ : 0 < β₁ := by
    rw [hβ₁d]; exact lt_min (by positivity) (lt_min (by positivity) (Rq.β₁_pos _ _))
  have hβ₁b₀ : β₁ < b₀ := by rw [hβ₁d]; exact (min_le_left _ _).trans_lt (by linarith)
  have hβ₁ζ : β₁ < ζ := by
    rw [hβ₁d]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hβ₁R : β₁ ≤ Rq.β₁ β₂ Δ := by
    rw [hβ₁d]; exact (min_le_right _ _).trans (min_le_right _ _)
  let β : ℕ → ℝ := fun n =>
    if n = 2 then β₂ else if n = 3 then threeSplittingExclusionThreshold.{0, 0} else β₁
  have hβ2 : β 2 = β₂ := by simp [β]
  have hβ1 : β 1 = β₁ := by simp [β]
  have hβ3 : β 3 = threeSplittingExclusionThreshold.{0, 0} := by simp [β]
  obtain ⟨εr, δ', Λz, hεr, hεr4, hεrcap, -, hΛz, h⟩ := h β hβ2 (hβ1 ▸ hβ₁) (hβ1 ▸ hβ₁b₀)
    (hβ1 ▸ hβ₁ζ.trans hζ1) hβ3.le ζ (Rq.cap β₂ Δ) (hβ1 ▸ hβ₁ζ) hζ1 (Rq.cap_pos _ _)
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = max (20 * Λz) (Rq.T β₂ Δ) := ⟨_, rfl⟩
  have hTΛ : 20 * Λz ≤ T := by rw [hTd]; exact le_max_left _ _
  have hT : 0 < T := (by positivity : (0 : ℝ) < 20 * Λz).trans_le hTΛ
  have hTR : Rq.T β₂ Δ ≤ T := by rw [hTd]; exact le_max_right _ _
  obtain ⟨e, hed⟩ : ∃ e : ℝ, e = min (Rq.e β₂ Δ) (1 / 80) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hed]; exact lt_min (Rq.e_pos _ _) (by norm_num)
  have heR : e ≤ Rq.e β₂ Δ := by rw [hed]; exact min_le_left _ _
  have he1 : e < 1 / 40 := by rw [hed]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hfin := h T hT hTΛ e he he1
  refine ⟨{
    γ := γ
    βc := γc / 2000
    γc := γc
    β₂ := β₂
    Δ := Δ
    σc := σc
    ε := ε
    μ := μ
    τ := τ
    s := s
    b' := b'
    s' := s'
    Λ := Λ
    w := min (w₀ / 2) 1
    b := b
    σs := σs
    vs := Rq.vs β₂ Δ
    β := β
    ζ := ζ
    cap := Rq.cap β₂ Δ
    εr := εr
    Λz := Λz
    T := T
    e := e
    γ_le := by rw [hγd]; exact min_le_left _ _
    γc_le := by rw [hγcd]; exact min_le_left _ _
    β₂_le := hβ₂R
    Δ_ge := hΔR
    σc_le := hσcR
    ε_le := hεR
    μ_le := hμR
    τ_le := hτR
    s_le := hsR
    b'_le := hb'R
    s'_le := hs'R
    Λ_le := hΛR
    b_le := hbR
    σs_le := hσsR
    vs_le := le_rfl
    β₁_le := hβ1 ▸ hβ₁R
    ζ_le := hζR
    cap_eq := rfl
    εr_lt_cap := hεrcap
    T_ge := hTR
    e_le := heR
    γ_pos := hγ
    γ_lt := hγ1
    βc_pos := hβc
    βc_lt := hβcγ
    γc_pos := hγc
    γc_lt := hγc1
    β_two := hβ2
    β₂_pos := hβ₂
    β₂_lt := hβ₂1
    Δ_gt := hΔβ₂
    σc_pos := hσc
    ε_pos := hε
    ε_le8 := hε8
    μ_pos := hμ
    μ_le8 := hμ8
    τ_pos := hτ
    s_pos := hs
    b'_lt := hb'D
    s'_lt := hs'D
    s_lt_b' := hsb'
    s_lt_s' := hss'
    Λ_pos := hΛ
    ΔΛ_le := hΛ5
    w_pos := hw
    b_pos := hb
    b_lt := hbs
    b_inv := hsource
    σs_pos := hσs
    σs_le_one := hσs1
    vs_pos := Rq.vs_pos _ _
    β₁_pos := hβ1 ▸ hβ₁
    β₁_lt := hβ1 ▸ hβ₁ζ
    ζ_lt := hζ1
    β_three := hβ3.le
    εr_pos := hεr
    εr_lt := hεr4
    Λz_pos := hΛz
    T_Λz := hTΛ
    e_pos := he
    e_lt := he1 }, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, -, hV⟩ := hfin X g hmetric α hα hstand hder hor
  exact ⟨V, hTV, δ, hδ, hV (max 1 (Rq.Lmax β₂ Δ V)) (lt_max_of_lt_left one_pos)⟩

end DifferentialGeometry.Geometry.Collapse
