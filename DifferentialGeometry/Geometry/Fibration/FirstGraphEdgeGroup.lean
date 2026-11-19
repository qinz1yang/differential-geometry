module

public import DifferentialGeometry.Geometry.Fibration.FirstGraphModel
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import DifferentialGeometry.Geometry.Fibration.FirstGraphTags
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.CompositionBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Network

variable {ι : Type*} [Fintype ι]

theorem tcpNetwork_some_apply (Δ : ℝ) (s : ι → ℝ) (v : EuclideanSpace ℝ (Option ι)) (j : ι) :
    tcpNetwork Δ s v (some j) =
      (edgeCoordinateProfile (Δ⁻¹ * v (some j)) * edgeHeightProfile (Δ⁻¹ * v none)) •
        WithLp.toLp 2 (s j * v (some j), s j) :=
  rfl

theorem tcpNetwork_none_apply (Δ : ℝ) (s : ι → ℝ) (v : EuclideanSpace ℝ (Option ι)) :
    tcpNetwork Δ s v none =
      (cgpEdgeH (Δ⁻¹ * v none) * edgeSumProfile (∑ j, edgeCoordinateProfile (Δ⁻¹ * v (some j)) *
        edgeHeightProfile (Δ⁻¹ * v none))) • WithLp.toLp 2 (1 * v none, 1) :=
  rfl

theorem norm_tcpNetwork_le {Δ : ℝ} (hΔ : 1 ≤ Δ) (s : ι → ℝ) (hs : ∀ j, s j ∈ Icc (1 / 2) 2)
    (y : EuclideanSpace ℝ (Option ι)) :
    ‖tcpNetwork Δ s y‖ ≤ 20 * Real.sqrt ((Fintype.card ι : ℝ) + 1) * Δ := by
  obtain ⟨hP, -, -, -, hprof⟩ := tcpProfileBound_spec
  have hf := hprof edgeCoordinateProfile (by simp)
  have hg := hprof edgeHeightProfile (by simp)
  have hh := hprof cgpEdgeH (by simp)
  have hc := hprof edgeSumProfile (by simp)
  have hb := jointCutoffNetwork_bounds (edgeProfiles_contDiff.1.of_le (by simp))
    (edgeProfiles_contDiff.2.1.of_le (by simp)) (cgpEdgeH_contDiff.of_le (by simp))
    (edgeProfiles_contDiff.2.2.2.of_le (by simp)) hΔ hP
    (fun y => (edgeProfiles_mem_Icc y).1) (fun y => (edgeProfiles_mem_Icc y).2.1)
    cgpEdgeH_mem_Icc (fun y => (edgeProfiles_mem_Icc y).2.2.2)
    hf.1 hg.1 hh.1 hc.1 hf.2 hg.2 hh.2 hc.2 edgeProfiles_support.1 tsupport_cgpEdgeH_subset
    s hs (fun j => EuclideanSpace.proj (some j)) (EuclideanSpace.proj none)
    (fun j => EuclideanSpace.norm_euclideanProj_le _) (EuclideanSpace.norm_euclideanProj_le _) y
  exact hb.1

theorem tcp_networkBlock_bounds {Δ : ℝ} (hΔ : 1 ≤ Δ) (s : ι → ℝ)
    (hs : ∀ j, s j ∈ Icc (1 / 2) 2) (hcard : (Fintype.card ι : ℝ) ≤ activeSupportBound)
    (o : Option ι) (y : EuclideanSpace ℝ (Option ι)) :
    ‖fderiv ℝ (fun v => blockLift (tcpNetwork Δ s v o)) y‖ ≤ tcpBlockBound ∧
      ‖fderiv ℝ (fderiv ℝ (fun v => blockLift (tcpNetwork Δ s v o))) y‖ ≤ tcpBlockBound := by
  have hP := tcpProfileBound_spec.1
  have hN1 := one_le_activeSupportBound
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set NB : ℝ := activeSupportBound with hNB
  have hK : 10 * (n + 1) ^ 2 * tcpProfileBound ^ 3 ≤ tcpNetworkK := by
    rw [tcpNetworkK]
    have h3 : 0 ≤ tcpProfileBound ^ 3 := by positivity
    have h2 : (n + 1) ^ 2 ≤ (NB + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hK0 : 0 ≤ 10 * (n + 1) ^ 2 * tcpProfileBound ^ 3 := by positivity
  have hKs : 0 ≤ tcpNetworkK := hK0.trans hK
  have hsq : Real.sqrt (n + 1) ≤ Real.sqrt (NB + 1) := Real.sqrt_le_sqrt (by linarith)
  set BW : ℝ := Real.sqrt (NB + 1) * (2 + 20 * tcpNetworkK) +
    24 * Real.sqrt (NB + 1) * tcpNetworkK with hBW
  have hBW0 : 0 ≤ BW := by positivity
  have hW1 : ∀ y, ‖fderiv ℝ (tcpNetwork Δ s) y‖ ≤ BW := by
    intro y
    refine (tcpNetwork_bounds hΔ s hs y).1.trans ?_
    have : Real.sqrt (n + 1) * (2 + 20 * (10 * (n + 1) ^ 2 * tcpProfileBound ^ 3)) ≤
        Real.sqrt (NB + 1) * (2 + 20 * tcpNetworkK) :=
      mul_le_mul hsq (by linarith) (by positivity) (Real.sqrt_nonneg _)
    have h0 : 0 ≤ 24 * Real.sqrt (NB + 1) * tcpNetworkK := by positivity
    linarith
  have hW2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (tcpNetwork Δ s)) y‖ ≤ BW := by
    intro y
    refine (tcpNetwork_bounds hΔ s hs y).2.trans ?_
    have hΔ0 : 0 < Δ := by linarith
    have h1 : 24 * Real.sqrt (n + 1) * (10 * (n + 1) ^ 2 * tcpProfileBound ^ 3) / Δ ≤
        24 * Real.sqrt (n + 1) * (10 * (n + 1) ^ 2 * tcpProfileBound ^ 3) := by
      rw [div_le_iff₀ hΔ0]
      have : 0 ≤ 24 * Real.sqrt (n + 1) * (10 * (n + 1) ^ 2 * tcpProfileBound ^ 3) := by
        positivity
      nlinarith
    have h2 : 24 * Real.sqrt (n + 1) * (10 * (n + 1) ^ 2 * tcpProfileBound ^ 3) ≤
        24 * Real.sqrt (NB + 1) * tcpNetworkK :=
      mul_le_mul (by linarith) hK hK0 (by positivity)
    have h0 : 0 ≤ Real.sqrt (NB + 1) * (2 + 20 * tcpNetworkK) := by positivity
    linarith
  have hge := tcpBlockBound_ge.2
  have hBWle : BW ≤ tcpBlockBound := by
    have h4 : BW ≤ 4 * (NB + 1) * BW := by
      have : 1 ≤ 4 * (NB + 1) := by linarith
      nlinarith
    linarith
  have hcomp : (fun v => blockLift (tcpNetwork Δ s v o)) =
      (blockLift.comp (PiLp.proj 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) o)) ∘
        tcpNetwork Δ s := rfl
  have hLn : ‖blockLift.comp (PiLp.proj 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) o)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hp : ‖(PiLp.proj 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) o :
        PiLp 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) →L[ℝ] WithLp 2 (ℝ × ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact PiLp.norm_apply_le x o
    nlinarith [norm_blockLift_le, norm_nonneg blockLift,
      norm_nonneg (PiLp.proj 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) o :
        PiLp 2 (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) →L[ℝ] WithLp 2 (ℝ × ℝ))]
  rw [hcomp]
  exact clm_comp_bounds _ hLn ((contDiff_tcpNetwork Δ s).of_le (by simp))
    (fun y => (hW1 y).trans hBWle) (fun y => (hW2 y).trans hBWle) y

theorem contDiff_tcpNetworkBlock (Δ : ℝ) (s : ι → ℝ) (o : Option ι) :
    ContDiff ℝ ∞ (fun v => blockLift (tcpNetwork Δ s v o)) :=
  blockLift.contDiff.comp
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Option ι => WithLp 2 (ℝ × ℝ)) o).contDiff.comp
      (contDiff_tcpNetwork Δ s))

end Network

section Actual

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

def tcpEdge (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (y : X) :
    EuclideanSpace ℝ (Option Se) :=
  WithLp.toLp 2 (fun o => Option.elim o (τ y) fun k => L.edge.coord k.1.1 y)

theorem edgeNetworkInput_some (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (y : X) (k : Se) :
    tcpEdge L Se τ y (some k) = L.edge.coord k.1.1 y :=
  rfl

theorem edgeNetworkInput_none (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (y : X) :
    tcpEdge L Se τ y none = τ y :=
  rfl

def tcpEdgeLinear (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (Bτ : ℝ² →L[ℝ] ℝ) : ℝ² →L[ℝ] EuclideanSpace ℝ (Option Se) :=
  tcpEdgeRows (fun q : Option Se => Option.elim q Bτ fun j : Se => A1 (.inr (.inr (.inl j.1))))

def tcpEdgeOffset (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (c1 : GlobalBlockIndex L Z → ℝ) (cτ : ℝ) :
    EuclideanSpace ℝ (Option Se) :=
  WithLp.toLp 2 (fun q : Option Se => Option.elim q cτ fun j : Se => c1 (.inr (.inr (.inl j.1))))

theorem tcpEdgeInput_eq_affine
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (a : ℝ²) :
    tcpEdgeInput L Z Se A1 c1 Bτ cτ a = tcpEdgeLinear L Z Se A1 Bτ a + tcpEdgeOffset L Z Se c1 cτ :=
  rfl

theorem edge_block_eq_network
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) {i y : X}
    (j : L.edge.finite_centres.toFinset) (hj : j ∈ Se)
    (hy : L.edge.cutoff j.1 y =
      edgeCoordinateProfile (L.edge.coord j.1 y / Δ) * edgeHeightProfile (τ y / Δ)) :
    cgpGlobalMap L Z y (.inr (.inr (.inl j))) =
      ρ i • blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) (tcpEdge L Se τ y)
        (some ⟨j, hj⟩)) := by
  have hri := hρ i
  set φ := edgeCoordinateProfile (L.edge.coord j.1 y / Δ) * edgeHeightProfile (τ y / Δ) with hφ
  change WithLp.toLp 2 ((ρ j.1 * L.edge.cutoff j.1 y) • planeAxis (L.edge.coord j.1 y),
    ρ j.1 * L.edge.cutoff j.1 y) = _
  rw [hy, tcpNetwork_some_apply, edgeNetworkInput_some, edgeNetworkInput_none,
    scalar_block_eq (ρ i) (ρ j.1) φ (L.edge.coord j.1 y) hri.ne']
  congr 2
  rw [← div_eq_inv_mul, ← div_eq_inv_mul]
  change WithLp.toLp 2 (φ * (ρ j.1 / ρ i * L.edge.coord j.1 y), ρ j.1 / ρ i * φ) =
    WithLp.toLp 2 (φ * (ρ j.1 / ρ i * L.edge.coord j.1 y), φ * (ρ j.1 / ρ i))
  rw [mul_comm (ρ j.1 / ρ i) φ]

theorem cgpEdgeSum_eq_network
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) {y : X}
    (hcut : ∀ k ∈ Se, L.edge.cutoff k.1 y =
      edgeCoordinateProfile (L.edge.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ k ∉ Se, L.edge.cutoff k.1 y = 0) :
    cgpEdgeSum L y = ∑ k : Se, edgeCoordinateProfile (Δ⁻¹ * tcpEdge L Se τ y (some k)) *
      edgeHeightProfile (Δ⁻¹ * tcpEdge L Se τ y none) := by
  classical
  unfold cgpEdgeSum
  rw [← Finset.sum_subset (Finset.subset_univ Se) (fun k _ hk => hoff k hk)]
  rw [← Finset.sum_coe_sort Se]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcut k.1 k.2, edgeNetworkInput_some, edgeNetworkInput_none, div_eq_inv_mul, div_eq_inv_mul]

theorem edgeSumProfile_eq_cfsRamp (u : ℝ) :
    edgeSumProfile u = cfsRamp edgeTransition (1 / 2) 1 u := by
  rw [edgeSumProfile, descendingIntervalProfile_eq_one_sub_cfsRamp, sub_sub_cancel]

theorem edgeMarker_block_eq_network
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) {i y : X}
    (hcut : ∀ k ∈ Se, L.edge.cutoff k.1 y =
      edgeCoordinateProfile (L.edge.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ k ∉ Se, L.edge.cutoff k.1 y = 0)
    (hτ : τ y = cgpHeight L y ∨ (τ y = 0 ∧ cgpEdgeMarker L y = 0)) :
    cgpGlobalMap L Z y (cgpEdgeTag L Z) =
      (ρ i * (ρ y / ρ i)) • blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
        (tcpEdge L Se τ y) none) := by
  have hri := hρ i
  have hR : ρ i * (ρ y / ρ i) = ρ y := by field_simp
  rw [hR, tcpNetwork_none_apply, edgeNetworkInput_none]
  set z := cgpEdgeH (Δ⁻¹ * τ y) * edgeSumProfile (∑ k : Se,
    edgeCoordinateProfile (Δ⁻¹ * tcpEdge L Se τ y (some k)) *
      edgeHeightProfile (Δ⁻¹ * τ y)) with hz
  have hsm : ∀ (c : ℝ) (u : ℝ²) (t : ℝ),
      c • (WithLp.toLp 2 (u, t) : WithLp 2 (ℝ² × ℝ)) = WithLp.toLp 2 (c • u, c * t) :=
    fun c u t => rfl
  have hrhs : ρ y • blockLift (z • WithLp.toLp 2 (1 * τ y, (1 : ℝ))) =
      WithLp.toLp 2 ((ρ y * z) • planeAxis (τ y), ρ y * z) := by
    change ρ y • blockLift (WithLp.toLp 2 (z * (1 * τ y), z * 1)) = _
    rw [blockLift_apply, hsm, planeAxis_apply, planeAxis_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_smul]
    ring_nf
  rw [hrhs]
  change WithLp.toLp 2 ((ρ y * cgpEdgeMarker L y) • planeAxis (cgpHeight L y),
    ρ y * cgpEdgeMarker L y) = _
  rcases hτ with hτ | ⟨hτ0, hm⟩
  · have hmz : cgpEdgeMarker L y = z := by
      rw [cgpEdgeMarker, hz, cgpEdgeSum_eq_network L Se τ hcut hoff, edgeNetworkInput_none,
        edgeSumProfile_eq_cfsRamp, ← hτ, div_eq_inv_mul]
    rw [hmz, hτ]
  · have hz0 : z = 0 := by
      rw [hz, hτ0, mul_zero, cgpEdgeH_eq_zero_of_le (by norm_num), zero_mul]
    rw [hm, hz0, mul_zero, zero_smul, zero_smul]

theorem mvfderiv_edgeNetworkInput_apply
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) {x : X}
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (tcpEdge L Se τ) x)
    (w : TangentSpace 𝓘(ℝ, E3) x) (q : Option Se) :
    mvfderiv 𝓘(ℝ, E3) (tcpEdge L Se τ) x w q =
      mvfderiv 𝓘(ℝ, E3) (fun y => tcpEdge L Se τ y q) x w := by
  have h := DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hV
    ((EuclideanSpace.proj q : EuclideanSpace ℝ (Option Se) →L[ℝ] ℝ).hasFDerivAt) w
  exact h.symm

theorem contMDiffAt_tcpEdge
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) {x : X}
    (hτ : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ τ x)
    (hc : ∀ k ∈ Se, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.edge.coord k.1) x) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) ∞ (tcpEdge L Se τ) x := by
  have hpi : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, Option Se → ℝ) ∞
      (fun y => fun q : Option Se => Option.elim q (τ y) fun k => L.edge.coord k.1.1 y) x := by
    rw [contMDiffAt_pi_space]
    intro q
    cases q with
    | none => exact hτ
    | some k => exact hc k.1 k.2
  exact ((EuclideanSpace.equiv (Option Se) ℝ).symm.toContinuousLinearMap.contMDiffAt).comp x hpi

end Actual

section Errors

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem edgeNetworkInput_compare
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) {x : X} (η : X → ℝ²)
    (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) (hν : ∀ w, 0 ≤ ν w) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (tcpEdge L Se τ) x)
    (hk : ∀ k : Se, |L.edge.coord k.1.1 x - (A1 (.inr (.inr (.inl k.1))) (η x) +
        c1 (.inr (.inr (.inl k.1))))| ≤ θ ∧
      ∀ w, |mvfderiv 𝓘(ℝ, E3) (L.edge.coord k.1.1) x w -
        A1 (.inr (.inr (.inl k.1))) (mvfderiv 𝓘(ℝ, E3) η x w)| ≤ θ * ν w)
    (hτ : |τ x - (Bτ (η x) + cτ)| ≤ θ ∧
      ∀ w, |mvfderiv 𝓘(ℝ, E3) τ x w - Bτ (mvfderiv 𝓘(ℝ, E3) η x w)| ≤ θ * ν w)
    (hrows : ∀ k : Se, ‖A1 (.inr (.inr (.inl k.1)))‖ ≤ 2) (hB : ‖Bτ‖ ≤ 2)
    (hη : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) η x w‖ ≤ 2 * ν w) :
    ‖tcpEdge L Se τ x -
        (tcpEdgeLinear L Z Se A1 Bτ (η x) + tcpEdgeOffset L Z Se c1 cτ)‖ ≤
        Real.sqrt ((Se.card : ℝ) + 1) * θ ∧
      (∀ w, ‖mvfderiv 𝓘(ℝ, E3) (tcpEdge L Se τ) x w -
        tcpEdgeLinear L Z Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Real.sqrt ((Se.card : ℝ) + 1) * θ * ν w) ∧
      ∀ w, ‖tcpEdgeLinear L Z Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ 4 * Real.sqrt ((Se.card : ℝ) + 1) * ν w := by
  classical
  set Ar : Option Se → ℝ² →L[ℝ] ℝ :=
    fun q : Option Se => Option.elim q Bτ fun j : Se => A1 (.inr (.inr (.inl j.1))) with hAr
  have hLin : tcpEdgeLinear L Z Se A1 Bτ = tcpEdgeRows Ar := rfl
  rw [hLin]
  have hcardU : ((Finset.univ : Finset (Option Se)).card : ℝ) = (Se.card : ℝ) + 1 := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
    push_cast
    rfl
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · have h := norm_le_of_active_blocks (V := fun _ : Option Se => ℝ)
      (tcpEdge L Se τ x - (tcpEdgeRows Ar (η x) +
        tcpEdgeOffset L Z Se c1 cτ))
      Finset.univ hθ (fun q _ => ?_) (fun q hq => (hq (Finset.mem_univ q)).elim)
    · rwa [hcardU] at h
    rw [PiLp.sub_apply, PiLp.add_apply, tcpEdgeRows_apply, Real.norm_eq_abs]
    cases q with
    | none => exact hτ.1
    | some k => exact (hk k).1
  · have h := norm_le_of_active_blocks (V := fun _ : Option Se => ℝ)
      (mvfderiv 𝓘(ℝ, E3) (tcpEdge L Se τ) x w - tcpEdgeRows Ar (mvfderiv 𝓘(ℝ, E3) η x w))
      Finset.univ (mul_nonneg hθ (hν w)) (fun q _ => ?_)
      (fun q hq => (hq (Finset.mem_univ q)).elim)
    · rw [hcardU] at h
      calc _ ≤ Real.sqrt ((Se.card : ℝ) + 1) * (θ * ν w) := h
        _ = Real.sqrt ((Se.card : ℝ) + 1) * θ * ν w := by ring
    rw [PiLp.sub_apply, tcpEdgeRows_apply, Real.norm_eq_abs,
      mvfderiv_edgeNetworkInput_apply L Se τ hV w q]
    cases q with
    | none => exact hτ.2 w
    | some k => exact (hk k).2 w
  · have hM : ‖tcpEdgeRows Ar‖ ≤ Real.sqrt ((Fintype.card (Option Se) : ℝ)) * 2 :=
      norm_tcpEdgeRows_le Ar (by norm_num) (fun q => by
        cases q with
        | none => exact hB
        | some k => exact hrows k)
    have hcard : (Fintype.card (Option Se) : ℝ) = (Se.card : ℝ) + 1 := by
      rw [← hcardU, Finset.card_univ]
    rw [hcard] at hM
    have hsq0 : 0 ≤ Real.sqrt ((Se.card : ℝ) + 1) := Real.sqrt_nonneg _
    calc ‖tcpEdgeRows Ar (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        ‖tcpEdgeRows Ar‖ * ‖mvfderiv 𝓘(ℝ, E3) η x w‖ := (tcpEdgeRows Ar).le_opNorm _
      _ ≤ (Real.sqrt ((Se.card : ℝ) + 1) * 2) * (2 * ν w) :=
          mul_le_mul hM (hη w) (norm_nonneg _) (by positivity)
      _ = 4 * Real.sqrt ((Se.card : ℝ) + 1) * ν w := by ring

theorem scale_ratio_bounds
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΛ : 0 ≤ Λ)
    {i x : X} (hx : x ∈ ball i (10 * ρ i)) :
    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => ρ y / ρ i) x ∧ |ρ x / ρ i - 1| ≤ 10 * Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) (fun y => ρ y / ρ i) x w| ≤
        Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hlip : ∀ y z : X, |ρ y - ρ z| ≤ Λ * dist y z := by
    intro y z
    have h := L.lipschitz_scale.dist_le_mul y z
    rwa [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h
  have hρd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ρ x :=
    L.contMDiff_scale.mdifferentiableAt (by simp)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ →L[ℝ] ℝ, ∀ t, J t = t / ρ i :=
    ⟨(ρ i)⁻¹ • ContinuousLinearMap.id ℝ ℝ, fun t => by
      simp [div_eq_inv_mul]⟩
  have hfun : (fun y => ρ y / ρ i) = fun y => J (ρ y) := funext fun y => (hJ _).symm
  have hσd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => ρ y / ρ i) x := by
    rw [hfun]
    exact J.differentiableAt.comp_mdifferentiableAt hρd
  refine ⟨hσd, ?_, fun w => ?_⟩
  · have hq : ρ x / ρ i - 1 = (ρ x - ρ i) / ρ i := by field_simp
    rw [hq, abs_div, abs_of_pos hri, div_le_iff₀ hri]
    have hd : dist x i < 10 * ρ i := mem_ball.mp hx
    have := hlip x i
    nlinarith
  · have hd : mvfderiv 𝓘(ℝ, E3) (fun y => J (ρ y)) x w = J (mvfderiv 𝓘(ℝ, E3) ρ x w) :=
      DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hρd J.hasFDerivAt w
    rw [hfun, hd, hJ, abs_div, abs_of_pos hri, div_le_iff₀ hri]
    have hb := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ x) hρd
      (fun y _ z _ => hlip y z) w
    have hsq : Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) = (ρ i)⁻¹ * Real.sqrt (g.inner x w w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hri).le]
    rw [hsq]
    calc |mvfderiv 𝓘(ℝ, E3) ρ x w| ≤ Λ * Real.sqrt (g.inner x w w) := hb
      _ = Λ * ((ρ i)⁻¹ * Real.sqrt (g.inner x w w)) * ρ i := by field_simp

theorem tg_edge_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (hΔ : 1 ≤ Δ) {i x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, L.edge.cutoff k.1 y =
      edgeCoordinateProfile (L.edge.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound) (j : L.edge.finite_centres.toFinset) (hj : j ∈ Se)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (tcpEdge L Se τ) x)
    (η : X → ℝ²) (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) {ε₀ Lc : ℝ}
    (hval : ‖tcpEdge L Se τ x - tcpEdgeInput L Z Se A1 c1 Bτ cτ (η x)‖ ≤ ε₀)
    (hder : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (tcpEdge L Se τ) x w -
      tcpEdgeLinear L Z Se A1 Bτ
        (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ ε₀ * ν w)
    (hbd : ∀ w, ‖tcpEdgeLinear L Z Se A1 Bτ
      (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Lc * ν w) :
    ‖(ρ i)⁻¹ • cgpGlobalMap L Z x (.inr (.inr (.inl j))) -
        blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (tcpEdgeInput L Z Se A1 c1 Bτ cτ (η x)) (some ⟨j, hj⟩))‖ ≤ tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y (.inr (.inr (.inl j)))) x w -
        fderiv ℝ (fun a => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (tcpEdgeInput L Z Se A1 c1 Bτ cτ a) (some ⟨j, hj⟩))) (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        (tcpBlockBound + tcpBlockBound * Lc) * ε₀ * ν w := by
  have hri := hρ i
  have hsI : ∀ k : Se, (fun k : Se => ρ k.1.1 / ρ i) k ∈ Icc (1 / 2 : ℝ) 2 := hs
  have hcardT : (Fintype.card Se : ℝ) ≤ activeSupportBound := by
    rw [Fintype.card_coe]
    exact hcard
  have hb := tcp_networkBlock_bounds hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI hcardT
    (some ⟨j, hj⟩)
  have hf : (fun y => cgpGlobalMap L Z y (.inr (.inr (.inl j)))) =ᶠ[𝓝 x]
      fun y => ρ i • (fun v => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) v
        (some ⟨j, hj⟩))) (tcpEdge L Se τ y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact edge_block_eq_network L Z Se τ j hj (hcut y hy j hj)
  exact manifold_comp_c1_scaled_le (I := 𝓘(ℝ, E3))
    ((contDiff_tcpNetworkBlock Δ _ _).of_le (by simp)) (fun y => (hb y).1)
    (fun y => (hb y).2) hri.ne' hf hV η _ _ ν hval hder hbd

theorem tg_edgeMarker_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (Se : Finset L.edge.finite_centres.toFinset) (τ : X → ℝ) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) {i x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, L.edge.cutoff k.1 y =
      edgeCoordinateProfile (L.edge.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ y ∈ ball i (10 * ρ i), ∀ k ∉ Se, L.edge.cutoff k.1 y = 0)
    (hτ : ∀ y ∈ ball i (10 * ρ i), τ y = cgpHeight L y ∨ (τ y = 0 ∧ cgpEdgeMarker L y = 0))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (tcpEdge L Se τ) x)
    (η : X → ℝ²) {ε₀ Lc : ℝ}
    (hval : ‖tcpEdge L Se τ x - tcpEdgeInput L Z Se A1 c1 Bτ cτ (η x)‖ ≤ ε₀)
    (hder : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (tcpEdge L Se τ) x w -
      tcpEdgeLinear L Z Se A1 Bτ
        (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ ε₀ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hbd : ∀ w, ‖tcpEdgeLinear L Z Se A1 Bτ
      (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Lc * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • cgpGlobalMap L Z x (cgpEdgeTag L Z) -
        blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (tcpEdgeInput L Z Se A1 c1 Bτ cτ (η x)) none)‖ ≤
        10 * Λ * (20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ) + tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y (cgpEdgeTag L Z)) x w -
        fderiv ℝ (fun a => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (tcpEdgeInput L Z Se A1 c1 Bτ cτ a) none)) (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        (Λ * (20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ) + 10 * Λ * (tcpBlockBound * (Lc + ε₀)) +
          (tcpBlockBound + tcpBlockBound * Lc) * ε₀) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hsI : ∀ k : Se, (fun k : Se => ρ k.1.1 / ρ i) k ∈ Icc (1 / 2 : ℝ) 2 := hs
  have hcardT : (Fintype.card Se : ℝ) ≤ activeSupportBound := by
    rw [Fintype.card_coe]
    exact hcard
  have hb := tcp_networkBlock_bounds hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI hcardT none
  obtain ⟨hσd, hσ0, hσ1⟩ := scale_ratio_bounds (hρ := hρ) (g := g) (hmetric := hmetric) L hΛ hx
  have hf : (fun y => cgpGlobalMap L Z y (cgpEdgeTag L Z)) =ᶠ[𝓝 x]
      fun y => (ρ i * (ρ y / ρ i)) • (fun v => blockLift (tcpNetwork Δ
        (fun k : Se => ρ k.1.1 / ρ i) v none)) (tcpEdge L Se τ y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact edgeMarker_block_eq_network L Z Se τ (hcut y hy) (hoff y hy) (hτ y hy)
  have hGm : ‖(fun v => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) v none))
      (tcpEdge L Se τ x)‖ ≤ 20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ := by
    change ‖blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
      (tcpEdge L Se τ x) none)‖ ≤ _
    rw [norm_blockLift_apply]
    refine (PiLp.norm_apply_le _ none).trans ?_
    have h := norm_tcpNetwork_le hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI
      (tcpEdge L Se τ x)
    rwa [Fintype.card_coe] at h
  exact manifold_comp_c1_var_scaled_le (I := 𝓘(ℝ, E3))
    ((contDiff_tcpNetworkBlock Δ _ _).of_le (by simp)) (fun y => (hb y).1)
    (fun y => (hb y).2) hri.ne' hf hV hσd η _ _ _ hval hder hbd hσ0 hσ1 hGm

end Errors

end DifferentialGeometry.Geometry.Collapse
