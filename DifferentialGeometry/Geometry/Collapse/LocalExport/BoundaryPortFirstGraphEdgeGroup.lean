module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphModel
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import DifferentialGeometry.Geometry.Fibration.FirstGraphEdgeGroup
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

end Network

section Actual

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

def edgeInput (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (y : X) :
    EuclideanSpace ℝ (Option Se) :=
  WithLp.toLp 2 (fun o => Option.elim o (τ y) fun k => L.edgeB.coord k.1.1 y)

theorem edgeInput_some (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (y : X) (k : Se) :
    edgeInput L Se τ y (some k) = L.edgeB.coord k.1.1 y :=
  rfl

theorem edgeInput_none (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (y : X) :
    edgeInput L Se τ y none = τ y :=
  rfl

def edgeLinear (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ)
    (Bτ : ℝ² →L[ℝ] ℝ) : ℝ² →L[ℝ] EuclideanSpace ℝ (Option Se) :=
  tcpEdgeRows (fun q : Option Se => Option.elim q Bτ fun j : Se => A1 (.inr (.inr (.inl j.1))))

def edgeOffset (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (c1 : BlockTag L Z → ℝ) (cτ : ℝ) :
    EuclideanSpace ℝ (Option Se) :=
  WithLp.toLp 2 (fun q : Option Se => Option.elim q cτ fun j : Se => c1 (.inr (.inr (.inl j.1))))

theorem globalBlockMap_edgeBlock_eq_network
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) {i y : X}
    (j : L.edgeB.finite_centres.toFinset) (hj : j ∈ Se)
    (hy : L.edgeB.cutoff j.1 y =
      edgeCoordinateProfile (L.edgeB.coord j.1 y / Δ) * edgeHeightProfile (τ y / Δ)) :
    globalBlockMap L Z y (.inr (.inr (.inl j))) =
      ρ i • blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) (edgeInput L Se τ y)
        (some ⟨j, hj⟩)) := by
  have hri := hρ i
  set φ := edgeCoordinateProfile (L.edgeB.coord j.1 y / Δ) * edgeHeightProfile (τ y / Δ) with
      hφ
  change WithLp.toLp 2 ((ρ j.1 * L.edgeB.cutoff j.1 y) • planeAxis (L.edgeB.coord j.1
      y),
    ρ j.1 * L.edgeB.cutoff j.1 y) = _
  rw [hy, tcpNetwork_some_apply, edgeInput_some, edgeInput_none,
    scalar_block_eq (ρ i) (ρ j.1) φ (L.edgeB.coord j.1 y) hri.ne']
  congr 2
  rw [← div_eq_inv_mul, ← div_eq_inv_mul]
  change WithLp.toLp 2 (φ * (ρ j.1 / ρ i * L.edgeB.coord j.1 y), ρ j.1 / ρ i * φ) =
    WithLp.toLp 2 (φ * (ρ j.1 / ρ i * L.edgeB.coord j.1 y), φ * (ρ j.1 / ρ i))
  rw [mul_comm (ρ j.1 / ρ i) φ]

theorem edgeCutoffSum_eq_network
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) {y : X}
    (hcut : ∀ k ∈ Se, L.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (L.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ k ∉ Se, L.edgeB.cutoff k.1 y = 0) :
    edgeCutoffSum L y = ∑ k : Se, edgeCoordinateProfile (Δ⁻¹ * edgeInput L Se τ y
        (some k)) *
      edgeHeightProfile (Δ⁻¹ * edgeInput L Se τ y none) := by
  classical
  unfold edgeCutoffSum
  rw [← Finset.sum_subset (Finset.subset_univ Se) (fun k _ hk => hoff k hk)]
  rw [← Finset.sum_coe_sort Se]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcut k.1 k.2, edgeInput_some, edgeInput_none, div_eq_inv_mul,
      div_eq_inv_mul]

theorem globalBlockMap_edgeMarker_eq_network
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) {i y : X}
    (hcut : ∀ k ∈ Se, L.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (L.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ k ∉ Se, L.edgeB.cutoff k.1 y = 0)
    (hτ : τ y = edgeHeight L y ∨ (τ y = 0 ∧ edgeMarker L y = 0)) :
    globalBlockMap L Z y (edgeMarkerBlockTag L Z) =
      (ρ i * (ρ y / ρ i)) • blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
        (edgeInput L Se τ y) none) := by
  have hri := hρ i
  have hR : ρ i * (ρ y / ρ i) = ρ y := by field_simp
  rw [hR, tcpNetwork_none_apply, edgeInput_none]
  set z := cgpEdgeH (Δ⁻¹ * τ y) * edgeSumProfile (∑ k : Se,
    edgeCoordinateProfile (Δ⁻¹ * edgeInput L Se τ y (some k)) *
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
  change WithLp.toLp 2 ((ρ y * edgeMarker L y) • planeAxis (edgeHeight L y),
    ρ y * edgeMarker L y) = _
  rcases hτ with hτ | ⟨hτ0, hm⟩
  · have hmz : edgeMarker L y = z := by
      rw [edgeMarker, hz, edgeCutoffSum_eq_network L Se τ hcut hoff,
          edgeInput_none,
        edgeSumProfile_eq_cfsRamp, ← hτ, div_eq_inv_mul]
    rw [hmz, hτ]
  · have hz0 : z = 0 := by
      rw [hz, hτ0, mul_zero, cgpEdgeH_eq_zero_of_le (by norm_num), zero_mul]
    rw [hm, hz0, mul_zero, zero_smul, zero_smul]

theorem mvfderiv_edgeInput_apply
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) {x : X}
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (edgeInput L Se
        τ) x)
    (w : TangentSpace 𝓘(ℝ, E3) x) (q : Option Se) :
    mvfderiv 𝓘(ℝ, E3) (edgeInput L Se τ) x w q =
      mvfderiv 𝓘(ℝ, E3) (fun y => edgeInput L Se τ y q) x w := by
  have h := DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hV
    ((EuclideanSpace.proj q : EuclideanSpace ℝ (Option Se) →L[ℝ] ℝ).hasFDerivAt) w
  exact h.symm

theorem contMDiffAt_edgeInput
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) {x : X}
    (hτ : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ τ x)
    (hc : ∀ k ∈ Se, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.edgeB.coord k.1) x) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) ∞ (edgeInput L Se τ) x := by
  have hpi : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, Option Se → ℝ) ∞
      (fun y => fun q : Option Se => Option.elim q (τ y) fun k => L.edgeB.coord k.1.1 y)
          x := by
    rw [contMDiffAt_pi_module_iff]
    intro q
    cases q with
    | none => exact hτ
    | some k => exact hc k.1 k.2
  exact ((EuclideanSpace.equiv (Option Se) ℝ).symm.toContinuousLinearMap.contMDiffAt).comp x hpi

end Actual

section Errors

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

private theorem tcp_edge_compare_of_coordinate_bounds_KA7_BAUGP
    {ι : Type*} [Fintype ι] {W : Type*}
    (u : EuclideanSpace ℝ (Option ι)) (du : W → EuclideanSpace ℝ (Option ι))
    (a : ℝ²) (da : W → ℝ²) (A : Option ι → ℝ² →L[ℝ] ℝ)
    (c : EuclideanSpace ℝ (Option ι)) (ν : W → ℝ) (hν : ∀ w, 0 ≤ ν w)
    {θ n : ℝ} (hθ : 0 ≤ θ) (hcard : (Fintype.card (Option ι) : ℝ) = n)
    (hval : ∀ q, |u q - (A q a + c q)| ≤ θ)
    (hder : ∀ w q, |du w q - A q (da w)| ≤ θ * ν w)
    (hrows : ∀ q, ‖A q‖ ≤ 2) (hda : ∀ w, ‖da w‖ ≤ 2 * ν w) :
    ‖u - (tcpEdgeRows A a + c)‖ ≤ Real.sqrt n * θ ∧
      (∀ w, ‖du w - tcpEdgeRows A (da w)‖ ≤ Real.sqrt n * θ * ν w) ∧
      ∀ w, ‖tcpEdgeRows A (da w)‖ ≤ 4 * Real.sqrt n * ν w := by
  classical
  have hcardU : ((Finset.univ : Finset (Option ι)).card : ℝ) = n := by
    simpa only [Finset.card_univ] using hcard
  have hM : ‖tcpEdgeRows A‖ ≤ Real.sqrt n * 2 := by
    have h := norm_tcpEdgeRows_le A (by norm_num) hrows
    rwa [hcard] at h
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · have h := norm_le_of_active_blocks (V := fun _ : Option ι => ℝ)
      (u - (tcpEdgeRows A a + c)) Finset.univ hθ (fun q _ => by
        rw [PiLp.sub_apply, PiLp.add_apply, tcpEdgeRows_apply, Real.norm_eq_abs]
        exact hval q) (fun q hq => (hq (Finset.mem_univ q)).elim)
    rwa [hcardU] at h
  · have h := norm_le_of_active_blocks (V := fun _ : Option ι => ℝ)
      (du w - tcpEdgeRows A (da w)) Finset.univ (mul_nonneg hθ (hν w))
      (fun q _ => by
        rw [PiLp.sub_apply, tcpEdgeRows_apply, Real.norm_eq_abs]
        exact hder w q) (fun q hq => (hq (Finset.mem_univ q)).elim)
    rw [hcardU] at h
    exact h.trans_eq (mul_assoc _ _ _).symm
  · calc ‖tcpEdgeRows A (da w)‖ ≤ ‖tcpEdgeRows A‖ * ‖da w‖ :=
          (tcpEdgeRows A).le_opNorm _
      _ ≤ (Real.sqrt n * 2) * (2 * ν w) :=
          mul_le_mul hM (hda w) (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))
      _ = 4 * Real.sqrt n * ν w := by ring

theorem edgeInput_close_edgeLinear_add_edgeOffset
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) {x : X} (η : X → ℝ²)
    (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) (hν : ∀ w, 0 ≤ ν w) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (edgeInput L Se
        τ) x)
    (hk : ∀ k : Se, |L.edgeB.coord k.1.1 x - (A1 (.inr (.inr (.inl k.1))) (η x) +
        c1 (.inr (.inr (.inl k.1))))| ≤ θ ∧
      ∀ w, |mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord k.1.1) x w -
        A1 (.inr (.inr (.inl k.1))) (mvfderiv 𝓘(ℝ, E3) η x w)| ≤ θ * ν w)
    (hτ : |τ x - (Bτ (η x) + cτ)| ≤ θ ∧
      ∀ w, |mvfderiv 𝓘(ℝ, E3) τ x w - Bτ (mvfderiv 𝓘(ℝ, E3) η x w)| ≤ θ * ν w)
    (hrows : ∀ k : Se, ‖A1 (.inr (.inr (.inl k.1)))‖ ≤ 2) (hB : ‖Bτ‖ ≤ 2)
    (hη : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) η x w‖ ≤ 2 * ν w) :
    ‖edgeInput L Se τ x -
        (edgeLinear L Z Se A1 Bτ (η x) + edgeOffset L Z Se c1 cτ)‖ ≤
        Real.sqrt ((Se.card : ℝ) + 1) * θ ∧
      (∀ w, ‖mvfderiv 𝓘(ℝ, E3) (edgeInput L Se τ) x w -
        edgeLinear L Z Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Real.sqrt ((Se.card : ℝ) + 1) * θ * ν w) ∧
      ∀ w, ‖edgeLinear L Z Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ 4 * Real.sqrt ((Se.card : ℝ) + 1) * ν w := by
  classical
  have hcard : (Fintype.card (Option Se) : ℝ) = (Se.card : ℝ) + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine tcp_edge_compare_of_coordinate_bounds_KA7_BAUGP
    (edgeInput L Se τ x)
    (fun w => mvfderiv 𝓘(ℝ, E3) (edgeInput L Se τ) x w)
    (η x) (fun w => mvfderiv 𝓘(ℝ, E3) η x w)
    (fun q : Option Se => Option.elim q Bτ fun k : Se => A1 (.inr (.inr (.inl k.1))))
    (edgeOffset L Z Se c1 cτ) ν hν hθ hcard ?_ ?_ ?_ hη
  · intro q
    cases q with
    | none => exact hτ.1
    | some k => exact (hk k).1
  · intro w q
    rw [mvfderiv_edgeInput_apply L Se τ hV w q]
    cases q with
    | none => exact hτ.2 w
    | some k => exact (hk k).2 w
  · intro q
    cases q with
    | none => exact hB
    | some k => exact hrows k

theorem scale_ratio_derivative_bounds
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) (hΛ : 0 ≤ Λ)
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

theorem globalBlockMap_edgeBlock_close_networkBlock
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (hΔ : 1 ≤ Δ) {i x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, L.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (L.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound) (j : L.edgeB.finite_centres.toFinset) (hj : j ∈ Se)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (edgeInput L Se
        τ) x)
    (η : X → ℝ²) (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) {ε₀ Lc : ℝ}
    (hval : ‖edgeInput L Se τ x - edgeModelInput L Z Se A1 c1 Bτ cτ (η x)‖ ≤ ε₀)
    (hder : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (edgeInput L Se τ) x w -
      edgeLinear L Z Se A1 Bτ
        (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ ε₀ * ν w)
    (hbd : ∀ w, ‖edgeLinear L Z Se A1 Bτ
      (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Lc * ν w) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (.inr (.inr (.inl j))) -
        blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (edgeModelInput L Z Se A1 c1 Bτ cτ (η x)) (some ⟨j, hj⟩))‖ ≤ tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (.inr (.inr (.inl j))))
          x w -
        fderiv ℝ (fun a => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (edgeModelInput L Z Se A1 c1 Bτ cτ a) (some ⟨j, hj⟩))) (η x) (mvfderiv 𝓘(ℝ, E3) η x
              w)‖ ≤
        (tcpBlockBound + tcpBlockBound * Lc) * ε₀ * ν w := by
  have hri := hρ i
  have hsI : ∀ k : Se, (fun k : Se => ρ k.1.1 / ρ i) k ∈ Icc (1 / 2 : ℝ) 2 := hs
  have hcardT : (Fintype.card Se : ℝ) ≤ activeSupportBound := by
    rw [Fintype.card_coe]
    exact hcard
  have hb := tcp_networkBlock_bounds hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI hcardT
    (some ⟨j, hj⟩)
  have hf : (fun y => globalBlockMap L Z y (.inr (.inr (.inl j)))) =ᶠ[𝓝 x]
      fun y => ρ i • (fun v => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) v
        (some ⟨j, hj⟩))) (edgeInput L Se τ y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact globalBlockMap_edgeBlock_eq_network L Z Se τ j hj (hcut y hy j hj)
  exact manifold_comp_c1_scaled_le (I := 𝓘(ℝ, E3))
    ((contDiff_tcpNetworkBlock Δ _ _).of_le (by simp)) (fun y => (hb y).1)
    (fun y => (hb y).2) hri.ne' hf hV η _ _ ν hval hder hbd

theorem globalBlockMap_edgeMarker_close_networkBlock
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (Se : Finset L.edgeB.finite_centres.toFinset) (τ : X → ℝ) (A1 : BlockTag L Z → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) {i x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, L.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (L.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τ y / Δ))
    (hoff : ∀ y ∈ ball i (10 * ρ i), ∀ k ∉ Se, L.edgeB.cutoff k.1 y = 0)
    (hτ : ∀ y ∈ ball i (10 * ρ i), τ y = edgeHeight L y ∨ (τ y = 0 ∧ edgeMarker L y =
        0))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se)) (edgeInput L Se
        τ) x)
    (η : X → ℝ²) {ε₀ Lc : ℝ}
    (hval : ‖edgeInput L Se τ x - edgeModelInput L Z Se A1 c1 Bτ cτ (η x)‖ ≤ ε₀)
    (hder : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (edgeInput L Se τ) x w -
      edgeLinear L Z Se A1 Bτ
        (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ ε₀ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hbd : ∀ w, ‖edgeLinear L Z Se A1 Bτ
      (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤ Lc * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (edgeMarkerBlockTag L Z) -
        blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (edgeModelInput L Z Se A1 c1 Bτ cτ (η x)) none)‖ ≤
        10 * Λ * (20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ) + tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (edgeMarkerBlockTag L Z))
          x w -
        fderiv ℝ (fun a => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
          (edgeModelInput L Z Se A1 c1 Bτ cτ a) none)) (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        (Λ * (20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ) + 10 * Λ * (tcpBlockBound * (Lc + ε₀)) +
          (tcpBlockBound + tcpBlockBound * Lc) * ε₀) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hsI : ∀ k : Se, (fun k : Se => ρ k.1.1 / ρ i) k ∈ Icc (1 / 2 : ℝ) 2 := hs
  have hcardT : (Fintype.card Se : ℝ) ≤ activeSupportBound := by
    rw [Fintype.card_coe]
    exact hcard
  have hb := tcp_networkBlock_bounds hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI hcardT none
  obtain ⟨hσd, hσ0, hσ1⟩ := scale_ratio_derivative_bounds (hρ := hρ) (g := g) (hmetric := hmetric) L
      hΛ hx
  have hf : (fun y => globalBlockMap L Z y (edgeMarkerBlockTag L Z)) =ᶠ[𝓝 x]
      fun y => (ρ i * (ρ y / ρ i)) • (fun v => blockLift (tcpNetwork Δ
        (fun k : Se => ρ k.1.1 / ρ i) v none)) (edgeInput L Se τ y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact globalBlockMap_edgeMarker_eq_network L Z Se τ (hcut y hy) (hoff y hy) (hτ y hy)
  have hGm : ‖(fun v => blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i) v none))
      (edgeInput L Se τ x)‖ ≤ 20 * Real.sqrt ((Se.card : ℝ) + 1) * Δ := by
    change ‖blockLift (tcpNetwork Δ (fun k : Se => ρ k.1.1 / ρ i)
      (edgeInput L Se τ x) none)‖ ≤ _
    rw [norm_blockLift_apply]
    refine (PiLp.norm_apply_le _ none).trans ?_
    have h := norm_tcpNetwork_le hΔ (fun k : Se => ρ k.1.1 / ρ i) hsI
      (edgeInput L Se τ x)
    rwa [Fintype.card_coe] at h
  exact manifold_comp_c1_var_scaled_le (I := 𝓘(ℝ, E3))
    ((contDiff_tcpNetworkBlock Δ _ _).of_le (by simp)) (fun y => (hb y).1)
    (fun y => (hb y).2) hri.ne' hf hV hσd η _ _ _ hval hder hbd hσ0 hσ1 hGm

end Errors

end DifferentialGeometry.Geometry.Collapse
