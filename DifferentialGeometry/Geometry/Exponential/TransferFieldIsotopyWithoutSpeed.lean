module

public import DifferentialGeometry.Geometry.Exponential.GlobalDiffeomorphism
public import DifferentialGeometry.Geometry.Exponential.TransferIsotopyInst

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Hyperbolic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

omit [LocallyCompactSpace M] in
theorem scaledExp_zero (X : ∀ y : M, TangentSpace I y) (x : M) :
    scaledExp g hEnorm X 0 x = x := by
  simp only [scaledExp, zero_smul]
  exact expMapIntrinsic_zero g hEnorm x

def exp_flow_of_inverse (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M) (s t : ℝ) (y : M) : M :=
  scaledExp g hEnorm X (clamp t) (G s y)

omit [LocallyCompactSpace M] in
theorem contMDiff_psi (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) (G : ℝ → M → M)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2)) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun q : (ℝ × ℝ) × M => exp_flow_of_inverse g hEnorm X G q.1.1 q.1.2 q.2) :=
  contMDiff_scaledExp (J := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) g hEnorm
    (fun q : (ℝ × ℝ) × M => secBundle X (G q.1.1 q.2))
    (fun q : (ℝ × ℝ) × M => clamp q.1.2)
    (hX.comp (hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)))
    (contMDiff_clamp.comp (contMDiff_snd.comp contMDiff_fst))

omit [LocallyCompactSpace M] in
theorem psi_self (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M)
    (hG2 : ∀ μ y, scaledExp g hEnorm X (clamp μ) (G μ y) = y) (s : ℝ) (y : M) :
    exp_flow_of_inverse g hEnorm X G s s y = y := hG2 s y

omit [LocallyCompactSpace M] in
theorem psi_cocycle (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M)
    (hG1 : ∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) (s t u : ℝ) (y : M) :
    exp_flow_of_inverse g hEnorm X G t u (exp_flow_of_inverse g hEnorm X G s t y) = exp_flow_of_inverse g hEnorm X G s u y := by
  simp only [exp_flow_of_inverse, hG1]

omit [LocallyCompactSpace M] in
theorem psi_fixed (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M) {D2 : Set M}
    (hX0 : ∀ p, p ∉ D2 → X p = 0)
    (hG1 : ∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) (s t : ℝ) {y : M}
    (hy : y ∉ D2) : exp_flow_of_inverse g hEnorm X G s t y = y := by
  have h1 : scaledExp g hEnorm X (clamp s) y = y :=
    scaledExp_zero_field g hEnorm X _ (hX0 y hy)
  have h2 : G s y = y := by
    have := hG1 s y
    rwa [h1] at this
  simp only [exp_flow_of_inverse, h2]
  exact scaledExp_zero_field g hEnorm X _ (hX0 y hy)

omit [LocallyCompactSpace M] in
theorem psi_zero_left (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M)
    (hG1 : ∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
    exp_flow_of_inverse g hEnorm X G 0 t x = scaledExp g hEnorm X t x := by
  have h0 : G 0 x = x := by
    have := hG1 0 x
    rwa [clamp_zero, scaledExp_zero g hEnorm] at this
  have ht' : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    ⟨(show (-1 / 2 : ℝ) < 0 by norm_num).trans_le ht.1,
      ht.2.trans_lt (show (1 : ℝ) < 3 / 2 by norm_num)⟩
  simp only [exp_flow_of_inverse, h0, clamp_eq_self ht']

omit [LocallyCompactSpace M] in
theorem psi_zero_right (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M) (μ : ℝ) (p : M) :
    exp_flow_of_inverse g hEnorm X G μ 0 p = G μ p := by
  simp only [exp_flow_of_inverse, clamp_zero, scaledExp_zero g hEnorm]

omit [LocallyCompactSpace M] in
theorem psi_displacement (X : ∀ y : M, TangentSpace I y) (G : ℝ → M → M)
    (hG2 : ∀ μ y, scaledExp g hEnorm X (clamp μ) (G μ y) = y) {ε : ℝ}
    (htan : ∀ p, tanLen g (secBundle X p) < ε) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (p : M) :
    riemannianEDistOf g p (exp_flow_of_inverse g hEnorm X G μ 0 p) ≤ ENNReal.ofReal ε := by
  rw [psi_zero_right g hEnorm]
  have hμ' : μ ∈ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    ⟨(show (-1 / 2 : ℝ) < 0 by norm_num).trans_le hμ.1,
      hμ.2.trans_lt (show (1 : ℝ) < 3 / 2 by norm_num)⟩
  have hq : scaledExp g hEnorm X μ (G μ p) = p := by
    have := hG2 μ p
    rwa [clamp_eq_self hμ'] at this
  have hcomm := (riemannianEDistOf_eq_riemannianEDist g hEnorm p (G μ p)).trans
    (Manifold.riemannianEDist_comm (I := I) (x := p) (y := G μ p))
  rw [hcomm]
  have h := edist_scaledExp_le g hEnorm X μ (G μ p)
  rw [hq] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ tanLen g (secBundle X (G μ p)) := Real.sqrt_nonneg _
  have hμa : |μ| ≤ 1 := abs_le.mpr ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans hμ.1, hμ.2⟩
  calc |μ| * tanLen g (secBundle X (G μ p))
      ≤ 1 * tanLen g (secBundle X (G μ p)) := mul_le_mul_of_nonneg_right hμa h0
    _ ≤ ε := by rw [one_mul]; exact (htan _).le

theorem exists_CkSmall_transfer_field_with_inverse [ConnectedSpace M] (A : CkAtlas I M)
    {D1 D2 : Set M} (hD1 : IsCompact D1) (hD2 : IsCompact D2) (hD12 : D1 ⊆ interior D2)
    (hD2A : D2 ⊆ A.cover) (k : ℕ) (hk : 1 ≤ k) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf g p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : M, TangentSpace I p) (G : ℝ → M → M),
            ContMDiff I I.tangent ∞ (secBundle X) ∧ CkSmall g A X k ε ∧
            CkSmall g A X 1 ε₁ ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
            ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2) ∧
            (∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) ∧
            (∀ μ y, scaledExp g hEnorm X (clamp μ) (G μ y) = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp g hEnorm X t)) := by
  obtain ⟨O, hO, hD2O, ρ, hρ, χ, _, _, _, _, hfield⟩ :=
    exists_CkSmall_transfer_field_edistOf g hEnorm A hD1 hD2 hD12 k
  obtain ⟨δ, B, hδ, hB, hbound⟩ := transfer_isotopy_Ck_bound g hEnorm A k
  obtain ⟨ε₀, hε₀, hinv⟩ := exists_inverse_family g hEnorm A hD2 hD2A
  refine ⟨O, hO, hD2O, ρ, hρ, fun ε hε => ?_⟩
  let σ : ℝ := min ε₀ (min δ (min ε₁ (min ε (ε / (2 * B)))))
  have hσ : 0 < σ :=
    lt_min hε₀ (lt_min hδ (lt_min hε₁ (lt_min hε (div_pos hε (mul_pos zero_lt_two hB)))))
  have hσ₀ : σ ≤ ε₀ := min_le_left _ _
  have hσδ : σ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₁ : σ ≤ ε₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσε : σ ≤ ε :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσB : σ ≤ ε / (2 * B) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBσε : B * σ < ε := by
    have hσB' : σ * (2 * B) ≤ ε :=
      (le_div_iff₀ (mul_pos zero_lt_two hB)).mp hσB
    calc
      B * σ < B * σ + B * σ := lt_add_of_pos_right _ (mul_pos hB hσ)
      _ = (B + B) * σ := (add_mul B B σ).symm
      _ = (2 * B) * σ := congrArg (fun a : ℝ => a * σ) (two_mul B).symm
      _ = σ * (2 * B) := mul_comm _ _
      _ ≤ ε := hσB'
  obtain ⟨ε', hε', hfield⟩ := hfield σ hσ
  refine ⟨ε', hε', fun Φ hΦ hdist hclose => ?_⟩
  obtain ⟨v, _, _, hXs, hXΦ, hX0, hsmall⟩ := hfield Φ hΦ hdist hclose
  let X : ∀ p : M, TangentSpace I p := fun p => χ p • secOf v p
  obtain ⟨G, hGs, hG1, hG2⟩ := hinv X hXs hX0 (CkSmall_mono g hsmall hk hσ₀)
  refine ⟨X, G, hXs, CkSmall_mono g hsmall le_rfl hσε, CkSmall_mono g hsmall hk hσ₁, hX0,
    hXΦ, hGs, hG1, hG2, fun t ht i x hx _ => ?_⟩
  have ht2 : |t| ≤ 2 := abs_le.mpr ⟨(neg_nonpos.mpr (zero_le_two : (0 : ℝ) ≤ 2)).trans ht.1,
    ht.2.trans (one_le_two : (1 : ℝ) ≤ 2)⟩
  have hb := hbound X hXs σ hσ.le hσδ hsmall t ht2 i x hx
  exact ⟨hb.1, fun j hj => lt_of_le_of_lt (hb.2 j hj) hBσε⟩

theorem exists_CkSmall_transfer_field_with_isotopy_without_speed [ConnectedSpace M] (A : CkAtlas I M)
    {D D1 D2 V : Set M} (_hD : IsCompact D) (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hDD1 : D ⊆ D1) (hD12 : D1 ⊆ interior D2) (hD2A : D2 ⊆ A.cover) (_hV : IsOpen V)
    (hD2V : D2 ⊆ V) (k : ℕ) (hk : 1 ≤ k) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf g p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : M, TangentSpace I p) (Ψ : ℝ → ℝ → M → M) (C : Set M),
            ContMDiff I I.tangent ∞ (secBundle X) ∧ CkSmall g A X k ε ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
            IsCompact C ∧ ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
              (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
            (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
            (∀ s t y, y ∉ C → Ψ s t y = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = scaledExp g hEnorm X t x) ∧
            (∀ x ∈ D, Ψ 0 1 x = Φ x) ∧
            C ⊆ V ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M, Ψ 0 t x = scaledExp g hEnorm X t x) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp g hEnorm X t)) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : M,
              riemannianEDistOf g p (Ψ μ 0 p) ≤ ENNReal.ofReal ε) := by
  obtain ⟨O, hO, hD2O, ρ, hρ, hmain⟩ := exists_CkSmall_transfer_field_with_inverse g hEnorm A hD1 hD2 hD12 hD2A k hk 1 one_pos
  refine ⟨O, hO, hD2O, ρ, hρ, fun ε hε => ?_⟩
  obtain ⟨ε', hε', h⟩ := hmain ε hε
  refine ⟨ε', hε', fun Φ hΦ hdist hclose => ?_⟩
  obtain ⟨X, G, hXs, hsmall, _, hX0, hXΦ, hGs, hG1, hG2, hclose2⟩ := h Φ hΦ hdist hclose
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M,
      exp_flow_of_inverse g hEnorm X G 0 t x = scaledExp g hEnorm X t x :=
    fun t ht x => psi_zero_left g hEnorm X G hG1 ht x
  have htan : ∀ q, tanLen g (secBundle X q) < ε :=
    fun q => tanLen_lt_of_CkSmall g A hD2A X hX0 hε hsmall q
  refine ⟨X, exp_flow_of_inverse g hEnorm X G, D2, hXs, hsmall, hX0, hXΦ, hD2,
    contMDiff_psi g hEnorm X hXs G hGs, psi_self g hEnorm X G hG2,
    psi_cocycle g hEnorm X G hG1, fun s t y hy => psi_fixed g hEnorm X G hX0 hG1 s t hy,
    fun t ht x _ => heq t ht x, ?_, hD2V, heq, hclose2, ?_⟩
  · intro x hx
    rw [heq 1 ⟨zero_le_one, le_rfl⟩ x]
    simp only [scaledExp, one_smul]
    exact hXΦ x (hDD1 hx)
  · intro μ hμ p
    exact psi_displacement g hEnorm X G hG2 htan hμ p

end Generic

universe u

theorem exists_CkSmall_transfer_field_with_isotopy_without_speed_finiteVolumeHyperbolic (Hm : FiniteVolumeHyperbolicModel.{u})
    (A : CkAtlas (𝓡 3) Hm.Carrier) {D D1 D2 V : Set Hm.Carrier}
    (hD : IsCompact D) (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hDD1 : D ⊆ D1) (hD12 : D1 ⊆ interior D2) (hD2A : D2 ⊆ A.cover) (hV : IsOpen V)
    (hD2V : D2 ⊆ V) (k : ℕ) (hk : 1 ≤ k) :
    withS99% Hm as hE,
    ∃ O : Set Hm.Carrier, IsOpen O ∧ D2 ⊆ O ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : Hm.Carrier → Hm.Carrier, ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf Hm.metric p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : Hm.Carrier, TangentSpace (𝓡 3) p) (Ψ : ℝ → ℝ → Hm.Carrier → Hm.Carrier)
            (C : Set Hm.Carrier),
            ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (secBundle X) ∧ CkSmall Hm.metric A X k ε ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic Hm.metric hE p (X p) = Φ p) ∧
            IsCompact C ∧ ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
              (fun q : (ℝ × ℝ) × Hm.Carrier => Ψ q.1.1 q.1.2 q.2) ∧
            (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
            (∀ s t y, y ∉ C → Ψ s t y = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = scaledExp Hm.metric hE X t x) ∧
            (∀ x ∈ D, Ψ 0 1 x = Φ x) ∧
            C ⊆ V ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Hm.Carrier, Ψ 0 t x = scaledExp Hm.metric hE X t x) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp Hm.metric hE X t)) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : Hm.Carrier,
              riemannianEDistOf Hm.metric p (Ψ μ 0 p) ≤ ENNReal.ofReal ε) :=
  withS99% Hm as hE,
    exists_CkSmall_transfer_field_with_isotopy_without_speed Hm.metric hE A hD hD1 hD2 hDD1 hD12 hD2A hV hD2V k hk

end DifferentialGeometry.Geometry.Riemannian.Exponential
