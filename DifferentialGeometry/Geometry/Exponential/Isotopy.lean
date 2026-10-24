import DifferentialGeometry.Geometry.Exponential.GlobalDiffeomorphism
import DifferentialGeometry.Geometry.Exponential.TransferIsotopyInverse

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal Bundle
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.RicciFlow.LongTime

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

omit [LocallyCompactSpace M] in
private theorem scaledExp_zero_S15 (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (X : ∀ y : M, TangentSpace I y) (x : M) :
    scaledExp g hEnorm X 0 x = x := by
  simp only [scaledExp, zero_smul]
  exact expMapIntrinsic_zero g hEnorm x

theorem exp_flow_of_inverse_cocycle (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (X : ∀ p : M, TangentSpace I p) (G : ℝ → M → M)
    {ε : ℝ} :
    let Ψ : ℝ → ℝ → M → M :=
      fun s t y => scaledExp g hEnorm X (clamp t) (G s y)
    ((ContMDiff I I.tangent ∞ (secBundle X) →
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2) →
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
          (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2)) ∧
      ((∀ s y, scaledExp g hEnorm X (clamp s) (G s y) = y) →
        ∀ s y, Ψ s s y = y) ∧
      ((∀ s x, G s (scaledExp g hEnorm X (clamp s) x) = x) →
        ∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
      ((∀ s x, G s (scaledExp g hEnorm X (clamp s) x) = x) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Ψ 0 t x = scaledExp g hEnorm X t x) ∧
      (∀ s y, Ψ s 0 y = G s y) ∧
      ((∀ s x, G s (scaledExp g hEnorm X (clamp s) x) = x) →
        ∀ s t y, X y = 0 → Ψ s t y = y) ∧
      ((∀ s y, scaledExp g hEnorm X (clamp s) (G s y) = y) →
        ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : M,
          (∀ q : M, tanLen g (secBundle X q) < ε) →
            riemannianEDistOf g p (Ψ μ 0 p) ≤ ENNReal.ofReal ε)) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hX hG
    have hV : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I.tangent ∞
        (fun q : (ℝ × ℝ) × M => secBundle X (G q.1.1 q.2)) :=
      hX.comp (hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))
    have hA : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × ℝ) × M => clamp q.1.2) :=
      contMDiff_clamp.comp (contMDiff_snd.comp contMDiff_fst)
    exact contMDiff_scaledExp (J := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I)
      g hEnorm (fun q : (ℝ × ℝ) × M => secBundle X (G q.1.1 q.2))
      (fun q : (ℝ × ℝ) × M => clamp q.1.2) hV hA
  · intro hG2 s y
    exact hG2 s y
  · intro hG1 s t u y
    rw [hG1 t (G s y)]
  · intro hG1 t ht x
    have h0 : G 0 x = x := by
      have := hG1 0 x
      rwa [clamp_zero, scaledExp_zero_S15 g hEnorm] at this
    have ht' : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) :=
      ⟨(show (-1 / 2 : ℝ) < 0 by norm_num).trans_le ht.1,
        ht.2.trans_lt (show (1 : ℝ) < 3 / 2 by norm_num)⟩
    simp only [h0, clamp_eq_self ht']
  · intro s y
    rw [clamp_zero, scaledExp_zero_S15 g hEnorm]
  · intro hG1 s t y hy
    have h1 : scaledExp g hEnorm X (clamp s) y = y :=
      scaledExp_zero_field g hEnorm X _ hy
    have h2 : G s y = y := by
      have := hG1 s y
      rwa [h1] at this
    simp only [h2]
    exact scaledExp_zero_field g hEnorm X _ hy
  · intro hG2 μ hμ p htan
    rw [clamp_zero, scaledExp_zero_S15 g hEnorm]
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
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      have h0 : 0 ≤ tanLen g (secBundle X (G μ p)) := Real.sqrt_nonneg _
      have hμa : |μ| ≤ 1 := abs_le.mpr ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans hμ.1, hμ.2⟩
      calc |μ| * tanLen g (secBundle X (G μ p))
          ≤ 1 * tanLen g (secBundle X (G μ p)) := mul_le_mul_of_nonneg_right hμa h0
        _ ≤ ε := by rw [one_mul]; exact (htan _).le))

end DifferentialGeometry.Geometry.Riemannian.Exponential
