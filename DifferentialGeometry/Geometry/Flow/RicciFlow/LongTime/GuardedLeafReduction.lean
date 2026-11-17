module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedShortWindowReduction

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem scalarBackwardTimeGuard_of_scalar_ceiling {M : Type*} {Rt : M → ℝ} {q Ct t v Mc τ : ℝ} {z : M}
    (hCt : 0 ≤ Ct) (hz : Rt z ≤ Mc) (hq : q ≤ Mc) (hvt : v ≤ t) (hv : t - τ ≤ v)
    (hb : Ct * Mc * τ ≤ 1 / 2) : ScalarBackwardTimeGuard Rt q Ct t v z := by
  unfold ScalarBackwardTimeGuard
  have hm : max (Rt z) q ≤ Mc := max_le hz hq
  have hd0 : 0 ≤ t - v := sub_nonneg.mpr hvt
  have hdτ : t - v ≤ τ := by linarith
  rcases le_or_gt 0 (max (Rt z) q) with h0 | h0
  · have h1 : max (Rt z) q * (t - v) ≤ Mc * τ := mul_le_mul hm hdτ hd0 (h0.trans hm)
    nlinarith [mul_le_mul_of_nonneg_left h1 hCt]
  · have h1 : max (Rt z) q * (t - v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hd0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hCt h1]

theorem guardedChainTracesLeaf : GuardedChainTracesLeaf.{u} := by
  intro H hend s G hG t ht hts p T₀ records hcan hscale hacc Ctime qcan Dcap Dstar θ phi hphi a
    hTa hpinch hpinchG U hslabs hderG hDstar hDmodel y hnot Nc pc δc hpc0 hδc hchainc hchainUc
    Mc lamc hMc hlamc N pp δ M τ h0 hδ hUpp hch hb hMcM hq hM1 hτ0 hτt haτ hC h4 hD
  let U' : Set (H.stage (Fin.last H.eventCount)).Carrier :=
    {z | z ∈ U ∧ (G.closedPrefix t ht hts).flow.scalar t z ≤ M}
  have hgd : ∀ z ∈ U', ∀ v, v ≤ t → t - τ ≤ v →
      ScalarBackwardTimeGuard (G.flow.scalar t) qcan Ctime t v z :=
    fun z hz v hvt hv => scalarBackwardTimeGuard_of_scalar_ceiling Ctime.coe_nonneg hz.2 hq hvt hv hC
  have hvt : ∀ (j : Fin H.eventCount) (v : ℝ),
      v ∈ Ioo (H.time j.castSucc) (H.time j.succ) → v ≤ t :=
    fun j v hv => (hv.2.le.trans (H.time_strictMono.monotone (Fin.le_last _))).trans ht.le
  have hsub : Ici (t - τ) ⊆ Ici a := Ici_subset_Ici.mpr haτ
  exact RetainedCoreHistory.chain_traces_of_not_capWindowPoint_of_incomingSlab_late
    H hend G hG ht hts records hcan hscale hacc hphi (t - τ) (hTa.trans haτ)
    (fun j => RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch j)
      (inter_subset_inter_right _ hsub))
    (RetainedCoreHistory.phiAlmostNonnegative_mono hpinchG (inter_subset_inter_right _ hsub))
    U'
    (fun j first hf z hz B v hv hav hqv =>
      hslabs j first hf z hz.1 B v hv (haτ.trans hav) hqv (hgd z hz v (hvt j v hv) hav))
    (fun z hz v hv hav hqv => hderG z hz.1 v hv (haτ.trans hav) hqv (hgd z hz v hv.2.le hav))
    hDstar hDmodel y hnot pc δc hpc0 hδc hchainc
    (fun k hk z hz => ⟨hchainUc k hk z hz, (hMc k hk z hz).trans hMcM⟩) hMc hlamc
    N pp δ M τ h0 hδ (fun k hk z hz => ⟨hUpp k hk z hz, hb k hk z hz⟩) hch hb hMcM hq hM1
    hτ0 hτt le_rfl hC h4 hD

theorem guardedRebaseLeaf : GuardedRebaseLeaf.{u} := by
  intro P a T A Cgrad Ct q hq U c hc hgradient y z r hyz hz hU
  have hTmem : T ∈ (RealTimeInterval.closed a T A.lt.le).carrier := by
    change T ∈ Icc a T
    exact ⟨A.lt.le, le_rfl⟩
  have h1 : Continuous (fun x : P.Carrier => ((T, x) : ℝ × P.Carrier)) :=
    continuous_const.prodMk continuous_id
  have h2 := A.equation.scalarCont.comp_continuous h1 (fun x => ⟨hTmem, mem_univ x⟩)
  obtain ⟨Mb, hMb⟩ := isCompact_univ.bddAbove_image h2.continuousOn
  have hMb' : ∀ x, A.flow.scalar T x ≤ Mb := fun x => hMb ⟨x, mem_univ x, rfl⟩
  have hMc : 0 < |Mb| + |q| + 1 := by positivity
  have hden : 0 < 2 * ((Ct : ℝ) + 1) * (|Mb| + |q| + 1) := by positivity
  obtain ⟨τ, hτ, hb⟩ : ∃ τ : ℝ, 0 < τ ∧ (Ct : ℝ) * (|Mb| + |q| + 1) * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * ((Ct : ℝ) + 1) * (|Mb| + |q| + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_iff₀ hden]
    nlinarith [Ct.coe_nonneg]
  refine A.exists_rebase_chain_window Cgrad hq U (max c (T - τ))
    (max_lt hc (by linarith)) ?_ y z hyz hz hU
  intro y' hy' t' ht' hct' hq' v
  have hR : A.flow.scalar T y' ≤ |Mb| + |q| + 1 := by
    have := le_abs_self Mb
    linarith [hMb' y', abs_nonneg q]
  have hqM : q ≤ |Mb| + |q| + 1 := by
    have := le_abs_self q
    linarith [abs_nonneg Mb]
  exact hgradient y' hy' t' ht' ((le_max_left _ _).trans hct') hq'
    (scalarBackwardTimeGuard_of_scalar_ceiling Ct.coe_nonneg hR hqM ht'.2.le ((le_max_right _ _).trans hct') hb) v

theorem guardedShortTimeScalarBound_of_normalizedTerminalScalarBound (hL3 : NormalizedTerminalScalarBound.{u}) {θ : ℝ} (hθ : 0 < θ) :
    GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_guardedRebase_guardedChainTraces_normalizedTerminalScalarBound guardedRebaseLeaf guardedChainTracesLeaf hL3 hθ

end DifferentialGeometry.RicciFlow.Surgery.Topology
