import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsEZ

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem earlyDataSharedV4_P_RGC (K : ℕ) :
    (earlyDataSharedV4 K).P = max 1 (max cgpProfileBound (max sgpProfileBound zeroProfileBound)) :=
  rfl

namespace ClosedStage

variable {K : ℕ} (st : ClosedStage (earlyDataSharedV4 K))

theorem jb_RGC (j : Fin 3) :
    (earlyDataSharedV4 K).Ξ j (st.Γ j) < 1 / 10 ∧
      (earlyDataSharedV4 K).Ξ j (st.Γ j) < (earlyDataSharedV4 K).α (st.c j) ∧
      (earlyDataSharedV4 K).Ξ j (st.Γ j) < 1 / (1000 * (gafGraphOmega_BAS + 1)) ∧
      st.Sig j < 1 / 2 ∧ st.Sig j < (earlyDataSharedV4 K).Ξ j (st.Γ j) / 10000 ∧
      st.Sig j < st.Γ j / 200 ∧ st.Sig j < st.Γ j ^ 3 / (100 * gafGraphConst j) ∧
      st.e j < 1 / 100 ∧ st.e j < st.Γ j * st.Sig j / 100 ∧ st.e j < st.Sig j / 1000 ∧
      st.e j < 1 / (200 * gafGraphOmega_BAS) ∧ 0 < st.Γ j ∧ st.Γ j ≤ st.c j / 16 := by
  have hΞ := st.Ξ_lt j
  have hS := st.Sig_lt j
  have he := st.e_lt j
  simp only [closedAccuracyBound, closedSigmaBound, closedErrorBound,
    earlyDataSharedV4_Ω_RGC, lt_min_iff] at hΞ hS he
  exact ⟨hΞ.1, hΞ.2.1, hΞ.2.2, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, he.1, he.2.1, he.2.2.1, he.2.2.2,
    st.Γ_pos j, st.Γ_le j⟩

theorem se_RGC :
    st.c 2 < 1 / 100000 ∧ st.c 2 < 1 / (10 ^ 5 * ((earlyDataSharedV4 K).P + 1)) := by
  obtain ⟨-, h2, h3⟩ := registerCadj_le_RGC K
  have hc : st.c 2 < registerCadj_RGC K := st.c₃_lt
  exact ⟨hc.trans_le h2, hc.trans_le h3⟩

end ClosedStage

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem coframe_bound_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (j : Fin 3) :
    8 * R.stage.e j * (1 + gafGraphOmega_BAS) ≤ 1 ∧
      2 * R.stage.e j < 1 / (48 * gafGraphOmega_BAS) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, he, -, -⟩ := R.stage.jb_RGC j
  have hΩ : 1 ≤ gafGraphOmega_BAS := one_le_gafGraphOmega_BAS
  have hep := R.stage.e_pos j
  rw [lt_div_iff₀ (by positivity)] at he
  exact ⟨by nlinarith, (S.chain.rough.os j).2.2⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
