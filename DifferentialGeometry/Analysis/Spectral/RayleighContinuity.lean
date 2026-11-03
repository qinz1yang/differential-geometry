module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open Filter Topology
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [Nontrivial W]

private theorem exists_rayleigh_minimizer
    (G A : W →L[ℝ] W)
    (hG : ∀ v : W, v ≠ 0 → 0 < ⟪G v, v⟫) :
    ∃ v : {v : W // v ≠ 0}, ∀ w : {w : W // w ≠ 0},
      ⟪A v.1, v.1⟫ / ⟪G v.1, v.1⟫ ≤
        ⟪A w.1, w.1⟫ / ⟪G w.1, w.1⟫ := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : W, u ≠ 0 := exists_ne 0
  let S : Set W := Metric.sphere (0 : W) 1
  have hScompact : IsCompact S := isCompact_sphere (0 : W) 1
  have hSne : S.Nonempty := by
    refine ⟨‖u‖⁻¹ • u, ?_⟩
    simp [S, norm_smul, hu]
  let q : W → ℝ := fun v => ⟪A v, v⟫ / ⟪G v, v⟫
  have hcont : ContinuousOn q S := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h
      rw [h] at hv
      simp [S] at hv
    exact ne_of_gt (hG v hv0)
  obtain ⟨v₀, hv₀S, hmin⟩ := hScompact.exists_isMinOn hSne hcont
  have hv₀ : v₀ ≠ 0 := by
    intro h
    rw [h] at hv₀S
    simp [S] at hv₀S
  refine ⟨⟨v₀, hv₀⟩, ?_⟩
  intro w
  have hw : (w : W) ≠ 0 := w.2
  let c : ℝ := ‖(w : W)‖⁻¹
  have hc : c ≠ 0 := by
    simp [c, hw]
  have hmem : c • (w : W) ∈ S := by
    simp [S, c, norm_smul, hw]
  have hq : q (c • (w : W)) = q (w : W) := by
    dsimp only [q]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hc]
  have hle := hmin hmem
  change q v₀ ≤ q (c • (w : W)) at hle
  rwa [hq] at hle

theorem leastEigenvalue_eventually_lt_add_of_tendsto
    (G : ℕ → W →L[ℝ] W) (A : ℕ → W →L[ℝ] W)
    (Ginf Ainf : W →L[ℝ] W)
    (hG : ∀ v w, Tendsto (fun k => ⟪G k v, w⟫) atTop (𝓝 ⟪Ginf v, w⟫))
    (hA : ∀ v w, Tendsto (fun k => ⟪A k v, w⟫) atTop (𝓝 ⟪Ainf v, w⟫))
    (hGpos : ∀ᶠ k in atTop, ∀ v, v ≠ 0 → 0 < ⟪G k v, v⟫)
    (hGinfpos : ∀ v, v ≠ 0 → 0 < ⟪Ginf v, v⟫)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ k in atTop,
      (⨅ v : {v : W // v ≠ 0}, ⟪A k v.1, v.1⟫ / ⟪G k v.1, v.1⟫) <
        (⨅ v : {v : W // v ≠ 0}, ⟪Ainf v.1, v.1⟫ / ⟪Ginf v.1, v.1⟫) + eps := by
  classical
  obtain ⟨v, hvmin⟩ := exists_rayleigh_minimizer (W := W) Ginf Ainf hGinfpos
  have hvne : (v : W) ≠ 0 := v.2
  have hqinf : (⨅ w : {w : W // w ≠ 0},
      ⟪Ainf w.1, w.1⟫ / ⟪Ginf w.1, w.1⟫) =
      ⟪Ainf (v : W), (v : W)⟫ / ⟪Ginf (v : W), (v : W)⟫ := by
    have hbdd : BddBelow (Set.range (fun w : {w : W // w ≠ 0} =>
        ⟪Ainf w.1, w.1⟫ / ⟪Ginf w.1, w.1⟫)) :=
      ⟨_, by rintro y ⟨w, rfl⟩; exact hvmin w⟩
    exact le_antisymm (ciInf_le hbdd v)
      (@le_ciInf ℝ {w : W // w ≠ 0} _ ⟨v⟩
        (fun w => ⟪Ainf w.1, w.1⟫ / ⟪Ginf w.1, w.1⟫) _
        (fun w => hvmin w))
  have hconv : Tendsto
      (fun k => ⟪A k (v : W), (v : W)⟫ / ⟪G k (v : W), (v : W)⟫) atTop
      (𝓝 (⟪Ainf (v : W), (v : W)⟫ / ⟪Ginf (v : W), (v : W)⟫)) := by
    exact (hA (v : W) (v : W)).div (hG (v : W) (v : W)) (ne_of_gt (hGinfpos (v : W) hvne))
  have hevent : ∀ᶠ k in atTop,
      ⟪A k (v : W), (v : W)⟫ / ⟪G k (v : W), (v : W)⟫ <
        ⟪Ainf (v : W), (v : W)⟫ / ⟪Ginf (v : W), (v : W)⟫ + eps :=
    hconv (isOpen_Iio.mem_nhds (lt_add_of_pos_right _ heps))
  filter_upwards [hevent, hGpos] with k hk hkG
  rw [hqinf]
  refine (show (⨅ w : {w : W // w ≠ 0},
      ⟪A k w.1, w.1⟫ / ⟪G k w.1, w.1⟫) ≤
      ⟪A k (v : W), (v : W)⟫ / ⟪G k (v : W), (v : W)⟫ from ?_).trans_lt hk
  obtain ⟨vk, hvkmin⟩ := exists_rayleigh_minimizer (W := W) (G k) (A k) hkG
  have hkinf : (⨅ w : {w : W // w ≠ 0},
      ⟪A k w.1, w.1⟫ / ⟪G k w.1, w.1⟫) =
      ⟪A k vk.1, vk.1⟫ / ⟪G k vk.1, vk.1⟫ := by
    have hbdd : BddBelow (Set.range (fun w : {w : W // w ≠ 0} =>
        ⟪A k w.1, w.1⟫ / ⟪G k w.1, w.1⟫)) :=
      ⟨_, by rintro y ⟨w, rfl⟩; exact hvkmin w⟩
    exact le_antisymm (ciInf_le hbdd vk)
      (@le_ciInf ℝ {w : W // w ≠ 0} _ ⟨vk⟩
        (fun w => ⟪A k w.1, w.1⟫ / ⟪G k w.1, w.1⟫) _
        (fun w => hvkmin w))
  rw [hkinf]
  exact hvkmin v

end DifferentialGeometry.Analysis.Spectral
