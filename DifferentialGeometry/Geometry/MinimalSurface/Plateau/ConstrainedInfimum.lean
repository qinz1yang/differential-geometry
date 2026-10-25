import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConfinedMorreyR7E
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskLipschitzR7E
import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lipschitz_collarProj_comp [T3Space N]
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
    (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (c : ℝ) {V : C(closedDisk, N)} {L : ℝ≥0}
    (hV : ∀ z w, riemannianEDistOf G (V z) (V w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ K' : ℝ≥0, ∀ z w, riemannianEDistOf G (collarProj X hXc ρ c (V z))
      (collarProj X hXc ρ c (V w)) ≤ (K' : ℝ≥0∞) * edist z w := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : N → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : N → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace N := .ofRiemannianMetric 𝓘(ℝ, E) N
  have hψc : Continuous fun z => ρ (V z) := hρ.continuous.comp V.continuous
  let R : N → N := fun y => collarFlow X hXc (ρ y - c) y
  have hRs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ R :=
    (contMDiff_collarFlow_joint X hXc).comp ((hρ.sub contMDiff_const).prodMk contMDiff_id)
  obtain ⟨K', hK'⟩ := lipschitz_of_local_closedDisk (collarProj X hXc ρ c ∘ V)
    (fun z₀ => by
      by_cases h0 : ρ (V z₀) < c
      · refine ⟨{z | ρ (V z) < c}, (isOpen_lt hψc continuous_const).mem_nhds h0, L,
          fun x hx y hy => ?_⟩
        change edist (collarProj X hXc ρ c (V x)) (collarProj X hXc ρ c (V y)) ≤ _
        rw [collarProj_of_le X hXc (le_of_lt hx), collarProj_of_le X hXc (le_of_lt hy)]
        exact hV x y
      · obtain ⟨K₂, s₂, hs₂, hK₂⟩ :=
          ((hRs (V z₀)).of_le (by norm_num)).exists_lipschitzOnWith
        obtain ⟨ε, hε, hεs⟩ :=
          Metric.mem_nhds_iff.mp (V.continuous.continuousAt.preimage_mem_nhds hs₂)
        refine ⟨ball z₀ ε, ball_mem_nhds z₀ hε, max L (K₂ * L), ?_⟩
        apply lipschitzOn_glue_closedDisk (w := collarProj X hXc ρ c ∘ V) (f₁ := V)
          (f₂ := R ∘ V) hψc (c := c)
        · intro x hx
          exact collarProj_of_le X hXc hx
        · intro x hx
          exact collarProj_of_ge X hXc hx
        · intro x _ y _ _ _
          exact (hV x y).trans (by gcongr; exact le_max_left _ _)
        · intro x hx y hy _ _
          refine (hK₂ (hεs hx) (hεs hy)).trans ?_
          calc (K₂ : ℝ≥0∞) * edist (V x) (V y) ≤ (K₂ : ℝ≥0∞) * ((L : ℝ≥0∞) * edist x y) := by
                gcongr
                exact hV x y
            _ = ((K₂ * L : ℝ≥0) : ℝ≥0∞) * edist x y := by rw [ENNReal.coe_mul, mul_assoc]
            _ ≤ ((max L (K₂ * L) : ℝ≥0) : ℝ≥0∞) * edist x y := by
                gcongr
                exact le_max_right _ _)
  exact ⟨K', fun z w => hK' z w⟩

section Component

variable (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
  (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
  {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ}
  (hdρ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y))
  (hβ0 : ∀ r, 0 ≤ β r) (hβ1 : ∀ r, β r ≤ 1) {a b : ℝ}
  (hβeq : ∀ r, a ≤ r → r ≤ b → β r = 1)

include hρ hdρ hβ0 hβ1 hβeq in
theorem collarProj_mem_interior_of_mem_of_rho_le {K : Set N} (hKcl : IsClosed K) {hi : ℝ}
    (hhib : hi ≤ b) {y : N} (hy : y ∈ K) (hyhi : ρ y ≤ hi)
    (hfr : frontier K ⊆ {x | ρ x = hi})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ hi} → (S ∩ K).Nonempty → S ⊆ K)
    {c : ℝ} (hac : a ≤ c) (hchi : c < hi) :
    collarProj X hXc ρ c y ∈ interior K := by
  have hint : ∀ z ∈ K, ρ z < hi → z ∈ interior K := by
    intro z hzK hz
    by_contra hnot
    have hfront : z ∈ frontier K := by
      rw [frontier, hKcl.closure_eq]
      exact ⟨hzK, hnot⟩
    have h1 : ρ z = hi := hfr hfront
    linarith
  rcases le_total (ρ y) c with h | h
  · rw [collarProj_of_le X hXc h]
    exact hint y hy (by linarith)
  · rw [collarProj_of_ge X hXc h]
    have hρτ : ρ (collarFlow X hXc (ρ y - c) y) = c := by
      rw [rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq (by linarith) (by linarith)
        (by linarith)]
      ring
    let P : Set N := (fun s => collarFlow X hXc s y) '' Icc 0 (ρ y - c)
    have hPc : IsPreconnected P :=
      isPreconnected_Icc.image _ ((continuous_collarFlow_joint X hXc).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hPρ : P ⊆ {x | ρ x ≤ hi} := by
      rintro _ ⟨s, hs, rfl⟩
      have hρs : ρ (collarFlow X hXc s y) = ρ y - s :=
        rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq (by linarith) hs.1 (by linarith [hs.2])
      change ρ (collarFlow X hXc s y) ≤ hi
      linarith [hs.1]
    have hPK := hKcomp P hPc hPρ ⟨y, ⟨0, ⟨le_rfl, by linarith⟩, collarFlow_zero X hXc y⟩, hy⟩
    exact hint _ (hPK ⟨ρ y - c, ⟨by linarith, le_rfl⟩, rfl⟩) (by rw [hρτ]; exact hchi)


end Component


theorem exists_area_le_of_mem_constrained_disk [T3Space N]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) {ρ : N → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {b δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcpt : IsCompact {x | ρ x ≤ -b + η})
    (hcoll : ∀ x, -b - δ ≤ ρ x → ρ x ≤ -b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun G ρ x v v)
    {K : Set N} (hKcl : IsClosed K) (hKρ : K ⊆ {x | ρ x ≤ -b})
    (hfr : frontier K ⊆ {x | ρ x = -b})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ -b} → (S ∩ K).Nonempty → S ⊆ K)
    (Ko : TopologicalSpace.Opens N) (hKo : (Ko : Set N) = interior K) {Γ : freeLoop Ko}
    (hΓρ : ∀ θ, ρ (Γ θ : N) < -b - δ) {v : C(closedDisk, N)}
    (hvK : Set.range v ⊆ K)
    (hvt : DiskWeakJordanTrace
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Ko, N)).comp Γ) v)
    (hvL : ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ w : C(closedDisk, Ko), DiskWeakJordanTrace Γ w ∧
      (∃ L : ℝ≥0, ∀ z z', riemannianEDistOf (G.restrictOpen Ko) (w z) (w z') ≤
        (L : ℝ≥0∞) * edist z z') ∧
      riemannianDiskArea (G.restrictOpen Ko) w ≤ riemannianDiskArea G v := by
  obtain ⟨X, hXc, β, ε, hε, hdρ, hβ0, hβ1, hβeq, hperp, hlie⟩ :=
    exists_collar_levelField G hρ (lo := -b - δ) (hi := -b) (by linarith) hη hcpt hcoll
  have hhib : -b < -b + ε := by linarith
  have hΓfix : ∀ c, -b - δ ≤ c → ∀ θ,
      collarProj X hXc ρ c (Γ θ : N) = (Γ θ : N) := by
    intro c hc θ
    exact collarProj_of_le X hXc (by linarith [hΓρ θ])
  obtain ⟨c, hc, hcS⟩ := exists_mem_Ioo_notMem_of_countable
    (countable_not_null_level hρ.continuous v.continuous)
    (show -b - δ < -b by linarith)
  have hnull : volume ({z : ℂ | ρ (diskExtension v z) = c} ∩ Metric.closedBall 0 1) = 0 := by
    by_contra h
    exact hcS h
  let Rv : C(closedDisk, N) :=
    ⟨collarProj X hXc ρ c ∘ v, (continuous_collarProj X hXc hρ.continuous c).comp
      v.continuous⟩
  have hRvO : Set.range Rv ⊆ Ko := by
    rintro _ ⟨z, rfl⟩
    change collarProj X hXc ρ c (v z) ∈ (Ko : Set N)
    rw [hKo]
    exact collarProj_mem_interior_of_mem_of_rho_le X hXc hρ hdρ hβ0 hβ1 hβeq hKcl hhib.le
      (hvK (mem_range_self z)) (hKρ (hvK (mem_range_self z))) hfr hKcomp
      (by linarith [hc.1]) hc.2
  have hRvt : DiskWeakJordanTrace
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Ko, N)).comp Γ) Rv :=
    diskWeakJordanTrace_comp_of_fix hvt
      ⟨collarProj X hXc ρ c, continuous_collarProj X hXc hρ.continuous c⟩
      (hΓfix c hc.1.le)
  obtain ⟨L, hL⟩ := hvL
  obtain ⟨K₁, hK₁⟩ := lipschitz_collarProj_comp X hXc hρ G c hL
  obtain ⟨K₂, hK₂⟩ := exists_lipschitz_liftToOpen G Ko hRvO (V := Rv) (L := K₁) hK₁
  refine ⟨liftToOpen Rv hRvO, ?_, ?_, ?_⟩
  · exact diskWeakJordanTrace_liftToOpen (fun θ => rfl) hRvt hRvO
  · refine ⟨K₂, ?_⟩
    intro z z'
    simpa [liftToOpen] using hK₂ z z'
  · rw [riemannianDiskArea_restrictOpen]
    change riemannianDiskArea G (collarProj X hXc ρ c ∘ v) ≤ _
    exact riemannianDiskArea_collarProj_le X hXc G hρ hdρ hβ0 hβ1 hβeq hperp
      (by linarith [hc.1]) hc.1.le hhib hlie hL (fun z => hKρ (hvK (mem_range_self z))) hnull


theorem sInf_area_image_eq_sInf_interior [T3Space N]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) {ρ : N → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {b δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcpt : IsCompact {x | ρ x ≤ -b + η})
    (hcoll : ∀ x, -b - δ ≤ ρ x → ρ x ≤ -b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun G ρ x v v)
    {K : Set N} (hKcl : IsClosed K) (hKρ : K ⊆ {x | ρ x ≤ -b})
    (hfr : frontier K ⊆ {x | ρ x = -b})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ -b} → (S ∩ K).Nonempty → S ⊆ K)
    (Ko : TopologicalSpace.Opens N) (hKo : (Ko : Set N) = interior K) {Γ : freeLoop Ko}
    (hΓρ : ∀ θ, ρ (Γ θ : N) < -b - δ) :
    let ι : C(Ko, N) := ⟨Subtype.val, continuous_subtype_val⟩
    let SK : Set C(closedDisk, N) := {v | Set.range v ⊆ K ∧ DiskWeakJordanTrace (ι.comp Γ) v ∧
      ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w}
    let SKo : Set C(closedDisk, Ko) := {w | DiskWeakJordanTrace Γ w ∧
      ∃ L : ℝ≥0, ∀ z z', riemannianEDistOf (G.restrictOpen Ko) (w z) (w z') ≤
        (L : ℝ≥0∞) * edist z z'}
    sInf ((fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK) =
      sInf ((fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) '' SKo) := by
  intro ι SK SKo
  have hA : ∀ v ∈ SK, ∃ w ∈ SKo,
      riemannianDiskArea (G.restrictOpen Ko) w ≤ riemannianDiskArea G v := by
    rintro v ⟨hvK, hvt, hvL⟩
    obtain ⟨w, hwt, hwL, hle⟩ := exists_area_le_of_mem_constrained_disk G hρ hδ hη hcpt hcoll
      hKcl hKρ hfr hKcomp Ko hKo hΓρ hvK hvt hvL
    exact ⟨w, ⟨hwt, hwL⟩, hle⟩
  have hB : ∀ w ∈ SKo, ι.comp w ∈ SK ∧
      riemannianDiskArea G (ι.comp w) = riemannianDiskArea (G.restrictOpen Ko) w := by
    rintro w ⟨hwt, L, hwL⟩
    refine ⟨⟨?_, diskWeakJordanTrace_comp_val (fun θ => rfl) hwt, L, fun z z' =>
      (riemannianEDistOf_le_restrictOpen G Ko (w z) (w z')).trans (hwL z z')⟩, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact interior_subset (show ((w z : Ko) : N) ∈ interior K by rw [← hKo]; exact (w z).2)
    · exact (riemannianDiskArea_restrictOpen G Ko w).symm
  have hbddK : BddBelow ((fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK) :=
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact riemannianDiskArea_nonneg G v⟩
  have hbddKo : BddBelow ((fun w : C(closedDisk, Ko) =>
      riemannianDiskArea (G.restrictOpen Ko) w) '' SKo) :=
    ⟨0, by rintro _ ⟨w, -, rfl⟩; exact riemannianDiskArea_nonneg _ w⟩
  have hsub : (fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) '' SKo ⊆
      (fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨ι.comp w, (hB w hw).1, (hB w hw).2⟩
  rcases ((fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK).eq_empty_or_nonempty with
    hemp | hne
  · have hemp' : (fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) '' SKo =
        ∅ := subset_empty_iff.mp (hemp ▸ hsub)
    rw [hemp, hemp']
  · have hne' : ((fun w : C(closedDisk, Ko) =>
        riemannianDiskArea (G.restrictOpen Ko) w) '' SKo).Nonempty := by
      obtain ⟨_, ⟨v, hv, rfl⟩⟩ := hne
      obtain ⟨w, hw, -⟩ := hA v hv
      exact ⟨_, w, hw, rfl⟩
    apply le_antisymm
    · exact csInf_le_csInf hbddK hne' hsub
    · apply le_csInf hne
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, hle⟩ := hA v hv
      exact (csInf_le hbddKo ⟨w, hw, rfl⟩).trans hle

end DifferentialGeometry.Geometry
