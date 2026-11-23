module

public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.SquareHomotopyToSurface

@[expose] public section

section SurfaceLoopDecomposition

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_surface_path_homotopic_of_sides {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W S O₁ O₂ : Set E} (hW : IsOpen W) (hS : IsCompact S) (hSW : S ⊆ W)
    [LocallyPathConnectedSpace S] (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hO : Disjoint O₁ O₂)
    (hWS : W \ S ⊆ O₁ ∪ O₂)
    (h₁ : ∀ (a b : S) (p : Path (Set.inclusion hSW a) (Set.inclusion hSW b)),
      (∀ s, (p s : E) ∈ O₁ ∪ S) → ∃ τ : Path a b, p.Homotopic (τ.map (continuous_inclusion hSW)))
    (h₂ : ∀ (a b : S) (p : Path (Set.inclusion hSW a) (Set.inclusion hSW b)),
      (∀ s, (p s : E) ∈ O₂ ∪ S) → ∃ τ : Path a b, p.Homotopic (τ.map (continuous_inclusion hSW)))
    {a b : S} (γ : Path (Set.inclusion hSW a) (Set.inclusion hSW b)) :
    ∃ τ : Path a b, γ.Homotopic (τ.map (continuous_inclusion hSW)) := by
  classical
  have hinc := continuous_inclusion hSW
  let Good : (t : unitInterval) → ((γ t : E) ∈ S) → Prop := fun t hS' =>
    ∃ σ : Path a ⟨γ t, hS'⟩, (γ.subpath 0 t).Homotopic ((σ.map hinc).cast γ.source rfl)
  have hext : ∀ (t t' : unitInterval) (hS₀ : (γ t : E) ∈ S) (hS₁ : (γ t' : E) ∈ S),
      Good t hS₀ → (∃ τ : Path (⟨γ t, hS₀⟩ : S) ⟨γ t', hS₁⟩,
        (γ.subpath t t').Homotopic (τ.map hinc)) → Good t' hS₁ := by
    rintro t t' hS₀ hS₁ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ.trans τ, ?_⟩
    have h1 : (γ.subpath 0 t').Homotopic ((γ.subpath 0 t).trans (γ.subpath t t')) :=
      ⟨(Path.Homotopy.subpathTransSubpath γ 0 t t').symm⟩
    have h2 := hσ.hcomp hτ
    have h3 : ((σ.map hinc).cast γ.source rfl).trans (τ.map hinc) =
        ((σ.trans τ).map hinc).cast γ.source rfl := by
      ext s
      rw [Path.cast_coe, Path.map_trans, Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [h3] at h2
    exact h1.trans h2
  have hγc : IsCompact (range fun t : unitInterval => (γ t : E)) :=
    isCompact_range (continuous_subtype_val.comp γ.continuous)
  obtain ⟨ρ, hρ, hρW⟩ := hγc.exists_thickening_subset_open hW (by
    rintro _ ⟨t, rfl⟩
    exact (γ t).2)
  have hball : ∀ t : unitInterval, Metric.ball (γ t : E) ρ ⊆ W := fun t =>
    (Metric.ball_subset_thickening (mem_range_self t) ρ).trans hρW
  obtain ⟨δ₂, hδ₂, hS2⟩ := exists_pos_forall_exists_path_dist_lt hS (half_pos hρ)
  obtain ⟨κ, hκ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous))
    (min (ρ / 2) δ₂) (lt_min (half_pos hρ) hδ₂)
  have hsmall : ∀ (t t' : unitInterval) (hS₀ : (γ t : E) ∈ S) (hS₁ : (γ t' : E) ∈ S),
      dist t t' < κ → Good t hS₀ → Good t' hS₁ := by
    intro t t' hS₀ hS₁ htt' hgood
    refine hext t t' hS₀ hS₁ hgood ?_
    obtain ⟨τ, hτ⟩ := hS2 ⟨γ t, hS₀⟩ ⟨γ t', hS₁⟩ (by
      change dist (γ t : E) (γ t' : E) < δ₂
      exact (hunif htt').trans_le (min_le_right _ _))
    refine ⟨τ, path_homotopic_of_forall_mem_convex (convex_ball (γ t : E) ρ) (hball t) _ _
      (fun s => ?_) (fun s => ?_)⟩
    · have hmem : (γ.subpath t t' s : W) ∈ range (γ.subpath t t') := mem_range_self s
      rw [Path.range_subpath] at hmem
      obtain ⟨u, hu, hus⟩ := hmem
      rw [← hus, Metric.mem_ball]
      have hut : dist u t < κ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hu' : (u : ℝ) ∈ uIcc (t : ℝ) (t' : ℝ) := by
          rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_uIcc.mpr (Or.inl ⟨h1, h2⟩)
          · exact mem_uIcc.mpr (Or.inr ⟨h1, h2⟩)
        calc |(u : ℝ) - t| ≤ |(t' : ℝ) - t| := abs_sub_left_of_mem_uIcc hu'
          _ = dist t t' := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
          _ < κ := htt'
      exact ((hunif hut).trans_le (min_le_left _ _)).trans (half_lt_self hρ)
    · change ((τ s : S) : E) ∈ Metric.ball (γ t : E) ρ
      rw [Metric.mem_ball]
      exact (hτ s).trans (half_lt_self hρ)
  have hgap : ∀ (t t' : unitInterval) (hS₀ : (γ t : E) ∈ S) (hS₁ : (γ t' : E) ∈ S), t < t' →
      (∀ u : unitInterval, t < u → u < t' → (γ u : E) ∉ S) → Good t hS₀ → Good t' hS₁ := by
    intro t t' hS₀ hS₁ htt' hno hgood
    refine hext t t' hS₀ hS₁ hgood ?_
    have hIoo : IsPreconnected ((fun r : ℝ => (γ.extend r : E)) '' Ioo (t : ℝ) (t' : ℝ)) :=
      isPreconnected_Ioo.image _ (continuous_subtype_val.comp γ.continuous_extend).continuousOn
    have hsub : (fun r : ℝ => (γ.extend r : E)) '' Ioo (t : ℝ) (t' : ℝ) ⊆ O₁ ∪ O₂ := by
      rintro _ ⟨r, hr, rfl⟩
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨t.2.1.trans hr.1.le, hr.2.le.trans t'.2.2⟩
      have hext' : γ.extend r = γ ⟨r, hr01⟩ := Path.extend_extends' γ ⟨r, hr01⟩
      simp only
      rw [hext']
      exact hWS ⟨(γ ⟨r, hr01⟩).2, hno ⟨r, hr01⟩ hr.1 hr.2⟩
    have hside : ∀ O : Set E, (fun r : ℝ => (γ.extend r : E)) '' Ioo (t : ℝ) (t' : ℝ) ⊆ O →
        ∀ s, ((γ.subpath t t' s : W) : E) ∈ O ∪ S := by
      intro O hOs s
      have hmem : (γ.subpath t t' s : W) ∈ range (γ.subpath t t') := mem_range_self s
      rw [Path.range_subpath_of_le _ _ _ htt'.le] at hmem
      obtain ⟨u, hu, hus⟩ := hmem
      rw [← hus]
      rcases eq_or_lt_of_le hu.1 with h | h
      · right
        rw [← h]
        exact hS₀
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · right
        rw [h']
        exact hS₁
      left
      apply hOs
      exact ⟨(u : ℝ), ⟨h, h'⟩, congrArg Subtype.val (Path.extend_extends' γ u)⟩
    rcases hIoo.subset_or_subset hO₁ hO₂ hO hsub with h | h
    · exact h₁ ⟨γ t, hS₀⟩ ⟨γ t', hS₁⟩ (γ.subpath t t') (hside O₁ h)
    · exact h₂ ⟨γ t, hS₀⟩ ⟨γ t', hS₁⟩ (γ.subpath t t') (hside O₂ h)
  have hS0 : ((γ 0 : W) : E) ∈ S := by
    rw [γ.source]
    exact a.2
  have hgood0 : Good 0 hS0 := by
    refine ⟨(Path.refl a).cast rfl (Subtype.ext (congrArg (fun w : W => (w : E)) γ.source)), ?_⟩
    rw [Path.subpath_self]
    refine path_homotopic_of_forall_mem_convex (convex_singleton ((γ 0 : W) : E))
      (singleton_subset_iff.mpr (γ 0).2) _ _ (fun s => rfl) (fun s => ?_)
    change (a : E) = ((γ 0 : W) : E)
    rw [γ.source]
  let Tr : Set ℝ := {r | r ∈ Icc (0 : ℝ) 1 ∧ (γ.extend r : E) ∈ S}
  have hTr : IsClosed Tr :=
    isClosed_Icc.inter (hS.isClosed.preimage (continuous_subtype_val.comp γ.continuous_extend))
  let A : Set ℝ := {r | ∃ hr : r ∈ Icc (0 : ℝ) 1, ∃ hS' : ((γ ⟨r, hr⟩ : W) : E) ∈ S,
    Good ⟨r, hr⟩ hS'}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, hS0, hgood0⟩
  have hAbdd : BddAbove A := ⟨1, fun r hr => hr.1.2⟩
  have hATr : A ⊆ Tr := by
    rintro r ⟨hr, hS', -⟩
    refine ⟨hr, ?_⟩
    rw [show γ.extend r = γ ⟨r, hr⟩ from Path.extend_extends' γ ⟨r, hr⟩]
    exact hS'
  have hs0 : 0 ≤ sSup A := le_csSup hAbdd hA0
  have hs1 : sSup A ≤ 1 := csSup_le ⟨0, hA0⟩ fun r hr => hr.1.2
  have hsTr : sSup A ∈ Tr :=
    hTr.closure_subset (closure_mono hATr (csSup_mem_closure ⟨0, hA0⟩ hAbdd))
  have hmemS : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), r ∈ Tr → ((γ ⟨r, hr⟩ : W) : E) ∈ S := by
    intro r hr hrT
    have h := hrT.2
    rwa [show γ.extend r = γ ⟨r, hr⟩ from Path.extend_extends' γ ⟨r, hr⟩] at h
  have hsA : sSup A ∈ A := by
    obtain ⟨r, hrA, hr⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (show sSup A - κ < sSup A by linarith)
    obtain ⟨hr01, hrS, hrgood⟩ := hrA
    have hrs : r ≤ sSup A := le_csSup hAbdd ⟨hr01, hrS, hrgood⟩
    refine ⟨⟨hs0, hs1⟩, hmemS _ ⟨hs0, hs1⟩ hsTr,
      hsmall ⟨r, hr01⟩ ⟨sSup A, hs0, hs1⟩ hrS _ ?_ hrgood⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r - sSup A| < κ
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hsone : sSup A = 1 := by
    by_contra hne
    have hlt : sSup A < 1 := lt_of_le_of_ne hs1 hne
    let D : Set ℝ := {r | r ∈ Tr ∧ sSup A < r}
    have hb1 : (1 : ℝ) ∈ Tr := by
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [Path.extend_one]
      exact b.2
    have hDne : D.Nonempty := ⟨1, hb1, hlt⟩
    have hDbdd : BddBelow D := ⟨sSup A, fun r hr => hr.2.le⟩
    have hsd : sSup A ≤ sInf D := le_csInf hDne fun r hr => hr.2.le
    have hdTr : sInf D ∈ Tr :=
      hTr.closure_subset (closure_mono (fun r hr => hr.1) (csInf_mem_closure hDne hDbdd))
    by_cases hdD : sInf D ∈ D
    · have hd01 := hdTr.1
      have hgd := hgap ⟨sSup A, hs0, hs1⟩ ⟨sInf D, hd01⟩ (hmemS _ ⟨hs0, hs1⟩ hsTr)
        (hmemS _ hd01 hdTr) hdD.2 (fun u hu1 hu2 huS => ?_) hsA.2.2
      · have hdA : sInf D ∈ A := ⟨hd01, hmemS _ hd01 hdTr, hgd⟩
        exact absurd (le_csSup hAbdd hdA) (not_le.mpr hdD.2)
      · have huD : (u : ℝ) ∈ D := by
          refine ⟨⟨u.2, ?_⟩, hu1⟩
          rw [show γ.extend (u : ℝ) = γ u from Path.extend_extends' γ u]
          exact huS
        exact absurd (csInf_le hDbdd huD) (not_le.mpr hu2)
    · have hdeq : sInf D = sSup A := by
        refine le_antisymm ?_ hsd
        by_contra hgt
        exact hdD ⟨hdTr, not_le.mp hgt⟩
      obtain ⟨r, hrD, hr⟩ := exists_lt_of_csInf_lt hDne (show sInf D < sSup A + κ by linarith)
      have hr01 := hrD.1.1
      have hrgood := hsmall ⟨sSup A, hs0, hs1⟩ ⟨r, hr01⟩ (hmemS _ ⟨hs0, hs1⟩ hsTr)
        (hmemS _ hr01 hrD.1) (by
          rw [Subtype.dist_eq, Real.dist_eq]
          change |sSup A - r| < κ
          exact abs_sub_lt_iff.mpr ⟨by linarith [hrD.2], by linarith [hrD.2]⟩) hsA.2.2
      have hrA : r ∈ A := ⟨hr01, hmemS _ hr01 hrD.1, hrgood⟩
      exact absurd (le_csSup hAbdd hrA) (not_le.mpr hrD.2)
  have h1A : (1 : ℝ) ∈ A := hsone ▸ hsA
  obtain ⟨hr1, hS1, σ, hσ⟩ := h1A
  have hb : b = ⟨((γ ⟨1, hr1⟩ : W) : E), hS1⟩ :=
    Subtype.ext (congrArg Subtype.val γ.target).symm
  refine ⟨σ.cast rfl hb, ?_⟩
  have e1 : γ.subpath 0 ⟨1, hr1⟩ = γ.cast γ.source γ.target := γ.subpath_zero_one
  rw [e1] at hσ
  have hfin := hσ.pathCast γ.source.symm γ.target.symm
  have hL : (γ.cast γ.source γ.target).cast γ.source.symm γ.target.symm = γ := by
    ext s
    rfl
  have hR : ((σ.map hinc).cast γ.source rfl).cast γ.source.symm γ.target.symm =
      (σ.cast rfl hb).map hinc := by
    ext s
    rfl
  rw [hL, hR] at hfin
  exact hfin

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceLoopDecomposition

section SurfaceSideLoops

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_path_homotopic_map_of_loops {T V : Type*} [TopologicalSpace T]
    [TopologicalSpace V] [PathConnectedSpace T] (f : C(T, V)) {R : Set V} (hR : range f ⊆ R)
    (x₀ : T)
    (hloop : ∀ γ : Path (f x₀) (f x₀), (∀ s, γ s ∈ R) →
      ∃ σ : Path x₀ x₀, γ.Homotopic (σ.map f.continuous))
    {a b : T} (p : Path (f a) (f b)) (hp : ∀ s, p s ∈ R) :
    ∃ τ : Path a b, p.Homotopic (τ.map f.continuous) := by
  let ωa := PathConnectedSpace.somePath x₀ a
  let ωb := PathConnectedSpace.somePath x₀ b
  let ℓ := (ωa.map f.continuous).trans (p.trans (ωb.map f.continuous).symm)
  have hℓ : ∀ s, ℓ s ∈ R := by
    intro s
    have hs : ℓ s ∈ range ℓ := mem_range_self s
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hs
    rcases hs with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      exact hR ⟨ωa u, rfl⟩
    · rw [← hu]
      exact hp u
    · rw [← hu]
      exact hR ⟨ωb u, rfl⟩
  obtain ⟨σ, hσ⟩ := hloop ℓ hℓ
  refine ⟨(ωa.symm.trans σ).trans ωb, ?_⟩
  rw [← Path.Homotopic.Quotient.eq] at hσ ⊢
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← hσ]
  simp only [ℓ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

theorem exists_surface_loop_homotopic_of_level {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W S O₁ O₂ Y : Set E} (hW : IsOpen W) (hS : IsCompact S) (hSW : S ⊆ W)
    [LocallyPathConnectedSpace S] (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hO : Disjoint O₁ O₂)
    (hWS : W \ S ⊆ O₁ ∪ O₂) {Φ : E → ℝ → E} {β : E → E} {τ : E → ℝ}
    (hΦc : ContinuousOn (fun q : E × ℝ => Φ q.1 q.2) (Y ×ˢ Icc 0 1))
    (hΦW : ∀ b ∈ Y, ∀ t ∈ Ioo (0 : ℝ) 1, Φ b t ∈ W)
    (hβc : ContinuousOn β W) (hτc : ContinuousOn τ W)
    (hinv : ∀ z ∈ W, β z ∈ Y ∧ τ z ∈ Ioo (0 : ℝ) 1 ∧ Φ (β z) (τ z) = z)
    (x₀ : S) (hlev : ∀ b ∈ Y, Φ b (τ x₀) ∈ O₂ ∪ S)
    (γ : Path (Set.inclusion hSW x₀) (Set.inclusion hSW x₀))
    (hγ : ∀ s, (γ s : E) ∈ O₁ ∪ S) :
    ∃ σ : Path x₀ x₀, γ.Homotopic (σ.map (continuous_inclusion hSW)) := by
  have hx₀W : (x₀ : E) ∈ W := hSW x₀.2
  let g : ℝ → E := fun s => (γ.extend s : E)
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  have hgW : ∀ s, g s ∈ W := fun s => (γ.extend s).2
  have hg0 : g 0 = x₀ := by
    change ((γ.extend 0 : W) : E) = x₀
    rw [Path.extend_zero]
  have hg1 : g 1 = x₀ := by
    change ((γ.extend 1 : W) : E) = x₀
    rw [Path.extend_one]
  let lev : ℝ × ℝ → ℝ := fun q => (1 - q.2) * τ (g q.1) + q.2 * τ x₀
  have hlevI : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, lev q ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    convex_Ioo (0 : ℝ) 1 (hinv _ (hgW q.1)).2.1 (hinv _ hx₀W).2.1 (sub_nonneg.mpr hq.2.2)
      hq.2.1 (by ring)
  have hβg : Continuous fun q : ℝ × ℝ => β (g q.1) :=
    hβc.comp_continuous (hg.comp continuous_fst) fun q => hgW q.1
  have hτg : Continuous fun q : ℝ × ℝ => τ (g q.1) :=
    hτc.comp_continuous (hg.comp continuous_fst) fun q => hgW q.1
  have hlevc : Continuous lev :=
    ((continuous_const.sub continuous_snd).mul hτg).add (continuous_snd.mul continuous_const)
  let Ψ : ℝ × ℝ → E := fun q => Φ (β (g q.1)) (lev q)
  have hΨc : ContinuousOn Ψ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hΦc.comp (hβg.prodMk hlevc).continuousOn fun q hq =>
      ⟨(hinv _ (hgW q.1)).1, (hlevI q hq).1.le, (hlevI q hq).2.le⟩
  have hΨW : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ψ q ∈ W := fun q hq =>
    hΦW _ (hinv _ (hgW q.1)).1 _ (hlevI q hq)
  have hside : ∀ s, g s = x₀ → ∀ u : ℝ, Ψ (s, u) = x₀ := by
    intro s hs u
    change Φ (β (g s)) ((1 - u) * τ (g s) + u * τ x₀) = x₀
    rw [hs, ← add_mul, sub_add_cancel, one_mul]
    exact (hinv _ hx₀W).2.2
  have hΨ0 : ∀ s, Ψ (s, 0) = g s := by
    intro s
    change Φ (β (g s)) ((1 - 0) * τ (g s) + 0 * τ x₀) = g s
    rw [sub_zero, one_mul, zero_mul, add_zero]
    exact (hinv _ (hgW s)).2.2
  refine exists_surface_path_homotopic_of_square hW hS hSW hO₁ hO₂ hO hWS hΨc hΨW
    (fun u _ => hside 0 hg0 u) (fun u _ => hside 1 hg1 u) (fun s hs => ?_) (fun s _ => ?_) γ
    (fun t => ?_)
  · rw [hΨ0]
    change ((γ.extend s : W) : E) ∈ O₁ ∪ S
    rw [show γ.extend s = γ ⟨s, hs⟩ from Path.extend_extends' γ ⟨s, hs⟩]
    exact hγ _
  · change Φ (β (g s)) ((1 - 1) * τ (g s) + 1 * τ x₀) ∈ O₂ ∪ S
    rw [sub_self, zero_mul, zero_add, one_mul]
    exact hlev _ (hinv _ (hgW s)).1
  · rw [hΨ0]
    exact congrArg Subtype.val (Path.extend_extends' γ t).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end SurfaceSideLoops
