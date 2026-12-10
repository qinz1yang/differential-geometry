module

public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Manifold.AddCircle.Descent
public import DifferentialGeometry.Topology.Manifold.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.HalfSpaceExtension
public import DifferentialGeometry.Topology.Manifold.IntervalExtension
public import DifferentialGeometry.Topology.Compactness.TimeInterval
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.TimeDerivative
public import DifferentialGeometry.Geometry.Curve.Reparametrization

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.LoopSpace

open DifferentialGeometry.Topology.Homotopy.LoopModel


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isOpen_setOf_tangentBundle_snd_ne_zero :
    IsOpen {v : TangentBundle I M | v.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  set e := trivializationAt E (TangentSpace I) v.1 with he
  have hbase : v.1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) v.1
  have hvsrc : v ∈ e.source := (e.mem_source).mpr hbase
  have hU : IsOpen {z : M × E | z.2 ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_snd
  have hsub : e.source ∩ e ⁻¹' {z : M × E | z.2 ≠ 0} ⊆ {w : TangentBundle I M | w.2 ≠ 0} := by
    rintro ⟨proj, snd⟩ hw hw0
    have hsnd : snd = 0 := by simpa using hw0
    have hwb : proj ∈ e.baseSet := (e.mem_source).mp hw.1
    have h' := congrArg Prod.snd
      (e.apply_eq_prod_continuousLinearEquivAt ℝ proj hwb snd)
    exact hw.2 (by simpa only [hsnd, map_zero] using h')
  refine mem_of_superset ?_ hsub
  have hvU : v ∈ e.source ∩ e ⁻¹' {z : M × E | z.2 ≠ 0} := by
    refine ⟨hvsrc, ?_⟩
    change (e v).2 ≠ 0
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ v.1 hbase v.2]
    exact fun hcon => hv ((e.continuousLinearEquivAt ℝ v.1 hbase).map_eq_zero_iff.mp hcon)
  exact (e.isOpen_inter_preimage hU).mem_nhds hvU


omit [IsManifold I ∞ M] in
private theorem contMDiffOn_strip_of_lift {gamma : ℝ → ContinuousFreeLoop M} {a b : ℝ}
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ Icc a b)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => gamma p.1 p.2) (Icc a b ×ˢ univ) := by
  have hswap : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (Icc a b ×ˢ univ) :=
    hgamma.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun _ hp => ⟨hp.2, hp.1⟩)
  rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hswap
  exact AddCircle.contMDiffOn_of_comp_coe hswap

private noncomputable def loopFamilyOfContMDiffLift (G : ℝ × ℝ → M)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G)
    (hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1) :
    ℝ → ContinuousFreeLoop M :=
  fun t =>
    let hslice : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => G (x, t)) :=
      hG.comp (contDiff_id.prodMk contDiff_const).contMDiff
    let hloop : ContMDiff 𝓘(ℝ, ℝ) I ∞ (hper t).lift :=
      AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
        (f := fun x : ℝ => (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (g := (hper t).lift)
        QuotientAddGroup.mk_surjective
        hslice
    ⟨(hper t).lift, hloop.continuous⟩

omit [IsManifold I ∞ M] in
private theorem loopFamilyOfContMDiffLift_lift (G : ℝ × ℝ → M)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G)
    (hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1) :
    (fun p : ℝ × ℝ => loopFamilyOfContMDiffLift G hG hper p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = G := by
  funext p
  rfl

omit [IsManifold I ∞ M] in
private theorem loopFamilyOfContMDiffLift_eq_of_eqOn (G : ℝ × ℝ → M)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G)
    (hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1)
    {gamma : ℝ → ContinuousFreeLoop M} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ x : ℝ, G (x, t) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :
    ∀ t ∈ Icc a b, loopFamilyOfContMDiffLift G hG hper t = gamma t := by
  intro t ht
  apply ContinuousMap.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change G (x, t) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
  exact h t ht x


private theorem exists_immersed_lift_Icc_superset (G : ℝ × ℝ → M)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G)
    (hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1)
    {a b : ℝ} (hab : a < b)
    (hi : ∀ x t, t ∈ Icc a b →
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) x
        ((NormedSpace.fromTangentSpace x).symm 1) ≠ 0) :
    ∃ lo hi', lo < a ∧ b < hi' ∧
      ∀ x t, t ∈ Icc lo hi' →
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) x
        ((NormedSpace.fromTangentSpace x).symm 1) ≠ 0 := by
  let D : ℝ × ℝ → TangentBundle I M := fun p =>
    ⟨G p, mfderivWithin 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, p.2)) univ p.1
      ((NormedSpace.fromTangentSpace p.1).symm 1)⟩
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞ D := by
    have hGprod : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ G := by
      have h := hG
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    have hG' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ G (univ ×ˢ (univ : Set ℝ)) := by
      simpa only [univ_prod_univ] using hGprod.contMDiffOn
    have h := ContMDiffOn.time_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := I) (N := M)
      (γ := fun x t => G (x, t)) (s := univ) (u := univ) (n := ∞) (m := ∞)
      hG' uniqueDiffOn_univ le_rfl
    rw [← contMDiffOn_univ]
    simpa only [univ_prod_univ] using h
  let O : Set (ℝ × ℝ) := D ⁻¹' {v : TangentBundle I M | v.2 ≠ 0}
  have hO : IsOpen O :=
    (isOpen_setOf_tangentBundle_snd_ne_zero (I := I) (M := M)).preimage hD.continuous
  have hsub : (Icc (0 : ℝ) 1) ×ˢ (Icc a b) ⊆ O := by
    intro p hp
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, p.2)) univ p.1
      ((NormedSpace.fromTangentSpace p.1).symm 1) ≠ 0
    rw [mfderivWithin_univ]
    exact hi p.1 p.2 hp.2
  obtain ⟨lo, hi', hlo, hhi, hlarge⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_prod_Icc_superset_of_isOpen
      hab.le hO hsub
  refine ⟨lo, hi', hlo, hhi, ?_⟩
  intro x t ht
  have hperD : Function.Periodic (fun x : ℝ =>
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) x
        ((NormedSpace.fromTangentSpace x).symm 1)) 1 := by
    intro x
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) (x + 1) := by
      have hslice : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => G (y, t)) :=
        hG.comp (contDiff_id.prodMk contDiff_const).contMDiff
      exact hslice.mdifferentiableAt (by simp)
    have hd := DifferentialGeometry.Geometry.mfderiv_comp_add_apply_one
      (I := I) (γ := fun y : ℝ => G (y, t)) x 1 hmd
    have hfun : (fun y : ℝ => G (y + 1, t)) = fun y : ℝ => G (y, t) :=
      funext (fun y => hper t y)
    rw [hfun] at hd
    exact hd.symm
  obtain ⟨y, hy, hxy⟩ := hperD.exists_mem_Ico₀ (by norm_num) x
  rw [hxy]
  have hmem := hlarge (show (y, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc lo hi' from ⟨⟨hy.1, hy.2.le⟩, ht⟩)
  change mfderivWithin 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) univ y
    ((NormedSpace.fromTangentSpace y).symm 1) ≠ 0 at hmem
  rw [mfderivWithin_univ] at hmem
  exact hmem


private theorem exists_local_extension_of_contMDiffOn_strip
    [I.Boundaryless] [CompleteSpace E]
    {F : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M} {a b : ℝ} (hab : a < b)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ F (Icc a b ×ˢ univ))
    {q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle} (hq : q.1 ∈ Icc a b) :
    ∃ U : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M, ∃ V : Set (ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle),
      IsOpen V ∧ q ∈ V ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ U V ∧
        EqOn U F ((Icc a b ×ˢ univ) ∩ V) := by
  by_cases hqa : q.1 = a
  · let ψ := extChartAt 𝓘(ℝ, ℝ) q.2
    let ε := (b - a) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hab)
    have haε : a + ε ≤ b := by dsimp [ε]; linarith
    let U₀ : Set (ℝ × ℝ) := ψ.target ×ˢ Ioo (-ε) ε
    have hU₀ : IsOpen U₀ :=
      (isOpen_extChartAt_target (I := 𝓘(ℝ, ℝ)) q.2).prod isOpen_Ioo
    have hqU₀ : (ψ q.2, (0 : ℝ)) ∈ U₀ :=
      ⟨mem_extChartAt_target q.2, ⟨by linarith, hε⟩⟩
    let f : ℝ × ℝ → M := fun p => F (a + p.2, ψ.symm p.1)
    have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) := by
      have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (a + p.2, ψ.symm p.1)) (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) := by
        have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => a + p.2)
            (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) :=
          (contDiff_const.add contDiff_snd).contMDiff.contMDiffOn
        have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => ψ.symm p.1)
            (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℝ)) (x := q.2)).comp
            contDiff_fst.contMDiff.contMDiffOn (fun p hp => hp.1.1)
        exact h1.prodMk h2
      exact hF.comp hΦ (fun p hp => ⟨⟨le_add_of_nonneg_right hp.2.2, by
        have hp2 : p.2 < ε := hp.1.2.2
        linarith⟩, mem_univ _⟩)
    obtain ⟨V₀, hV₀, hqV₀, hV₀U₀, g, hg, hgeq⟩ :=
      DifferentialGeometry.Topology.exists_contMDiffOn_extension_across_halfSpace_boundary
        (I := I) (X := ℝ) (p := ψ q.2) (U := U₀) hU₀ hqU₀ hf
    let Vman : Set (ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :=
      {p | p.2 ∈ ψ.source ∧ (ψ p.2, p.1 - a) ∈ V₀}
    have hVman : IsOpen Vman := by
      have hsrc : IsOpen {p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle | p.2 ∈ ψ.source} :=
        (isOpen_extChartAt_source (I := 𝓘(ℝ, ℝ)) q.2).preimage continuous_snd
      have hcont : ContinuousOn (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, p.1 - a))
          {p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle | p.2 ∈ ψ.source} := by
        exact ((continuousOn_extChartAt (I := 𝓘(ℝ, ℝ)) q.2).comp continuous_snd.continuousOn
          (fun p hp => hp)).prodMk (continuous_fst.sub continuous_const).continuousOn
      have h := hcont.isOpen_inter_preimage hsrc hV₀
      convert h using 1
      ext p
      simp [Vman]
    have hqVman : q ∈ Vman := by
      refine ⟨mem_extChartAt_source q.2, ?_⟩
      have hq2 : q.1 - a = 0 := by rw [hqa]; ring
      rw [hq2]
      exact hqV₀
    refine ⟨fun p => g (ψ p.2, p.1 - a), Vman, hVman, hqVman, ?_, ?_⟩
    · have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, p.1 - a)) Vman := by
        have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => ψ p.2) Vman :=
          (contMDiffOn_extChartAt (I := 𝓘(ℝ, ℝ)) (n := ∞) (x := q.2)).comp
            contMDiffOn_snd (fun p hp => by
              rw [← extChartAt_source (I := 𝓘(ℝ, ℝ)) q.2]
              exact hp.1)
        have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => p.1 - a) Vman :=
          contMDiffOn_fst.sub contMDiffOn_const
        have hpair' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, p.1 - a)) Vman := h1.prodMk h2
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hpair'
      exact hg.comp hpair (fun p hp => hp.2)
    · intro p hp
      have hpV : (ψ p.2, p.1 - a) ∈ V₀ := hp.2.2
      have hpsrc : p.2 ∈ ψ.source := hp.2.1
      have hpstrip : (ψ p.2, p.1 - a) ∈ (univ ×ˢ Ici (0 : ℝ)) := by
        refine ⟨mem_univ _, ?_⟩
        have hp1 : a ≤ p.1 := hp.1.1.1
        exact sub_nonneg.mpr hp1
      have heq := hgeq ⟨hpV, hpstrip⟩
      change g (ψ p.2, p.1 - a) = F p
      rw [heq]
      change F (a + (p.1 - a), ψ.symm (ψ p.2)) = F p
      rw [show a + (p.1 - a) = p.1 by ring]
      rw [ψ.left_inv hpsrc]
  · by_cases hqb : q.1 = b
    · let ψ := extChartAt 𝓘(ℝ, ℝ) q.2
      let ε := (b - a) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hab)
      have hbε : b - ε ≥ a := by dsimp [ε]; linarith
      let U₀ : Set (ℝ × ℝ) := ψ.target ×ˢ Ioo (-ε) ε
      have hU₀ : IsOpen U₀ :=
        (isOpen_extChartAt_target (I := 𝓘(ℝ, ℝ)) q.2).prod isOpen_Ioo
      have hqU₀ : (ψ q.2, (0 : ℝ)) ∈ U₀ :=
        ⟨mem_extChartAt_target q.2, ⟨by linarith, hε⟩⟩
      let f : ℝ × ℝ → M := fun p => F (b - p.2, ψ.symm p.1)
      have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) := by
        have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (fun p : ℝ × ℝ => (b - p.2, ψ.symm p.1)) (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) := by
          have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => b - p.2)
              (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) :=
            (contDiff_const.sub contDiff_snd).contMDiff.contMDiffOn
          have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => ψ.symm p.1)
              (U₀ ∩ (univ ×ˢ Ici (0 : ℝ))) :=
            (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℝ)) (x := q.2)).comp
              contDiff_fst.contMDiff.contMDiffOn (fun p hp => hp.1.1)
          exact h1.prodMk h2
        exact hF.comp hΦ (fun p hp => ⟨⟨by
          have hp2 : p.2 < ε := hp.1.2.2
          linarith, sub_le_self b hp.2.2⟩, mem_univ _⟩)
      obtain ⟨V₀, hV₀, hqV₀, hV₀U₀, g, hg, hgeq⟩ :=
        DifferentialGeometry.Topology.exists_contMDiffOn_extension_across_halfSpace_boundary
          (I := I) (X := ℝ) (p := ψ q.2) (U := U₀) hU₀ hqU₀ hf
      let Vman : Set (ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :=
        {p | p.2 ∈ ψ.source ∧ (ψ p.2, b - p.1) ∈ V₀}
      have hVman : IsOpen Vman := by
        have hsrc : IsOpen {p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle | p.2 ∈ ψ.source} :=
          (isOpen_extChartAt_source (I := 𝓘(ℝ, ℝ)) q.2).preimage continuous_snd
        have hcont : ContinuousOn (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, b - p.1))
            {p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle | p.2 ∈ ψ.source} := by
          exact ((continuousOn_extChartAt (I := 𝓘(ℝ, ℝ)) q.2).comp continuous_snd.continuousOn
            (fun p hp => hp)).prodMk (continuous_const.sub continuous_fst).continuousOn
        have h := hcont.isOpen_inter_preimage hsrc hV₀
        convert h using 1
        ext p
        simp [Vman]
      have hqVman : q ∈ Vman := by
        refine ⟨mem_extChartAt_source q.2, ?_⟩
        have hq2 : b - q.1 = 0 := by rw [hqb]; ring
        rw [hq2]
        exact hqV₀
      refine ⟨fun p => g (ψ p.2, b - p.1), Vman, hVman, hqVman, ?_, ?_⟩
      · have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
            (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, b - p.1)) Vman := by
          have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => ψ p.2) Vman :=
            (contMDiffOn_extChartAt (I := 𝓘(ℝ, ℝ)) (n := ∞) (x := q.2)).comp
              contMDiffOn_snd (fun p hp => by
                rw [← extChartAt_source (I := 𝓘(ℝ, ℝ)) q.2]
                exact hp.1)
          have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
              (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => b - p.1) Vman :=
            contMDiffOn_const.sub contMDiffOn_fst
          have hpair' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
              (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (ψ p.2, b - p.1)) Vman := h1.prodMk h2
          rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hpair'
        exact hg.comp hpair (fun p hp => hp.2)
      · intro p hp
        have hpV : (ψ p.2, b - p.1) ∈ V₀ := hp.2.2
        have hpsrc : p.2 ∈ ψ.source := hp.2.1
        have hpstrip : (ψ p.2, b - p.1) ∈ (univ ×ˢ Ici (0 : ℝ)) := by
          refine ⟨mem_univ _, ?_⟩
          have hp2 : p.1 ≤ b := hp.1.1.2
          exact sub_nonneg.mpr hp2
        have heq := hgeq ⟨hpV, hpstrip⟩
        change g (ψ p.2, b - p.1) = F p
        rw [heq]
        change F (b - (b - p.1), ψ.symm (ψ p.2)) = F p
        rw [show b - (b - p.1) = p.1 by ring]
        rw [ψ.left_inv hpsrc]
    · let V : Set (ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := Ioo a b ×ˢ univ
      have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
      have hqV : q ∈ V := by
        refine ⟨⟨lt_of_le_of_ne hq.1 (Ne.symm hqa), lt_of_le_of_ne hq.2 hqb⟩, mem_univ _⟩
      have hmono : V ⊆ Icc a b ×ˢ univ := by
        intro p hp
        exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
      exact ⟨F, V, hV, hqV, hF.mono hmono, fun _ _ => rfl⟩


theorem exists_smooth_loopFamily_extension [I.Boundaryless] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (gamma : ℝ → ContinuousFreeLoop M)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ Icc a b)) :
    ∃ gammaExt : ℝ → ContinuousFreeLoop M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ univ) ∧
      ∀ t ∈ Icc a b, gammaExt t = gamma t := by
  rcases lt_or_eq_of_le hab with hablt | rfl
  · have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => gamma p.1 p.2) (Icc a b ×ˢ univ) :=
      contMDiffOn_strip_of_lift hgamma
    let clamp : ℝ → ℝ := fun t => max a (min b t)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t, clamp t ∈ Icc a b :=
      fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_eq : ∀ t ∈ Icc a b, clamp t = t := by
      intro t ht
      dsimp only [clamp]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    let F₀ : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M := fun p => gamma (clamp p.1) p.2
    have hF₀_cont : Continuous F₀ := by
      have hΦ : Continuous (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (clamp p.1, p.2)) :=
        (hclamp_cont.comp continuous_fst).prodMk continuous_snd
      have hmaps : MapsTo (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => (clamp p.1, p.2))
          univ (Icc a b ×ˢ univ) :=
        fun p _ => ⟨hclamp_mem p.1, mem_univ _⟩
      have hcont := hF.continuousOn.comp hΦ.continuousOn hmaps
      simpa only [Function.comp_def, F₀] using continuousOn_univ.mp hcont
    have hloc : ∀ q ∈ Icc a b ×ˢ univ, ∃ U : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M,
        ∃ V : Set (ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle), IsOpen V ∧ q ∈ V ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ U V ∧
          EqOn U F₀ ((Icc a b ×ˢ univ) ∩ V) := by
      intro q hq
      obtain ⟨U, V, hV, hqV, hU, hEq⟩ :=
        exists_local_extension_of_contMDiffOn_strip hablt hF hq.1
      refine ⟨U, V, hV, hqV, hU, ?_⟩
      intro p hp
      exact (hEq hp).trans (by
        change gamma p.1 p.2 = gamma (clamp p.1) p.2
        rw [hclamp_eq p.1 hp.1.1])
    obtain ⟨g, hg_cont, hg_eq, N, hN, hKN, hgN⟩ :=
      DifferentialGeometry.Topology.exists_contMDiffOn_eqOn_of_locally_extendable
        (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I := I) (n := (⊤ : ℕ∞)) hF₀_cont
        (isCompact_Icc.prod isCompact_univ) hloc
    obtain ⟨V, W, hV, _hW, hseg, hWuniv, hVW⟩ :=
      generalized_tube_lemma (isCompact_Icc (a := a) (b := b))
        (isCompact_univ (X := DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) hN hKN
    have hVN : V ×ˢ (univ : Set DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) ⊆ N :=
      fun p hp => hVW ⟨hp.1, hWuniv (mem_univ p.2)⟩
    obtain ⟨rho, lo, hi, hlo, hhi, hrho, hrhoid, _hrhoderiv, hrhorange⟩ :=
      DifferentialGeometry.exists_smooth_time_clamp_range_subset hV hablt hseg
    let G : ℝ × ℝ → M := fun p => g (rho p.2, (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G := by
      have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (rho p.2, (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :=
        (hrho.contMDiff.comp contDiff_snd.contMDiff).prodMk
          (AddCircle.contMDiff_coe.comp contDiff_fst.contMDiff)
      have hmaps : MapsTo (fun p : ℝ × ℝ => (rho p.2, (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) univ N :=
        fun p _ => hVN ⟨hrhorange p.2, mem_univ _⟩
      exact contMDiffOn_univ.mp (hgN.comp hΦ.contMDiffOn hmaps)
    have hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1 := by
      intro t x
      change g (rho t, ((x + 1 : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = g (rho t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      rw [AddCircle.coe_add_period (1 : ℝ) x]
    have hGagree : ∀ t ∈ Icc a b, ∀ x : ℝ, G (x, t) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
      intro t ht x
      change g (rho t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      have htlo : t ∈ Icc lo hi := ⟨hlo.le.trans ht.1, ht.2.trans hhi.le⟩
      rw [hrhoid htlo]
      simp only [id_eq]
      have hgx := hg_eq (show (t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∈ Icc a b ×ˢ univ from ⟨ht, mem_univ _⟩)
      rw [hgx]
      change gamma (clamp t) (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      rw [hclamp_eq t ht]
    exact ⟨loopFamilyOfContMDiffLift G hG hper, by
        rw [loopFamilyOfContMDiffLift_lift]
        simpa only [univ_prod_univ] using hG.contMDiffOn,
      loopFamilyOfContMDiffLift_eq_of_eqOn G hG hper hGagree⟩
  · have hloop : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => gamma a (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hΨ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ => (x, a)) :=
        (contDiff_id.prodMk contDiff_const).contMDiff
      have hmaps : MapsTo (fun x : ℝ => (x, a)) univ (univ ×ˢ Icc a a) :=
        fun x _ => ⟨mem_univ _, ⟨le_rfl, le_rfl⟩⟩
      have h := hgamma.comp hΨ.contMDiffOn hmaps
      simpa only [Function.comp_def] using contMDiffOn_univ.mp h
    let gammaExt : ℝ → ContinuousFreeLoop M := fun _ => gamma a
    refine ⟨gammaExt, ?_, ?_⟩
    · have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun p : ℝ × ℝ => gamma a (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
        hloop.comp contDiff_fst.contMDiff
      simpa only [gammaExt] using hlift.contMDiffOn
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      subst t
      rfl

theorem exists_smooth_immersed_loopFamily_extension [I.Boundaryless] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (gamma : ℝ → ContinuousFreeLoop M)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ Icc a b))
    (hi : ∀ x t, t ∈ Icc a b →
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x (1 : ℝ) ≠ 0) :
    ∃ gammaExt : ℝ → ContinuousFreeLoop M, ∃ lo hi' : ℝ,
      lo < a ∧ b < hi' ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ univ) ∧
      (∀ x t, t ∈ Icc lo hi' →
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => gammaExt t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x (1 : ℝ) ≠ 0) ∧
      ∀ t ∈ Icc a b, gammaExt t = gamma t := by
  rcases lt_or_eq_of_le hab with hablt | rfl
  · obtain ⟨gammaExt, hsm, heq⟩ :=
      exists_smooth_loopFamily_extension (I := I) hab gamma hgamma
    let G : ℝ × ℝ → M := fun p => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
    have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G := by
      have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G univ := by
        simpa only [G, univ_prod_univ] using hsm
      exact contMDiffOn_univ.mp h
    have hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1 := by
      intro t x
      change gammaExt t ((x + 1 : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = gammaExt t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      rw [AddCircle.coe_add_period (1 : ℝ) x]
    have hiG : ∀ x t, t ∈ Icc a b →
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) x (1 : ℝ) ≠ 0 := by
      intro x t ht
      have hfun : (fun y : ℝ => G (y, t)) = fun y : ℝ => gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
        funext y
        change gammaExt t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
        rw [heq t ht]
      rw [hfun]
      exact hi x t ht
    obtain ⟨lo, hi', hlo, hhi, himm⟩ :=
      exists_immersed_lift_Icc_superset G hG hper hablt hiG
    refine ⟨gammaExt, lo, hi', hlo, hhi, hsm, ?_, heq⟩
    · intro x t ht
      exact himm x t ht
  · have hloop : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => gamma a (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hΨ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ => (x, a)) :=
        (contDiff_id.prodMk contDiff_const).contMDiff
      have hmaps : MapsTo (fun x : ℝ => (x, a)) univ (univ ×ˢ Icc a a) :=
        fun x _ => ⟨mem_univ _, ⟨le_rfl, le_rfl⟩⟩
      have h := hgamma.comp hΨ.contMDiffOn hmaps
      simpa only [Function.comp_def] using contMDiffOn_univ.mp h
    let gammaExt : ℝ → ContinuousFreeLoop M := fun _ => gamma a
    have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => p.1) := contMDiff_fst
      have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun p : ℝ × ℝ => gamma a (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := hloop.comp hfst
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      simpa only [gammaExt] using h
    refine ⟨gammaExt, a - 1, a + 1, by linarith, by linarith, ?_, ?_, ?_⟩
    · simpa only [univ_prod_univ] using hlift.contMDiffOn
    · intro x t ht
      have h := hi x a ⟨le_rfl, le_rfl⟩
      simpa only [gammaExt] using h
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      subst t
      rfl

omit [IsManifold I ∞ M] in
theorem exists_smooth_loopFamily_extension_of_retraction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : Set F} (hU : IsOpen U) (hrange : range e ⊆ U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (hleft : Function.LeftInverse r e)
    {a b : ℝ} (hab : a ≤ b) (gamma : ℝ → ContinuousFreeLoop M)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ Icc a b)) :
    ∃ gammaExt : ℝ → ContinuousFreeLoop M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ univ) ∧
      ∀ t ∈ Icc a b, gammaExt t = gamma t := by
  rcases lt_or_eq_of_le hab with hablt | rfl
  · have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => gamma p.1 p.2) (Icc a b ×ˢ univ) :=
      contMDiffOn_strip_of_lift hgamma
    obtain ⟨G, hG, hGeq⟩ :=
      _root_.Manifold.exists_contMDiff_extension_Icc_of_retraction
        (I := 𝓘(ℝ, ℝ)) (J := I) (X := DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) (Y := M) (F := F)
        he r U hU hrange hr hleft hF
    let Glift : ℝ × ℝ → M := fun p => G (p.2, (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    have hGlift : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ Glift := by
      have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (p.2, (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :=
        contMDiff_snd.prodMk (AddCircle.contMDiff_coe.comp contMDiff_fst)
      exact hG.comp hΦ
    have hGliftSelf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Glift := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hGlift
      exact hGlift
    have hper : ∀ t, Function.Periodic (fun x : ℝ => Glift (x, t)) 1 := by
      intro t x
      change G (t, ((x + 1 : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = G (t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      rw [AddCircle.coe_add_period (1 : ℝ) x]
    have hGagree : ∀ t ∈ Icc a b, ∀ x : ℝ, Glift (x, t) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
      intro t ht x
      change G (t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) = gamma t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      rw [hGeq (show (t, (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∈ Icc a b ×ˢ univ from ⟨ht, mem_univ _⟩)]
    exact ⟨loopFamilyOfContMDiffLift Glift hGliftSelf hper, by
        rw [loopFamilyOfContMDiffLift_lift]
        simpa only [univ_prod_univ] using hGliftSelf.contMDiffOn,
      loopFamilyOfContMDiffLift_eq_of_eqOn Glift hGliftSelf hper hGagree⟩
  · have hloop : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => gamma a (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hΨ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ => (x, a)) :=
        (contDiff_id.prodMk contDiff_const).contMDiff
      have hmaps : MapsTo (fun x : ℝ => (x, a)) univ (univ ×ˢ Icc a a) :=
        fun x _ => ⟨mem_univ _, ⟨le_rfl, le_rfl⟩⟩
      have h := hgamma.comp hΨ.contMDiffOn hmaps
      simpa only [Function.comp_def] using contMDiffOn_univ.mp h
    let gammaExt : ℝ → ContinuousFreeLoop M := fun _ => gamma a
    have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => p.1) := contMDiff_fst
      have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun p : ℝ × ℝ => gamma a (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := hloop.comp hfst
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      simpa only [gammaExt] using h
    refine ⟨gammaExt, ?_, ?_⟩
    · simpa only [univ_prod_univ] using hlift.contMDiffOn
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      subst t
      rfl

theorem exists_smooth_immersed_loopFamily_extension_of_retraction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : Set F} (hU : IsOpen U) (hrange : range e ⊆ U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (hleft : Function.LeftInverse r e)
    {a b : ℝ} (hab : a ≤ b) (gamma : ℝ → ContinuousFreeLoop M)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => gamma p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ Icc a b))
    (hi : ∀ x t, t ∈ Icc a b →
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x (1 : ℝ) ≠ 0) :
    ∃ gammaExt : ℝ → ContinuousFreeLoop M, ∃ lo hi' : ℝ,
      lo < a ∧ b < hi' ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (univ ×ˢ univ) ∧
      (∀ x t, t ∈ Icc lo hi' →
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => gammaExt t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x (1 : ℝ) ≠ 0) ∧
      ∀ t ∈ Icc a b, gammaExt t = gamma t := by
  rcases lt_or_eq_of_le hab with hablt | rfl
  · obtain ⟨gammaExt, hsm, heq⟩ :=
      exists_smooth_loopFamily_extension_of_retraction (I := I) he hU hrange hr hleft
        hab gamma hgamma
    let G : ℝ × ℝ → M := fun p => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
    have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G := by
      have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G univ := by
        simpa only [G, univ_prod_univ] using hsm
      exact contMDiffOn_univ.mp h
    have hper : ∀ t, Function.Periodic (fun x : ℝ => G (x, t)) 1 := by
      intro t x
      change gammaExt t ((x + 1 : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = gammaExt t (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      rw [AddCircle.coe_add_period (1 : ℝ) x]
    have hiG : ∀ x t, t ∈ Icc a b →
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => G (y, t)) x (1 : ℝ) ≠ 0 := by
      intro x t ht
      have hfun : (fun y : ℝ => G (y, t)) = fun y : ℝ => gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
        funext y
        change gammaExt t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = gamma t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
        rw [heq t ht]
      rw [hfun]
      exact hi x t ht
    obtain ⟨lo, hi', hlo, hhi, himm⟩ :=
      exists_immersed_lift_Icc_superset G hG hper hablt hiG
    exact ⟨gammaExt, lo, hi', hlo, hhi, hsm, himm, heq⟩
  · have hloop : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => gamma a (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hΨ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ => (x, a)) :=
        (contDiff_id.prodMk contDiff_const).contMDiff
      have hmaps : MapsTo (fun x : ℝ => (x, a)) univ (univ ×ˢ Icc a a) :=
        fun x _ => ⟨mem_univ _, ⟨le_rfl, le_rfl⟩⟩
      have h := hgamma.comp hΨ.contMDiffOn hmaps
      simpa only [Function.comp_def] using contMDiffOn_univ.mp h
    let gammaExt : ℝ → ContinuousFreeLoop M := fun _ => gamma a
    have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => gammaExt p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × ℝ => p.1) := contMDiff_fst
      have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun p : ℝ × ℝ => gamma a (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := hloop.comp hfst
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      simpa only [gammaExt] using h
    refine ⟨gammaExt, a - 1, a + 1, by linarith, by linarith, ?_, ?_, ?_⟩
    · simpa only [univ_prod_univ] using hlift.contMDiffOn
    · intro x t ht
      have h := hi x a ⟨le_rfl, le_rfl⟩
      simpa only [gammaExt] using h
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      subst t
      rfl

end DifferentialGeometry.Topology.LoopSpace
