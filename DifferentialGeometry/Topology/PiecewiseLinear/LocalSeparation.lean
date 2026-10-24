import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronLocalConnectedness

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_isPreconnected_arc {J C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hCpoly : IsPolyhedron C)
    (hρpl : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ J) {Va : Set (EuclideanSpace ℝ (Fin 2))} (hVa : IsOpen Va) (haVa : a ∈ Va)
    {δ : ℝ} (hδpos : 0 < δ) :
    ∃ Ja : Set (EuclideanSpace ℝ (Fin 2)), Ja ⊆ J ∧ Ja ⊆ Va ∧ a ∈ Ja ∧ IsPreconnected Ja ∧
      Ja ∈ 𝓝[J] a := by
  classical
  have hCloc : LocallyConnectedSpace C := hCpoly.locallyConnectedSpace
  have hTloc : LocallyConnectedSpace (J ×ˢ Icc (-1 : ℝ) 1 :
      Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := hρpl.homeomorph.locallyConnectedSpace
  have haT : ((a, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨ha, by constructor <;> norm_num⟩
  have hSopen : IsOpen ((Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ)) :
      Set (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
    (hVa.prod isOpen_Ioo).preimage continuous_subtype_val
  have hx₀S : (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ∈
      Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ) := ⟨haVa, by constructor <;> linarith⟩
  have hK'open : IsOpen (connectedComponentIn (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ))
      (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))) :=
    hSopen.connectedComponentIn
  have hx₀K' : (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ∈
      connectedComponentIn (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ)) ⟨(a, 0), haT⟩ :=
    mem_connectedComponentIn hx₀S
  obtain ⟨W, hWnhds, hWsub⟩ :=
    (mem_nhds_subtype _ ⟨(a, 0), haT⟩ _).mp (hK'open.mem_nhds hx₀K')
  refine ⟨Prod.fst '' (Subtype.val '' connectedComponentIn
    (Subtype.val ⁻¹' (Va ×ˢ Ioo (-δ) δ))
    (⟨(a, 0), haT⟩ : (J ×ˢ Icc (-1 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2) × ℝ)))),
    ?_, ?_, ⟨(a, 0), ⟨⟨(a, 0), haT⟩, hx₀K', rfl⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact v.2.1
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (connectedComponentIn_subset _ _ hv).1
  · exact (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).image _ continuous_fst.continuousOn
  · obtain ⟨W', hW'sub, hW'open, haW'⟩ := mem_nhds_iff.mp hWnhds
    obtain ⟨V₁, V₂, hV₁, hV₂, haV₁, h0V₂, hV12⟩ := isOpen_prod_iff.mp hW'open a 0 haW'
    refine mem_nhdsWithin.mpr ⟨V₁, hV₁, haV₁, ?_⟩
    rintro w ⟨hwV₁, hwJ⟩
    have hwT : ((w, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hwJ, by constructor <;> norm_num⟩
    exact ⟨(w, 0), ⟨⟨(w, 0), hwT⟩, hWsub (hW'sub (hV12 ⟨hwV₁, h0V₂⟩)), rfl⟩, rfl⟩

private theorem exists_collar_half_sign {J C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hCpoly : IsPolyhedron C)
    (hρpl : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) (hCa : C ∈ 𝓝 a)
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O) (haO : a ∈ O)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} (hGcont : ContinuousOn G O) (hGinj : InjOn G O)
    (hGzero : ∀ x ∈ C ∩ O, ((G x).2 = 0 ↔ x ∈ J)) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ), σ ≠ 0 ∧ IsOpen P ∧ a ∈ P ∧ P ⊆ C ∩ O ∧
      ∀ x ∈ P, (0 < σ * (G x).2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) := by
  classical
  have haC : a ∈ C := mem_of_mem_nhds hCa
  have haT : ((a, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨ha, by constructor <;> norm_num⟩
  have hρa : ρ (a, 0) = a := hρ0 a ha
  have hρcont : ContinuousOn ρ (J ×ˢ Icc (-1 : ℝ) 1) := hρpl.isPiecewiseAffineOn.continuousOn
  obtain ⟨Ja, δ, hδpos, hδ1, hJaJ, haJa, hJaconn, hJanhds, hJaO⟩ :
      ∃ (Ja : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ Ja ⊆ J ∧ a ∈ Ja ∧
        IsPreconnected Ja ∧ Ja ∈ 𝓝[J] a ∧ ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ O := by
    have hmem : ρ ⁻¹' O ∈ 𝓝[J ×ˢ Icc (-1 : ℝ) 1] ((a, (0 : ℝ))) := by
      refine hρcont _ haT ?_
      rw [hρa]
      exact hO.mem_nhds haO
    obtain ⟨O₁, hO₁, haO₁, hO₁sub⟩ := mem_nhdsWithin.mp hmem
    obtain ⟨Va, Vs, hVa, hVs, haVa, h0Vs, hbox⟩ := isOpen_prod_iff.mp hO₁ a 0 haO₁
    obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.isOpen_iff.mp hVs 0 h0Vs
    obtain ⟨δ, hδpos, hδ1, hIooVs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Ioo (-δ) δ ⊆ Vs := by
      refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun t ht => hδ₀sub ?_⟩
      have h1 : min δ₀ 1 ≤ δ₀ := min_le_left _ _
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIooIcc : Ioo (-δ) δ ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨Ja, hJaJ, hJaVa, haJa, hJaconn, hJanhds⟩ :=
      exists_isPreconnected_arc hCpoly hρpl ha hVa haVa hδpos
    refine ⟨Ja, δ, hδpos, hδ1, hJaJ, haJa, hJaconn, hJanhds, ?_⟩
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    exact hO₁sub ⟨hbox ⟨hJaVa hw, hIooVs hs⟩, ⟨hJaJ hw, hIooIcc hs⟩⟩
  have hIooIcc : Ioo (-δ) δ ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprodT : Ja ×ˢ Ioo (-δ) δ ⊆ J ×ˢ Icc (-1 : ℝ) 1 := fun z hz => ⟨hJaJ hz.1, hIooIcc hz.2⟩
  have hZC : ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    exact hρpl.bijOn.mapsTo (hprodT hz)
  have hZsub : ρ '' (Ja ×ˢ Ioo (-δ) δ) ⊆ C ∩ O := fun x hx => ⟨hZC hx, hJaO hx⟩
  have hZnhds : ρ '' (Ja ×ˢ Ioo (-δ) δ) ∈ 𝓝 a := by
    have hψcont : ContinuousOn (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1)) C :=
      hρpl.isPiecewiseAffineOn_invFunOn.continuousOn
    have hψa : Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) a = (a, 0) := by
      have h1 := hρpl.bijOn.injOn.leftInvOn_invFunOn haT
      rwa [hρa] at h1
    have hprodnhds : Ja ×ˢ Ioo (-δ) δ ∈ 𝓝[J ×ˢ Icc (-1 : ℝ) 1] ((a, (0 : ℝ))) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hJanhds
        (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, hδpos⟩))
    have htend : Filter.Tendsto (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1)) (𝓝[C] a)
        (𝓝[J ×ˢ Icc (-1 : ℝ) 1] (Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hψcont a haC)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          hρpl.bijOn.surjOn.mapsTo_invFunOn hx)
    rw [hψa] at htend
    obtain ⟨O₂, hO₂open, haO₂, hO₂sub⟩ := mem_nhdsWithin.mp (htend hprodnhds)
    refine Filter.mem_of_superset (Filter.inter_mem hCa (hO₂open.mem_nhds haO₂)) ?_
    rintro x ⟨hxC, hxO₂⟩
    exact ⟨Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1) x, hO₂sub ⟨hxO₂, hxC⟩,
      hρpl.bijOn.invOn_invFunOn.2 hxC⟩
  have haZ : a ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)) := mem_interior_iff_mem_nhds.mpr hZnhds
  have hzeroJ : ∀ w ∈ J, ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → ρ (w, s) ∈ J → s = 0 := by
    intro w hw s hs hmem
    have h1 : ρ (ρ (w, s), 0) = ρ (w, s) := hρ0 _ hmem
    have h2 := hρpl.bijOn.injOn
      (⟨hmem, by constructor <;> norm_num⟩ :
        ((ρ (w, s), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1)
      ⟨hw, hs⟩ h1
    exact (congrArg Prod.snd h2).symm
  have hsign : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) δ), ((G x).2 = 0 ↔ x ∈ J) := fun x hx =>
    hGzero x (hZsub hx)
  have hZpZ : ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ⊆ ρ '' (Ja ×ˢ Ioo (-δ) δ) := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩
    exact ⟨(w, s), ⟨hws.1, by linarith [hws.2.1], hws.2.2⟩, rfl⟩
  have hZmZ : ρ '' (Ja ×ˢ Ioo (-δ) 0) ⊆ ρ '' (Ja ×ˢ Ioo (-δ) δ) := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩
    exact ⟨(w, s), ⟨hws.1, hws.2.1, by linarith [hws.2.2]⟩, rfl⟩
  have hnzp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), (G x).2 ≠ 0 := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩ hzero
    have hJ' : ρ (w, s) ∈ J := (hsign _ (hZpZ ⟨(w, s), hws, rfl⟩)).mp hzero
    have hs0 := hzeroJ w (hJaJ hws.1) s (hIooIcc ⟨by linarith [hws.2.1], hws.2.2⟩) hJ'
    linarith [hws.2.1]
  have hnzm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x).2 ≠ 0 := by
    rintro _ ⟨⟨w, s⟩, hws, rfl⟩ hzero
    have hJ' : ρ (w, s) ∈ J := (hsign _ (hZmZ ⟨(w, s), hws, rfl⟩)).mp hzero
    have hs0 := hzeroJ w (hJaJ hws.1) s (hIooIcc ⟨hws.2.1, by linarith [hws.2.2]⟩) hJ'
    linarith [hws.2.2]
  have hconst : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S → S ⊆ O →
      (∀ x ∈ S, (G x).2 ≠ 0) → ∀ x ∈ S, ∀ x' ∈ S, 0 < (G x).2 → 0 < (G x').2 := by
    intro S hS hSO hSne x hx x' hx' hpos
    by_contra hcon
    have hneg : (G x').2 < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hSne x' hx')
    have himg : IsPreconnected ((fun z => (G z).2) '' S) := hS.image _ (hGcont.mono hSO).snd
    obtain ⟨z, hz, hz0⟩ := himg.ordConnected.out ⟨x', hx', rfl⟩ ⟨x, hx, rfl⟩
      (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Icc (G x').2 (G x).2)
    exact hSne z hz hz0
  have hZpconn : IsPreconnected (ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ)) :=
    (hJaconn.prod (convex_Ioo (0 : ℝ) δ).isPreconnected).image _
      (hρcont.mono fun z hz => ⟨hJaJ hz.1, hIooIcc ⟨by linarith [hz.2.1], hz.2.2⟩⟩)
  have hZmconn : IsPreconnected (ρ '' (Ja ×ˢ Ioo (-δ) 0)) :=
    (hJaconn.prod (convex_Ioo (-δ) (0 : ℝ)).isPreconnected).image _
      (hρcont.mono fun z hz => ⟨hJaJ hz.1, hIooIcc ⟨hz.2.1, by linarith [hz.2.2]⟩⟩)
  have hZpO : ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ⊆ O := fun x hx => hJaO (hZpZ hx)
  have hZmO : ρ '' (Ja ×ˢ Ioo (-δ) 0) ⊆ O := fun x hx => hJaO (hZmZ hx)
  have hGa : (G a).2 = 0 := (hGzero a ⟨haC, haO⟩).mpr ha
  have hGopen : IsOpen (G '' interior (ρ '' (Ja ×ˢ Ioo (-δ) δ))) := by
    refine invariance_of_domain_isOpen_image_of_finrank_eq ?_ isOpen_interior
      (hGcont.mono (interior_subset.trans hJaO)) (hGinj.mono (interior_subset.trans hJaO))
    simp [Module.finrank_prod]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hGopen (G a) ⟨a, haZ, rfl⟩
  have hnear : ∀ t : ℝ, |t| < ε →
      ∃ x ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), (G x).2 = t := by
    intro t ht
    have hdist : dist (((G a).1, t) : ℝ × ℝ) (G a) < ε := by
      rw [Prod.dist_eq]
      have h1 : dist ((G a).1) ((G a).1) = 0 := dist_self _
      have h2 : dist t ((G a).2) = |t| := by rw [Real.dist_eq, hGa, sub_zero]
      rw [h1, h2]
      exact max_lt hε ht
    obtain ⟨x, hx, hxeq⟩ := hball (Metric.mem_ball.mpr hdist)
    exact ⟨x, hx, by rw [hxeq]⟩
  obtain ⟨xp, hxp, hxpval⟩ := hnear (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨xm, hxm, hxmval⟩ := hnear (-(ε / 2)) (by rw [abs_of_neg (by linarith)]; linarith)
  have hclass : ∀ x ∈ interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), (G x).2 ≠ 0 →
      x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ) ∨ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0) := by
    intro x hx hne
    obtain ⟨⟨w, s⟩, hws, rfl⟩ := interior_subset hx
    rcases lt_trichotomy s 0 with hlt | heq | hgt
    · exact Or.inr ⟨(w, s), ⟨hws.1, hws.2.1, hlt⟩, rfl⟩
    · refine absurd ((hsign _ ⟨(w, s), hws, rfl⟩).mpr ?_) hne
      rw [heq, hρ0 w (hJaJ hws.1)]
      exact hJaJ hws.1
    · exact Or.inl ⟨(w, s), ⟨hws.1, hgt, hws.2.2⟩, rfl⟩
  obtain ⟨σ, hσ0, hσp, hσm⟩ : ∃ σ : ℝ, σ ≠ 0 ∧
      (∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < σ * (G x).2) ∧
      (∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), σ * (G x).2 < 0) := by
    by_cases hcase : ∃ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < (G x).2
    · obtain ⟨x₁, hx₁, hx₁pos⟩ := hcase
      have hallp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), 0 < (G x).2 := fun x hx =>
        hconst _ hZpconn hZpO hnzp x₁ hx₁ x hx hx₁pos
      have hallm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x).2 < 0 := by
        intro x hx
        by_contra hcon
        have hxpos : 0 < (G x).2 := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hnzm x hx))
        have hm : ∀ x' ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), 0 < (G x').2 := fun x' hx' =>
          hconst _ hZmconn hZmO hnzm x hx x' hx' hxpos
        rcases hclass xm hxm (by rw [hxmval]; intro hz; linarith) with hin | hin
        · have h := hallp xm hin
          rw [hxmval] at h
          linarith
        · have h := hm xm hin
          rw [hxmval] at h
          linarith
      exact ⟨1, one_ne_zero, fun x hx => by have := hallp x hx; linarith,
        fun x hx => by have := hallm x hx; linarith⟩
    · have hcase' : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), ¬0 < (G x).2 := fun x hx hpos =>
        hcase ⟨x, hx, hpos⟩
      have hallp : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (0 : ℝ) δ), (G x).2 < 0 := fun x hx =>
        lt_of_le_of_ne (not_lt.mp (hcase' x hx)) (hnzp x hx)
      have hallm : ∀ x ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), 0 < (G x).2 := by
        intro x hx
        by_contra hcon
        have hxneg : (G x).2 < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hnzm x hx)
        have hm : ∀ x' ∈ ρ '' (Ja ×ˢ Ioo (-δ) 0), (G x').2 < 0 := by
          intro x' hx'
          by_contra hcon'
          have hx'pos : 0 < (G x').2 := lt_of_le_of_ne (not_lt.mp hcon') (Ne.symm (hnzm x' hx'))
          have := hconst _ hZmconn hZmO hnzm x' hx' x hx hx'pos
          linarith
        rcases hclass xp hxp (by rw [hxpval]; intro hz; linarith) with hin | hin
        · have h := hallp xp hin
          rw [hxpval] at h
          linarith
        · have h := hm xp hin
          rw [hxpval] at h
          linarith
      exact ⟨-1, by norm_num, fun x hx => by have := hallp x hx; linarith,
        fun x hx => by have := hallm x hx; linarith⟩
  refine ⟨interior (ρ '' (Ja ×ˢ Ioo (-δ) δ)), σ, hσ0, isOpen_interior, haZ,
    interior_subset.trans hZsub, ?_⟩
  intro x hx
  obtain ⟨⟨w, s⟩, hws, rfl⟩ := interior_subset hx
  have hwJ : w ∈ J := hJaJ hws.1
  have hsIcc : s ∈ Icc (-1 : ℝ) 1 := hIooIcc hws.2
  have hRHS : (∃ s' ∈ Ioc (0 : ℝ) 1, ∃ w' ∈ J, ρ (w, s) = ρ (w', s')) ↔ 0 < s := by
    constructor
    · rintro ⟨s', hs', w', hw', heq⟩
      have hpair := hρpl.bijOn.injOn ⟨hwJ, hsIcc⟩
        (⟨hw', ⟨by linarith [hs'.1], hs'.2⟩⟩ :
          ((w', s') : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (-1 : ℝ) 1) heq
      have hss : s = s' := congrArg Prod.snd hpair
      linarith [hs'.1]
    · intro hpos
      exact ⟨s, ⟨hpos, le_of_lt (lt_of_lt_of_le hws.2.2 hδ1)⟩, w, hwJ, rfl⟩
  rw [hRHS]
  rcases lt_trichotomy s 0 with hlt | heq | hgt
  · have hneg := hσm _ ⟨(w, s), ⟨hws.1, hws.2.1, hlt⟩, rfl⟩
    exact ⟨fun hcon => absurd hcon (by linarith), fun hcon => absurd hcon (by linarith)⟩
  · have hz : (G (ρ (w, s))).2 = 0 := by
      refine (hsign _ ⟨(w, s), hws, rfl⟩).mpr ?_
      rw [heq, hρ0 w hwJ]
      exact hwJ
    rw [hz, mul_zero]
    exact ⟨fun hcon => absurd hcon (lt_irrefl 0), fun hcon => absurd hcon (by linarith)⟩
  · exact ⟨fun _ => hgt, fun _ => hσp _ ⟨(w, s), ⟨hws.1, hgt, hws.2.2⟩, rfl⟩⟩

theorem exists_sign_of_continuous_injective_of_zero_set_inter_eq
    {C J O : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hC : IsPolyhedron C)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) (hCa : C ∈ 𝓝 a)
    (hO : IsOpen O) (haO : a ∈ O)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    (hG : ContinuousOn G O) (hGinj : InjOn G O)
    (hzero : ∀ x ∈ C ∩ O, ((G x).2 = 0 ↔ x ∈ J)) :
    ∃ P σ, σ ≠ 0 ∧ IsOpen P ∧ a ∈ P ∧ P ⊆ C ∩ O ∧
      ∀ x ∈ P, (0 < σ * (G x).2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) :=
  exists_collar_half_sign hC hρ hρ0 ha hCa hO haO hG hGinj hzero

end DifferentialGeometry.Topology.PiecewiseLinear
