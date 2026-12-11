module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Topology.VectorBundle.Homotopy
public import DifferentialGeometry.Topology.VectorBundle.ClosedDiscCompact
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology.VectorBundle

section RadialNormalization

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem exists_homeomorph_outside_disc (Q : TotalSpace F V → ℝ)
    (hQ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ Q)
    (hQsmul : ∀ (c : ℝ) (z : TotalSpace F V), Q ⟨z.proj, c • z.snd⟩ = c ^ 2 * Q z)
    {R : ℝ} (hR : 0 < R) :
    ∃ Θ : {z : TotalSpace F V // R ^ 2 < Q z} ≃ₜ {z : TotalSpace F V // Q z = 1} × Ioi R,
      (∀ z, ((Θ z).1 : TotalSpace F V) = ⟨z.1.proj, (Real.sqrt (Q z.1))⁻¹ • z.1.snd⟩ ∧
        ((Θ z).2 : ℝ) = Real.sqrt (Q z.1)) ∧
      ∀ (u : {z : TotalSpace F V // Q z = 1}) (t : Ioi R),
        ((Θ.symm (u, t)) : TotalSpace F V) = ⟨u.1.proj, (t : ℝ) • u.1.snd⟩ := by
  have hsmul : Continuous (fun z : ℝ × TotalSpace F V =>
      (⟨z.2.proj, z.1 • z.2.snd⟩ : TotalSpace F V)) :=
    (DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul (IB := IB) (F := F) (V := V)).continuous
  have hQc : Continuous Q := hQ.continuous
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hpos (z : {z : TotalSpace F V // R ^ 2 < Q z}) : 0 < Q z.1 := lt_of_le_of_lt hR2 z.2
  have hsqrt (z : {z : TotalSpace F V // R ^ 2 < Q z}) : 0 < Real.sqrt (Q z.1) :=
    Real.sqrt_pos.mpr (hpos z)
  have hunit (z : {z : TotalSpace F V // R ^ 2 < Q z}) :
      Q ⟨z.1.proj, (Real.sqrt (Q z.1))⁻¹ • z.1.snd⟩ = 1 := by
    rw [hQsmul, inv_pow, Real.sq_sqrt (hpos z).le, inv_mul_cancel₀ (hpos z).ne']
  have hlarge (z : {z : TotalSpace F V // R ^ 2 < Q z}) : R < Real.sqrt (Q z.1) := by
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
      _ < Real.sqrt (Q z.1) := Real.sqrt_lt_sqrt hR2 z.2
  have hout (u : {z : TotalSpace F V // Q z = 1}) (t : Ioi R) :
      R ^ 2 < Q ⟨u.1.proj, (t : ℝ) • u.1.snd⟩ := by
    rw [hQsmul, u.2, mul_one]
    exact pow_lt_pow_left₀ t.2 hR.le two_ne_zero
  let fwd : {z : TotalSpace F V // R ^ 2 < Q z} → {z : TotalSpace F V // Q z = 1} × Ioi R :=
    fun z => (⟨⟨z.1.proj, (Real.sqrt (Q z.1))⁻¹ • z.1.snd⟩, hunit z⟩,
      ⟨Real.sqrt (Q z.1), hlarge z⟩)
  let bwd : {z : TotalSpace F V // Q z = 1} × Ioi R → {z : TotalSpace F V // R ^ 2 < Q z} :=
    fun p => ⟨⟨p.1.1.proj, (p.2 : ℝ) • p.1.1.snd⟩, hout p.1 p.2⟩
  have hcoef : Continuous (fun z : {z : TotalSpace F V // R ^ 2 < Q z} =>
      (Real.sqrt (Q z.1))⁻¹) :=
    (Real.continuous_sqrt.comp (hQc.comp continuous_subtype_val)).inv₀ fun z => (hsqrt z).ne'
  have hfwd : Continuous fwd := by
    refine Continuous.prodMk ?_ ?_
    · exact (hsmul.comp (hcoef.prodMk continuous_subtype_val)).subtype_mk _
    · exact (Real.continuous_sqrt.comp (hQc.comp continuous_subtype_val)).subtype_mk _
  have hbwd : Continuous bwd := by
    refine Continuous.subtype_mk ?_ _
    exact hsmul.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have hleft : Function.LeftInverse bwd fwd := by
    intro z
    apply Subtype.ext
    change (⟨z.1.proj, Real.sqrt (Q z.1) • (Real.sqrt (Q z.1))⁻¹ • z.1.snd⟩ :
      TotalSpace F V) = z.1
    rw [smul_smul, mul_inv_cancel₀ (hsqrt z).ne', one_smul]
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨u, t⟩
    have hQt : Q (bwd (u, t)).1 = (t : ℝ) ^ 2 := by
      change Q ⟨u.1.proj, (t : ℝ) • u.1.snd⟩ = _
      rw [hQsmul, u.2, mul_one]
    have ht : 0 < (t : ℝ) := hR.trans t.2
    have hst : Real.sqrt (Q (bwd (u, t)).1) = t := by
      rw [hQt, Real.sqrt_sq ht.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hst)
    change (⟨u.1.proj, (Real.sqrt (Q (bwd (u, t)).1))⁻¹ • (t : ℝ) • u.1.snd⟩ :
      TotalSpace F V) = u.1
    rw [hst, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  refine ⟨⟨⟨fwd, bwd, hleft, hright⟩, hfwd, hbwd⟩, fun z => ⟨rfl, rfl⟩, fun u t => rfl⟩

end RadialNormalization

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]
  {N : Type*} [MetricSpace N] [ProperSpace N]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V] in
private theorem norm_smul_unit {u : TotalSpace F V} (hu : ‖u.2‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖((⟨u.proj, t • u.2⟩ : TotalSpace F V)).2‖ = t := by
  change ‖t • u.2‖ = t
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]

omit [FiniteDimensional ℝ F] [IsContinuousRiemannianBundle F V] in
private theorem isPreconnected_outside_of_isPreconnected_sphereBundle
    (hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1}) {T : ℝ} (hT : 0 ≤ T) :
    IsPreconnected {z : TotalSpace F V | T < ‖z.2‖} := by
  have himage : {z : TotalSpace F V | T < ‖z.2‖} =
      (fun p : TotalSpace F V × ℝ => (⟨p.1.proj, p.2 • p.1.2⟩ : TotalSpace F V)) ''
        ({z : TotalSpace F V | ‖z.2‖ = 1} ×ˢ Ioi T) := by
    ext z
    constructor
    · intro hz
      have hz' : T < ‖z.2‖ := hz
      have hpos : 0 < ‖z.2‖ := hT.trans_lt hz'
      refine ⟨(⟨z.proj, ‖z.2‖⁻¹ • z.2⟩, ‖z.2‖), ⟨?_, hz'⟩, ?_⟩
      · change ‖‖z.2‖⁻¹ • z.2‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · change (⟨z.proj, ‖z.2‖ • ‖z.2‖⁻¹ • z.2⟩ : TotalSpace F V) = z
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have ht' : T < t := ht
      change T < ‖((⟨u.proj, t • u.2⟩ : TotalSpace F V)).2‖
      rw [norm_smul_unit hu (hT.trans ht'.le)]
      exact ht'
  rw [himage]
  exact (hS.prod isPreconnected_Ioi).image _
    ((_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
      (continuous_snd.prodMk continuous_fst)).continuousOn

omit [FiniteDimensional ℝ F] in
private theorem not_isBounded_of_forall_exists_norm_gt (e : TotalSpace F V ≃ₜ N) {A : Set N}
    (hA : ∀ M : ℝ, ∃ x ∈ A, M < ‖(e.symm x).2‖) : ¬ Bornology.IsBounded A := by
  intro hbdd
  have hc : IsCompact (closure A) := hbdd.isCompact_closure
  have hr : Continuous (fun x : N => ‖(e.symm x).2‖) :=
    continuous_fiberRadius.comp e.symm.continuous
  obtain ⟨M, hM⟩ := (hc.image hr).bddAbove
  obtain ⟨x, hx, hxM⟩ := hA M
  exact (hM ⟨x, subset_closure hx, rfl⟩).not_gt hxM

omit [FiniteDimensional ℝ F] in
theorem isPreconnected_and_not_isBounded_ray (e : TotalSpace F V ≃ₜ N) {u : TotalSpace F V}
    (hu : ‖u.2‖ = 1) (c : ℝ) :
    IsPreconnected ((fun t : ℝ => e ⟨u.proj, t • u.2⟩) '' Ioi c) ∧
      ¬ Bornology.IsBounded ((fun t : ℝ => e ⟨u.proj, t • u.2⟩) '' Ioi c) := by
  have hcont : Continuous (fun t : ℝ => e ⟨u.proj, t • u.2⟩) :=
    e.continuous.comp
      ((_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
      (continuous_id.prodMk continuous_const))
  refine ⟨isPreconnected_Ioi.image _ hcont.continuousOn, ?_⟩
  apply not_isBounded_of_forall_exists_norm_gt e
  intro M
  refine ⟨e ⟨u.proj, (max M c + 1 + |M|) • u.2⟩, ⟨max M c + 1 + |M|, ?_, rfl⟩, ?_⟩
  · change c < max M c + 1 + |M|
    have := le_max_right M c
    have := abs_nonneg M
    linarith
  · rw [e.symm_apply_apply, norm_smul_unit hu (by
      have := le_max_left M c
      have := neg_abs_le M
      linarith)]
    have := le_max_left M c
    have := abs_nonneg M
    linarith

variable [CompactSpace B]

omit [ProperSpace N] in
theorem unbounded_components_eq_of_isPreconnected_sphereBundle (e : TotalSpace F V ≃ₜ N)
    (hS : IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1}) (K : Set N) (hK : IsCompact K)
    (a b : N) (ha : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    (hb : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  have hr : Continuous (fun x : N => ‖(e.symm x).2‖) :=
    continuous_fiberRadius.comp e.symm.continuous
  obtain ⟨T₀, hT₀⟩ := (hK.image hr).bddAbove
  set T := max T₀ 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  let O : Set N := e '' {z : TotalSpace F V | T < ‖z.2‖}
  have hO : IsPreconnected O :=
    (isPreconnected_outside_of_isPreconnected_sphereBundle hS hT).image _ e.continuous.continuousOn
  have hOK : O ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hzK
    have h1 : ‖(e.symm (e z)).2‖ ≤ T₀ := hT₀ ⟨e z, hzK, rfl⟩
    rw [e.symm_apply_apply] at h1
    exact (lt_irrefl T) (hz.trans_le (h1.trans (le_max_left _ _)))
  have hD : Bornology.IsBounded (e '' {z : TotalSpace F V | ‖z.2‖ ≤ T}) :=
    (isCompact_transportedClosedDiscBundle e T).isBounded
  have hmeet : ∀ c : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      ∃ x ∈ O, x ∈ connectedComponentIn Kᶜ c := by
    intro c hc
    have hnot : ¬ connectedComponentIn Kᶜ c ⊆ e '' {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
      fun hsub => hc (hD.subset hsub)
    obtain ⟨x, hxc, hxD⟩ := not_subset.mp hnot
    refine ⟨x, ⟨e.symm x, ?_, e.apply_symm_apply x⟩, hxc⟩
    change T < ‖(e.symm x).2‖
    by_contra hle
    exact hxD ⟨e.symm x, not_lt.mp hle, e.apply_symm_apply x⟩
  obtain ⟨x, hxO, hxa⟩ := hmeet a ha
  obtain ⟨y, hyO, hyb⟩ := hmeet b hb
  have hxy : y ∈ connectedComponentIn Kᶜ x :=
    hO.subset_connectedComponentIn hxO hOK hyO
  rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hyb, connectedComponentIn_eq hxy]

theorem exists_two_unbounded_components_of_not_isPreconnected (e : TotalSpace F V ≃ₜ N)
    (hS : ¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1}) :
    ∃ K : Set N, IsCompact K ∧ ∃ a b : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) ∧
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b := by
  set S := {z : TotalSpace F V | ‖z.2‖ = 1} with hSdef
  obtain ⟨u, v, hu, hv, hSuv, ⟨p, hpS, hpu⟩, ⟨q, hqS, hqv⟩, huv⟩ : ∃ u v : Set (TotalSpace F V),
      IsOpen u ∧ IsOpen v ∧ S ⊆ u ∪ v ∧ (S ∩ u).Nonempty ∧ (S ∩ v).Nonempty ∧
        ¬ (S ∩ (u ∩ v)).Nonempty := by
    simpa only [IsPreconnected, not_forall, exists_prop] using hS
  let K : Set N := e '' {z : TotalSpace F V | ‖z.2‖ ≤ 1}
  have hK : IsCompact K := isCompact_transportedClosedDiscBundle e 1
  let ρ : TotalSpace F V → TotalSpace F V := fun z => ⟨z.proj, ‖z.2‖⁻¹ • z.2⟩
  let Out : Set (TotalSpace F V) := {z | 1 < ‖z.2‖}
  have hρc : ContinuousOn ρ Out := by
    have hn : ContinuousOn (fun z : TotalSpace F V => ‖z.2‖⁻¹) Out :=
      continuous_fiberRadius.continuousOn.inv₀ fun z hz => (zero_lt_one.trans hz).ne'
    exact
      (_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp_continuousOn
      (hn.prodMk continuousOn_id)
  have hρS : ∀ z ∈ Out, ρ z ∈ S := by
    intro z hz
    have hpos : 0 < ‖z.2‖ := zero_lt_one.trans hz
    change ‖‖z.2‖⁻¹ • z.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hKc : ∀ x, x ∈ Kᶜ ↔ e.symm x ∈ Out := by
    intro x
    constructor
    · intro hx
      change 1 < ‖(e.symm x).2‖
      by_contra hle
      exact hx ⟨e.symm x, not_lt.mp hle, e.apply_symm_apply x⟩
    · rintro hx ⟨z, hz, rfl⟩
      rw [e.symm_apply_apply] at hx
      exact (lt_irrefl (1 : ℝ)) (hx.trans_le hz)
  have hside : ∀ c : N, c ∈ Kᶜ →
      IsPreconnected (ρ '' (e.symm '' connectedComponentIn Kᶜ c)) ∧
        ρ '' (e.symm '' connectedComponentIn Kᶜ c) ⊆ S ∧
        ρ (e.symm c) ∈ ρ '' (e.symm '' connectedComponentIn Kᶜ c) := by
    intro c hc
    have hsub : e.symm '' connectedComponentIn Kᶜ c ⊆ Out := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hKc x).mp (connectedComponentIn_subset _ _ hx)
    refine ⟨((isPreconnected_connectedComponentIn).image _
      e.symm.continuous.continuousOn).image _ (hρc.mono hsub), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hρS z (hsub hz)
    · exact ⟨e.symm c, ⟨c, mem_connectedComponentIn hc, rfl⟩, rfl⟩
  have hone : ∀ c : N, c ∈ Kᶜ → ρ (e.symm c) ∈ u →
      ¬ (ρ '' (e.symm '' connectedComponentIn Kᶜ c) ∩ v).Nonempty := by
    intro c hc hcu hcv
    obtain ⟨hpre, hsubS, hmem⟩ := hside c hc
    obtain ⟨y, hy, hyuv⟩ := hpre u v hu hv (hsubS.trans hSuv) ⟨_, hmem, hcu⟩ hcv
    exact huv ⟨y, hsubS hy, hyuv⟩
  let a : N := e ⟨p.proj, (2 : ℝ) • p.2⟩
  let b : N := e ⟨q.proj, (2 : ℝ) • q.2⟩
  have hp1 : ‖p.2‖ = 1 := hpS
  have hq1 : ‖q.2‖ = 1 := hqS
  have hρa : ρ (e.symm a) = p := by
    change ρ (e.symm (e ⟨p.proj, (2 : ℝ) • p.2⟩)) = p
    rw [e.symm_apply_apply]
    change (⟨p.proj, ‖(2 : ℝ) • p.2‖⁻¹ • (2 : ℝ) • p.2⟩ : TotalSpace F V) = p
    rw [norm_smul, hp1, mul_one, Real.norm_two, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hρb : ρ (e.symm b) = q := by
    change ρ (e.symm (e ⟨q.proj, (2 : ℝ) • q.2⟩)) = q
    rw [e.symm_apply_apply]
    change (⟨q.proj, ‖(2 : ℝ) • q.2‖⁻¹ • (2 : ℝ) • q.2⟩ : TotalSpace F V) = q
    rw [norm_smul, hq1, mul_one, Real.norm_two, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have haK : a ∈ Kᶜ := by
    rw [hKc]
    change 1 < ‖(e.symm (e ⟨p.proj, (2 : ℝ) • p.2⟩)).2‖
    rw [e.symm_apply_apply, norm_smul_unit hp1 zero_le_two]
    norm_num
  have hbK : b ∈ Kᶜ := by
    rw [hKc]
    change 1 < ‖(e.symm (e ⟨q.proj, (2 : ℝ) • q.2⟩)).2‖
    rw [e.symm_apply_apply, norm_smul_unit hq1 zero_le_two]
    norm_num
  have hunb : ∀ (w : TotalSpace F V), ‖w.2‖ = 1 → e ⟨w.proj, (2 : ℝ) • w.2⟩ ∈ Kᶜ →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ (e ⟨w.proj, (2 : ℝ) • w.2⟩)) := by
    intro w hw hwK hbdd
    obtain ⟨hpre, hnb⟩ := isPreconnected_and_not_isBounded_ray e hw 1
    have hray : (fun t : ℝ => e ⟨w.proj, t • w.2⟩) '' Ioi 1 ⊆ Kᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hKc, e.symm_apply_apply]
      change 1 < ‖((⟨w.proj, t • w.2⟩ : TotalSpace F V)).2‖
      rw [norm_smul_unit hw (zero_le_one.trans (le_of_lt ht))]
      exact ht
    have h2 : e ⟨w.proj, (2 : ℝ) • w.2⟩ ∈ (fun t : ℝ => e ⟨w.proj, t • w.2⟩) '' Ioi 1 :=
      ⟨2, by norm_num, rfl⟩
    exact hnb (hbdd.subset (hpre.subset_connectedComponentIn h2 hray))
  refine ⟨K, hK, a, b, hunb p hp1 haK, hunb q hq1 hbK, fun heq => ?_⟩
  have hbmem : ρ (e.symm b) ∈ ρ '' (e.symm '' connectedComponentIn Kᶜ a) := by
    rw [heq]
    exact (hside b hbK).2.2
  apply hone a haK (by rw [hρa]; exact hpu)
  exact ⟨_, hbmem, by rw [hρb]; exact hqv⟩

theorem isPreconnected_sphereBundle_iff (e : TotalSpace F V ≃ₜ N) :
    IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} ↔
      ∀ K : Set N, IsCompact K → ∀ a b : N,
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  refine ⟨fun hS K hK a b ha hb =>
    unbounded_components_eq_of_isPreconnected_sphereBundle e hS K hK a b ha hb, fun h => ?_⟩
  by_contra hS
  obtain ⟨K, hK, a, b, ha, hb, hne⟩ := exists_two_unbounded_components_of_not_isPreconnected e hS
  exact hne (h K hK a b ha hb)

omit [CompactSpace B] in
theorem isConnected_sphereBundle_of_one_lt_finrank [ConnectedSpace B]
    (hF : 1 < Module.finrank ℝ F) : IsConnected {z : TotalSpace F V | ‖z.2‖ = 1} := by
  set S := {z : TotalSpace F V | ‖z.2‖ = 1} with hSdef
  let p : S → B := fun z => z.1.proj
  have hpc : Continuous p := (FiberBundle.continuous_proj F V).comp continuous_subtype_val
  have hfin : ∀ b : B, Module.finrank ℝ (V b) = Module.finrank ℝ F := fun b =>
    ((trivializationAt F V b).continuousLinearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv.finrank_eq
  have hfd : ∀ b : B, FiniteDimensional ℝ (V b) := fun b =>
    ((trivializationAt F V b).continuousLinearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv.symm.finiteDimensional
  have hfib : ∀ b : B, IsConnected (p ⁻¹' {b}) := by
    intro b
    have hrank : 1 < Module.rank ℝ (V b) := by
      rw [← Module.finrank_eq_rank, hfin b]
      exact_mod_cast hF
    have hsph : IsConnected (Metric.sphere (0 : V b) 1) := isConnected_sphere hrank 0 zero_le_one
    have : ConnectedSpace (Metric.sphere (0 : V b) 1) := isConnected_iff_connectedSpace.mp hsph
    let f : Metric.sphere (0 : V b) 1 → S := fun v =>
      ⟨⟨b, v.1⟩, by
        change ‖v.1‖ = 1
        exact norm_eq_of_mem_sphere v⟩
    have hf : Continuous f :=
      ((FiberBundle.totalSpaceMk_isInducing F V b).continuous.comp
        continuous_subtype_val).subtype_mk _
    have hrange : range f = p ⁻¹' {b} := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        rfl
      · intro hz
        obtain ⟨⟨b', w⟩, hw⟩ := z
        change b' = b at hz
        subst hz
        refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, rfl⟩
    rw [← hrange]
    exact isConnected_range hf
  have hsurj : Function.Surjective p := by
    intro b
    have : Nontrivial (V b) := Module.nontrivial_of_finrank_pos (by rw [hfin b]; omega)
    obtain ⟨v, hv⟩ := exists_norm_eq (V b) zero_le_one
    exact ⟨⟨⟨b, v⟩, hv⟩, rfl⟩
  have hopen : IsOpenMap p := by
    intro O hO
    obtain ⟨O', hO', hOO'⟩ := isOpen_induced_iff.mp hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hzO, rfl⟩
    let b₀ := z.1.proj
    let et := trivializationAt F V b₀
    have hb₀ : b₀ ∈ et.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
    let c : F := (et z.1).2
    let σ₀ : B → TotalSpace F V := fun b => et.toPartialHomeomorph.symm (b, c)
    have hzsrc : z.1 ∈ et.source := et.mem_source.mpr hb₀
    have het : et z.1 = (b₀, c) := Prod.ext (et.coe_fst hzsrc) rfl
    have hσ₀b₀ : σ₀ b₀ = z.1 := by
      change et.toPartialHomeomorph.symm (b₀, c) = z.1
      rw [← het]
      exact et.toPartialHomeomorph.left_inv hzsrc
    have htgt : (b₀, c) ∈ et.target := et.mem_target.mpr hb₀
    have hσ₀c : ContinuousAt σ₀ b₀ := by
      have h1 : ContinuousAt et.toPartialHomeomorph.symm (b₀, c) :=
        et.toPartialHomeomorph.continuousOn_symm.continuousAt (et.open_target.mem_nhds htgt)
      have h2 : ContinuousAt (fun b : B => (b, c)) b₀ := continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (x := b₀) h1 h2
    have hz1 : ‖z.1.2‖ = 1 := z.2
    have hnorm : ContinuousAt (fun b => ‖(σ₀ b).2‖) b₀ :=
      continuous_fiberRadius.continuousAt.comp hσ₀c
    have hne : ‖(σ₀ b₀).2‖ ≠ 0 := by rw [hσ₀b₀, hz1]; exact one_ne_zero
    let σ : B → TotalSpace F V := fun b => ⟨(σ₀ b).proj, ‖(σ₀ b).2‖⁻¹ • (σ₀ b).2⟩
    have hσc : ContinuousAt σ b₀ :=
      (_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).continuousAt.comp
        ((hnorm.inv₀ hne).prodMk hσ₀c)
    have hσb₀ : σ b₀ = z.1 := by
      change (⟨(σ₀ b₀).proj, ‖(σ₀ b₀).2‖⁻¹ • (σ₀ b₀).2⟩ : TotalSpace F V) = z.1
      rw [hσ₀b₀, hz1, inv_one, one_smul]
    have hzO' : z.1 ∈ O' := by
      have : z ∈ Subtype.val ⁻¹' O' := hOO'.symm ▸ hzO
      exact this
    have hev1 : ∀ᶠ b in 𝓝 b₀, σ b ∈ O' := hσc (hσb₀ ▸ hO'.mem_nhds hzO')
    have hev2 : ∀ᶠ b in 𝓝 b₀, b ∈ et.baseSet := et.open_baseSet.mem_nhds hb₀
    have hev3 : ∀ᶠ b in 𝓝 b₀, ‖(σ₀ b).2‖ ≠ 0 := hnorm.eventually_ne hne
    filter_upwards [hev1, hev2, hev3] with b h1 h2 h3
    have hσS : σ b ∈ S := by
      change ‖‖(σ₀ b).2‖⁻¹ • (σ₀ b).2‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3]
    have hproj : (σ b).proj = b := by
      change (et.toPartialHomeomorph.symm (b, c)).proj = b
      exact et.proj_symm_apply (et.mem_target.mpr h2)
    refine ⟨⟨σ b, hσS⟩, ?_, hproj⟩
    rw [← hOO']
    exact h1
  have hq : Topology.IsQuotientMap p := hopen.isQuotientMap hpc hsurj
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨z, -⟩ := hsurj b
  have hcc : connectedComponent z = univ := by
    rw [← hq.preimage_connectedComponent hfib z, PreconnectedSpace.connectedComponent_eq_univ,
      preimage_univ]
  have : ConnectedSpace S := connectedSpace_iff_connectedComponent.mpr ⟨z, hcc⟩
  exact isConnected_iff_connectedSpace.mpr this

omit [CompactSpace B] [FiniteDimensional ℝ F] in
private theorem exists_unbounded_component_of_nonempty_sphereBundle
    (e : TotalSpace F V ≃ₜ N) (hne : {z : TotalSpace F V | ‖z.2‖ = 1}.Nonempty) (K : Set N) (hK : IsCompact K) :
    ∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) := by
  obtain ⟨u, hu⟩ := hne
  have hr : Continuous (fun x : N => ‖(e.symm x).2‖) :=
    continuous_fiberRadius.comp e.symm.continuous
  obtain ⟨T₀, hT₀⟩ := (hK.image hr).bddAbove
  set T := max T₀ 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨hpre, hunb⟩ := isPreconnected_and_not_isBounded_ray e hu T
  let R : Set N := (fun t : ℝ => e ⟨u.proj, t • u.2⟩) '' Ioi T
  have hRK : R ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hK'
    have h1 : ‖(e.symm (e ⟨u.proj, t • u.2⟩)).2‖ ≤ T₀ := hT₀ ⟨_, hK', rfl⟩
    rw [Homeomorph.symm_apply_apply] at h1
    change ‖t • u.2‖ ≤ T₀ at h1
    have ht' : T < t := ht
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (hT.trans_lt ht')] at h1
    exact (lt_irrefl T) (ht'.trans_le (h1.trans (le_max_left _ _)))
  have ha : e ⟨u.proj, (T + 1) • u.2⟩ ∈ R := ⟨T + 1, by simp [Set.mem_Ioi], rfl⟩
  refine ⟨e ⟨u.proj, (T + 1) • u.2⟩, fun hb => hunb (hb.subset ?_)⟩
  exact hpre.subset_connectedComponentIn ha hRK

omit [CompactSpace B] [FiniteDimensional ℝ F] [IsContinuousRiemannianBundle F V]
  [ProperSpace N] in
private theorem isPreconnected_radialImage {P : Set (TotalSpace F V)} (hP : IsPreconnected P) (T : ℝ) :
    IsPreconnected ((fun p : TotalSpace F V × ℝ => (⟨p.1.proj, p.2 • p.1.2⟩ : TotalSpace F V)) ''
      (P ×ˢ Ioi T)) :=
  (hP.prod isPreconnected_Ioi).image _
    ((_root_.VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
      (continuous_snd.prodMk continuous_fst)).continuousOn

omit [ProperSpace N] in
private theorem exists_mem_component_radius_gt (e : TotalSpace F V ≃ₜ N) (K : Set N) (T : ℝ) (c : N)
    (hc : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c)) :
    ∃ x ∈ connectedComponentIn Kᶜ c, T < ‖(e.symm x).2‖ := by
  have hD : Bornology.IsBounded (e '' {z : TotalSpace F V | ‖z.2‖ ≤ T}) :=
    (isCompact_transportedClosedDiscBundle e T).isBounded
  have hnot : ¬ connectedComponentIn Kᶜ c ⊆ e '' {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
    fun hsub => hc (hD.subset hsub)
  obtain ⟨x, hxc, hxD⟩ := not_subset.mp hnot
  refine ⟨x, hxc, ?_⟩
  by_contra hle
  exact hxD ⟨e.symm x, not_lt.mp hle, e.apply_symm_apply x⟩

omit [ProperSpace N] in
private theorem unbounded_components_two_of_sphereBundle_subset_union (e : TotalSpace F V ≃ₜ N)
    {P Q : Set (TotalSpace F V)} (hP : IsPreconnected P) (hQ : IsPreconnected Q)
    (hPS : P ⊆ {z : TotalSpace F V | ‖z.2‖ = 1}) (hQS : Q ⊆ {z : TotalSpace F V | ‖z.2‖ = 1})
    (hS : {z : TotalSpace F V | ‖z.2‖ = 1} ⊆ P ∪ Q) (K : Set N) (hK : IsCompact K) (a b c : N)
    (ha : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    (hb : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b))
    (hc : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b ∨
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ c ∨
      connectedComponentIn Kᶜ b = connectedComponentIn Kᶜ c := by
  have hr : Continuous (fun x : N => ‖(e.symm x).2‖) :=
    continuous_fiberRadius.comp e.symm.continuous
  obtain ⟨T₀, hT₀⟩ := (hK.image hr).bddAbove
  set T := max T₀ 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  let rad : TotalSpace F V × ℝ → TotalSpace F V := fun p => ⟨p.1.proj, p.2 • p.1.2⟩
  let O : Set (TotalSpace F V) → Set N := fun W => e '' (rad '' (W ×ˢ Ioi T))
  have hOpre : ∀ W, IsPreconnected W → IsPreconnected (O W) := fun W hW =>
    (isPreconnected_radialImage hW T).image _ e.continuous.continuousOn
  have hOK : ∀ W, W ⊆ {z : TotalSpace F V | ‖z.2‖ = 1} → O W ⊆ Kᶜ := by
    rintro W hW _ ⟨_, ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩, rfl⟩ hzK
    have h1 : ‖(e.symm (e (rad (u, t)))).2‖ ≤ T₀ := hT₀ ⟨_, hzK, rfl⟩
    rw [Homeomorph.symm_apply_apply] at h1
    have hu1 : ‖u.2‖ = 1 := hW hu
    have ht' : T < t := ht
    change ‖t • u.2‖ ≤ T₀ at h1
    rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos (hT.trans_lt ht')] at h1
    exact (lt_irrefl T) (ht'.trans_le (h1.trans (le_max_left _ _)))
  have hmeet : ∀ d : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ d) →
      (∃ x ∈ O P, x ∈ connectedComponentIn Kᶜ d) ∨ ∃ x ∈ O Q, x ∈ connectedComponentIn Kᶜ d := by
    intro d hd
    obtain ⟨x, hxd, hxT⟩ := exists_mem_component_radius_gt e K T d hd
    set z := e.symm x with hz
    have hpos : 0 < ‖z.2‖ := hT.trans_lt hxT
    let u : TotalSpace F V := ⟨z.proj, ‖z.2‖⁻¹ • z.2⟩
    have hu : ‖u.2‖ = 1 := by
      change ‖‖z.2‖⁻¹ • z.2‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hx : x = e (rad (u, ‖z.2‖)) := by
      change x = e ⟨z.proj, ‖z.2‖ • ‖z.2‖⁻¹ • z.2⟩
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      change x = e (e.symm x)
      rw [e.apply_symm_apply]
    rcases hS hu with huP | huQ
    · exact Or.inl ⟨x, by rw [hx]; exact ⟨_, ⟨(u, ‖z.2‖), ⟨huP, hxT⟩, rfl⟩, rfl⟩, hxd⟩
    · exact Or.inr ⟨x, by rw [hx]; exact ⟨_, ⟨(u, ‖z.2‖), ⟨huQ, hxT⟩, rfl⟩, rfl⟩, hxd⟩
  have hsame : ∀ W, IsPreconnected W → W ⊆ {z : TotalSpace F V | ‖z.2‖ = 1} → ∀ d₁ d₂ : N,
      (∃ x ∈ O W, x ∈ connectedComponentIn Kᶜ d₁) → (∃ x ∈ O W, x ∈ connectedComponentIn Kᶜ d₂) →
      connectedComponentIn Kᶜ d₁ = connectedComponentIn Kᶜ d₂ := by
    rintro W hW hWS d₁ d₂ ⟨x, hxO, hx1⟩ ⟨y, hyO, hy2⟩
    have hxy : y ∈ connectedComponentIn Kᶜ x :=
      (hOpre W hW).subset_connectedComponentIn hxO (hOK W hWS) hyO
    rw [connectedComponentIn_eq hx1, connectedComponentIn_eq hy2, connectedComponentIn_eq hxy]
  rcases hmeet a ha with hA | hA <;> rcases hmeet b hb with hB | hB <;>
    rcases hmeet c hc with hC | hC
  · exact Or.inl (hsame P hP hPS a b hA hB)
  · exact Or.inl (hsame P hP hPS a b hA hB)
  · exact Or.inr (Or.inl (hsame P hP hPS a c hA hC))
  · exact Or.inr (Or.inr (hsame Q hQ hQS b c hB hC))
  · exact Or.inr (Or.inr (hsame P hP hPS b c hB hC))
  · exact Or.inr (Or.inl (hsame Q hQ hQS a c hA hC))
  · exact Or.inl (hsame Q hQ hQS a b hA hB)
  · exact Or.inl (hsame Q hQ hQS a b hA hB)

theorem exactly_one_end_of_isConnected_sphereBundle (e : TotalSpace F V ≃ₜ N)
    (hS : IsConnected {z : TotalSpace F V | ‖z.2‖ = 1}) :
    ∀ K : Set N, IsCompact K →
      (∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∧
      ∀ a b : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b :=
  fun K hK => ⟨exists_unbounded_component_of_nonempty_sphereBundle
    e hS.nonempty K hK,
    fun a b ha hb => unbounded_components_eq_of_isPreconnected_sphereBundle e hS.isPreconnected K hK
      a b ha hb⟩

private theorem exactly_two_ends_of_sphereBundle_eq_union (e : TotalSpace F V ≃ₜ N)
    {P Q : Set (TotalSpace F V)} (hP : IsPreconnected P) (hQ : IsPreconnected Q)
    (hPQ : {z : TotalSpace F V | ‖z.2‖ = 1} = P ∪ Q)
    (hnc : ¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1}) :
    (∃ K : Set N, IsCompact K ∧ ∃ a b : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) ∧
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) ∧
    ∀ K : Set N, IsCompact K → ∀ a b c : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b ∨
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ c ∨
      connectedComponentIn Kᶜ b = connectedComponentIn Kᶜ c :=
  ⟨exists_two_unbounded_components_of_not_isPreconnected e hnc,
    fun K hK a b c ha hb hc => unbounded_components_two_of_sphereBundle_subset_union e hP hQ
      (hPQ ▸ subset_union_left) (hPQ ▸ subset_union_right) hPQ.subset K hK a b c ha hb hc⟩

private theorem eq_single_or_eq_neg_single_of_norm_eq_one {w : EuclideanSpace ℝ (Fin 1)}
    (hw : ‖w‖ = 1) :
    w = EuclideanSpace.single 0 1 ∨ w = -EuclideanSpace.single 0 1 := by
  have hn : ‖w‖ = |w 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hn] at hw
  rcases abs_eq (zero_le_one' ℝ) |>.mp hw with h | h
  · left
    ext i
    fin_cases i
    simp [h]
  · right
    ext i
    fin_cases i
    simp [h]

theorem exactly_two_ends_of_normPreserving_prod {B₀ : Type*} [TopologicalSpace B₀]
    [PreconnectedSpace B₀] [Nonempty B₀] (Ψ : (B₀ × EuclideanSpace ℝ (Fin 1)) ≃ₜ TotalSpace F V)
    (hΨ : ∀ z, ‖(Ψ z).2‖ = ‖z.2‖) (e : TotalSpace F V ≃ₜ N) :
    (∃ K : Set N, IsCompact K ∧ ∃ a b : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) ∧
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) ∧
    ∀ K : Set N, IsCompact K → ∀ a b c : N,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b ∨
      connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ c ∨
      connectedComponentIn Kᶜ b = connectedComponentIn Kᶜ c := by
  set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hu
  have hun : ‖u‖ = 1 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  let P : Set (TotalSpace F V) := Ψ '' (univ ×ˢ {u})
  let Q : Set (TotalSpace F V) := Ψ '' (univ ×ˢ {-u})
  have hP : IsPreconnected P :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ Ψ.continuous.continuousOn
  have hQ : IsPreconnected Q :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ Ψ.continuous.continuousOn
  have hPQ : {z : TotalSpace F V | ‖z.2‖ = 1} = P ∪ Q := by
    ext z
    constructor
    · intro hz
      have hw : ‖(Ψ.symm z).2‖ = 1 := by
        rw [← hΨ (Ψ.symm z), Homeomorph.apply_symm_apply]
        exact hz
      rcases eq_single_or_eq_neg_single_of_norm_eq_one hw with h | h
      · exact Or.inl ⟨Ψ.symm z, ⟨mem_univ _, h⟩, Ψ.apply_symm_apply z⟩
      · exact Or.inr ⟨Ψ.symm z, ⟨mem_univ _, h⟩, Ψ.apply_symm_apply z⟩
    · rintro (⟨w, ⟨-, hw⟩, rfl⟩ | ⟨w, ⟨-, hw⟩, rfl⟩)
      · change ‖(Ψ w).2‖ = 1
        rw [hΨ, mem_singleton_iff.mp hw, hun]
      · change ‖(Ψ w).2‖ = 1
        rw [hΨ, mem_singleton_iff.mp hw, norm_neg, hun]
  have hnc : ¬ IsPreconnected {z : TotalSpace F V | ‖z.2‖ = 1} := by
    intro hS
    let g : TotalSpace F V → ℝ := fun z => (Ψ.symm z).2 0
    have hgc : Continuous g :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).comp Ψ.symm.continuous
    obtain ⟨b₀⟩ := (inferInstance : Nonempty B₀)
    have h1 : (1 : ℝ) ∈ g '' {z : TotalSpace F V | ‖z.2‖ = 1} :=
      ⟨Ψ (b₀, u), by change ‖(Ψ (b₀, u)).2‖ = 1; rw [hΨ, hun], by
        simp only [g, Homeomorph.symm_apply_apply, hu0]⟩
    have h2 : (-1 : ℝ) ∈ g '' {z : TotalSpace F V | ‖z.2‖ = 1} :=
      ⟨Ψ (b₀, -u), by change ‖(Ψ (b₀, -u)).2‖ = 1; rw [hΨ, norm_neg, hun], by
        simp only [g, Homeomorph.symm_apply_apply, PiLp.neg_apply, hu0]⟩
    have h0 : (0 : ℝ) ∈ g '' {z : TotalSpace F V | ‖z.2‖ = 1} :=
      (hS.image g hgc.continuousOn).Icc_subset h2 h1 ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz, hz0⟩ := h0
    have hw : ‖(Ψ.symm z).2‖ = 1 := by
      rw [← hΨ (Ψ.symm z), Homeomorph.apply_symm_apply]
      exact hz
    rcases eq_single_or_eq_neg_single_of_norm_eq_one hw with h | h
    · have : g z = 1 := by
        simp only [g, h, ← hu, hu0]
      linarith
    · have : g z = -1 := by
        simp only [g, h, ← hu, PiLp.neg_apply, hu0]
      linarith
  exact exactly_two_ends_of_sphereBundle_eq_union e hP hQ hPQ hnc

theorem exactly_one_end_of_connected_unit_cover {Sc : Type*}
    [TopologicalSpace Sc] [ConnectedSpace Sc] (ν : Sc → TotalSpace F V) (hν : Continuous ν)
    (hνS : ∀ p, ‖(ν p).2‖ = 1) (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z)
    (e : TotalSpace F V ≃ₜ N) :
    ∀ K : Set N, IsCompact K →
      (∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∧
      ∀ a b : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  have hrange : {z : TotalSpace F V | ‖z.2‖ = 1} = range ν := by
    ext z
    exact ⟨fun hz => hνsurj z hz, by rintro ⟨p, rfl⟩; exact hνS p⟩
  apply exactly_one_end_of_isConnected_sphereBundle e
  rw [hrange]
  exact isConnected_range hν

omit [CompactSpace B] in
theorem exactly_one_end_of_one_lt_finrank [CompactSpace B] [ConnectedSpace B]
    (hF : 1 < Module.finrank ℝ F) (e : TotalSpace F V ≃ₜ N) :
    ∀ K : Set N, IsCompact K →
      (∃ a : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∧
      ∀ a b : N, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) →
        ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b) →
        connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b :=
  exactly_one_end_of_isConnected_sphereBundle e (isConnected_sphereBundle_of_one_lt_finrank hF)

end DifferentialGeometry.Topology.VectorBundle
