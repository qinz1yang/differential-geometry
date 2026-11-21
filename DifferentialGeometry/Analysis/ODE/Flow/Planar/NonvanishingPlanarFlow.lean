module

public import DifferentialGeometry.Topology.PlanarJordan.InvariantDisk
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Topology.Compactness.UniformBounds
public import Mathlib.Dynamics.Flow
public import DifferentialGeometry.Topology.FixedPoint.PlanarDisk

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

open Set Filter _root_.Topology

theorem exists_uniform_injOn_of_continuous_deriv
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set P} (hK : IsCompact K) {γ dγ : P → ℝ → E}
    (hdγ : Continuous (fun q : P × ℝ ↦ dγ q.1 q.2))
    (hderiv : ∀ p ∈ K, ∀ t, HasDerivAt (γ p) (dγ p t) t)
    (hzero : ∀ p ∈ K, dγ p 0 ≠ 0) :
    ∃ ε > 0, ∀ p ∈ K, InjOn (γ p) (Icc (-ε) ε) := by
  let D : P × ℝ → ℝ := fun q ↦ inner ℝ (dγ q.1 0) (dγ q.1 q.2)
  have hD : Continuous D :=
    (hdγ.comp (continuous_fst.prodMk continuous_const)).inner hdγ
  have hpos (p : P) (hp : p ∈ K) : 0 < D (p, 0) :=
    real_inner_self_pos.mpr (hzero p hp)
  obtain ⟨m, hm, V, hV, hbound⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound hK
      (fun _ _ ↦ hD.continuousAt) hpos
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r / 2, half_pos hr, fun p hp ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ inner ℝ (dγ p 0) (γ p t)
  have hf (t : ℝ) : HasDerivAt f (D (p, t)) t := by
    simpa only [D, inner_zero_left, add_zero] using
      (hasDerivAt_const t (dγ p 0)).inner ℝ (hderiv p hp t)
  have hmono : StrictMonoOn f (Icc (-(r / 2)) (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hf t).deriv]
    apply hm.trans_le (hbound p hp t (hrV ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have ht' : t ∈ Icc (-(r / 2)) (r / 2) := interior_subset ht
    exact (abs_le.mpr ht').trans_lt (half_lt_self hr)
  intro s hs t ht he
  exact hmono.injOn hs ht (congrArg (fun z ↦ inner ℝ (dγ p 0) z) he)

theorem exists_uniform_injOn_of_continuous_deriv_on_Icc
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set P} (hK : IsCompact K) {γ dγ : P → ℝ → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hdγ : ContinuousOn (fun q : P × ℝ ↦ dγ q.1 q.2) (K ×ˢ Icc 0 ρ))
    (hderiv : ∀ p ∈ K, ∀ t ∈ Icc 0 ρ, HasDerivWithinAt (γ p) (dγ p t) (Icc 0 ρ) t)
    (hzero : ∀ p ∈ K, dγ p 0 ≠ 0) :
    ∃ ε > 0, ε ≤ ρ ∧ ∀ p ∈ K, InjOn (γ p) (Icc 0 ε) := by
  let D : P × ℝ → ℝ := fun q ↦ inner ℝ (dγ q.1 0) (dγ q.1 q.2)
  have hd₀ : ContinuousOn (fun q : P × ℝ ↦ dγ q.1 0) (K ×ˢ Icc 0 ρ) :=
    hdγ.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hq ↦ ⟨hq.1, le_rfl, hρ.le⟩)
  have hD : ContinuousOn D (K ×ˢ Icc 0 ρ) := hd₀.inner hdγ
  obtain ⟨ε, hε, hερ, m, hm, hbound⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound_on_Icc hK hρ hD
      (fun p hp ↦ real_inner_self_pos.mpr (hzero p hp))
  refine ⟨ε, hε, hερ, fun p hp ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ inner ℝ (dγ p 0) (γ p t)
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  have hf (t : ℝ) (ht : t ∈ Icc 0 ε) : HasDerivWithinAt f (D (p, t)) (Icc 0 ε) t := by
    have he := (hasDerivAt_const t (dγ p 0)).hasDerivWithinAt.inner ℝ
      (hderiv p hp t (hsub ht))
    simpa only [D, inner_zero_left, add_zero] using he.mono hsub
  have hmono : StrictMonoOn f (Icc 0 ε) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht ↦ (hf t ht).continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hm.trans_le (hbound p hp t (interior_subset ht)))
  intro s hs t ht he
  exact hmono.injOn hs ht (congrArg (fun z ↦ inner ℝ (dγ p 0) z) he)

open Set Metric

theorem exists_zero_of_forward_invariant_disk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (e : closedBall (0 : ℂ) 1 ≃ₜ K) (φ : _root_.Flow ℝ E)
    {v : E → E} (hv : ContinuousOn v K) (hK : IsForwardInvariant φ K)
    (hderiv : ∀ x ∈ K, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ φ s x) (v (φ t x)) (Ici 0) t) :
    ∃ x ∈ K, v x = 0 := by
  by_contra h
  push Not at h
  let : CompactSpace K := e.compactSpace
  have hd : ContinuousOn (fun q : K × ℝ ↦ v (φ q.2 q.1)) (univ ×ˢ Icc 0 1) :=
    hv.comp (φ.continuous continuous_snd
      (continuous_subtype_val.comp continuous_fst)).continuousOn
      (fun q hq ↦ hK hq.2.1 q.1.property)
  obtain ⟨ε, hε, _, hinj⟩ := exists_uniform_injOn_of_continuous_deriv_on_Icc
    (K := (univ : Set K)) isCompact_univ
    (γ := fun x t ↦ φ t x) (dγ := fun x t ↦ v (φ t x)) zero_lt_one hd
    (fun x _ t ht ↦ (hderiv x x.property t ht.1).mono Icc_subset_Ici_self)
    (fun x _ ↦ by simpa only [φ.map_zero_apply] using h x x.property)
  let t := ε / 2
  have ht : 0 ≤ t := (half_pos hε).le
  let f : C(K, K) :=
    ⟨fun x ↦ ⟨φ t x, hK ht x.property⟩,
      (φ.continuous continuous_const continuous_subtype_val).subtype_mk _⟩
  let a : C(closedBall (0 : ℂ) 1, K) := ⟨e, e.continuous⟩
  let b : C(K, closedBall (0 : ℂ) 1) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨z, hz⟩ := DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closed_unitDisk_aux
    (b.comp (f.comp a))
  have hfix : f (e z) = e z := by
    have he := congrArg e hz
    simpa only [a, b, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      e.apply_symm_apply] using he
  have heq : φ t (e z) = φ 0 (e z) := by
    rw [φ.map_zero_apply]
    exact congrArg Subtype.val hfix
  have htzero : t = 0 := hinj (e z) (mem_univ _)
    (by constructor <;> dsimp [t] <;> linarith)
    (by constructor <;> linarith) heq
  exact (half_pos hε).ne' htzero

theorem injective_orbit_of_nonvanishing
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hnz : ∀ x, v x ≠ 0)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    (x : ℂ) : Function.Injective (fun t ↦ φ t x) := by
  have hnon : ∃ s : ℝ, φ s x ≠ x := by
    by_contra h
    push Not at h
    have hd : HasDerivAt (fun s ↦ φ s x) (v x) 0 := by
      simpa only [φ.map_zero_apply] using hderiv x 0
    rw [show (fun s ↦ φ s x) = (fun _ ↦ x) from funext h] at hd
    exact hnz x (hd.unique (hasDerivAt_const 0 x))
  have hno (t : ℝ) (ht : 0 < t) (hret : φ t x = x) : False := by
    obtain ⟨U, _, _, _, ⟨e⟩, hinv⟩ :=
      DifferentialGeometry.Topology.PlanarJordan.exists_invariant_disk_of_periodic_orbit
        φ hnon ⟨t, ht, hret⟩
    obtain ⟨y, _, hy⟩ := exists_zero_of_forward_invariant_disk e φ hv.continuousOn
      (fun {s} _ ↦ hinv s) (fun y _ s _ ↦ (hderiv y s).hasDerivWithinAt)
    exact hnz y hy
  have horder (s t : ℝ) (hst : s < t) (he : φ s x = φ t x) : False := by
    apply hno (t - s) (sub_pos.mpr hst)
    calc
      φ (t - s) x = φ (-s) (φ t x) := by rw [← φ.map_add]; congr 1; ring
      _ = φ (-s) (φ s x) := congrArg (φ (-s)) he.symm
      _ = x := by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  intro s t he
  rcases lt_trichotomy s t with h | h | h
  · exact (horder s t h he).elim
  · exact h
  · exact (horder t s h he.symm).elim

end DifferentialGeometry.Analysis
