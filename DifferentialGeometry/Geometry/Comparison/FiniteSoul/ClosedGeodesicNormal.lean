module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteChartMetric
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalLineBundle
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftGauss
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftRegularity
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShapeLocal
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftNormalExists
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curve.NormalField
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem geodesicFlow_add_int_mul
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ) {p : TangentBundle I M} {ℓ : ℝ}
    (hper : g.geodesicFlow p ℓ = p) (t : ℝ) (n : ℤ) :
    g.geodesicFlow p (t + n * ℓ) = g.geodesicFlow p t := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  have h1 : ∀ s, g.geodesicFlow p (s + ℓ) = g.geodesicFlow p s := fun s => by
    rw [show s + ℓ = ℓ + s from add_comm s ℓ, g.geodesicFlow_add hr (hmem _) (hmem _), hper]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : t + (((k : ℤ) + 1 : ℤ) : ℝ) * ℓ = (t + ((k : ℤ) : ℝ) * ℓ) + ℓ := by push_cast; ring
    rw [e, h1, ih]
  | pred k ih =>
    have e : t + ((-(k : ℤ) : ℤ) : ℝ) * ℓ = (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ) + ℓ := by
      push_cast; ring
    rw [← ih, e, h1]

theorem exists_unitNormal_holonomy
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ) (hdim : Module.finrank ℝ E = 2)
    (p : TangentBundle I M) {ℓ : ℝ} (hunit : g.inner p.proj p.snd p.snd = 1)
    (hper : g.geodesicFlow p ℓ = p) {ν : ℝ → E}
    (hν : Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)))
    (hνunit : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (ν t) = 1)
    (hνperp : ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (g.geodesicFlow p t).snd = 0) :
    ∃ σ : ℤˣ, ∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  have hP : ∀ t, g.geodesicFlow p (t + ℓ) = g.geodesicFlow p t := fun t => by
    simpa using geodesicFlow_add_int_mul g hr hdom hper t 1
  have hspeed : ∀ t, g.inner (g.geodesicFlow p t).proj (g.geodesicFlow p t).snd
      (g.geodesicFlow p t).snd = 1 := fun t => by
    rw [g.inner_geodesicFlow_eq hr p t (hmem _), hunit]
  set c : ℝ → ℝ := fun t => g.inner (g.geodesicFlow p t).proj (ν (t + ℓ)) (ν t) with hc
  have hrep : ∀ t, ν (t + ℓ) = c t • ν t := by
    intro t
    have hX : g.inner (g.geodesicFlow p t).proj (ν (t + ℓ)) (g.geodesicFlow p t).snd = 0 := by
      have h := hνperp (t + ℓ)
      rwa [hP t] at h
    exact eq_smul_of_orthonormal_dim_two hdim (B := (g.inner (g.geodesicFlow p t).proj :
      E →L[ℝ] E →L[ℝ] ℝ)) (fun u v => g.symm _ u v) (hspeed t) (hνunit t) (hνperp t) hX
  have hsq : ∀ t, c t * c t = 1 := by
    intro t
    have h := hνunit (t + ℓ)
    rw [hP t, hrep t] at h
    have h1 := hνunit t
    set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (g.geodesicFlow p t).proj with hB
    change B (c t • ν t) (c t • ν t) = 1 at h
    change B (ν t) (ν t) = 1 at h1
    simp only [map_smul, smul_apply, smul_eq_mul, h1, mul_one] at h
    exact h
  have hshift : Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν (t + ℓ)⟩ :
      TangentBundle I M)) := by
    have h := hν.comp (continuous_id.add continuous_const : Continuous fun t : ℝ => t + ℓ)
    refine h.congr fun t => ?_
    change (⟨(g.geodesicFlow p (t + ℓ)).proj, ν (t + ℓ)⟩ : TangentBundle I M) = _
    rw [hP t]
  have hcc : Continuous c := continuousOn_univ.mp
    (DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.continuousOn_finiteInner_of_bundle (g := g)
      (b := fun t => (g.geodesicFlow p t).proj) hshift.continuousOn hν.continuousOn)
  have hconst : ∀ t, c t = c 0 := by
    intro t
    by_contra hne
    have h0 : c 0 = 1 ∨ c 0 = -1 := by
      have := hsq 0
      rcases mul_self_eq_one_iff.mp this with h | h <;> simp [h]
    have ht : c t = 1 ∨ c t = -1 := by
      have := hsq t
      rcases mul_self_eq_one_iff.mp this with h | h <;> simp [h]
    have hmem0 : (0 : ℝ) ∈ uIcc (c 0) (c t) := by
      rcases h0 with h0 | h0 <;> rcases ht with ht | ht
      · exact absurd (ht.trans h0.symm) hne
      · rw [h0, ht, uIcc_of_ge (by norm_num)]; norm_num
      · rw [h0, ht, uIcc_of_le (by norm_num)]; norm_num
      · exact absurd (ht.trans h0.symm) hne
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcc.continuousOn hmem0
    have := hsq s
    rw [hs, zero_mul] at this
    exact zero_ne_one this
  rcases mul_self_eq_one_iff.mp (hsq 0) with h0 | h0
  · refine ⟨1, fun t => ?_⟩
    rw [hrep t, hconst t, h0]
    simp
  · refine ⟨-1, fun t => ?_⟩
    rw [hrep t, hconst t, h0]
    simp

omit [FiniteDimensional ℝ E] in
theorem unitNormal_add_int_mul {ν : ℝ → E} {ℓ : ℝ} {σ : ℤˣ}
    (hσ : ∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t) (t : ℝ) (n : ℤ) :
    ν (t + n * ℓ) = holonomyPow σ n • ν t := by
  have hσσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    have := holonomyPow_mul_self σ 1
    rwa [holonomyPow_one] at this
  have hinv : holonomyPow σ (-1) = ((σ : ℤ) : ℝ) := by
    unfold holonomyPow
    rcases Int.units_eq_one_or σ with hs | hs <;> rw [hs] <;> simp
  induction n using Int.induction_on with
  | zero => simp [holonomyPow_zero]
  | succ k ih =>
    have e : t + (((k : ℤ) + 1 : ℤ) : ℝ) * ℓ = (t + ((k : ℤ) : ℝ) * ℓ) + ℓ := by push_cast; ring
    rw [e, hσ, ih, smul_smul, holonomyPow_add, holonomyPow_one, mul_comm]
  | pred k ih =>
    have e : t + ((-(k : ℤ) : ℤ) : ℝ) * ℓ = (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ) + ℓ := by
      push_cast; ring
    have h := hσ (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ)
    rw [← e, ih] at h
    have h' : ν (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ) = ((σ : ℤ) : ℝ) • holonomyPow σ (-k) • ν t := by
      rw [h, smul_smul, hσσ, one_smul]
    rw [h', smul_smul, show (-(k : ℤ) - 1) = -k + -1 by ring, holonomyPow_add, hinv, mul_comm]

theorem transverseShift_add_int_mul
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ) {p : TangentBundle I M} {ℓ : ℝ}
    (hper : g.geodesicFlow p ℓ = p) {ν : ℝ → E} {σ : ℤˣ}
    (hσ : ∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t) (t h : ℝ) (n : ℤ) :
    transverseShift g p ν (t + n * ℓ, h) = transverseShift g p ν (t, holonomyPow σ n * h) := by
  have hmem : ∀ q : TangentBundle I M × ℝ, q ∈ g.geodesicFlowDomain := fun q => by
    rw [hdom]; exact mem_univ q
  unfold transverseShift
  simp only
  rw [geodesicFlow_add_int_mul g hr hdom hper t n, unitNormal_add_int_mul hσ t n]
  have h := g.geodesicFlow_smul_eq hr (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)
    (holonomyPow σ n) h (hmem _)
  have h2 := congrArg Bundle.TotalSpace.proj h
  exact h2

def closedGeodesicTubeMap {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (p : TangentBundle I M)
    (ℓ : ℝ) (ν : ℝ → E) (σ : ℤˣ) (z : NormalCover σ) : M :=
  transverseShift g p ν (ℓ * NormalCover.time σ z, NormalCover.fiber σ z)

theorem closedGeodesicTubeMap_smul
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r) (hdom : g.geodesicFlowDomain = univ) {p : TangentBundle I M} {ℓ : ℝ}
    (hper : g.geodesicFlow p ℓ = p) {ν : ℝ → E} {σ : ℤˣ}
    (hσ : ∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t) (k : Multiplicative ℤ) (z : NormalCover σ) :
    closedGeodesicTubeMap g p ℓ ν σ (k • z) = closedGeodesicTubeMap g p ℓ ν σ z := by
  unfold closedGeodesicTubeMap
  rw [NormalCover.smul_def, NormalCover.time_mk, NormalCover.fiber_mk,
    show ℓ * (NormalCover.time σ z + ((Multiplicative.toAdd k : ℤ) : ℝ)) =
      ℓ * NormalCover.time σ z + ((Multiplicative.toAdd k : ℤ) : ℝ) * ℓ by ring,
    transverseShift_add_int_mul g hr hdom hper hσ, ← mul_assoc, holonomyPow_mul_self, one_mul]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
theorem inner_smul_left_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (z : M) (c : ℝ) (a b : E) : g.inner z (c • a) b = c * g.inner z a b := by
  have h : g.inner z (c • a) = c • g.inner z a := (g.inner z).map_smul c a
  rw [h]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
theorem exists_unit_orthogonal_dim_two
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (z : M) {U : E} (hU : g.inner z U U = 1) :
    ∃ w : E, g.inner z w w = 1 ∧ g.inner z w U = 0 := by
  set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner z with hBdef
  have hsymm : ∀ a b : E, B a b = B b a := fun a b => g.symm z a b
  have hU0 : U ≠ 0 := by
    intro h0
    have h1 := inner_smul_smul_self_finite g z 0 U
    rw [zero_smul, ← h0, hU] at h1
    norm_num at h1
  obtain ⟨W, hW⟩ := exists_not_mem_span_singleton_dim_two hdim hU0
  set c : ℝ := B W U with hcdef
  have hne : W - c • U ≠ 0 := by
    intro h0
    have h1 := LinearIndependent.pair_iff.1 hW (-c) 1 (by rw [neg_smul, one_smul, ← h0]; abel)
    exact one_ne_zero h1.2
  have hpos : 0 < B (W - c • U) (W - c • U) := g.pos z _ hne
  have hexp : B (W - c • U) (W - c • U) = B W W - c ^ 2 := by
    simp only [map_sub, map_smul, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hU' : B U U = 1 := hU
    rw [hsymm U W, ← hcdef]
    linear_combination c ^ 2 * hU'
  have hd : 0 < B W W - (B W U) ^ 2 := by rw [← hcdef, ← hexp]; exact hpos
  obtain ⟨h1, h2⟩ := gramSchmidt_unit B hsymm hU hd
  exact ⟨_, h2, h1⟩

theorem exists_unitNormal_closedGeodesic_dim_two
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hdim : Module.finrank ℝ E = 2) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hunit : g.inner p.proj p.snd p.snd = 1) (hper : g.geodesicFlow p ℓ = p) :
    ∃ ν : ℝ → E,
      Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)) ∧
      (∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (ν t) = 1) ∧
      ∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (g.geodesicFlow p t).snd = 0 := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  have hmem : ∀ (Q : TangentBundle I M) (τ : ℝ), (Q, τ) ∈ g.geodesicFlowDomain := fun Q τ => by
    rw [hD]; exact mem_univ _
  set U : E := p.snd with hUdef
  obtain ⟨w, hw, hwU⟩ := exists_unit_orthogonal_dim_two g hdim p.proj (U := U) hunit
  obtain ⟨ξ, hξc, hξ, hξ0⟩ := exists_unitNormal_dim_two g hr1 hdim p (fun t => hmem p t) hunit
    hw hwU (a := 0) (b := ℓ) le_rfl hℓ.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ξ ℓ = (((σ : ℤ) : ℝ)) • w := by
    have hℓmem : ℓ ∈ Icc (0 : ℝ) ℓ := ⟨hℓ.le, le_rfl⟩
    have h1 := (hξ ℓ hℓmem).1
    have h2 := (hξ ℓ hℓmem).2
    rw [hper] at h1 h2
    set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner p.proj with hBdef
    have hsymm : ∀ a b : E, B a b = B b a := fun a b => g.symm p.proj a b
    have heq := eq_smul_of_orthonormal_dim_two hdim (B := B) hsymm (U := U) (N := w) (X := ξ ℓ)
      hunit hw hwU h2
    set s : ℝ := B (ξ ℓ) w with hsdef
    have hs2 : s ^ 2 = 1 := by
      have h3 := inner_smul_smul_self_finite g p.proj s w
      rw [← heq, h1, hw, mul_one] at h3
      exact h3.symm
    have hs : s = 1 ∨ s = -1 := by
      have h4 : (s - 1) * (s + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 h4 with h | h
      · left; linarith
      · right; linarith
    rcases hs with hs | hs
    · exact ⟨1, by rw [heq, hs]; simp⟩
    · exact ⟨-1, by rw [heq, hs]; simp⟩
  have hflow : ∀ t, g.geodesicFlow p (t + ℓ) = g.geodesicFlow p t := by
    intro t
    simpa using geodesicFlow_add_int_mul g hr1 hD hper t 1
  have hb : ∀ t, (g.geodesicFlow p (t + ℓ)).proj = (g.geodesicFlow p t).proj :=
    fun t => congrArg Bundle.TotalSpace.proj (hflow t)
  have hB : ∀ t, g.inner (g.geodesicFlow p (t + ℓ)).proj =
      g.inner (g.geodesicFlow p t).proj := by
    intro t
    rw [hflow t]
  have hT : ∀ t, (g.geodesicFlow p (t + ℓ)).snd = (g.geodesicFlow p t).snd :=
    fun t => congrArg Bundle.TotalSpace.snd (hflow t)
  have hξunit : ∀ t ∈ Icc (0 : ℝ) ℓ,
      g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 :=
    fun t ht => (hξ t ht).1
  have hξorth : ∀ t ∈ Icc (0 : ℝ) ℓ,
      g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0 :=
    fun t ht => (hξ t ht).2
  have hσ' : ξ ℓ = (((σ : ℤ) : ℝ)) • ξ 0 := by
    simpa only [hξ0] using hσ
  obtain ⟨ν, hνc, hνu, hνo, -⟩ :=
    DifferentialGeometry.Geometry.exists_unit_normal_of_closed_curve
      (b := fun t => (g.geodesicFlow p t).proj) (ℓ := ℓ) hℓ hb
      (B := fun t => g.inner (g.geodesicFlow p t).proj) hB
      (T := fun t => (g.geodesicFlow p t).snd) hT hξc hξunit hξorth (σ := σ) hσ'
  exact ⟨ν, hνc, hνu, hνo⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end
