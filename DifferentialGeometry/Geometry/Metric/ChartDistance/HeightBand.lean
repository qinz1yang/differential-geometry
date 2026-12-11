module

public import DifferentialGeometry.Geometry.Metric.ChartDistance.FirstExit
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set MeasureTheory Manifold
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem mem_range_of_riemannianEDistOf_lt_of_height_bound
    {M X : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M)
    {Z : M → ℝ} {c : X → M}
    (hopen : IsOpen (Set.range c))
    (hZ : ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) 1 Z (Set.range c))
    {L h₀ : ℝ} {K : ℝ≥0}
    (hclosed : closure {p : M | p ∈ Set.range c ∧ |Z p| ≤ L} ⊆ Set.range c)
    (hK : 0 < K)
    (hdz : ∀ p ∈ Set.range c, |Z p| ≤ L → ∀ v : TangentSpace ThreeModel p,
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z p v) ^ 2 ≤
        (K : ℝ) ^ 2 * g.inner p v v)
    (w₀ : X) (hh₀ : |Z (c w₀)| ≤ h₀) (hh₀L : h₀ < L)
    {q : M}
    (hq : riemannianEDistOf g (c w₀) q < ENNReal.ofReal (L - h₀) / K) :
    q ∈ Set.range c ∧ |Z q| < L := by
  let : RiemannianBundle (TangentSpace ThreeModel : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hC0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  have hshort : (K : ℝ≥0∞) * riemannianCurveELength g γ 0 1 < ENNReal.ofReal (L - h₀) := by
    rw [riemannianCurveELength_eq_pathELength]
    have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.coe_ne_top)).mp hlen
    simpa only [mul_comm] using h
  let U : Set M := Set.range c ∩ Z ⁻¹' {z : ℝ | |z| < L}
  let Kset : Set M := {p : M | p ∈ Set.range c ∧ |Z p| ≤ L}
  have hUo : IsOpen U :=
    hZ.continuousOn.isOpen_inter_preimage hopen (isOpen_lt continuous_abs continuous_const)
  have hKcl : closure Kset ⊆ Set.range c := hclosed
  have hKclosed : IsClosed Kset := by
    refine closure_subset_iff_isClosed.mp ?_
    intro p hp
    have hpc := hKcl hp
    have hcont : ContinuousAt Z p := hZ.continuousOn.continuousAt (hopen.mem_nhds hpc)
    have himg := mem_closure_image hcont hp
    have hsub : Z '' Kset ⊆ Set.Icc (-L) L := by
      rintro _ ⟨y, hy, rfl⟩
      exact abs_le.mp hy.2
    exact ⟨hpc, abs_le.mpr (closure_minimal hsub isClosed_Icc himg)⟩
  have hUK : U ⊆ Kset := fun p hp => ⟨hp.1, le_of_lt hp.2⟩
  have hZ0 : |Z (γ 0)| ≤ h₀ := by
    rw [hγ0]
    exact hh₀
  have h0 : γ 0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hγ0]
      exact ⟨w₀, rfl⟩
    · change |Z (γ 0)| < L
      linarith
  suffices h1 : γ 1 ∈ U by
    rw [hγ1] at h1
    exact ⟨h1.1, h1.2⟩
  by_contra h1U
  obtain ⟨t, ht, hbefore, hfront⟩ :=
    DifferentialGeometry.exists_first_exit_frontier_of_not_mem_interior zero_lt_one
      hγ.continuousOn (hUo.interior_eq ▸ h0) (by simpa only [hUo.interior_eq] using h1U)
  have hbeforeU : ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ U := by
    simpa only [hUo.interior_eq] using hbefore
  have htK : γ t ∈ Kset := closure_minimal hUK hKclosed (frontier_subset_closure hfront)
  have htNot : γ t ∉ U := by
    simpa only [hUo.interior_eq] using hfront.2
  have hZt : L ≤ |Z (γ t)| := le_of_not_gt (fun hlt => htNot ⟨htK.1, hlt⟩)
  have hmaps : MapsTo γ (Icc 0 t) (Set.range c) := by
    intro s hs
    by_cases hst : s = t
    · rw [hst]
      exact htK.1
    · exact (hbeforeU s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).1
  have hbound : ∀ s ∈ Ioo (0 : ℝ) t, ∀ v : TangentSpace ThreeModel (γ s),
      ‖(mfderiv ThreeModel 𝓘(ℝ, ℝ) Z (γ s) v : ℝ)‖ ≤
        (K : ℝ) * Real.sqrt (g.inner (γ s) v v) := by
    intro s hs v
    have hsU := hbeforeU s ⟨hs.1.le, hs.2⟩
    have hsq := hdz (γ s) hsU.1 (le_of_lt hsU.2) v
    have hg : 0 ≤ g.inner (γ s) v v := metric_inner_self_nonneg g _ v
    change ‖(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z (γ s) v)‖ ≤ _
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z (γ s) v) ^ 2)
        ≤ Real.sqrt ((K : ℝ) ^ 2 * g.inner (γ s) v v) := Real.sqrt_le_sqrt hsq
      _ = (K : ℝ) * Real.sqrt (g.inner (γ s) v v) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg K)]
  have hdisp := DifferentialGeometry.Geometry.edist_comp_le_riemannianCurveELength_of_bound_on_path
    g hopen hZ ht.1.le (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hmaps hbound
  have hge : ENNReal.ofReal (L - h₀) ≤ edist (Z (γ 0)) (Z (γ t)) := by
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have := abs_sub_abs_le_abs_sub (Z (γ t)) (Z (γ 0))
    rw [abs_sub_comm] at this
    linarith
  have hlen' : riemannianCurveELength g γ 0 t ≤ riemannianCurveELength g γ 0 1 :=
    lintegral_mono' (Measure.restrict_mono_set volume (Icc_subset_Icc le_rfl ht.2))
      (fun _ => le_rfl)
  exact (not_lt_of_ge ((hge.trans hdisp).trans (mul_le_mul_right hlen' _))) hshort

end DifferentialGeometry.Geometry
