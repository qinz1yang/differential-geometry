module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointInterpolation

open DifferentialGeometry.Geometry.Comparison.Variation

public section

noncomputable section
open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

namespace DifferentialGeometry.Geometry.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma velocity_contMDiff {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t =>
      (⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ : TangentBundle I M)) := by
  have hconst : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hγ.contMDiff_tangentMap (m := ∞) (by simp)).comp hconst

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem parallelTransportSection_velocity (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hg : IsGeodesicOn (I := I) g γ (Icc 0 L)) :
    let hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ := hγ.of_le (by decide)
    ∀ t ∈ Icc (0 : ℝ) L,
      parallelTransportSectionOnIcc (I := I) g γ hγ2 hL
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) t = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  dsimp only
  have hvel := velocity_contMDiff hγ
  have hh := parallel_field_eq_section g γ (hγ.of_le (by decide)) hL
    (fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) rfl
    (fun t _ => DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      (hvel.contMDiffAt.of_le (by decide)))
    (fun t ht => Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t
      (hγ.contMDiffAt.of_le (by decide)) (hg t ht))
  exact fun t ht => (hh t ht).symm

theorem exists_smooth_parallel_unit_normal_field (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hg : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (v : TangentSpace I (γ 0)) (hunit : g.inner (γ 0) v v = 1)
    (hnormal : g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) v = 0) :
    let hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ := hγ.of_le (by decide)
    ∃ (δ : ℝ) (V : ∀ t, TangentSpace I (γ t)), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => (⟨γ t, V t⟩ : TangentBundle I M)) (Ioo (-δ) (L + δ)) ∧
      V 0 = v ∧
      (∀ t ∈ Icc (0 : ℝ) L, covDerivAlong (I := I) g γ V t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (V t) (V t) = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (V t) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) L,
        V t = parallelTransportSectionOnIcc (I := I) g γ hγ2 hL v t) := by
  dsimp only
  let hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ := hγ.of_le (by decide)
  obtain ⟨δ, hδ, V, hV0, hdiff, hpar, hsmooth⟩ :=
    parallelTransport_section_contMDiffOn_Ioo g γ hγ hL v
  have hcc : Icc (0 : ℝ) L ⊆ Ioo (-δ) (L + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hVdiff := fun t ht => hdiff t (hcc ht)
  have hVpar := fun t ht => hpar t (hcc ht)
  have hVeq := parallel_field_eq_section g γ hγ2 hL V v hV0 hVdiff hVpar
  have hTdiff := fun t (_ : t ∈ Icc (0 : ℝ) L) =>
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((velocity_contMDiff hγ).contMDiffAt (x := t) |>.of_le (by decide))
  have hTpar := fun t (ht : t ∈ Icc (0 : ℝ) L) =>
    Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t
      (hγ.contMDiffAt.of_le (by decide)) (hg t ht)
  refine ⟨δ, V, hδ, hsmooth, hV0, hVpar, ?_, ?_, hVeq⟩
  · intro t ht
    have hh := parallel_transport_preserves_inner_product g γ le_rfl hγ2 V V
      hVdiff hVdiff hVpar hVpar t ht
    rw [hV0, hunit] at hh
    exact hh
  · intro t ht
    have hh := parallel_transport_preserves_inner_product g γ le_rfl hγ2
      (fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) V hTdiff hVdiff hTpar hVpar t ht
    rw [hV0, hnormal] at hh
    exact hh

theorem exists_parallel_orthonormal_normal_frame (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) {L : ℝ} (hL : 0 < L) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    {ι : Type*} [DecidableEq ι] (e : ι → TangentSpace I (γ 0))
    (hON : ∀ i j, g.inner (γ 0) (e i) (e j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (e i) = 0) :
    ∃ Z : ι → ∀ t : ℝ, TangentSpace I (γ t),
      (∀ i, Z i 0 = e i) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L →
        ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun s => (⟨γ s, Z i s⟩ : TangentBundle I M)) t) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) L → covDerivAlong g γ (Z i) t = 0) ∧
      (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
        g.inner (γ t) (Z i t) (Z j t) = if i = j then 1 else 0) ∧
      (∀ t, t ∈ Icc (0 : ℝ) L → ∀ i,
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (Z i t) = 0) := by
  classical
  have hfields : ∀ i : ι,
      ∃ d : ℝ, ∃ V : ∀ t, TangentSpace I (γ t),
        0 < d ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t => (⟨γ t, V t⟩ : TangentBundle I M))
          (Ioo (-d) (L + d)) ∧
        V 0 = e i ∧
        (∀ t, t ∈ Icc (0 : ℝ) L → covDerivAlong g γ V t = 0) ∧
        (∀ t, t ∈ Icc (0 : ℝ) L →
          g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (V t) = 0) := by
    intro i
    obtain ⟨d, V, hd, hVsm, hV0, hVpar, _hVunit, hVperp, _hVpt⟩ :=
      exists_smooth_parallel_unit_normal_field g γ hγ hL hgeo (e i)
        (by simpa using hON i i) (hperp i)
    exact ⟨d, V, hd, hVsm, hV0, hVpar, hVperp⟩
  choose d V hd hVsm hV0 hVpar hVperp using hfields
  have hIcc (i : ι) : Icc (0 : ℝ) L ⊆ Ioo (-d i) (L + d i) := by
    intro t ht
    exact ⟨by linarith [hd i, ht.1], by linarith [hd i, ht.2]⟩
  have hZbundle (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s => (⟨γ s, V i s⟩ : TangentBundle I M)) t :=
    (hVsm i).contMDiffAt (isOpen_Ioo.mem_nhds (hIcc i ht))
  have hZdiff (i : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((hZbundle i t ht).of_le (by norm_num))
  have hZON : ∀ t, t ∈ Icc (0 : ℝ) L → ∀ i j,
      g.inner (γ t) (V i t) (V j t) = if i = j then 1 else 0 := by
    intro t ht i j
    have hconst := parallel_transport_preserves_inner_product (I := I) g γ
      (N := 2) le_rfl (hγ.of_le (by norm_num)) (V i) (V j)
      (fun s hs => hZdiff i s hs) (fun s hs => hZdiff j s hs)
      (fun s hs => hVpar i s hs) (fun s hs => hVpar j s hs)
    rw [hV0 i, hV0 j, hON i j] at hconst
    exact hconst t ht
  exact ⟨V, hV0, hZbundle, hVpar, hZON, fun t ht i => hVperp i t ht⟩

theorem exists_parallel_orthonormal_normal_frame_continuation
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {ι : Type*} [DecidableEq ι]
    {lo r₁ T : ℝ} (hlo : lo < 0) (hr₁ : 0 < r₁) (hT : 0 < T)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 T))
    (F₀ : ι → ∀ t, TangentSpace I (γ t))
    (hF₀sm : ∀ i t, t ∈ Ioo lo r₁ →
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s => (⟨γ s, F₀ i s⟩ : TangentBundle I M)) t)
    (hF₀par : ∀ i t, t ∈ Ioo lo r₁ → covDerivAlong g γ (F₀ i) t = 0)
    (hF₀ON : ∀ t, t ∈ Ioo lo r₁ → ∀ i j,
      g.inner (γ t) (F₀ i t) (F₀ j t) = if i = j then 1 else 0)
    (hF₀perp : ∀ t, t ∈ Ioo lo r₁ → ∀ i,
      g.inner (γ t) (F₀ i t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    ∃ F : ι → ∀ t, TangentSpace I (γ t),
      (∀ i t, t ∈ Ioo lo (min r₁ T) → F i t = F₀ i t) ∧
      (∀ i t, t ∈ Ioo lo T →
        ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun s => (⟨γ s, F i s⟩ : TangentBundle I M)) t) ∧
      (∀ i t, t ∈ Ioo lo T → covDerivAlong g γ (F i) t = 0) ∧
      (∀ t, t ∈ Ioo lo T → ∀ i j,
        g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0) ∧
      (∀ t, t ∈ Ioo lo T → ∀ i,
        g.inner (γ t) (F i t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) := by
  classical
  set s₁ : ℝ := min r₁ T with hs₁def
  have hs₁ : 0 < s₁ := lt_min hr₁ hT
  have hs₁r : s₁ ≤ r₁ := min_le_left _ _
  have hs₁T : s₁ ≤ T := min_le_right _ _
  have h0s₁ : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, le_of_lt hs₁⟩
  have h0r : (0 : ℝ) ∈ Ioo lo r₁ := ⟨hlo, hr₁⟩
  obtain ⟨Z, hZ0, hZsm, hZpar, hZON, hZperp⟩ :=
    exists_parallel_orthonormal_normal_frame (I := I) g γ hT hγ hgeo
      (fun i => F₀ i 0) (fun i j => hF₀ON 0 h0r i j) (fun i => (g.symm (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (F₀ i 0)).trans (hF₀perp 0 h0r i))
  have hZdiff (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (Z i) t) t :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((hZsm i t ht).of_le (by norm_num))
  have hF₀diff (i : ι) (t : ℝ) (ht : t ∈ Ioo lo r₁) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (F₀ i) t) t :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two
      ((hF₀sm i t ht).of_le (by norm_num))
  have hZeqF0 (i : ι) (t : ℝ) (ht : t ∈ Ico 0 s₁) : Z i t = F₀ i t := by
    have htr : t < r₁ := lt_of_lt_of_le ht.2 hs₁r
    have htT : t ≤ T := le_trans (le_of_lt ht.2) hs₁T
    refine parallel_transport_unique_of_eq_at_point (I := I) g γ
      (N := 2) (by norm_num) (hγ.of_le (by norm_num))
      (lo := 0) (hi := t) (Z i) (F₀ i) ?_ ?_ ?_ ?_ ⟨le_rfl, ht.1⟩ ?_ t ⟨ht.1, le_rfl⟩
    · intro u hu
      exact hZdiff i u ⟨hu.1, le_trans hu.2 htT⟩
    · intro u hu
      exact hF₀diff i u ⟨lt_of_lt_of_le hlo hu.1, lt_of_le_of_lt hu.2 htr⟩
    · intro u hu
      exact hZpar i u ⟨hu.1, le_trans hu.2 htT⟩
    · intro u hu
      exact hF₀par i u ⟨lt_of_lt_of_le hlo hu.1, lt_of_le_of_lt hu.2 htr⟩
    · exact hZ0 i
  let F : ι → ∀ t, TangentSpace I (γ t) :=
    fun i t => if t < s₁ / 2 then F₀ i t else Z i t
  have hF_eq_F0_near (i : ι) {t : ℝ} (ht : t ∈ Ioo lo s₁) :
      F i =ᶠ[𝓝 t] F₀ i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    simp only [F]
    by_cases h : u < s₁ / 2
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have hu0 : 0 ≤ u := le_of_lt (lt_of_lt_of_le (show (0 : ℝ) < s₁ / 2 by linarith)
        (le_of_not_gt h))
      exact hZeqF0 i u ⟨hu0, hu.2⟩
  have hF_eq_Z_near (i : ι) {t : ℝ} (ht : s₁ / 2 < t) :
      F i =ᶠ[𝓝 t] Z i := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    simp only [F]
    rw [ite_eq_right (not_lt.mpr (le_of_lt hu))]
  have htZ_of_mem (t : ℝ) (ht : t ∈ Ioo lo T) (h : ¬ t < s₁) : t ∈ Icc 0 T := by
    have hgt : s₁ / 2 < t := lt_of_lt_of_le (show s₁ / 2 < s₁ by linarith) (le_of_not_gt h)
    exact ⟨le_of_lt (lt_trans (show (0:ℝ) < s₁ / 2 by linarith) hgt), le_of_lt ht.2⟩
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    exact (hF_eq_F0_near i ht).eq_of_nhds
  · intro i t ht
    by_cases h : t < s₁
    · have hF₀ := hF₀sm i t ⟨ht.1, lt_of_lt_of_le h hs₁r⟩
      have heq : (fun s => (⟨γ s, F i s⟩ : TangentBundle I M)) =ᶠ[𝓝 t]
          (fun s => (⟨γ s, F₀ i s⟩ : TangentBundle I M)) := by
        filter_upwards [hF_eq_F0_near i ⟨ht.1, h⟩] with u hu
        rw [hu]
      exact hF₀.congr_of_eventuallyEq heq
    · have hZ := hZsm i t (htZ_of_mem t ht h)
      have heq : (fun s => (⟨γ s, F i s⟩ : TangentBundle I M)) =ᶠ[𝓝 t]
          (fun s => (⟨γ s, Z i s⟩ : TangentBundle I M)) := by
        filter_upwards [hF_eq_Z_near i
          (lt_of_lt_of_le (show s₁ / 2 < s₁ by linarith) (le_of_not_gt h))] with u hu
        rw [hu]
      exact hZ.congr_of_eventuallyEq heq
  · intro i t ht
    by_cases h : t < s₁
    · have heq := hF_eq_F0_near i ⟨ht.1, h⟩
      rw [covDerivAlong_congr_of_eventuallyEq (I := I) g γ heq]
      exact hF₀par i t ⟨ht.1, lt_of_lt_of_le h hs₁r⟩
    · have heq := hF_eq_Z_near i (lt_of_lt_of_le (show s₁ / 2 < s₁ by linarith) (le_of_not_gt h))
      rw [covDerivAlong_congr_of_eventuallyEq (I := I) g γ heq]
      exact hZpar i t (htZ_of_mem t ht h)
  · intro t ht i j
    by_cases h : t < s₁
    · have heq_i := (hF_eq_F0_near i ⟨ht.1, h⟩).eq_of_nhds
      have heq_j := (hF_eq_F0_near j ⟨ht.1, h⟩).eq_of_nhds
      rw [heq_i, heq_j]
      exact hF₀ON t ⟨ht.1, lt_of_lt_of_le h hs₁r⟩ i j
    · have htz : s₁ / 2 < t := lt_of_lt_of_le (show s₁ / 2 < s₁ by linarith) (le_of_not_gt h)
      have heq_i := (hF_eq_Z_near i htz).eq_of_nhds
      have heq_j := (hF_eq_Z_near j htz).eq_of_nhds
      rw [heq_i, heq_j]
      exact hZON t (htZ_of_mem t ht h) i j
  · intro t ht i
    by_cases h : t < s₁
    · have heq := (hF_eq_F0_near i ⟨ht.1, h⟩).eq_of_nhds
      rw [heq]
      exact hF₀perp t ⟨ht.1, lt_of_lt_of_le h hs₁r⟩ i
    · have htz : s₁ / 2 < t := lt_of_lt_of_le (show s₁ / 2 < s₁ by linarith) (le_of_not_gt h)
      have heq := (hF_eq_Z_near i htz).eq_of_nhds
      rw [heq]
      exact (g.symm (γ t) (Z i t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))).trans
        (hZperp t (htZ_of_mem t ht h) i)

end DifferentialGeometry.Geometry.Geodesic
