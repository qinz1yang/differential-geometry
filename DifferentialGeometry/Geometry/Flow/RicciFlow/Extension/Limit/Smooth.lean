module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Analysis.Calculus.Derivative.EndpointLimit
public import DifferentialGeometry.Analysis.Calculus.Derivative.Gluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Existence

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem chartGramMatrix_tendsto_nhdsLT_of_bounded_deriv
    (g_fam : ℝ → SmoothRiemannianMetric I M) {α omega : ℝ} (hαomega : α < omega)
    (x₀ x : M) (i j : Fin (Module.finrank ℝ E))
    {C : ℝ}
    (hderiv : ∀ s : ℝ, s ∈ Set.Ioo α omega →
      HasDerivAt (fun u : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam u) x₀ x i j)
        (deriv (fun u : ℝ =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam u) x₀ x i j) s) s)
    (hbound : ∀ s : ℝ, s ∈ Set.Ioo α omega →
      |deriv (fun u : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam u) x₀ x i j) s| ≤ C) :
    ∃ L : ℝ, Tendsto (fun s : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam s) x₀ x i j) (𝓝[<] omega) (𝓝 L) := by
  refine DifferentialGeometry.Analysis.exists_tendsto_nhdsLT_of_bounded_deriv
    (F := ℝ) (a := α) (b := omega) (C := C) hαomega hderiv (fun s hs => ?_)
  simpa [Real.norm_eq_abs] using hbound s hs

structure SmoothMetricLimit
    (g_fam : ℝ → SmoothRiemannianMetric I M) (α omega : ℝ) (hαomega : α < omega) where
  limitMetric : SmoothRiemannianMetric I M
  tendsto_left :
    ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ E)),
      Tendsto (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam s) x₀ x i j) (𝓝[<] omega)
        (𝓝 (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) limitMetric x₀ x i j))
  ricci_match :
    ∀ (x : M) (v w : TangentSpace I x),
      Tendsto
        (fun s : ℝ =>
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam s) x v w)
        (𝓝[<] omega)
        (𝓝 (DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
          limitMetric x v w))

omit [SigmaCompactSpace M] in
theorem restart_short_time (gomega : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, 0 < T ∧ ∃ r : ℝ → SmoothRiemannianMetric I M,
      r 0 = gomega ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (r p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (r p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (r s).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r t) x v w)
          (Set.Ici 0) t) := by
  obtain ⟨T, hT, r, hr0, hsmooth, hpde⟩ :=
    ricci_flow_short_time_existence (I := I) (M := M) gomega
  refine ⟨T, hT, r, hr0, hsmooth, ?_, hpde⟩
  intro x₀ i j
  exact (hsmooth x₀ i j).continuousOn

def gluedFamily
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (r : ℝ → SmoothRiemannianMetric I M) (omega : ℝ) :
    ℝ → SmoothRiemannianMetric I M :=
  fun s => if s < omega then g_fam s else r (s - omega)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem gluedFamily_of_lt
    (g_fam r : ℝ → SmoothRiemannianMetric I M) (omega : ℝ) {s : ℝ} (hs : s < omega) :
    gluedFamily (I := I) g_fam r omega s = g_fam s := by
  simp [gluedFamily, hs]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem gluedFamily_of_ge
    (g_fam r : ℝ → SmoothRiemannianMetric I M) (omega : ℝ) {s : ℝ} (hs : omega ≤ s) :
    gluedFamily (I := I) g_fam r omega s = r (s - omega) := by
  simp [gluedFamily, not_lt.mpr hs]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem gluedFamily_at_endpoint
    (g_fam r : ℝ → SmoothRiemannianMetric I M) (omega : ℝ) :
    gluedFamily (I := I) g_fam r omega omega = r 0 := by
  rw [gluedFamily_of_ge (I := I) g_fam r omega (le_refl omega), sub_self]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem gluedFamily_pde_cross_of_matching
    (g_fam r : ℝ → SmoothRiemannianMetric I M) (gomega : SmoothRiemannianMetric I M)
    {α omega : ℝ} (hαomega : α < omega) (hr0 : r 0 = gomega)
    (hleft : ∀ t ∈ Set.Ico α omega, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam t) x v w)
        (Set.Ici α) t)
    (hcont : ∀ x : M, ∀ v w : TangentSpace I x,
      Tendsto (fun s : ℝ => (g_fam s).inner x v w) (𝓝[<] omega)
        (𝓝 ((gomega).inner x v w)))
    (hderiv_lim : ∀ x : M, ∀ v w : TangentSpace I x,
      Tendsto
        (fun s : ℝ => (-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam s) x v w)
        (𝓝[<] omega)
        (𝓝 ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) gomega x v w))) :
    ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (gluedFamily (I := I) g_fam r omega s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            (gluedFamily (I := I) g_fam r omega omega) x v w)
        (Set.Iic omega) omega := by
  intro x v w
  set F : ℝ → ℝ := fun s => (g_fam s).inner x v w with hF
  set e : ℝ := (-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) gomega x v w
    with he
  set G : ℝ → ℝ := fun u =>
    if u ≤ 0 then (r u).inner x v w else (gomega).inner x v w + u * e with hG
  have hG0 : G 0 = (gomega).inner x v w := by
    simp [G, hr0]
  have hG_eq : ∀ u ∈ Set.Ici (0 : ℝ), G u = (gomega).inner x v w + u * e := by
    intro u hu
    by_cases h : u ≤ 0
    · have hu0 : u = 0 := le_antisymm h (Set.mem_Ici.mp hu)
      rw [hu0]
      simp [G, hr0]
    · simp [G, h]
  have hg : HasDerivWithinAt G e (Set.Ici 0) 0 := by
    have hbase : HasDerivAt (fun u : ℝ => u * e) e 0 := by
      simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const e
    have hlin : HasDerivAt (fun u : ℝ => (gomega).inner x v w + u * e) e 0 := by
      simpa only [Pi.add_apply] using hbase.const_add ((gomega).inner x v w)
    exact hlin.hasDerivWithinAt.congr (fun u hu => hG_eq u hu) (by simp [G, hr0])
  have hf : ∀ t ∈ Set.Ioo α omega, HasDerivAt F (deriv F t) t := by
    intro t ht
    have hd : HasDerivAt F
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam t) x v w) t := by
      simpa [F] using (hleft t ⟨ht.1.le, ht.2⟩ x v w).hasDerivAt (Ici_mem_nhds ht.1)
    rw [hd.deriv]
    exact hd
  have hf_lim : Tendsto F (𝓝[<] omega) (𝓝 (G 0)) := by
    rw [hG0]
    exact hcont x v w
  have hderiv_lim : Tendsto (deriv F) (𝓝[<] omega) (𝓝 e) := by
    refine (hderiv_lim x v w).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hαomega] with s hs
    have hd : HasDerivAt F
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam s) x v w) s := by
      simpa [F] using (hleft s ⟨hs.1.le, hs.2⟩ x v w).hasDerivAt (Ici_mem_nhds hs.1)
    exact hd.deriv.symm
  have hmain := DifferentialGeometry.Analysis.hasDerivAt_piecewise_of_tendsto_deriv
    (F := ℝ) hαomega hf hf_lim hderiv_lim hg
  have hcongr : ∀ t ∈ Set.Iic omega,
      (if t < omega then F t else G (t - omega)) =
        (gluedFamily (I := I) g_fam r omega t).inner x v w := by
    intro t ht
    by_cases hlt : t < omega
    · simp [F, gluedFamily, hlt]
    · have htω : t = omega := le_antisymm (Set.mem_Iic.mp ht) (not_lt.mp hlt)
      rw [htω]
      simp [G, gluedFamily, hr0]
  have hderiv : HasDerivWithinAt (fun t => (gluedFamily (I := I) g_fam r omega t).inner x v w)
      e (Set.Iic omega) omega :=
    hmain.hasDerivWithinAt.congr (fun t ht => (hcongr t ht).symm) (hcongr omega (by simp)).symm
  have hric : DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
      (gluedFamily (I := I) g_fam r omega omega) x v w =
      DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) gomega x v w := by
    rw [gluedFamily_at_endpoint (I := I) g_fam r omega, hr0]
  rw [hric]
  exact hderiv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem gluedFamily_pde
    (g_fam r : ℝ → SmoothRiemannianMetric I M) {α omega ε T : ℝ}
    (hαω : α < omega) (hε : 0 < ε) (hεT : ε ≤ T)
    (hleft : ∀ t ∈ Set.Ico α omega, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam t) x v w)
        (Set.Ici α) t)
    (hright : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u : ℝ => (r u).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r t) x v w)
        (Set.Ici 0) t)
    (hcross : ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (gluedFamily (I := I) g_fam r omega s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            (gluedFamily (I := I) g_fam r omega omega) x v w)
        (Set.Iic omega) omega) :
    ∀ t ∈ Set.Ico α (omega + ε), ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (gluedFamily (I := I) g_fam r omega s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            (gluedFamily (I := I) g_fam r omega t) x v w)
        (Set.Ici α) t := by
  intro t ht x v w
  rcases lt_trichotomy t omega with htlt | hteq | htgt
  · have hg_t : gluedFamily (I := I) g_fam r omega t = g_fam t :=
      gluedFamily_of_lt (I := I) g_fam r omega htlt
    have hleftt := hleft t ⟨ht.1, htlt⟩ x v w
    have hev : (fun s : ℝ => (gluedFamily (I := I) g_fam r omega s).inner x v w)
        =ᶠ[𝓝[Set.Ici α] t] (fun s : ℝ => (g_fam s).inner x v w) := by
      have hmem : Set.Iio omega ∈ 𝓝[Set.Ici α] t :=
        nhdsWithin_le_nhds (Iio_mem_nhds htlt)
      filter_upwards [hmem] with s hs
      rw [gluedFamily_of_lt (I := I) g_fam r omega hs]
    rw [hg_t]
    exact hleftt.congr_of_eventuallyEq hev
      (by rw [gluedFamily_of_lt (I := I) g_fam r omega htlt])
  · subst hteq
    have h0memT : (0 : ℝ) ∈ Set.Ico (0 : ℝ) T := ⟨le_refl 0, lt_of_lt_of_le hε hεT⟩
    have hr_pde0 := hright 0 h0memT x v w
    have hshift : HasDerivWithinAt (fun s : ℝ => s - t) (1 : ℝ) (Set.Ici t) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ici t)).sub_const t
    have hmaps : Set.MapsTo (fun s : ℝ => s - t) (Set.Ici t) (Set.Ici 0) := by
      intro s hs; simp only [Set.mem_Ici] at hs ⊢; linarith
    have hcomp :
        HasDerivWithinAt (fun s : ℝ => (r (s - t)).inner x v w)
          ((1 : ℝ) • ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r 0) x v w))
          (Set.Ici t) t :=
      HasDerivWithinAt.scomp_of_eq t hr_pde0 hshift hmaps (sub_self t).symm
    have hright_one :
        HasDerivWithinAt
          (fun s : ℝ => (gluedFamily (I := I) g_fam r t s).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
              (gluedFamily (I := I) g_fam r t t) x v w)
          (Set.Ici t) t := by
      have hev : (fun s : ℝ => (gluedFamily (I := I) g_fam r t s).inner x v w)
          =ᶠ[𝓝[Set.Ici t] t] (fun s : ℝ => (r (s - t)).inner x v w) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [gluedFamily_of_ge (I := I) g_fam r t (Set.mem_Ici.mp hs)]
      have hval : gluedFamily (I := I) g_fam r t t = r 0 :=
        gluedFamily_at_endpoint (I := I) g_fam r t
      rw [hval]
      refine (hcomp.congr_of_eventuallyEq hev ?_).congr_deriv ?_
      · simp [sub_self]
      · simp
    have hleft_one := hcross x v w
    have hunion := hleft_one.union hright_one
    rw [Set.Iic_union_Ici] at hunion
    have hderiv : HasDerivAt
        (fun s : ℝ => (gluedFamily (I := I) g_fam r t s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            (gluedFamily (I := I) g_fam r t t) x v w)
        t := hasDerivWithinAt_univ.mp hunion
    exact hderiv.hasDerivWithinAt
  · have hg_t : gluedFamily (I := I) g_fam r omega t = r (t - omega) :=
      gluedFamily_of_ge (I := I) g_fam r omega (le_of_lt htgt)
    have htmem : t - omega ∈ Set.Ico (0 : ℝ) T :=
      ⟨by linarith, by linarith [hε, hεT, ht.2]⟩
    have hr_pdet := hright (t - omega) htmem x v w
    have htpos : (0 : ℝ) < t - omega := by linarith
    have hshift : HasDerivAt (fun s : ℝ => s - omega) (1 : ℝ) t := by
      simpa using (hasDerivAt_id t).sub_const omega
    have hcomp : HasDerivAt (fun s : ℝ => (r (s - omega)).inner x v w)
        ((1 : ℝ) • ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r (t - omega)) x v w))
        t := by
      have hr_at : HasDerivAt (fun u : ℝ => (r u).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r (t - omega)) x v w)
          (t - omega) :=
        hr_pdet.hasDerivAt (Ici_mem_nhds htpos)
      exact hr_at.scomp t hshift
    have hev : (fun s : ℝ => (gluedFamily (I := I) g_fam r omega s).inner x v w)
        =ᶠ[𝓝[Set.Ici α] t] (fun s : ℝ => (r (s - omega)).inner x v w) := by
      have hmem : Set.Ioi omega ∈ 𝓝[Set.Ici α] t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds htgt)
      filter_upwards [hmem] with s hs
      rw [gluedFamily_of_ge (I := I) g_fam r omega (le_of_lt (Set.mem_Ioi.mp hs))]
    rw [hg_t]
    refine (hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev
      (by rw [gluedFamily_of_ge (I := I) g_fam r omega (le_of_lt htgt)])).congr_deriv ?_
    simp

structure SmoothMetricGluing
    (g_fam r : ℝ → SmoothRiemannianMetric I M) (α omega ε : ℝ) : Prop where
  gram_smooth :
    ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (gluedFamily (I := I) g_fam r omega p.1) x₀ p.2 i j)
        (Set.Ioo α (omega + ε) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
  gram_cont :
    ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (gluedFamily (I := I) g_fam r omega p.1) x₀ p.2 i j)
        (Set.Ico α (omega + ε) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
  metric_match :
    ∀ x : M, ∀ v w : TangentSpace I x,
      Tendsto (fun s : ℝ => (g_fam s).inner x v w) (𝓝[<] omega)
        (𝓝 ((r 0).inner x v w))

omit [SigmaCompactSpace M] in
theorem ricci_flow_extends_construction
    (g_fam : ℝ → SmoothRiemannianMetric I M) {α omega : ℝ} (hαomega : α < omega)
    (hleft : ∀ t ∈ Set.Ico α omega, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
        ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam t) x v w)
        (Set.Ici α) t)
    (limit : SmoothMetricLimit (I := I) g_fam α omega hαomega)
    (glue : ∀ (r : ℝ → SmoothRiemannianMetric I M) (T : ℝ),
      r 0 = limit.limitMetric → 0 < T →
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (r p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun u : ℝ => (r u).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (r t) x v w)
          (Set.Ici 0) t) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧ SmoothMetricGluing (I := I) g_fam r α omega ε) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g_ext : ℝ → SmoothRiemannianMetric I M,
      (∀ s : ℝ, s < omega → g_ext s = g_fam s) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
          (Set.Ioo α (omega + ε) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
          (Set.Ico α (omega + ε) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Set.Ico α (omega + ε), ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (g_ext s).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
              (g_ext t) x v w)
          (Set.Ici α) t) := by
  obtain ⟨T, hT, r, hr0, hr_smooth_closed, _hr_cont, hr_pde⟩ :=
    restart_short_time (I := I) (M := M) limit.limitMetric
  obtain ⟨ε, hε, hεT, hglue⟩ := glue r T hr0 hT hr_smooth_closed hr_pde
  have hcont : ∀ x : M, ∀ v w : TangentSpace I x,
      Tendsto (fun s : ℝ => (g_fam s).inner x v w) (𝓝[<] omega)
        (𝓝 ((limit.limitMetric).inner x v w)) := by
    intro x v w
    have h := hglue.metric_match x v w
    rwa [hr0] at h
  have hderiv_lim : ∀ x : M, ∀ v w : TangentSpace I x,
      Tendsto
        (fun s : ℝ => (-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_fam s) x v w)
        (𝓝[<] omega)
        (𝓝 ((-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            limit.limitMetric x v w)) :=
    fun x v w => (limit.ricci_match x v w).const_mul (-2)
  have hcross :=
    gluedFamily_pde_cross_of_matching (I := I) g_fam r limit.limitMetric
      hαomega hr0 hleft hcont hderiv_lim
  refine ⟨ε, hε, gluedFamily (I := I) g_fam r omega, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => gluedFamily_of_lt (I := I) g_fam r omega hs
  · exact hglue.gram_smooth
  · exact hglue.gram_cont
  · exact gluedFamily_pde (I := I) g_fam r hαomega hε hεT hleft hr_pde hcross

end DifferentialGeometry.RicciFlow
