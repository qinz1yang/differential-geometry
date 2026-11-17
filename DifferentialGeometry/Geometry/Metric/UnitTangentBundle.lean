module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation
public import DifferentialGeometry.Geometry.TensorField.Evaluation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem continuous_quadraticForm_tangentBundle
    (A : ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hA : Continuous (fun p : TangentBundle I M =>
      TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun x : M =>
          TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
        p.proj (A p.proj))) :
    Continuous (fun p : TangentBundle I M => A p.proj p.2 p.2) := by
  have hvec : Continuous (fun p : TangentBundle I M =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) p.proj p.2) :=
    continuous_id
  have htotal := Continuous.clm_bundle_apply₂
    (𝕜 := Real) (F₁ := E) (F₂ := E) (F₃ := Real)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (E₃ := Bundle.Trivial M Real)
    (b := fun p : TangentBundle I M => p.proj)
    hA hvec hvec
  have hprod :
      Continuous (fun p : TangentBundle I M =>
        (Bundle.Trivial.homeomorphProd M Real)
          (TotalSpace.mk' Real (E := Bundle.Trivial M Real)
            p.proj (A p.proj p.2 p.2))) :=
    (Bundle.Trivial.homeomorphProd M Real).continuous.comp htotal
  exact (continuous_snd.comp hprod).congr fun _ => rfl

omit [FiniteDimensional Real E] in
theorem continuous_metric_quadraticForm
    (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) := by
  exact continuous_quadraticForm_tangentBundle (fun x => g.inner x)
    (g.contMDiff.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I)))

omit [FiniteDimensional Real E] in
theorem isClosed_unitTangentBundle
    (g : SmoothRiemannianMetric I M) :
    IsClosed {p : TangentBundle I M | g.inner p.proj p.2 p.2 = 1} := by
  change IsClosed ((fun p : TangentBundle I M => g.inner p.proj p.2 p.2) ⁻¹' {1})
  exact isClosed_singleton.preimage (continuous_metric_quadraticForm (I := I) (M := M) g)

theorem continuous_tensorQuadraticForm_tangentBundle
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 2) :
    Continuous (fun p : TangentBundle I M =>
      tensorQuadraticForm (I := I) (M := M) (A p.proj) p.2) := by
  let b : TangentBundle I M → M := fun p => p.proj
  let v : Fin 2 → (p : TangentBundle I M) → TangentSpace I (b p) :=
    fun _ p => p.2
  have hb : Continuous b := by
    dsimp [b]
    exact FiberBundle.continuous_proj E (TangentSpace I)
  have hv : ∀ i : Fin 2, Continuous (fun p : TangentBundle I M =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (v i p)) := by
    intro i
    exact (continuous_id : Continuous (fun p : TangentBundle I M => p)).congr fun _ => rfl
  have hAsec : Continuous (fun x : M =>
      TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun y : M => Tensor0SSpace 2 I y) x (A x)) :=
    A.contMDiff.continuous
  have hA : Continuous (fun p : TangentBundle I M =>
      TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun y : M => Tensor0SSpace 2 I y) (b p) (A (b p))) :=
    hAsec.comp hb
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := Real) (I := I) (M := M) (P := TangentBundle I M)
    (n := 2) b hb (fun p => A (b p)) hA v hv
  exact hEval.congr fun _ => rfl

private theorem coordMetric_lower
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    {K : Set M}
    (hK : IsCompact K)
    (hKsub : K ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ∃ c : Real, 0 < c ∧
      ∀ x ∈ K, ∀ w : E, ‖w‖ = 1 →
        c ≤ g.inner x
          ((trivializationAt E (TangentSpace I) x₀).symmL Real x w)
          ((trivializationAt E (TangentSpace I) x₀).symmL Real x w) := by
  classical
  let e := trivializationAt E (TangentSpace I) x₀
  let S : Set (M × E) := K ×ˢ Metric.sphere (0 : E) 1
  have hScompact : IsCompact S := hK.prod (isCompact_sphere (0 : E) 1)
  have hSsub : S ⊆ e.baseSet ×ˢ (Set.univ : Set E) := by
    intro z hz
    exact ⟨hKsub hz.1, Set.mem_univ z.2⟩
  have hsymm_cont : ContinuousOn
      (fun z : M × E =>
        TotalSpace.mk' E (E := fun x : M => TangentSpace I x)
          z.1 (e.symm z.1 z.2)) S :=
    e.continuousOn_symm.mono hSsub
  have hq_cont : ContinuousOn
      (fun z : M × E =>
        g.inner z.1 (e.symmL Real z.1 z.2) (e.symmL Real z.1 z.2)) S := by
    refine ContinuousOn.congr
      ((continuous_metric_quadraticForm (I := I) (M := M) g).continuousOn.comp hsymm_cont
        (fun _ _ => Set.mem_univ _)) ?_
    intro z hz
    change g.inner z.1 (e.symmL Real z.1 z.2) (e.symmL Real z.1 z.2) =
      g.inner z.1 (e.symm z.1 z.2) (e.symm z.1 z.2)
    rw [e.symmL_apply (hKsub hz.1)]
  have hq_pos : ∀ z ∈ S,
      0 < g.inner z.1 (e.symmL Real z.1 z.2) (e.symmL Real z.1 z.2) := by
    intro z hz
    have hx : z.1 ∈ e.baseSet := hKsub hz.1
    have hnorm : ‖z.2‖ = 1 := by
      simpa [Metric.sphere, dist_eq_norm] using hz.2
    have hw_ne : z.2 ≠ 0 := by
      intro hzero
      simp [hzero] at hnorm
    have hv_ne : e.symmL Real z.1 z.2 ≠ 0 := by
      intro hv
      have hforward :
          e.continuousLinearMapAt Real z.1 (e.symmL Real z.1 z.2) = z.2 :=
        e.continuousLinearMapAt_symmL (R := Real) hx z.2
      rw [hv, map_zero] at hforward
      exact hw_ne (by simpa using hforward.symm)
    exact g.pos z.1 (e.symmL Real z.1 z.2) hv_ne
  by_cases hSne : S.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hScompact.exists_isMinOn hSne hq_cont
    let c : Real :=
      g.inner z₀.1 (e.symmL Real z₀.1 z₀.2) (e.symmL Real z₀.1 z₀.2)
    refine ⟨c, hq_pos z₀ hz₀, ?_⟩
    intro x hxK w hw
    have hz : (x, w) ∈ S := by
      exact ⟨hxK, by simpa [Metric.sphere, dist_eq_norm] using hw⟩
    exact (isMinOn_iff.mp hmin) (x, w) hz
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hxK w hw
    exfalso
    exact hSne ⟨(x, w), ⟨hxK, by simpa [Metric.sphere, dist_eq_norm] using hw⟩⟩

private theorem coordMetric_bound
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    {K : Set M}
    (hK : IsCompact K)
    (hKsub : K ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ∃ R : Real, 0 ≤ R ∧
      ∀ y ∈ K, ∀ v : TangentSpace I y,
        g.inner y v v = 1 →
          ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt Real y v‖ ≤ R := by
  classical
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨c, hcpos, hclower⟩ :=
    coordMetric_lower (I := I) (M := M) g x₀ hK hKsub
  refine ⟨c⁻¹ + 1, by positivity, ?_⟩
  intro y hyK v hunit
  have hybase : y ∈ e.baseSet := hKsub hyK
  let w : E := e.continuousLinearMapAt Real y v
  let r : Real := ‖w‖
  have hr_nonneg : 0 ≤ r := norm_nonneg w
  by_cases hw : w = 0
  · change r ≤ c⁻¹ + 1
    have hr0 : r = 0 := by simp [r, hw]
    rw [hr0]
    positivity
  have hrpos : 0 < r := by
    simpa [r] using (norm_pos_iff.mpr hw)
  let u : E := r⁻¹ • w
  have hnormu : ‖u‖ = 1 := by
    calc
      ‖u‖ = |r⁻¹| * ‖w‖ := by simp [u, norm_smul]
      _ = r⁻¹ * r := by
        rw [abs_of_pos (inv_pos.mpr hrpos)]
      _ = 1 := by
        exact inv_mul_cancel₀ (ne_of_gt hrpos)
  have hv_from_w : e.symmL Real y w = v := by
    simpa [w] using e.symmL_continuousLinearMapAt (R := Real) hybase v
  have hsymm_u : e.symmL Real y u = r⁻¹ • v := by
    change e.symmL Real y (r⁻¹ • w) = r⁻¹ • v
    rw [map_smul, hv_from_w]
  have hq_u :
      g.inner y (e.symmL Real y u) (e.symmL Real y u) = r⁻¹ * r⁻¹ := by
    calc
      g.inner y (e.symmL Real y u) (e.symmL Real y u)
          = g.inner y (r⁻¹ • v) (r⁻¹ • v) := by rw [hsymm_u]
      _ = r⁻¹ * (r⁻¹ * g.inner y v v) := by
        simp [smul_eq_mul]
      _ = r⁻¹ * r⁻¹ := by rw [hunit]; ring
  have hc_le : c ≤ r⁻¹ * r⁻¹ := by
    have hc_le' := hclower y hyK u hnormu
    rw [hq_u] at hc_le'
    exact hc_le'
  have hmul : c * (r * r) ≤ 1 := by
    have hrr_nonneg : 0 ≤ r * r := mul_nonneg hr_nonneg hr_nonneg
    have hle := mul_le_mul_of_nonneg_right hc_le hrr_nonneg
    have hright : (r⁻¹ * r⁻¹) * (r * r) = 1 := by
      field_simp [ne_of_gt hrpos]
    simpa [hright, mul_assoc, mul_comm, mul_left_comm] using hle
  have hsqr_le : r * r ≤ c⁻¹ := by
    have := (le_inv_mul_iff₀ hcpos).2 hmul
    simpa using this
  by_cases hrle : r ≤ 1
  · have hc_inv_nonneg : 0 ≤ c⁻¹ := by positivity
    linarith
  · have hone_le : 1 ≤ r := le_of_lt (lt_of_not_ge hrle)
    have hr_le_sq : r ≤ r * r := by nlinarith
    linarith

private theorem unitRest_compact
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (e : Bundle.Trivialization E
      (Bundle.TotalSpace.proj : Bundle.TotalSpace E
        (TangentSpace I : M → Type _) → M))
    [e.IsLinear Real]
    {K : Set M} (hK : IsCompact K) (hKe : K ⊆ e.baseSet)
    {R : Real} (_hR : 0 ≤ R)
    (hbound : ∀ y ∈ K, ∀ v : TangentSpace I y,
      g.inner y v v = 1 →
        ‖e.continuousLinearMapAt Real y v‖ ≤ R) :
    IsCompact {p : TangentBundle I M | p.proj ∈ K ∧ g.inner p.proj p.2 p.2 = 1} := by
  classical
  let Kball : Set (K × E) :=
    {z | z.2 ∈ Metric.closedBall (0 : E) R}
  have hKball : IsCompact Kball := by
    have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : CompactSpace K := hKc
    have hball : IsCompact (Metric.closedBall (0 : E) R) :=
      isCompact_closedBall (0 : E) R
    convert
      (isCompact_univ.prod hball :
        IsCompact ((Set.univ : Set K) ×ˢ Metric.closedBall (0 : E) R))
      using 1
    ext z
    simp [Kball]
  let toTan : K × E → TangentBundle I M :=
    fun z =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x)
        z.1.1 (e.symmL Real z.1.1 z.2)
  have htoTan : ContinuousOn toTan Kball := by
    have hpair : Continuous (fun z : K × E => (z.1.1, z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun z : K × E => (z.1.1, z.2)) Kball
        (e.baseSet ×ˢ (Set.univ : Set E)) := by
      intro z hz
      exact ⟨hKe z.1.2, Set.mem_univ _⟩
    have hsymm := e.continuousOn_symm.comp hpair.continuousOn hmaps
    refine hsymm.congr ?_
    intro z hz
    change (TotalSpace.mk' E (E := fun x : M => TangentSpace I x)
      z.1.1 (e.symmL Real z.1.1 z.2)) =
        TotalSpace.mk' E z.1.1 (e.symm z.1.1 z.2)
    rw [e.symmL_apply (hKe z.1.2)]
  let unitSet : Set (TangentBundle I M) :=
    {p | g.inner p.proj p.2 p.2 = 1}
  let D : Set (K × E) := Kball ∩ toTan ⁻¹' unitSet
  have hDcompact : IsCompact D := by
    have hclosed_pre : IsClosed (Kball ∩ toTan ⁻¹' unitSet) := by
      have hclosedUnit : IsClosed unitSet := by
        simpa [unitSet] using isClosed_unitTangentBundle (I := I) (M := M) g
      exact htoTan.preimage_isClosed_of_isClosed hKball.isClosed hclosedUnit
    have hclosedD : IsClosed D := by
      simpa [D] using hclosed_pre
    exact hKball.of_isClosed_subset hclosedD inter_subset_left
  let mkUnit : D → TangentBundle I M := fun z => toTan z.1
  have hmkCont : Continuous mkUnit := by
    have hsub : Continuous (fun z : D => toTan z.1) := by
      rw [← continuousOn_univ]
      exact htoTan.comp continuous_subtype_val.continuousOn
        (fun z _ => z.2.1)
    exact hsub
  have hlocal :
      {p : TangentBundle I M | p.proj ∈ K ∧ g.inner p.proj p.2 p.2 = 1} =
        Set.range mkUnit := by
    ext p
    constructor
    · intro hp
      let y : K := ⟨p.proj, hp.1⟩
      let w : E := e.continuousLinearMapAt Real y.1 p.2
      have hwball : w ∈ Metric.closedBall (0 : E) R := by
        have hle := hbound y.1 y.2 p.2 hp.2
        simpa [w, Metric.mem_closedBall, dist_eq_norm] using hle
      let z0 : K × E := (y, w)
      have hz0K : z0 ∈ Kball := by
        simpa [Kball, z0] using hwball
      have hz0unit : toTan z0 ∈ unitSet := by
        have hybase : y.1 ∈ e.baseSet := hKe y.2
        have hsymm :
            e.symmL Real y.1 (e.continuousLinearMapAt Real y.1 p.2) = p.2 :=
          e.symmL_continuousLinearMapAt (R := Real) hybase p.2
        change g.inner y.1 (e.symmL Real y.1 w) (e.symmL Real y.1 w) = 1
        rw [show e.symmL Real y.1 w = p.2 by
          simpa [w] using hsymm]
        exact hp.2
      let z : D := ⟨z0, ⟨hz0K, hz0unit⟩⟩
      refine ⟨z, ?_⟩
      change toTan z0 = p
      have hybase : y.1 ∈ e.baseSet := hKe y.2
      have hsymm : e.symmL Real y.1 w = p.2 := by
        simpa [w] using
          e.symmL_continuousLinearMapAt (R := Real) hybase p.2
      change
        (TotalSpace.mk' E (E := fun x : M => TangentSpace I x)
          y.1 (e.symmL Real y.1 w)) = p
      refine TotalSpace.ext rfl ?_
      exact heq_of_eq hsymm
    · rintro ⟨z, rfl⟩
      exact ⟨z.1.1.2, z.2.2⟩
  rw [hlocal]
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDcompact
  exact isCompact_range hmkCont

theorem isCompact_unitTangentBundle_of_isCompact
    [T2Space M]
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    IsCompact {p : TangentBundle I M | p.proj ∈ K ∧ g.inner p.proj p.2 p.2 = 1} := by
  classical
  let U : M → Set M := fun x => (trivializationAt E (TangentSpace I) x).baseSet
  have hUopen : ∀ x : M, IsOpen (U x) := by
    intro x
    exact (trivializationAt E (TangentSpace I) x).open_baseSet
  have hUcover : K ⊆ ⋃ x : M, U x := by
    intro y hy
    exact mem_iUnion.mpr
      ⟨y, mem_baseSet_trivializationAt E (TangentSpace I) y⟩
  obtain ⟨t, htcover⟩ :=
    hK.elim_finite_subcover U hUopen hUcover
  obtain ⟨Kloc, hKcompact, hKsub, hKeq⟩ :=
    hK.finite_compact_cover t U (fun i _ => hUopen i) htcover
  let localPiece : M → Set (TangentBundle I M) :=
    fun i => {p | p.proj ∈ Kloc i ∧ g.inner p.proj p.2 p.2 = 1}
  have hlocal_compact : ∀ i ∈ t, IsCompact (localPiece i) := by
    intro i hi
    obtain ⟨R, hR, hbound⟩ :=
      coordMetric_bound (I := I) (M := M) g i
        (hKcompact i) (by simpa [U] using hKsub i)
    simpa [localPiece] using
      unitRest_compact (I := I) (M := M) g
        (trivializationAt E (TangentSpace I) i)
        (hKcompact i) (by simpa [U] using hKsub i) hR hbound
  have hunion :
      {p : TangentBundle I M | p.proj ∈ K ∧ g.inner p.proj p.2 p.2 = 1} =
        ⋃ i ∈ t, localPiece i := by
    ext p
    constructor
    · intro hp
      have hbase : p.proj ∈ ⋃ i ∈ t, Kloc i := by
        simpa [hKeq] using hp.1
      simpa [localPiece, hp.2] using hbase
    · intro hp
      simp only [localPiece, mem_iUnion, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨i, hik, hit, hunit⟩
      exact ⟨by
        rw [hKeq]
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hik, hit⟩⟩, hunit⟩
  rw [hunion]
  exact t.isCompact_biUnion hlocal_compact

end DifferentialGeometry.Geometry
