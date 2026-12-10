module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.TerminalSolutionExtension
public import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothLimits
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Continuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ContinuationFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SpatialDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SpeedBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpeedContinuity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.TerminalLimit
public import DifferentialGeometry.Topology.Manifold.ContMDiffOnProductIcc
public import DifferentialGeometry.Topology.Manifold.LeftInverse
public import DifferentialGeometry.Topology.Manifold.SpatialJets

public section

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.LoopSpace.SmoothTubularRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contMDiffOn_of_contDiffOn_comp {N : ℕ}
    {e : SmoothLoopEmbedding (I := I) (Q := Q) N} (R : SmoothTubularRetraction e)
    {g : F → Q} {s : Set F} {n : ℕ∞ω} (hn : n ≤ ∞)
    (hg : ContDiffOn ℝ n (e.map ∘ g) s) : ContMDiffOn 𝓘(ℝ, F) I n g s := by
  exact ((R.smoothOn.of_le hn).comp hg.contMDiffOn
    (fun x _ => R.range_subset (Set.mem_range_self (g x)))).congr
    (fun x _ => (R.leftInverse (g x)).symm)

end DifferentialGeometry.Topology.LoopSpace.SmoothTubularRetraction

end

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q] [Nonempty Q]

private theorem exists_smoothLoopEmbedding_with_retraction :
    ∃ N : ℕ, ∃ e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := Q) N,
      Nonempty (DifferentialGeometry.Topology.LoopSpace.SmoothTubularRetraction e) := by
  obtain ⟨N, ⟨e⟩⟩ := DifferentialGeometry.Topology.LoopSpace.smoothLoopEmbedding_exists (I := I) (Q := Q)
  obtain ⟨r, U, hU, hrange, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction e.smooth
      e.isClosedEmbedding.isEmbedding e.injective_mfderiv
  exact ⟨N, e, ⟨⟨U, hU, hrange, r, hr, hleft⟩⟩⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem exists_embedded_spatial_endpoint_extension
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T s : ℝ}
    (hTb : T ≤ b) (has : a < s) (hsT : s < T)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : M → F)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : Function.Injective f) :
    ∃ closed : CurveMap M,
      (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧
      Continuous (fun z => closed z T) ∧
      TendstoUniformly (fun t x => f (c.lift x t))
        (fun x => f (closed.lift x T)) (𝓝[<] T) ∧
      (∀ z, Tendsto (c z) (𝓝[<] T) (𝓝 (closed z T))) ∧
      (∀ t ∈ Icc s T, ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : ℝ => f (closed.lift x t)) Set.univ) ∧
      (∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => f (closed.lift x p.1)) p.2)
        (Icc s T ×ˢ Set.univ)) := by
  have haT : a < T := has.trans hsT
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  have hg := DifferentialGeometry.Geometry.Metric.Family.metricTensor_cont_restrict_of_metricFamilySmoothOn B.family.metric B.smooth
    (fun t (ht : t ∈ Icc a T) => D.regular_subset (B.regular ⟨ht.1, ht.2.trans hTb⟩))
  obtain ⟨cT, hcTlim, hcTpoint⟩ :=
    hc.exists_continuous_terminal_curve haT hg (hf.of_le (by norm_num)) hinj hcurv
  let closed : CurveMap M := fun z t => if t < T then c z t else cT z
  have heq : ∀ z t, t ∈ Ico a T → closed z t = c z t := by
    intro z t ht
    simp [closed, ht.2]
  have hpoint : ∀ x : ℝ, x ∈ Set.univ →
      Tendsto (fun t => f (closed.lift x t)) (𝓝[Ico s T] T)
        (𝓝 (f (closed.lift x T))) := by
    intro x _
    have hct := hcTpoint (x : AddCircle (1 : ℝ))
    have hft : Tendsto (fun t => f (c.lift x t)) (𝓝[<] T)
        (𝓝 (f (cT (x : AddCircle (1 : ℝ))))) :=
      (hf.continuous.continuousAt.tendsto.comp hct)
    have heqT : closed.lift x T = cT (x : AddCircle (1 : ℝ)) := by simp [closed, CurveMap.lift]
    rw [heqT]
    apply (hft.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [closed, CurveMap.lift, ite_eq_left ht.2]
  have hGtime : ∀ x : ℝ, x ∈ Set.univ →
      ContinuousOn (fun t => f (closed.lift x t)) (Ico s T) := by
    intro x _
    have ht := hf.continuous.comp_continuousOn
      ((c.time_slice_contMDiffOn (Ico a T) hc.smooth x).continuousOn.mono hsub)
    exact ht.congr (fun t htm => by simp [closed, CurveMap.lift, htm.2])
  have hGs : ∀ t ∈ Ico s T, ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun x : ℝ => f (closed.lift x t)) Set.univ := by
    intro t ht
    have hsmooth := c.space_slice_contMDiffOn (Ico a T) hc.smooth t
      ⟨has.le.trans ht.1, ht.2⟩
    have hsm := (hf.comp (contMDiffOn_univ.mp hsmooth)).contDiff.contDiffOn (s := Set.univ)
    simpa only [Function.comp_def, closed, CurveMap.lift, ite_eq_left ht.2] using hsm
  have hbdd : ∀ r : ℕ, ∀ Q : Set ℝ, IsCompact Q → Q ⊆ Set.univ →
      ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ r (fun y : ℝ => f (closed.lift y t)) x‖ ≤ C := by
    intro r Q hQ hQsub
    obtain ⟨C, hC, hbound⟩ := c.exists_iteratedDeriv_comp_lift_bounds_on_Ico_of_curvature_le
      B haT hTb hc hcurv f hf s has r
    refine ⟨C, fun t ht x hx => ?_⟩
    rw [show (fun y : ℝ => f (closed.lift y t)) = (fun y => f (c.lift y t)) by
      funext y; simp [closed, CurveMap.lift, ht.2]]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hbound x t ht
  obtain ⟨hsmooth, hjets⟩ :=
    DifferentialGeometry.Analysis.Calculus.Compactness.contDiffOn_and_continuousOn_spatial_iteratedFDeriv_Icc
      (show s < T from hsT) (isOpen_univ) (fun t x => f (closed.lift x t)) hGtime hpoint hGs hbdd
  refine ⟨closed, heq, ?_, ?_, ?_, hsmooth, hjets⟩
  · simpa only [closed, lt_self_iff_false, ite_false] using cT.continuous
  · simpa only [closed, CurveMap.lift, lt_self_iff_false, ite_false] using hcTlim
  · intro z
    simpa only [closed, lt_self_iff_false, ite_false] using hcTpoint z

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

open DifferentialGeometry.Topology.LoopSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem exists_spatially_smooth_immersed_endpoint_extension
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T s : ℝ}
    (hTb : T ≤ b) (has : a < s) (hsT : s < T)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : SmoothTubularRetraction (I := I) (Q := M) e) :
    ∃ closed : CurveMap M,
      (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧
      Continuous (fun z => closed z T) ∧
      TendstoUniformly (fun t x => e.map (c.lift x t))
        (fun x => e.map (closed.lift x T)) (𝓝[<] T) ∧
      (∀ z, Tendsto (c z) (𝓝[<] T) (𝓝 (closed z T))) ∧
      (∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun x : ℝ => e.map (closed.lift x t))) ∧
      (∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => e.map (closed.lift x p.1)) p.2)
        (Icc s T ×ˢ univ)) ∧
      (∀ t ∈ Icc s T, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => closed.lift x t)) ∧
      closed.ImmersedOn (I := I) (Icc s T) := by
  obtain ⟨closed, heq, hcontT, hunif, hpoint, hsmooth, hjets⟩ :=
    exists_embedded_spatial_endpoint_extension B hTb has hsT c hc hcurv e.map
      e.smooth e.isClosedEmbedding.injective
  have hsm : ∀ t ∈ Icc s T,
      ContDiff ℝ ∞ (fun x : ℝ => e.map (closed.lift x t)) :=
    fun t ht => contDiffOn_univ.mp (hsmooth t ht)
  have hman : ∀ t ∈ Icc s T,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => closed.lift x t) := by
    intro t ht
    exact contMDiffOn_univ.mp
      (R.contMDiffOn_of_contDiffOn_comp le_rfl (hsmooth t ht))
  obtain ⟨m, C, hm, hC, hbound⟩ :=
    exists_speed_bounds_of_curvature_le_Ico B (has.trans hsT) hTb c hc hcurv
  have hslice : ∀ t ∈ Icc s T, Differentiable ℝ
      (fun x => e.map (closed.lift x t)) :=
    fun t ht => (hsm t ht).differentiable (by simp)
  have hval : ContinuousOn
      (fun p : ℝ × ℝ => e.map (closed.lift p.1 p.2)) (univ ×ˢ Icc s T) := by
    have h' := (hjets 0).comp
      (continuous_swap.continuousOn (s := univ ×ˢ Icc s T))
      (by intro p hp; exact ⟨hp.2, hp.1⟩)
    simpa [Function.comp_def, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.apply (𝕜 := ℝ) (E := fun _ : Fin 0 => ℝ)
        (F := EuclideanSpace ℝ (Fin N)) 0).continuous.comp_continuousOn h'
  have hder : ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun x => e.map (closed.lift x p.2)) p.1)
      (univ ×ˢ Icc s T) := by
    have h' := (hjets 1).comp
      (continuous_swap.continuousOn (s := univ ×ˢ Icc s T))
      (by intro p hp; exact ⟨hp.2, hp.1⟩)
    simpa [Function.comp_def, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] using
      (ContinuousMultilinearMap.apply (𝕜 := ℝ) (E := fun _ : Fin 1 => ℝ)
        (F := EuclideanSpace ℝ (Fin N)) 1).continuous.comp_continuousOn h'
  refine ⟨closed, heq, hcontT, hunif, hpoint, hsm, hjets, hman, ?_⟩
  apply immersedOn_Icc_of_leftInverse_of_speed_lower_bound B.smooth hsT
    (fun t ht => D.regular_subset (B.regular ⟨has.le.trans ht.1, ht.2.trans hTb⟩))
    e.map R.retract R.isOpen_neighborhood (R.smoothOn.of_le (by simp))
    (fun x t _ => R.range_subset ⟨closed.lift x t, rfl⟩)
    (fun x t _ => R.leftInverse (closed.lift x t)) hslice hval hder hm
  intro x t ht
  have hat : t ∈ Ico a T := ⟨has.le.trans ht.1, ht.2⟩
  have hmaps : ∀ y : ℝ, closed.lift y t = c.lift y t := fun y => heq y t hat
  have hX := X_congr (I := I) hmaps x
  have hs : closed.speed B.family.metric x t = c.speed B.family.metric x t := by
    unfold CurveMap.speed
    rw [hmaps x, hX]
  rw [hs]
  exact (hbound x t hat).1

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

end

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a T : ℝ}

namespace CurveMap

end CurveMap
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : CurveMap M} {a b : ℝ}

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.LoopSpace

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.LoopSpace

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem exists_isSolutionOn_Icc_of_curvature_le
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∃ closed : CurveMap M,
      closed.IsSolutionOn B.family.metric (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed z t = c z t := by
  let : Nonempty M := ⟨c 0 0⟩
  obtain ⟨N, e, ⟨R⟩⟩ := RicciFlow.Extinction.CurveShortening.exists_smoothLoopEmbedding_with_retraction (I := I) (Q := M)
  let s : ℝ := (a + T) / 2
  have has : a < s := by dsimp [s]; linarith
  have hsT : s < T := by dsimp [s]; linarith
  obtain ⟨closed, heq, _, _, _, hGs, hjets, _, hi⟩ :=
    exists_spatially_smooth_immersed_endpoint_extension B hTb has hsT c hc hcurv e R
  refine ⟨closed, ?_, heq⟩
  exact isSolutionOn_Icc_of_embedded_spatial_jets B.smooth has.le hsT
    (fun t ht => B.regular ⟨ht.1, ht.2.trans hTb⟩) hc heq
    (fun x => hi x T ⟨hsT.le, le_rfl⟩) e R
    (fun t ht => (hGs t ht).contDiffOn) hjets

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem curveShorteningTerminalClosure_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningTerminalClosure B := by
  intro T haT hTb c K _ hc hcurv
  exact DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.exists_isSolutionOn_Icc_of_curvature_le B haT hTb c hc hcurv

theorem curveShorteningExtension_of_localWindow
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwin : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow) :
    curveShorteningExtension (I := I) (M := M) B := by
  intro T haT hTb c K hK hc hcurv
  let : Nonempty M := ⟨c 0 0⟩
  obtain ⟨N, ⟨e⟩⟩ := DifferentialGeometry.Topology.LoopSpace.smoothLoopEmbedding_exists (I := I) (Q := M)
  exact curveShorteningExtension_of_terminalClosure_and_localWindow B
    (curveShorteningTerminalClosure_of_ricciBackground B) hwin huniq e
    T haT hTb c K hK hc hcurv

theorem curveShorteningContinuation_of_localWindow
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwin : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : DifferentialGeometry.Geometry.Flow.CurveShortening.curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow) :
    curveShorteningContinuation (I := I) (M := M) B :=
  (curveShorteningContinuation_iff_terminalClosure_and_extension B).mpr
    ⟨curveShorteningTerminalClosure_of_ricciBackground B,
      curveShorteningExtension_of_localWindow B hwin huniq⟩

theorem curveShorteningExtension_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningExtension (I := I) (M := M) B := by
  intro T haT hTb c K _ hc hcurv
  obtain ⟨closed, hclosed, heq⟩ :=
    DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.exists_isSolutionOn_Icc_of_curvature_le B haT hTb.le c hc hcurv
  obtain ⟨u, hTu, hub, extended, hextended, hagree⟩ :=
    closed.exists_solution_extension B.toSmoothMetricWindow haT hTb hclosed
  refine ⟨u - T, sub_pos.mpr hTu, ?_, extended, ?_, ?_⟩
  · simpa only [add_sub_cancel] using hub
  · simpa only [add_sub_cancel] using hextended
  · intro z t ht
    exact (hagree z t ⟨ht.1, ht.2.le⟩).trans (heq z t ht)

theorem curveShorteningContinuation_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningContinuation (I := I) (M := M) B :=
  (curveShorteningContinuation_iff_terminalClosure_and_extension B).mpr
    ⟨curveShorteningTerminalClosure_of_ricciBackground B,
      curveShorteningExtension_of_ricciBackground B⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.curvature_unbounded_of_maximal
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) {T : ℝ} (haT : a < T) (hTb : T < b)
    (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (hmax : ∀ u : ℝ, T < u → u ≤ b →
      ¬∃ extended : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M, extended.IsSolutionOn B.family.metric (Icc a u) ∧
        ∀ z t, t ∈ Ico a T → extended z t = c z t) :
    ∀ K : ℝ, ∃ x t, t ∈ Ico a T ∧ K < c.curvature B.family.metric x t := by
  intro K
  by_contra! hbound
  have hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ max K 0 := by
    intro x t ht
    exact (hbound x t ht).trans (le_max_left K 0)
  obtain ⟨τ, hτ, hτb, extended, hsol, heq⟩ :=
    curveShorteningExtension_of_ricciBackground B T haT hTb c (max K 0)
      (le_max_right K 0) hc hcurv
  exact hmax (T + τ) (lt_add_of_pos_right T hτ) hτb ⟨extended, hsol, heq⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
