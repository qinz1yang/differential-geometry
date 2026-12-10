module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis)
open DifferentialGeometry.Analysis.Calculus.MapConvergence (MapCPConvergenceOn mapDerivNorm
  mapDerivNorm_nonneg tendstoUniformlyOn_of_cPConvergence)
namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
def coefficientGramCLM :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.pi fun m =>
    (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E m)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (chartModelBasis E l))

def coefficientGram (b : E → E →L[ℝ] E →L[ℝ] ℝ) :
    E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
  fun w => coefficientGramCLM E (b w)

theorem coefficientGram_apply (b : E → E →L[ℝ] E →L[ℝ] ℝ) (w : E)
    (l m : Fin (Module.finrank ℝ E)) :
    coefficientGram b w l m = b w (chartModelBasis E l) (chartModelBasis E m) :=
  rfl

def jetRm04 (p : Curvature.Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)) (X Y Z W : E) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (chartModelBasis E).repr X i * (chartModelBasis E).repr Y j *
    (chartModelBasis E).repr Z k * (chartModelBasis E).repr W l *
      ∑ l', p.1 l l' * Curvature.Coordinates.MetricJet.jetRiemann (chartModelBasis E) p k i j l'

def coefficientRm04 (b : E → E →L[ℝ] E →L[ℝ] ℝ) (w X Y Z W : E) : ℝ :=
  jetRm04 (Analysis.jet2 (coefficientGram b) w) X Y Z W

theorem coefficientRm04_eq_sum (b : E → E →L[ℝ] E →L[ℝ] ℝ) (w X Y Z W : E) :
    coefficientRm04 b w X Y Z W =
      ∑ i, ∑ j, ∑ k, ∑ l, (chartModelBasis E).repr X i * (chartModelBasis E).repr Y j *
        (chartModelBasis E).repr Z k * (chartModelBasis E).repr W l *
          ∑ l', coefficientGram b w l l' *
            Curvature.Coordinates.MetricJet.jetRiemann (chartModelBasis E) (Analysis.jet2 (coefficientGram b) w) k i j l' :=
  rfl

theorem jetRm04_eq_sectional_order (p : Curvature.Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)) (v u : E) :
    jetRm04 p v u u v =
      ∑ i, ∑ j, ∑ k, ∑ l, (chartModelBasis E).repr v l * (chartModelBasis E).repr u i *
        (chartModelBasis E).repr v j * (chartModelBasis E).repr u k *
          ∑ m, p.1 l m * Curvature.Coordinates.MetricJet.jetRiemann (chartModelBasis E) p i j k m := by
  unfold jetRm04
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

theorem contDiffOn_coefficientGram {n : ℕ∞ω} {b : E → E →L[ℝ] E →L[ℝ] ℝ} {s : Set E}
    (hb : ContDiffOn ℝ n b s) : ContDiffOn ℝ n (coefficientGram b) s :=
  (coefficientGramCLM E).contDiff.comp_contDiffOn hb

theorem contDiffAt_coefficientGram {n : ℕ∞ω} {b : E → E →L[ℝ] E →L[ℝ] ℝ} {w : E}
    (hb : ContDiffAt ℝ n b w) : ContDiffAt ℝ n (coefficientGram b) w :=
  (coefficientGramCLM E).contDiff.comp_contDiffAt w hb

private theorem det_coefficientGram_ne_zero {b : E → E →L[ℝ] E →L[ℝ] ℝ} {w : E}
    (hpos : ∀ v : E, v ≠ 0 → 0 < b w v v) :
    (Matrix.of (coefficientGram b w)).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc0, hcv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of (coefficientGram b w))).2 hdet0
  set v : E := ∑ i, c i • chartModelBasis E i with hv
  have hrow0 : ∀ i, (b w (chartModelBasis E i)) v = 0 := by
    intro i
    have h1 : (b w (chartModelBasis E i)) v =
        ∑ j, Matrix.of (coefficientGram b w) i j * c j := by
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [coefficientGram_apply, Matrix.of_apply]
    have h2 : (∑ j, Matrix.of (coefficientGram b w) i j * c j) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hcv i
    rw [h1, h2]
  have hinner : b w v v = 0 := by
    have hout : (b w) v = ∑ i, c i • ((b w) (chartModelBasis E i)) := by
      rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    calc b w v v = (∑ i, c i • ((b w) (chartModelBasis E i))) v := by rw [hout]
      _ = ∑ i, c i • ((b w (chartModelBasis E i)) v) := by
          rw [_root_.sum_apply]
          exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hrow0 i, smul_zero]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hc0
    have hz : ∑ i, c i • chartModelBasis E i = 0 := hv.symm.trans hv0
    have hall := Fintype.linearIndependent_iff.1 (chartModelBasis E).linearIndependent c hz
    funext i
    exact hall i
  exact absurd hinner (ne_of_gt (hpos v hvne))

theorem contDiffAt_jetRm04 {p₀ : Curvature.Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)}
    (hp₀ : (Matrix.of p₀.1).det ≠ 0) (X Y Z W : E) :
    ContDiffAt ℝ ∞ (fun p : Curvature.Coordinates.MetricJet.MatJet E (Module.finrank ℝ E) => jetRm04 p X Y Z W) p₀ := by
  unfold jetRm04
  refine ContDiffAt.sum (fun i _ => ?_)
  refine ContDiffAt.sum (fun j _ => ?_)
  refine ContDiffAt.sum (fun k _ => ?_)
  refine ContDiffAt.sum (fun l _ => ?_)
  refine contDiffAt_const.mul (ContDiffAt.sum (fun l' _ => ?_))
  exact (Curvature.Coordinates.MetricJet.contDiff_jetVal l l').contDiffAt.mul (Curvature.Coordinates.MetricJet.contDiffAt_jetRiemann _ hp₀ k i j l')

omit [FiniteDimensional ℝ E] in
theorem jet2_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {w : E} (h : f =ᶠ[𝓝 w] g) : Analysis.jet2 f w = Analysis.jet2 g w := by
  have h1 : (fun y => fderiv ℝ f y) =ᶠ[𝓝 w] (fun y => fderiv ℝ g y) :=
    h.eventuallyEq_nhds.mono fun y hy => hy.fderiv_eq
  exact Prod.ext h.eq_of_nhds (Prod.ext h.fderiv_eq h1.fderiv_eq)

end

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mapCPConvergenceOn_comp_clm {U D : Set E} (hU : IsOpen U) (hDU : D ⊆ U) {p : ℕ}
    {f : ℕ → E → F} {f₀ : E → F} (hf : ∀ i, ContDiffOn ℝ p (f i) U)
    (hf₀ : ContDiffOn ℝ p f₀ U) (L : F →L[ℝ] G) (h : MapCPConvergenceOn D p f f₀) :
    MapCPConvergenceOn D p (fun i y => L (f i y)) (fun y => L (f₀ y)) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have hd : ContDiffAt ℝ p (fun y => f k y - f₀ y) x :=
    ((hf k).sub hf₀).contDiffAt (hU.mem_nhds (hDU hx))
  have hb : ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ ≤ ε / (‖L‖ + 1) :=
    hk0 k hk r hr x hx
  have heq : (fun y => L (f k y) - L (f₀ y)) = L ∘ (fun y => f k y - f₀ y) := by
    funext y
    simp only [Function.comp_apply, map_sub]
  have hcomp : iteratedFDeriv ℝ r (fun y => L (f k y) - L (f₀ y)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x) := by
    rw [heq]
    exact L.iteratedFDeriv_comp_left hd (by exact_mod_cast hr)
  have hbound : ‖iteratedFDeriv ℝ r (fun y => L (f k y) - L (f₀ y)) x‖ ≤ ε := by
    rw [hcomp]
    have hL := norm_nonneg L
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ :=
          L.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖L‖ * (ε / (‖L‖ + 1)) := mul_le_mul_of_nonneg_left hb hL
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  exact hbound

theorem tendsto_jet2_of_mapCPConvergenceOn {U D : Set E} (hU : IsOpen U) (hDU : D ⊆ U)
    {f : ℕ → E → F} {f₀ : E → F} (hf : ∀ i, ContDiffOn ℝ 2 (f i) U)
    (hf₀ : ContDiffOn ℝ 2 f₀ U) (hconv : MapCPConvergenceOn D 2 f f₀) {w : E} (hw : w ∈ D) :
    Tendsto (fun i => Analysis.jet2 (f i) w) atTop (𝓝 (Analysis.jet2 f₀ w)) := by
  have hwU : U ∈ 𝓝 w := hU.mem_nhds (hDU hw)
  have hdU (i : ℕ) (y : E) (hy : y ∈ U) : DifferentiableAt ℝ (f i) y :=
    ((hf i).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hdU₀ (y : E) (hy : y ∈ U) : DifferentiableAt ℝ f₀ y :=
    (hf₀.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hdd (i : ℕ) : DifferentiableAt ℝ (fun y => fderiv ℝ (f i) y) w :=
    (((hf i).contDiffAt hwU).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdd₀ : DifferentiableAt ℝ (fun y => fderiv ℝ f₀ y) w :=
    ((hf₀.contDiffAt hwU).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmd (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun i => mapDerivNorm r (f i) f₀ w) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv (ε / 2) (by positivity)
    refine ⟨k0, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mapDerivNorm_nonneg r (f k) f₀ w)]
    exact (hk0 k hk r hr w hw).trans_lt (by linarith)
  have h0 : Tendsto (fun i => f i w) atTop (𝓝 (f₀ w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ((hmd 0 (Nat.zero_le 2)).congr fun i => ?_)
    exact norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y => f i y - f₀ y) (x := w)
  have h1 : Tendsto (fun i => fderiv ℝ (f i) w) atTop (𝓝 (fderiv ℝ f₀ w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ((hmd 1 (by norm_num)).congr fun i => ?_)
    have hn := norm_iteratedFDeriv_one (𝕜 := ℝ) (fun y => f i y - f₀ y) (x := w)
    rw [fderiv_fun_sub (hdU i w (hDU hw)) (hdU₀ w (hDU hw))] at hn
    exact hn
  have h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) w) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f₀) w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ((hmd 2 le_rfl).congr fun i => ?_)
    have hev : (fderiv ℝ (fun y => f i y - f₀ y)) =ᶠ[𝓝 w]
        (fun y => fderiv ℝ (f i) y - fderiv ℝ f₀ y) := by
      filter_upwards [hwU] with y hy
      exact fderiv_fun_sub (hdU i y hy) (hdU₀ y hy)
    have hsec : fderiv ℝ (fderiv ℝ (fun y => f i y - f₀ y)) w =
        fderiv ℝ (fderiv ℝ (f i)) w - fderiv ℝ (fderiv ℝ f₀) w :=
      hev.fderiv_eq.trans (fderiv_fun_sub (hdd i) hdd₀)
    have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := fun y => f i y - f₀ y)
      (x := w)
    rw [norm_iteratedFDeriv_one, hsec] at hn
    exact hn.symm
  exact h0.prodMk_nhds (h1.prodMk_nhds h2)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem tendsto_jet2_coefficientGram_of_mapCPConvergenceOn {U D : Set E} (hU : IsOpen U)
    (hDU : D ⊆ U) {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ i, ContDiffOn ℝ 2 (B i) U) (hb : ContDiffOn ℝ 2 b U)
    (hconv : MapCPConvergenceOn D 2 B b) {w : E} (hw : w ∈ D) :
    Tendsto (fun i => Analysis.jet2 (coefficientGram (B i)) w) atTop
      (𝓝 (Analysis.jet2 (coefficientGram b) w)) :=
  tendsto_jet2_of_mapCPConvergenceOn hU hDU (fun i => contDiffOn_coefficientGram (hB i))
    (contDiffOn_coefficientGram hb)
    (mapCPConvergenceOn_comp_clm hU hDU hB hb (coefficientGramCLM E) hconv) hw

theorem tendsto_coefficientRm04_of_mapCPConvergenceOn {U D : Set E} (hU : IsOpen U)
    (hDU : D ⊆ U) {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ i, ContDiffOn ℝ 2 (B i) U) (hb : ContDiffOn ℝ 2 b U)
    (hconv : MapCPConvergenceOn D 2 B b) {w : E} (hw : w ∈ D)
    (hpos : ∀ v : E, v ≠ 0 → 0 < b w v v) (X Y Z W : E) :
    Tendsto (fun i => coefficientRm04 (B i) w X Y Z W) atTop
      (𝓝 (coefficientRm04 b w X Y Z W)) := by
  have hdet : (Matrix.of (Analysis.jet2 (coefficientGram b) w).1).det ≠ 0 :=
    det_coefficientGram_ne_zero hpos
  exact ((contDiffAt_jetRm04 hdet X Y Z W).continuousAt.tendsto).comp
    (tendsto_jet2_coefficientGram_of_mapCPConvergenceOn hU hDU hB hb hconv hw)

end

end DifferentialGeometry.Geometry.Metric.Convergence.Curvature


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature

open Set Filter
open DifferentialGeometry.Geometry.Comparison
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sectionalBoundedBelow_of_tendsto [CompactSpace M]
    (h : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (K : ℕ → ℝ) (K0 : ℝ) (hK : Tendsto K atTop (𝓝 K0))
    (hconv : MetricCPConvergenceOn (I := I) Set.univ 2 gSeq h h)
    (hsec : ∀ n, SectionalBoundedBelow (gSeq n) (K n)) :
    SectionalBoundedBelow h K0 := by
  intro x v w
  have hinner (a b : TangentSpace I x) :
      Tendsto (fun n => (gSeq n).inner x a b) atTop (𝓝 (h.inner x a b)) :=
    hconv.tendsto_inner isCompact_univ (mem_univ x) a b
  have hgram : Tendsto
      (fun n => K n * ((gSeq n).inner x v v * (gSeq n).inner x w w - (gSeq n).inner x v w ^ 2))
      atTop (𝓝 (K0 * (h.inner x v v * h.inner x w w - h.inner x v w ^ 2))) :=
    hK.mul (((hinner v v).mul (hinner w w)).sub ((hinner v w).pow 2))
  have hrm := hconv.tendsto_metricRm04StandardAt isCompact_univ (mem_univ x) v w w v
  exact le_of_tendsto_of_tendsto' hgram hrm (fun n => hsec n x v w)

theorem sectional_nonneg_of_error_tending_zero [CompactSpace M]
    (h : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (ε : ℕ → ℝ) (hεlim : Tendsto ε atTop (𝓝 0))
    (hconv : MetricCPConvergenceOn (I := I) Set.univ 2 gSeq h h)
    (hsec : ∀ n, SectionalBoundedBelow (gSeq n) (-ε n)) :
    SectionalBoundedBelow h 0 := by
  have hK : Tendsto (fun n => -ε n) atTop (𝓝 0) := by
    simpa using hεlim.neg
  exact sectionalBoundedBelow_of_tendsto h gSeq (fun n => -ε n) 0 hK hconv hsec

theorem sectional_nonneg_of_metricCInfConvergenceOnCompacts [CompactSpace M]
    (h : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (ε : ℕ → ℝ) (hεlim : Tendsto ε atTop (𝓝 0))
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq h h)
    (hsec : ∀ n, SectionalBoundedBelow (gSeq n) (-ε n)) :
    SectionalBoundedBelow h 0 :=
  sectional_nonneg_of_error_tending_zero h gSeq ε hεlim (hconv Set.univ isCompact_univ 2) hsec

end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

end

namespace DifferentialGeometry.Geometry.Metric

open Set Filter
open DifferentialGeometry.Analysis
open scoped _root_.DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem tendsto_jet2_comp_clm
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : F →L[ℝ] G} {f : ℕ → E → F} {f₀ : E → F} {w : E}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) w) (hf₀ : ContDiffAt ℝ 2 f₀ w)
    (h : Tendsto (fun i => jet2 (f i) w) atTop (nhds (jet2 f₀ w))) :
    Tendsto (fun i => jet2 (fun y => L (f i y)) w) atTop
      (nhds (jet2 (fun y => L (f₀ y)) w)) := by
  have hderiv (g : E → F) (x : E) (hg : ContDiffAt ℝ 2 g x) :
      fderiv ℝ (fun y => L (g y)) x = L ∘SL (fderiv ℝ g x) := by
    exact (L.hasFDerivAt.comp x
      (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  let M : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E F G) L
  let K : (E →L[ℝ] (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] G)) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] F) (E →L[ℝ] G) M
  have hsecond (g : E → F) (hg : ContDiffAt ℝ 2 g w) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => L (g z)) y) w =
        M.comp (fderiv ℝ (fun y : E => fderiv ℝ g y) w) := by
    have hg2 : DifferentiableAt ℝ (fun y => fderiv ℝ g y) w :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have heq : (fun y => fderiv ℝ (fun z => L (g z)) y) =ᶠ[nhds w]
        (fun y => L ∘SL (fderiv ℝ g y)) := by
      filter_upwards [hg.eventually (by simp)] with y hy
      exact hderiv g y hy
    rw [heq.fderiv_eq]
    change fderiv ℝ ((fun A : E →L[ℝ] F => L ∘SL A) ∘
      (fun y => fderiv ℝ g y)) w = M.comp (fderiv ℝ (fun y : E => fderiv ℝ g y) w)
    have hcomp : HasFDerivAt ((fun A : E →L[ℝ] F => L ∘SL A) ∘
        (fun y => fderiv ℝ g y))
        (M.comp (fderiv ℝ (fun y : E => fderiv ℝ g y) w)) w :=
      M.hasFDerivAt.comp w hg2.hasFDerivAt
    rw [hcomp.fderiv]
  have hpair : Tendsto (fun i => (f i w, fderiv ℝ (f i) w,
      fderiv ℝ (fun y : E => fderiv ℝ (f i) y) w)) atTop
      (nhds (f₀ w, fderiv ℝ f₀ w,
        fderiv ℝ (fun y : E => fderiv ℝ f₀ y) w)) := by
    simpa only [jet2] using h
  rw [nhds_prod_eq, nhds_prod_eq] at hpair
  have h0 : Tendsto (fun i => L (f i w)) atTop (nhds (L (f₀ w))) := by
    simpa only [Function.comp_def, Function.comp_apply] using
      (L.continuous.tendsto (f₀ w)).comp hpair.fst
  have h1 : Tendsto (fun i => L ∘SL (fderiv ℝ (f i) w)) atTop
      (nhds (L ∘SL (fderiv ℝ f₀ w))) := by
    simpa only [ContinuousLinearMap.compL_apply, Function.comp_def,
      Function.comp_apply] using
      (((ContinuousLinearMap.compL ℝ E F G) L).continuous.tendsto
        (fderiv ℝ f₀ w)).comp hpair.snd.fst
  have h2 : Tendsto (fun i =>
      M.comp (fderiv ℝ (fun y : E => fderiv ℝ (f i) y) w)) atTop
      (nhds (M.comp (fderiv ℝ (fun y : E => fderiv ℝ f₀ y) w))) :=
    (K.continuous.tendsto (fderiv ℝ (fun y : E => fderiv ℝ f₀ y) w)).comp hpair.snd.snd
  have htriple : Tendsto (fun i =>
      (L (f i w), L ∘SL (fderiv ℝ (f i) w),
        M.comp (fderiv ℝ (fun y : E => fderiv ℝ (f i) y) w))) atTop
      (nhds (L (f₀ w), L ∘SL (fderiv ℝ f₀ w),
        M.comp (fderiv ℝ (fun y : E => fderiv ℝ f₀ y) w))) :=
    h0.prodMk_nhds (h1.prodMk_nhds h2)
  have hleft : (fun i => jet2 (fun y => L (f i y)) w) =
      fun i => (L (f i w), L ∘SL (fderiv ℝ (f i) w),
        M.comp (fderiv ℝ (fun y : E => fderiv ℝ (f i) y) w)) := by
    funext i
    simp only [jet2, hderiv (f i) w (hf i), hsecond (f i) (hf i)]
  have hright : jet2 (fun y => L (f₀ y)) w =
      (L (f₀ w), L ∘SL (fderiv ℝ f₀ w),
        M.comp (fderiv ℝ (fun y : E => fderiv ℝ f₀ y) w)) := by
    simp only [jet2, hderiv f₀ w hf₀, hsecond f₀ hf₀]
  rw [hleft, hright]
  exact htriple

theorem nonneg_coefficientRm04_of_tendsto_jet2
    {U D : Set E} {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U)
    (hB : ∀ i, ContDiffOn ℝ 2 (B i) U) (hb : ContDiffOn ℝ 2 b U)
    (hconv : ∀ w ∈ D, Tendsto (fun i => jet2 (B i) w) atTop
      (nhds (jet2 b w)))
    (hpos : ∀ w ∈ D, ∀ v ≠ 0, 0 < b w v v)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0))
    (hlow : ∀ᶠ i in atTop, ∀ w ∈ D, ∀ v u,
      -ε i * (B i w v v * B i w u u - (B i w v u) ^ 2) ≤
        Convergence.Curvature.coefficientRm04 (B i) w v u u v) :
    ∀ w ∈ D, ∀ v u, 0 ≤ Convergence.Curvature.coefficientRm04 b w v u u v := by
  intro w hw v u
  have hwU : U ∈ nhds w := hU.mem_nhds (hDU hw)
  have hpair : Tendsto (fun i => (B i w, fderiv ℝ (B i) w,
      fderiv ℝ (fun y => fderiv ℝ (B i) y) w)) atTop
      (nhds (b w, fderiv ℝ b w, fderiv ℝ (fun y => fderiv ℝ b y) w)) := by
    simpa only [jet2] using hconv w hw
  rw [nhds_prod_eq, nhds_prod_eq] at hpair
  have hBlim : Tendsto (fun i => B i w) atTop (nhds (b w)) := by
    simpa only using hpair.fst
  have hjet : Tendsto (fun i => jet2 (Convergence.Curvature.coefficientGram (B i)) w) atTop
      (nhds (jet2 (Convergence.Curvature.coefficientGram b) w)) :=
    tendsto_jet2_comp_clm
      (L := Convergence.Curvature.coefficientGramCLM E)
      (fun i => (hB i).contDiffAt hwU) (hb.contDiffAt hwU) (hconv w hw)
  have hdet : (Matrix.of (jet2 (Convergence.Curvature.coefficientGram b) w).1).det ≠ 0 :=
    Convergence.Curvature.det_coefficientGram_ne_zero (b := b) (w := w) (hpos w hw)
  have hR : Tendsto (fun i => Convergence.Curvature.coefficientRm04 (B i) w v u u v) atTop
      (nhds (Convergence.Curvature.coefficientRm04 b w v u u v)) :=
    ((Convergence.Curvature.contDiffAt_jetRm04 hdet v u u v).continuousAt.tendsto).comp hjet
  have hev (x y : E) : Continuous (fun C : E →L[ℝ] E →L[ℝ] ℝ => C x y) := by
    fun_prop
  have hvv : Tendsto (fun i => B i w v v) atTop (nhds (b w v v)) :=
    ((hev v v).tendsto (b w)).comp hBlim
  have huu : Tendsto (fun i => B i w u u) atTop (nhds (b w u u)) :=
    ((hev u u).tendsto (b w)).comp hBlim
  have hvu : Tendsto (fun i => B i w v u) atTop (nhds (b w v u)) :=
    ((hev v u).tendsto (b w)).comp hBlim
  have hden : Tendsto (fun i => B i w v v * B i w u u - (B i w v u) ^ 2) atTop
      (nhds (b w v v * b w u u - (b w v u) ^ 2)) :=
    (hvv.mul huu).sub (hvu.pow 2)
  have hlhs : Tendsto
      (fun i => -ε i * (B i w v v * B i w u u - (B i w v u) ^ 2)) atTop (nhds 0) := by
    have h := hε.neg.mul hden
    rw [neg_zero, zero_mul] at h
    exact h
  exact le_of_tendsto_of_tendsto hlhs hR (hlow.mono fun i hi => hi w hw v u)

end DifferentialGeometry.Geometry.Metric
