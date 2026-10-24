import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.Clopen
import DifferentialGeometry.Topology.Diffeomorph.QuadraticCapProjection
import DifferentialGeometry.Topology.Embedding.Diffeomorph
import DifferentialGeometry.Topology.Embedding.GraphChartNeighborhood
import DifferentialGeometry.Topology.LevelSet.QuadraticGraph
import DifferentialGeometry.Topology.Embedding.ParaboloidCap
import DifferentialGeometry.Topology.Embedding.ParaboloidComponent

open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.ODE (quadraticLevelScaling)

namespace DifferentialGeometry.Topology.SphereSeparation

theorem eq_height_cap_vertex_of_image_connectedComponentIn_superlevel
    {E M : Type*} [NormedAddCommGroup E] [TopologicalSpace M]
    (e : M → E × ℝ) (A D : E × ℝ → E × ℝ) (hA : ∀ z, (A z).2 = z.2)
    {p : M} {c r : ℝ} (hc : (e p).2 = c)
    (hcap : e '' connectedComponentIn {x | c - r ^ 2 / 2 ≤ (e x).2} p =
      (fun y => A (y, c + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (hhi : ∃ ρ > r, ∀ t, c - r ^ 2 / 2 ≤ t →
      ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t)) :
    e p = D (0, c) := by
  have hp : p ∈ connectedComponentIn {x | c - r ^ 2 / 2 ≤ (e x).2} p :=
    mem_connectedComponentIn
      (by change c - r ^ 2 / 2 ≤ (e p).2; rw [hc]; nlinarith [sq_nonneg r])
  have hmem := hcap.subset (mem_image_of_mem e hp)
  have hvertex : e p = A (0, c) :=
    Function.eq_vertex_of_mem_image_quadratic_graph A hA (by norm_num : (-1 : ℝ) ≠ 0) hmem hc
  obtain ⟨y, hy, _⟩ := hmem
  obtain ⟨ρ, hrρ, hDA⟩ := hhi
  have hρ : 0 < ρ := ((norm_nonneg y).trans (mem_closedBall_zero_iff.mp hy)).trans_lt hrρ
  exact hvertex.trans (hDA c (by nlinarith [sq_nonneg r]) 0 (mem_ball_self hρ)).symm

theorem image_connectedComponentIn_superlevel_eq_height_cap
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ z, (D z).2 = z.2)
    {a c d : ℝ} (had : a < d) (hdc : d ≤ c)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2})
    {p : M} (hp : e p = D (0, c)) :
    e '' connectedComponentIn {x | d ≤ (e x).2} p =
      D '' {z | d ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} :=
  image_connectedComponentIn_superlevel_eq_quadratic_cap he hdim D hD had hdc hcap hp

open DifferentialGeometry.Analysis.ODE in
theorem image_connectedComponentIn_superlevel_inter_level_eq_image_sphere
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ z, (D z).2 = z.2)
    {a b c d r : ℝ} (hr : 0 < r) (hb : b = c - r ^ 2 / 2)
    (had : a < d) (hdb : d ≤ b)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2})
    {p : M} (hp : e p = D (0, c)) (G : E → E)
    (hlo : ∀ y, D (quadraticLevelScaling b c y d, d) = (G y, d)) :
    (fun x => (e x).1) ''
      (connectedComponentIn {x | d ≤ (e x).2} p ∩ {x | (e x).2 = d}) =
        G '' sphere 0 r := by
  have hbc : b < c := by rw [hb]; nlinarith [sq_pos_of_pos hr]
  have hdc : d < c := hdb.trans_lt hbc
  have hratio : 0 < (d - c) / (b - c) :=
    div_pos_of_neg_of_neg (sub_neg.mpr hdc) (sub_neg.mpr hbc)
  have hscaleSphere :
      (fun y : E => quadraticLevelScaling b c y d) '' sphere 0 r =
        sphere 0 (Real.sqrt (2 * (c - d))) := by
    rw [quadraticLevelScaling_image_sphere b c hratio r]
    congr 1
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hratio.le, Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d)),
      div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hbc.ne), hb]
    ring
  have hcomponent := image_connectedComponentIn_superlevel_eq_height_cap
    he hdim D hD had hdc.le hcap hp
  apply Subset.antisymm
  · rintro z ⟨x, ⟨hx, hxd⟩, rfl⟩
    obtain ⟨w, ⟨_, hwq⟩, hw⟩ := hcomponent.subset (mem_image_of_mem e hx)
    have hwd : w.2 = d := (hD w).symm.trans ((congrArg Prod.snd hw).trans hxd)
    have hwSphere : w.1 ∈ sphere 0 (Real.sqrt (2 * (c - d))) := by
      rw [mem_sphere_zero_iff_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d))]
      rw [hwd] at hwq
      linarith
    obtain ⟨y, hy, hyscale⟩ := hscaleSphere.symm.subset hwSphere
    refine ⟨y, hy, ?_⟩
    have hweq : w = (quadraticLevelScaling b c y d, d) := Prod.ext hyscale.symm hwd
    rw [hweq, hlo] at hw
    exact congrArg Prod.fst hw
  · rintro z ⟨y, hy, rfl⟩
    have hwSphere := hscaleSphere.subset (mem_image_of_mem _ hy)
    have hwNorm : ‖quadraticLevelScaling b c y d‖ ^ 2 = 2 * (c - d) := by
      rw [mem_sphere_zero_iff_norm.mp hwSphere, Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d))]
    have hq : (quadraticLevelScaling b c y d, d) ∈
        {z : E × ℝ | d ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} :=
      ⟨le_rfl, by dsimp only; linarith⟩
    obtain ⟨x, hx, hfx⟩ := hcomponent.symm.subset (mem_image_of_mem D hq)
    have heq : e x = (G y, d) := hfx.trans (hlo y)
    exact ⟨x, ⟨hx, congrArg Prod.snd heq⟩, congrArg Prod.fst heq⟩

theorem exists_isOpen_inter_range_eq_paraboloid_of_cylinder
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {a d b m r : ℝ} (hdb : d ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {A : Set E} (hA : IsClosed A)
    (hwall : (G '' sphere 0 r \ A) ×ˢ Ioo a d ⊆ range e) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ Q '' ((G '' sphere 0 r \ A) ×ˢ Ioo a d) ⊆ W ∧
      W ∩ range (Q ∘ e) = W ∩ {z : E × ℝ | z.2 = m - ‖z.1‖ ^ 2 / 2} :=
  Manifold.IsSmoothEmbedding.exists_isOpen_inter_range_eq_paraboloid he hdim Q G ψ hdb hbm hr
    hrsq hψ hψb hQfull hA hwall

end DifferentialGeometry.Topology.SphereSeparation
