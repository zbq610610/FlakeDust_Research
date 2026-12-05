import Mathlib
import FlakeDust.Core

/-!
# G2：对数周期性

迭代函数系统由位似变换 `Sᵢ = homothety (V i) r` 组成（正 n 边形尘埃正是如此：
`Sᵢ x = r x + (1 - r) Vᵢ`）。若各块 `Sᵢ '' F` 两两距离 `≥ l`，则对 `2rε ≤ l`：
`λ(F_{rε}) = N r² λ(F_ε)`。
-/

open MeasureTheory Metric Set Filter Topology

namespace FlakeDust

abbrev E2 := ℂ

/-- 位似变换把 ε-平行集映成 rε-平行集。 -/
theorem image_homothety_thickening (c : E2) {r : ℝ} (hr : 0 < r) (T : Set E2) (ε : ℝ) :
    AffineMap.homothety c r '' thickening ε T =
      thickening (r * ε) (AffineMap.homothety c r '' T) := by
  rw [thickening_eq_biUnion_ball, thickening_eq_biUnion_ball, image_iUnion₂, biUnion_image]
  refine iUnion₂_congr fun x _ => ?_
  rw [Metric.image_homothety_ball _ _ _ hr.ne', Real.norm_eq_abs, abs_of_pos hr]

/-- 位似变换把面积乘以 r²。 -/
theorem volume_image_homothety (c : E2) {r : ℝ} (hr : 0 < r) (S : Set E2) :
    volume (AffineMap.homothety c r '' S) = ENNReal.ofReal (r ^ 2) * volume S := by
  rw [Measure.addHaar_image_homothety, Complex.finrank_real_complex, abs_of_pos (by positivity)]

/-- **G2（测度形式）.** -/
theorem volume_thickening_scale {ι : Type*} [Fintype ι] (V : ι → E2) {r l : ℝ} (hr0 : 0 < r)
    (F : Set E2) (hF : F = ⋃ i, AffineMap.homothety (V i) r '' F)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ AffineMap.homothety (V i) r '' F,
      ∀ y ∈ AffineMap.homothety (V j) r '' F, l ≤ dist x y)
    {ε : ℝ} (hεl : 2 * (r * ε) ≤ l) :
    volume (thickening (r * ε) F) =
      (Fintype.card ι : ENNReal) * (ENNReal.ofReal (r ^ 2) * volume (thickening ε F)) := by
  have hU : thickening (r * ε) F = ⋃ i, AffineMap.homothety (V i) r '' thickening ε F := by
    conv_lhs => rw [hF]
    rw [thickening_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_homothety_thickening _ hr0]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i => AffineMap.homothety (V i) r '' thickening ε F) := by
    intro i j hij
    simp only [Function.onFun]
    rw [image_homothety_thickening _ hr0, image_homothety_thickening _ hr0]
    rw [Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hzi
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hzj
    have := hsep i j hij x hx y hy
    have := dist_triangle_left x y z
    linarith
  have hmeas : ∀ i, MeasurableSet (AffineMap.homothety (V i) r '' thickening ε F) := by
    intro i
    rw [image_homothety_thickening _ hr0]
    exact isOpen_thickening.measurableSet
  rw [hU, measure_iUnion hdisj hmeas, tsum_fintype]
  simp only [volume_image_homothety _ hr0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- 平行集面积（实数值）。 -/
noncomputable def pvol (F : Set E2) (ε : ℝ) : ℝ := (volume (thickening ε F)).toReal

theorem volume_thickening_ne_top {F : Set E2} (hb : Bornology.IsBounded F) (ε : ℝ) :
    volume (thickening ε F) ≠ ⊤ :=
  (hb.thickening).measure_lt_top.ne

/-- **G2（实数形式）.** `pvol F (rε) = N r² pvol F ε`。 -/
theorem pvol_scale {ι : Type*} [Fintype ι] (V : ι → E2) {r l : ℝ} (hr0 : 0 < r)
    (F : Set E2) (hF : F = ⋃ i, AffineMap.homothety (V i) r '' F)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ AffineMap.homothety (V i) r '' F,
      ∀ y ∈ AffineMap.homothety (V j) r '' F, l ≤ dist x y)
    {ε : ℝ} (hεl : 2 * (r * ε) ≤ l) :
    pvol F (r * ε) = Fintype.card ι * r ^ 2 * pvol F ε := by
  unfold pvol
  rw [volume_thickening_scale V hr0 F hF hsep hεl, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [mul_assoc]

/-- **G2（核心定理所需形式）.** 若 `N r^D = 1`，`s = 2 - D`，则
`pvol F (rε) / (rε)^s = pvol F ε / ε^s`（`0 < ε ≤ l/(2r)`）。 -/
theorem pvol_periodic {ι : Type*} [Fintype ι] (V : ι → E2) {r l D : ℝ} (hr0 : 0 < r)
    (F : Set E2) (hF : F = ⋃ i, AffineMap.homothety (V i) r '' F)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ AffineMap.homothety (V i) r '' F,
      ∀ y ∈ AffineMap.homothety (V j) r '' F, l ≤ dist x y)
    (hD : (Fintype.card ι : ℝ) * r ^ D = 1) :
    ∀ ε, 0 < ε → ε ≤ l / (2 * r) →
      pvol F (r * ε) / (r * ε) ^ (2 - D) = pvol F ε / ε ^ (2 - D) := by
  intro ε hε hle
  have hεl : 2 * (r * ε) ≤ l := by
    rw [le_div_iff₀ (by positivity)] at hle; linarith
  rw [pvol_scale V hr0 F hF hsep hεl, Real.mul_rpow hr0.le hε.le]
  have hr2 : r ^ (2:ℕ) = r ^ (2 - D) * r ^ D := by
    rw [← Real.rpow_add hr0, sub_add_cancel]; norm_cast
  have hpos1 : 0 < r ^ (2 - D) := Real.rpow_pos_of_pos hr0 _
  have hpos2 : 0 < ε ^ (2 - D) := Real.rpow_pos_of_pos hε _
  rw [hr2]
  field_simp
  rw [hD, one_mul]

end FlakeDust
