import Mathlib

/-!
# G4：透镜下界

若 `‖q - p‖ = l`，则两圆盘 `B(p, l/2+t) ∩ B(q, l/2+t)` 的面积 `≥ t √(2 l t)`。
做法：透镜内含一个（旋转后的）矩形，宽 `t`，高 `2√(lt/2)`。
-/

open MeasureTheory Set Metric Complex

namespace FlakeDust

/-- ℂ 中坐标矩形的面积。 -/
theorem volume_rect (a b c d : ℝ) :
    volume {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have e : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} =
      measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e, volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

theorem measurableSet_rect (a b c d : ℝ) :
    MeasurableSet {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} := by
  have e : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} =
      measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e]; exact measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)

/-- 若 `|ζ.re| < t/2`，`|ζ.im| < √(lt/2)`，则 `‖ζ + l/2‖ < l/2 + t`。 -/
theorem norm_add_half_lt {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (ζ : ℂ)
    (hre : ζ.re ∈ Ioo (-(t / 2)) (t / 2)) (him : ζ.im ∈ Ioo (-Real.sqrt (l * t / 2)) (Real.sqrt (l * t / 2)))
    (c : ℝ) (hc : |c| = l / 2) :
    ‖ζ + (c : ℂ)‖ < l / 2 + t := by
  have hs : Real.sqrt (l * t / 2) ^ 2 = l * t / 2 := Real.sq_sqrt (by positivity)
  have h1 : (ζ.re + c) ^ 2 < (l / 2 + t / 2) ^ 2 := by
    have : |ζ.re + c| < l / 2 + t / 2 := by
      calc |ζ.re + c| ≤ |ζ.re| + |c| := abs_add_le _ _
        _ < t / 2 + l / 2 := by rw [hc]; linarith [abs_lt.mpr ⟨hre.1, hre.2⟩]
        _ = l / 2 + t / 2 := by ring
    have := sq_lt_sq' (by linarith [abs_lt.mp this]) (abs_lt.mp this).2
    simpa using this
  have h2 : ζ.im ^ 2 < l * t / 2 := by
    rw [← hs]; exact sq_lt_sq' him.1 him.2
  have hsq : ‖ζ + (c : ℂ)‖ ^ 2 < (l / 2 + t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **G4（透镜下界）.** -/
theorem lens_lower (p q : ℂ) {l t : ℝ} (hl : 0 < l) (hpq : ‖q - p‖ = l) (ht : 0 < t) :
    ENNReal.ofReal (t * Real.sqrt (2 * l * t)) ≤
      volume (ball p (l / 2 + t) ∩ ball q (l / 2 + t)) := by
  set u : ℂ := (q - p) / l with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_div, hpq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl, div_self hl.ne']
  have huc : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  set a : Circle := ⟨(starRingEnd ℂ) u, by simp [Submonoid.unitSphere, hu]⟩
  set m : ℂ := (p + q) / 2
  set w : ℂ → ℂ := fun z => (rotation a) (z - m) with hw_def
  have hw : MeasurePreserving w volume volume :=
    (rotation a).measurePreserving.comp (measurePreserving_sub_right volume m)
  set s := Real.sqrt (l * t / 2) with hs_def
  set R := {z : ℂ | z.re ∈ Ioo (-(t / 2)) (t / 2) ∧ z.im ∈ Ioo (-s) s}
  have hsub : w ⁻¹' R ⊆ ball p (l / 2 + t) ∩ ball q (l / 2 + t) := by
    intro z hz
    simp only [mem_preimage, hw_def, rotation_apply] at hz
    set ζ := (starRingEnd ℂ) u * (z - m) with hζ
    have hzm : z - m = u * ζ := by
      rw [hζ, ← mul_assoc, huc, one_mul]
    have hmp : m - p = u * ((l / 2 : ℝ) : ℂ) := by
      rw [hu_def]; field_simp; push_cast; ring
    constructor
    · rw [mem_ball, dist_eq_norm]
      have : z - p = u * (ζ + ((l / 2 : ℝ) : ℂ)) := by
        rw [show z - p = (z - m) + (m - p) by ring, hzm, hmp]; ring
      rw [this, norm_mul, hu, one_mul]
      exact norm_add_half_lt hl ht ζ hz.1 hz.2 (l / 2) (abs_of_pos (by positivity))
    · rw [mem_ball, dist_eq_norm]
      have : z - q = u * (ζ + ((-(l / 2) : ℝ) : ℂ)) := by
        have hmq : m - q = -(m - p) := by simp only [m]; ring
        rw [show z - q = (z - m) + (m - q) by ring, hzm, hmq, hmp]; push_cast; ring
      rw [this, norm_mul, hu, one_mul]
      exact norm_add_half_lt hl ht ζ hz.1 hz.2 (-(l / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
  have harea : volume R = ENNReal.ofReal (t * Real.sqrt (2 * l * t)) := by
    rw [volume_rect, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have : Real.sqrt (2 * l * t) = 2 * s := by
      rw [hs_def, show 2 * l * t = 2 ^ 2 * (l * t / 2) by ring, Real.sqrt_mul' _ (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [this]; ring
  calc ENNReal.ofReal (t * Real.sqrt (2 * l * t)) = volume R := harea.symm
    _ = volume (w ⁻¹' R) := (hw.measure_preimage (measurableSet_rect _ _ _ _).nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub

end FlakeDust
