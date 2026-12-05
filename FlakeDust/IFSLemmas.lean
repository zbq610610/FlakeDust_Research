import Mathlib
import FlakeDust.Main

/-!
# G6-a：位似 IFS 的通用引理

`Sₖ = homothety (V k) r`，`F` 非空紧且 `F = ⋃ Sₖ F`。`φ_u(z) = Re(z · ū)`。
* (I1) 每个顶点 `V k ∈ F`；
* (I2) `F` 上 `φ_u` 的下确界等于各顶点处 `φ_u` 的最小值；
* (I3) 达到最小值的点集，其"坐标像"满足自相似包含关系，从而（`#argmin · r < 1` 时）长度为 0。
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped Pointwise

namespace FlakeDust

/-- 实线性泛函 `φ_u(z) = Re(z ū)`。 -/
def phi (u z : ℂ) : ℝ := (z * (starRingEnd ℂ) u).re

theorem homothety_apply_complex (c z : ℂ) (r : ℝ) :
    AffineMap.homothety c r z = (r : ℂ) * (z - c) + c := by
  simp [AffineMap.homothety_apply, Complex.real_smul]

theorem phi_homothety (u c z : ℂ) (r : ℝ) :
    phi u (AffineMap.homothety c r z) = r * phi u z + (1 - r) * phi u c := by
  rw [homothety_apply_complex]
  simp only [phi, mul_re, add_re, sub_re, ofReal_re, ofReal_im, sub_im, mul_im, add_im]
  ring


variable {ι : Type*} [Fintype ι] (V : ι → ℂ) (r : ℝ) (F : Set ℂ)

theorem piece_subset (hF : F = ⋃ i, piece V r F i) (k : ι) : piece V r F k ⊆ F := by
  intro z hz; rw [hF]; exact mem_iUnion.mpr ⟨k, hz⟩

/-- (I1) 顶点在 F 中。 -/
theorem vert_mem (hr0 : 0 < r) (hr1 : r < 1) (hFc : IsCompact F) (hFne : F.Nonempty)
    (hF : F = ⋃ i, piece V r F i) (k : ι) : V k ∈ F := by
  obtain ⟨x, hx⟩ := hFne
  have hsub := piece_subset V r F hF k
  -- 迭代
  have hit : ∀ m : ℕ, (r : ℂ) ^ m * (x - V k) + V k ∈ F := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have : AffineMap.homothety (V k) r ((r : ℂ) ^ m * (x - V k) + V k) =
          (r : ℂ) ^ (m + 1) * (x - V k) + V k := by
        rw [homothety_apply_complex]; ring
      rw [← this]
      exact hsub ⟨_, ih, rfl⟩
  have hlim : Tendsto (fun m : ℕ => (r : ℂ) ^ m * (x - V k) + V k) atTop (𝓝 (0 * (x - V k) + V k)) := by
    have : Tendsto (fun m : ℕ => (r : ℂ) ^ m) atTop (𝓝 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    exact (this.mul_const _).add_const _
  simpa using hFc.isClosed.mem_of_tendsto hlim (Eventually.of_forall hit)

/-- 顶点处的最小值。 -/
noncomputable def vmin [Nonempty ι] (u : ℂ) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k => phi u (V k)

/-- (I2) `F` 上 `φ_u ≥ min_k φ_u(V k)`。 -/
theorem phi_ge_vmin [Nonempty ι] (hr0 : 0 < r) (hr1 : r < 1) (hFc : IsCompact F) (hFne : F.Nonempty)
    (hF : F = ⋃ i, piece V r F i) (u : ℂ) : ∀ w ∈ F, vmin V u ≤ phi u w := by
  have hcont : Continuous (phi u) := by unfold phi; fun_prop
  obtain ⟨w0, hw0, hmin⟩ := hFc.exists_isMinOn hFne hcont.continuousOn
  suffices h : vmin V u ≤ phi u w0 from fun w hw => h.trans (hmin hw)
  have hw0' := hw0
  rw [hF] at hw0'
  obtain ⟨k, hk⟩ := mem_iUnion.mp hw0'
  obtain ⟨w', hw', rfl⟩ := hk
  have e := phi_homothety u (V k) w' r
  have h1 : phi u (AffineMap.homothety (V k) r w') ≤ phi u w' := hmin hw'
  have h2 : vmin V u ≤ phi u (V k) := Finset.inf'_le _ (Finset.mem_univ k)
  nlinarith


/-- 实直线上 `y ↦ r y + c` 的像的长度。 -/
theorem volume_image_affine_real {r : ℝ} (hr : 0 < r) (c : ℝ) (Y : Set ℝ) :
    volume ((fun y => r * y + c) '' Y) = ENNReal.ofReal r * volume Y := by
  have e : (fun y => r * y + c) '' Y = (fun y => y + c) '' (r • Y) := by
    rw [← image_smul, image_image]; rfl
  rw [e, image_add_right, measure_preimage_add_right, Measure.addHaar_smul, Module.finrank_self,
    pow_one, abs_of_pos hr]

/-- (I3) 接触集（在任意坐标 `w ↦ Im(a w)` 下）长度为 0。 -/
theorem contact_null [Nonempty ι] [DecidableEq ι] (hr0 : 0 < r) (hr1 : r < 1) (hFc : IsCompact F)
    (hFne : F.Nonempty) (hF : F = ⋃ i, piece V r F i) (u a : ℂ)
    (hcard : ((Finset.univ.filter fun k => phi u (V k) = vmin V u).card : ℝ) * r < 1) :
    volume ((fun w => (a * w).im) '' {w | w ∈ F ∧ phi u w = vmin V u}) = 0 := by
  set μ := vmin V u
  set E := {w | w ∈ F ∧ phi u w = μ}
  set Y := (fun w => (a * w).im) '' E with hYdef
  set T := Finset.univ.filter fun k => phi u (V k) = μ
  have hge := phi_ge_vmin V r F hr0 hr1 hFc hFne hF u
  -- 自相似包含
  have hsub : Y ⊆ ⋃ k ∈ T, (fun y => r * y + (1 - r) * (a * V k).im) '' Y := by
    rintro _ ⟨w, ⟨hwF, hwμ⟩, rfl⟩
    have hw := hwF
    rw [hF] at hw
    obtain ⟨k, w', hw', rfl⟩ := mem_iUnion.mp hw
    have e := phi_homothety u (V k) w' r
    have h1 := hge w' hw'
    have h2 : μ ≤ phi u (V k) := Finset.inf'_le _ (Finset.mem_univ k)
    have hk1 : phi u w' = μ := by nlinarith
    have hk2 : phi u (V k) = μ := by nlinarith
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk2⟩,
      (a * w').im, ⟨w', ⟨hw', hk1⟩, rfl⟩, ?_⟩
    simp [homothety_apply_complex, mul_im, mul_re]
    ring
  -- 有限
  have hEc : IsCompact E := hFc.inter_right (isClosed_eq (by unfold phi; fun_prop) continuous_const)
  have hYc : IsCompact Y := hEc.image (by fun_prop)
  have hYfin : volume Y ≠ ⊤ := hYc.measure_lt_top.ne
  have hle : volume Y ≤ (T.card : ENNReal) * ENNReal.ofReal r * volume Y := by
    calc volume Y ≤ volume (⋃ k ∈ T, (fun y => r * y + (1 - r) * (a * V k).im) '' Y) := measure_mono hsub
      _ ≤ ∑ k ∈ T, volume ((fun y => r * y + (1 - r) * (a * V k).im) '' Y) := measure_biUnion_finset_le _ _
      _ = ∑ k ∈ T, ENNReal.ofReal r * volume Y := by
          refine Finset.sum_congr rfl fun k _ => volume_image_affine_real hr0 _ _
      _ = (T.card : ENNReal) * ENNReal.ofReal r * volume Y := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hreal := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hYfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr0.le] at hreal
  have h0 : (volume Y).toReal = 0 := by
    have := ENNReal.toReal_nonneg (a := volume Y)
    nlinarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hYfin

/-- 单位圆上的点中，`φ_u` 取同一值的至多两个。 -/
theorem card_level_le_two [DecidableEq ι] (hV : ∀ k, ‖V k‖ = 1) (hinj : Function.Injective V)
    (u : ℂ) (hu : u ≠ 0) (μ : ℝ) :
    (Finset.univ.filter fun k => phi u (V k) = μ).card ≤ 2 := by
  set T := Finset.univ.filter fun k => phi u (V k) = μ
  -- 按 Im(V k · ū) 的符号分类，单射到 Bool
  let f : ι → Bool := fun k => decide (0 ≤ (V k * (starRingEnd ℂ) u).im)
  have hinjOn : Set.InjOn f T := by
    intro k1 hk1 k2 hk2 hf
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hk1 hk2
    set w1 := V k1 * (starRingEnd ℂ) u
    set w2 := V k2 * (starRingEnd ℂ) u
    have hre : w1.re = w2.re := by simp only [w1, w2]; unfold phi at hk1 hk2; rw [hk1, hk2]
    have hn : ‖w1‖ = ‖w2‖ := by simp [w1, w2, norm_mul, hV]
    have hsq : w1.im ^ 2 = w2.im ^ 2 := by
      have a1 := Complex.sq_norm w1; have a2 := Complex.sq_norm w2
      rw [Complex.normSq_apply] at a1 a2
      rw [hn] at a1; rw [hre] at a1; simp only [sq]; linarith
    have him : w1.im = w2.im := by
      simp only [f, decide_eq_decide] at hf
      rcases le_or_gt 0 w1.im with h1 | h1
      · have h2 := hf.mp h1
        exact (sq_eq_sq₀ h1 h2).mp hsq
      · have h2 : w2.im < 0 := lt_of_not_ge fun h => absurd (hf.mpr h) (not_le.mpr h1)
        have := (sq_eq_sq₀ (by linarith : 0 ≤ -w1.im) (by linarith : 0 ≤ -w2.im)).mp
          (by rw [neg_sq, neg_sq]; exact hsq)
        linarith
    have hw : w1 = w2 := Complex.ext hre him
    have hc : (starRingEnd ℂ) u ≠ 0 := by simpa using hu
    exact hinj (mul_right_cancel₀ hc hw)
  calc T.card ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card_of_injOn f
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinjOn
    _ = 2 := rfl

end FlakeDust
