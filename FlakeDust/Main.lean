import Mathlib
import FlakeDust.Core
import FlakeDust.Periodic
import FlakeDust.Lens
import FlakeDust.Overlap
import FlakeDust.Slab

/-!
# 定理 2（Lean 版）

位似迭代函数系统 `Sᵢ = homothety (V i) r`，吸引子 `F`（紧，`F = ⋃ Sᵢ F`）。
在 Kneser 定理（作为命题 `KneserTheorem` 显式输入）以及 (H1)–(H3) 下，
`λ(F_ε)/ε^{2-D}` 在 `ε → 0⁺` 时对任何 `M` 都不收敛。
-/

open MeasureTheory Set Metric Filter Topology Complex

namespace FlakeDust

/-- **Kneser 定理**（Kneser 1951, Hilfssatz 7）的陈述：
平面有界集的开平行集面积是（d = 2 的）Kneser 函数。 -/
def KneserTheorem : Prop :=
  ∀ T : Set ℂ, Bornology.IsBounded T → Kneser2 (fun ε => (volume (thickening ε T)).toReal)

theorem kneser2_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Kneser2 (f i)) :
    Kneser2 (fun ε => ∑ i ∈ s, f i ε) := by
  intro a b l ha hab hl
  simp only
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hf i hi a b l ha hab hl

/-- 刚体运动 `z ↦ a z + c` 与平行集。 -/
theorem thickening_eq_preimage_rigid (a : Circle) (c : ℂ) (T : Set ℂ) (ε : ℝ) :
    thickening ε T =
      (fun z => (a : ℂ) * z + c) ⁻¹' thickening ε ((fun z => (a : ℂ) * z + c) '' T) := by
  have key : ∀ x z : ℂ, dist ((a : ℂ) * x + c) ((a : ℂ) * z + c) = dist x z := by
    intro x z
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul,
      Circle.norm_coe, one_mul]
  ext x
  simp only [mem_preimage, mem_thickening_iff, mem_image]
  constructor
  · rintro ⟨z, hz, hd⟩; exact ⟨_, ⟨z, hz, rfl⟩, by rw [key]; exact hd⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hd⟩; exact ⟨z, hz, by rw [key] at hd; exact hd⟩

theorem measurePreserving_rigid (a : Circle) (c : ℂ) :
    MeasurePreserving (fun z => (a : ℂ) * z + c) volume volume := by
  have := (measurePreserving_add_right (volume : Measure ℂ) c).comp (rotation a).measurePreserving
  convert this using 1
  ext z; simp [rotation_apply]

section IFS

variable {ι : Type*} (V : ι → ℂ) (r : ℝ) (F : Set ℂ)

/-- 第一代小块 `Sᵢ F`。 -/
noncomputable def piece (i : ι) : Set ℂ := AffineMap.homothety (V i) r '' F

theorem thickening_F_eq (hF : F = ⋃ i, piece V r F i) (ε : ℝ) :
    thickening ε F = ⋃ i, thickening ε (piece V r F i) := by
  conv_lhs => rw [hF]
  exact thickening_iUnion ε _

theorem piece_compact (hFc : IsCompact F) (i : ι) : IsCompact (piece V r F i) :=
  hFc.image (AffineMap.homothety (V i) r).continuous_of_finiteDimensional

theorem vol_thick_ne_top {T : Set ℂ} (hT : IsCompact T) (ε : ℝ) : volume (thickening ε T) ≠ ⊤ :=
  hT.isBounded.thickening.measure_lt_top.ne

end IFS

/-- **定理 2（Lean 版）。** -/
theorem not_measurable_ifs {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → ℂ) {r l D : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hl : 0 < l) (hD0 : 0 ≤ D)
    (hD : (Fintype.card ι : ℝ) * r ^ D = 1)
    (F : Set ℂ) (hFc : IsCompact F) (hF : F = ⋃ i, piece V r F i)
    (hKn : KneserTheorem)
    -- (H1) 各小块两两距离 ≥ l
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ piece V r F i, ∀ y ∈ piece V r F j, l ≤ dist x y)
    -- (H2) 距离 l 被 F 中的点达到
    (hatt : ∃ i j, i ≠ j ∧ ∃ p ∈ piece V r F i, ∃ q ∈ piece V r F j, dist p q = l)
    -- (H3) 每一对要么严格更远，要么可经刚体运动放到标准带形位置，且接触集长度为 0
    (hcontact : ∀ i j, i ≠ j →
      (∃ δ > 0, ∀ x ∈ piece V r F i, ∀ y ∈ piece V r F j, l + δ ≤ dist x y) ∨
      (∃ (a : Circle) (c : ℂ),
        (∀ z ∈ piece V r F i, ((a : ℂ) * z + c).re ≤ 0) ∧
        (∀ z ∈ piece V r F j, l ≤ ((a : ℂ) * z + c).re) ∧
        volume (Complex.im '' ((fun z => (a : ℂ) * z + c) '' piece V r F i ∩ {z | z.re = 0})) = 0))
    (M : ℝ) :
    ¬ Tendsto (fun ε => pvol F ε / ε ^ (2 - D)) (𝓝[>] 0) (𝓝 M) := by
  -- 记号
  set P := piece V r F with hPdef
  set A : ℝ → ℝ := fun ε => ∑ i, pvol (P i) ε with hAdef
  set O : ℝ → ℝ := fun ε => A ε - pvol F ε with hOdef
  have hPc : ∀ i, IsCompact (P i) := piece_compact V r F hFc
  have hPmeas : ∀ i ε, MeasurableSet (thickening ε (P i)) := fun _ _ => isOpen_thickening.measurableSet
  have hPfin : ∀ i ε, volume (thickening ε (P i)) ≠ ⊤ := fun i ε => vol_thick_ne_top (hPc i) ε
  have hUnion : ∀ ε, thickening ε F = ⋃ i, thickening ε (P i) := thickening_F_eq V r F hF
  -- 面积在不相交时可加
  have hsum_sep : ∀ ε, 2 * ε ≤ l → pvol F ε = A ε := by
    intro ε hε
    simp only [pvol, hAdef, hUnion ε]
    have hdisj : Pairwise (Function.onFun Disjoint fun i => thickening ε (P i)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hzi
      obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hzj
      have := hsep i j hij x hx y hy
      have := dist_triangle_left x y z
      linarith
    rw [measure_iUnion hdisj (fun i => hPmeas i ε), tsum_fintype,
      ENNReal.toReal_sum (fun i _ => hPfin i ε)]
  -- A 在 0⁺ 处的极限（单调有界 ⇒ 存在，且 ≥ 0）
  have hAmono : Monotone A := by
    intro x y hxy
    exact Finset.sum_le_sum fun i _ =>
      ENNReal.toReal_mono (hPfin i y) (measure_mono (thickening_mono hxy _))
  have hT := hAmono.tendsto_nhdsGT (0 : ℝ)
  have hL : 0 ≤ sInf (A '' Ioi 0) :=
    le_csInf (Set.image_nonempty.mpr nonempty_Ioi) (by
      rintro _ ⟨x, _, rfl⟩
      exact Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
  -- 应用抽象定理
  refine not_measurable_abstract (pvol F) A O r l (2 - D) M (Real.sqrt (2 * l)) hr0 hr1 hl
    (by linarith) (fun ε _ => by simp [hOdef]) ?_ ?_ hL hT ?_ ?_ ?_ ?_ ?_ ?_
  · -- 对数周期性
    exact pvol_periodic V hr0 F hF hsep hD
  · -- Kneser
    exact kneser2_sum Finset.univ _ fun i _ => hKn _ (hPc i).isBounded
  · -- 单调
    intro x y hx hxy
    exact Finset.sum_le_sum fun i _ =>
      ENNReal.toReal_mono (hPfin i y) (measure_mono (thickening_mono hxy _))
  · -- 非负
    intro x _
    exact Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  · -- O(l/2) = 0
    simp only [hOdef]
    rw [hsum_sep (l / 2) (by linarith), sub_self]
  · exact Real.sqrt_pos.mpr (by positivity)
  · -- 透镜下界
    intro t ht htl
    obtain ⟨i, j, hij, p, hp, q, hq, hpq⟩ := hatt
    set ε := l / 2 + t
    have hge := overlap_ge_pair volume (fun k => thickening ε (P k)) (fun k => hPmeas k ε)
      (fun k => hPfin k ε) hij
    have hball : ball p ε ∩ ball q ε ⊆ thickening ε (P i) ∩ thickening ε (P j) :=
      inter_subset_inter (ball_subset_thickening hp ε) (ball_subset_thickening hq ε)
    have hlens := lens_lower p q hl (by rw [← dist_eq_norm, dist_comm]; exact hpq) ht
    have hlens' : t * Real.sqrt (2 * l * t) ≤ volume.real (thickening ε (P i) ∩ thickening ε (P j)) := by
      have := hlens.trans (measure_mono hball)
      have hfin : volume (thickening ε (P i) ∩ thickening ε (P j)) ≠ ⊤ :=
        (measure_mono inter_subset_left).trans_lt (hPfin i ε).lt_top |>.ne
      have := ENNReal.toReal_mono hfin this
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hO : O ε = ∑ k, volume.real (thickening ε (P k)) - volume.real (⋃ k, thickening ε (P k)) := by
      simp only [hOdef, hAdef, pvol, hUnion ε, measureReal_def]
    have hsq : Real.sqrt (2 * l * t) = Real.sqrt (2 * l) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    rw [hO]
    calc Real.sqrt (2 * l) * t * Real.sqrt t = t * Real.sqrt (2 * l * t) := by rw [hsq]; ring
      _ ≤ _ := hlens'.trans hge
  · -- O(l/2 + t) = o(t)
    -- 每一对的重叠面积 / t → 0
    have hpair : ∀ k j, k ≠ j →
        Tendsto (fun t => volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j)) / t)
          (𝓝[>] 0) (𝓝 0) := by
      intro k j hkj
      rcases hcontact k j hkj with ⟨δ, hδ, hfar⟩ | ⟨a, c, hre1, hre2, hC⟩
      · apply tendsto_nhds_of_eventually_eq
        filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < δ / 2 by positivity)] with t ht
        have : thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hzk, hzj⟩
          obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hzk
          obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hzj
          have := hfar x hx y hy
          have := dist_triangle_left x y z
          linarith [ht.2]
        rw [this]; simp
      · set ψ : ℂ → ℂ := fun z => (a : ℂ) * z + c
        have hψ := measurePreserving_rigid a c
        have heq : ∀ t, volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j)) =
            (volume (thickening (l / 2 + t) (ψ '' P k) ∩ thickening (l / 2 + t) (ψ '' P j))).toReal := by
          intro t
          rw [measureReal_def, thickening_eq_preimage_rigid a c (P k),
            thickening_eq_preimage_rigid a c (P j), ← preimage_inter,
            hψ.measure_preimage (isOpen_thickening.inter isOpen_thickening).measurableSet.nullMeasurableSet]
        simp only [heq]
        exact slab_overlap_small (ψ '' P k) (ψ '' P j) hl
          ((hPc k).image (by fun_prop))
          (by rintro _ ⟨z, hz, rfl⟩; exact hre1 z hz)
          (by rintro _ ⟨z, hz, rfl⟩; exact hre2 z hz) hC
    -- 夹逼
    have hO_le : ∀ t, O (l / 2 + t) ≤ ∑ k, ∑ j, (if j = k then 0 else
        volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j))) := by
      intro t
      have := overlap_le_pairs volume (fun k => thickening (l / 2 + t) (P k)) (fun k => hPmeas k _)
        (fun k => hPfin k _) Finset.univ
      simp only [Finset.mem_univ, iUnion_true] at this
      simp only [hOdef, hAdef, pvol, hUnion (l / 2 + t), ← measureReal_def]
      exact this
    have hupper : Tendsto (fun t => (∑ k, ∑ j, (if j = k then (0:ℝ) else
        volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j)))) / t)
        (𝓝[>] 0) (𝓝 0) := by
      simp only [Finset.sum_div]
      have key : ∀ k j : ι, Tendsto (fun t => (if j = k then (0:ℝ) else
          volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j))) / t)
          (𝓝[>] 0) (𝓝 0) := by
        intro k j
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, if_false]; exact hpair k j (Ne.symm hjk)
      have := tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun j _ => key k j
      simpa using this
    have hlower : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ O (l / 2 + t) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply div_nonneg _ (le_of_lt ht)
      simp only [hOdef, hAdef, pvol, hUnion (l / 2 + t)]
      have := measure_iUnion_fintype_le volume (fun k => thickening (l / 2 + t) (P k))
      have := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ => hPfin k _) this
      rw [ENNReal.toReal_sum (fun k _ => hPfin k _)] at this
      linarith
    have hupper' : ∀ᶠ t in 𝓝[>] (0:ℝ), O (l / 2 + t) / t ≤ (∑ k, ∑ j, (if j = k then (0:ℝ) else
        volume.real (thickening (l / 2 + t) (P k) ∩ thickening (l / 2 + t) (P j)))) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_le_div_of_nonneg_right (hO_le t) (le_of_lt ht)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlower hupper'

end FlakeDust
