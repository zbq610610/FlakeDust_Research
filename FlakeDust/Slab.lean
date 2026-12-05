import Mathlib

/-!
# G5：带形估计 —— 第一次接触时重叠面积是 o(t)

标准位置：`P ⊆ {re ≤ 0}`，`Q ⊆ {re ≥ l}`，`P` 紧，且接触集
`C = im '' (P ∩ {re = 0})` 的长度为 0。则
`λ(P_{l/2+t} ∩ Q_{l/2+t}) / t → 0`（`t → 0⁺`）。
-/

open MeasureTheory Set Metric Filter Topology Complex

namespace FlakeDust

/-- 竖直条带 × 可测集 的面积。 -/
theorem volume_strip (a b : ℝ) (G : Set ℝ) (hG : MeasurableSet G) :
    volume {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ G} = ENNReal.ofReal (b - a) * volume G := by
  have e : {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ G} = measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ G) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e, volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod hG).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

/-- 深度 `≤ δ` 的点的虚部集合，再加厚 `ρ`。 -/
def slabG (P : Set ℂ) (δ ρ : ℝ) : Set ℝ := cthickening ρ (Complex.im '' (P ∩ {z | -δ ≤ z.re}))

/-- 第一步：包含关系。 -/
theorem overlap_subset (P Q : Set ℂ) {l t : ℝ} (_hl : 0 < l) (_ht : 0 < t) (htl : t ≤ l / 2)
    (hPre : ∀ z ∈ P, z.re ≤ 0) (hQre : ∀ z ∈ Q, l ≤ z.re) :
    thickening (l / 2 + t) P ∩ thickening (l / 2 + t) Q ⊆
      {z : ℂ | z.re ∈ Ioo (l / 2 - t) (l / 2 + t) ∧ z.im ∈ slabG P (2 * t) (Real.sqrt (2 * l * t))} := by
  rintro x ⟨hxP, hxQ⟩
  obtain ⟨p, hp, hxp⟩ := mem_thickening_iff.mp hxP
  obtain ⟨q, hq, hxq⟩ := mem_thickening_iff.mp hxQ
  rw [dist_eq_norm] at hxp hxq
  have rp := hPre p hp
  have rq := hQre q hq
  have a1 : |(x - p).re| ≤ ‖x - p‖ := Complex.abs_re_le_norm _
  have a2 : |(x - q).re| ≤ ‖x - q‖ := Complex.abs_re_le_norm _
  simp only [sub_re] at a1 a2
  have hre1 : x.re < l / 2 + t := by linarith [(abs_lt.mp (lt_of_le_of_lt a1 hxp)).2]
  have hre2 : l / 2 - t < x.re := by linarith [(abs_lt.mp (lt_of_le_of_lt a2 hxq)).1]
  refine ⟨⟨hre2, hre1⟩, ?_⟩
  -- 深度与虚部
  have hdepth : -(2 * t) ≤ p.re := by linarith [(abs_lt.mp (lt_of_le_of_lt a1 hxp)).2]
  have hnorm2 : (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 < (l / 2 + t) ^ 2 := by
    have h := pow_lt_pow_left₀ hxp (norm_nonneg _) (two_ne_zero)
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [sub_re, sub_im] at h; nlinarith
  have hpos : l / 2 - t ≤ x.re - p.re := by linarith
  have him2 : (x.im - p.im) ^ 2 ≤ 2 * l * t := by
    have : (l / 2 - t) ^ 2 ≤ (x.re - p.re) ^ 2 := pow_le_pow_left₀ (by linarith) hpos 2
    nlinarith
  have hdist : dist x.im p.im ≤ Real.sqrt (2 * l * t) := by
    rw [Real.dist_eq]; exact Real.abs_le_sqrt him2
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨p, ⟨hp, hdepth⟩, rfl⟩ hdist

/-- 第二步：`slabG` 在 `t → 0` 时缩到接触集里。 -/
theorem iInter_slabG_subset (P : Set ℂ) {l : ℝ} (hl : 0 < l) (hP : IsCompact P)
    (hPre : ∀ z ∈ P, z.re ≤ 0) :
    (⋂ t > (0:ℝ), slabG P (2 * t) (Real.sqrt (2 * l * t))) ⊆ Complex.im '' (P ∩ {z | z.re = 0}) := by
  intro y hy
  simp only [mem_iInter] at hy
  -- 对每个 t > 0，存在 z ∈ P，re z ≥ -2t，|y - im z| ≤ √(2lt)
  have hex : ∀ t > (0:ℝ), ∃ z ∈ P, -(2 * t) ≤ z.re ∧ |y - z.im| ≤ Real.sqrt (2 * l * t) := by
    intro t ht
    have hyt := hy t ht
    have hK : IsCompact (Complex.im '' (P ∩ {z | -(2 * t) ≤ z.re})) :=
      (hP.inter_right (isClosed_le continuous_const Complex.continuous_re)).image Complex.continuous_im
    have hne : (Complex.im '' (P ∩ {z | -(2 * t) ≤ z.re})).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      simp only [slabG, hne, cthickening_empty] at hyt
      exact hyt
    obtain ⟨w, hw, hdw⟩ := hK.exists_infEDist_eq_edist hne y
    obtain ⟨z, ⟨hz, hzre⟩, rfl⟩ := hw
    refine ⟨z, hz, hzre, ?_⟩
    have h1 := mem_cthickening_iff.mp hyt
    rw [hdw, edist_le_ofReal (by positivity)] at h1
    rwa [Real.dist_eq] at h1
  -- P 非空
  obtain ⟨z1, hz1, -⟩ := hex 1 one_pos
  set g : ℂ → ℝ := fun z => max (-z.re) 0 + |y - z.im| with hg
  have gcont : Continuous g := by
    simp only [hg]; fun_prop
  obtain ⟨zs, hzs, hmin⟩ := hP.exists_isMinOn ⟨z1, hz1⟩ gcont.continuousOn
  have hbound : ∀ t > (0:ℝ), g zs ≤ 2 * t + Real.sqrt (2 * l * t) := by
    intro t ht
    obtain ⟨z, hz, hzre, hzim⟩ := hex t ht
    calc g zs ≤ g z := hmin hz
      _ ≤ 2 * t + Real.sqrt (2 * l * t) := by
        simp only [hg]
        have : max (-z.re) 0 ≤ 2 * t := max_le (by linarith) (by positivity)
        linarith
  have hlim : Tendsto (fun t : ℝ => 2 * t + Real.sqrt (2 * l * t)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 2 * t + Real.sqrt (2 * l * t)) (𝓝 0)
        (𝓝 (2 * 0 + Real.sqrt (2 * l * 0))) := by
      apply Continuous.tendsto; fun_prop
    simpa using this.mono_left nhdsWithin_le_nhds
  have hg0 : g zs ≤ 0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)
  have hm : max (-zs.re) 0 = 0 := le_antisymm (by
    have := abs_nonneg (y - zs.im); simp only [hg] at hg0; linarith) (le_max_right _ _)
  have habs : |y - zs.im| = 0 := le_antisymm (by
    simp only [hg] at hg0; linarith [le_max_right (-zs.re) 0]) (abs_nonneg _)
  refine ⟨zs, ⟨hzs, ?_⟩, ?_⟩
  · have : -zs.re ≤ 0 := by rw [← hm]; exact le_max_left _ _
    exact le_antisymm (hPre zs hzs) (by linarith)
  · have := abs_eq_zero.mp habs; linarith

/-- **G5（标准位置）.** -/
theorem slab_overlap_small (P Q : Set ℂ) {l : ℝ} (hl : 0 < l) (hP : IsCompact P)
    (hPre : ∀ z ∈ P, z.re ≤ 0) (hQre : ∀ z ∈ Q, l ≤ z.re)
    (hC : volume (Complex.im '' (P ∩ {z | z.re = 0})) = 0) :
    Tendsto (fun t => (volume (thickening (l / 2 + t) P ∩ thickening (l / 2 + t) Q)).toReal / t)
      (𝓝[>] 0) (𝓝 0) := by
  set G : ℝ → Set ℝ := fun t => slabG P (2 * t) (Real.sqrt (2 * l * t)) with hGdef
  have hGmeas : ∀ t, MeasurableSet (G t) := fun t => isClosed_cthickening.measurableSet
  have hGmono : ∀ i j : ℝ, 0 < i → i ≤ j → G i ⊆ G j := by
    intro i j hi hij
    simp only [hGdef, slabG]
    refine (cthickening_subset_of_subset _ ?_).trans
      (cthickening_mono (Real.sqrt_le_sqrt (by nlinarith)) _)
    exact image_mono (inter_subset_inter_right _ fun z hz => by simp only [mem_ofPred_eq] at hz ⊢; linarith)
  have hbdd : Bornology.IsBounded (G 1) :=
    ((hP.inter_right (isClosed_le continuous_const Complex.continuous_re)).image
      Complex.continuous_im).isBounded.cthickening
  have hT := tendsto_measure_biInter_gt (μ := volume) (s := G) (a := (0:ℝ))
    (fun r _ => (hGmeas r).nullMeasurableSet) hGmono ⟨1, one_pos, hbdd.measure_lt_top.ne⟩
  have hI : volume (⋂ r > (0:ℝ), G r) = 0 :=
    measure_mono_null (iInter_slabG_subset P hl hP hPre) hC
  rw [hI] at hT
  -- 实数形式：λ(G t) → 0
  have hT' : Tendsto (fun t => (volume (G t)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    simpa [Function.comp_def] using this
  -- 夹逼：0 ≤ λ(X_t)/t ≤ 2 λ(G t)
  have hup : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (volume (thickening (l / 2 + t) P ∩ thickening (l / 2 + t) Q)).toReal / t ≤
        2 * (volume (G t)).toReal := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < l / 2 by positivity)] with t ht
    have hsub := overlap_subset P Q hl ht.1 ht.2.le hPre hQre
    have hGfin : volume (G t) ≠ ⊤ := by
      have hb : Bornology.IsBounded (G t) :=
        ((hP.inter_right (isClosed_le continuous_const Complex.continuous_re)).image
          Complex.continuous_im).isBounded.cthickening
      exact hb.measure_lt_top.ne
    have hm := measure_mono (μ := (volume : Measure ℂ)) hsub
    rw [volume_strip _ _ _ (hGmeas t)] at hm
    have hm' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [ht.1])] at hm'
    rw [div_le_iff₀ ht.1]
    have : l / 2 + t - (l / 2 - t) = 2 * t := by ring
    rw [this] at hm'
    linarith
  have hlow : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤
      (volume (thickening (l / 2 + t) P ∩ thickening (l / 2 + t) Q)).toReal / t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt ht)
  have h2 : Tendsto (fun t => 2 * (volume (G t)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT'.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 hlow hup

end FlakeDust
