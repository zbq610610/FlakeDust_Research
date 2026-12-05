import Mathlib

/-!
# 分析核心：Kneser 上界 + 透镜下界 + o(h) 上界 ⇒ 不可测

记号：`d2 g a h = g (a + 2h) - 2 g (a + h) + g a`（二阶差分）。
-/

open Filter Topology Set

namespace FlakeDust

noncomputable def d2 (g : ℝ → ℝ) (a h : ℝ) : ℝ := g (a + 2 * h) - 2 * g (a + h) + g a

/-- 引理 1（伸缩求和）。若 `O a = 0`，二阶差分 `≤ K h²`，且 `O(a+h)/h → 0`，
则 `O (a + t) ≤ K t² / 2`。 -/
theorem telescope (O : ℝ → ℝ) (a h0 K : ℝ) (_hK : 0 ≤ K)
    (hO0 : O a = 0)
    (hd2 : ∀ h, 0 < h → 2 * h ≤ h0 → d2 O a h ≤ K * h ^ 2)
    (hsmall : Tendsto (fun h => O (a + h) / h) (𝓝[>] 0) (𝓝 0)) :
    ∀ t, 0 < t → t ≤ h0 → O (a + t) ≤ K * t ^ 2 / 2 := by
  intro t ht ht0
  set φ : ℝ → ℝ := fun h => O (a + h) / h with hφ
  -- 一步：φ t' ≤ φ (t'/2) + K t' / 4
  have step : ∀ t', 0 < t' → t' ≤ h0 → φ t' ≤ φ (t' / 2) + K * t' / 4 := by
    intro t' ht' ht'0
    have h1 := hd2 (t' / 2) (by positivity) (by linarith)
    simp only [d2, hO0, add_zero] at h1
    have e : a + 2 * (t' / 2) = a + t' := by ring
    rw [e] at h1
    simp only [hφ]
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ ht' (by positivity)]
    · nlinarith
  -- 归纳：φ t ≤ φ (t / 2^m) + K t / 2 * (1 - 1/2^m)
  have ind : ∀ m : ℕ, φ t ≤ φ (t / 2 ^ m) + K * t / 2 * (1 - 1 / 2 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < t / 2 ^ m := by positivity
      have hle : t / 2 ^ m ≤ h0 := by
        calc t / 2 ^ m ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
          _ ≤ h0 := ht0
      have s := step (t / 2 ^ m) hpos hle
      have e1 : t / 2 ^ m / 2 = t / 2 ^ (m + 1) := by rw [pow_succ, div_div]
      rw [e1] at s
      have e2 : K * t / 2 * (1 - 1 / 2 ^ (m + 1)) =
          K * t / 2 * (1 - 1 / 2 ^ m) + K * (t / 2 ^ m) / 4 := by
        rw [pow_succ]; field_simp; ring
      rw [e2]; linarith
  -- 取极限 m → ∞
  have hlim : Tendsto (fun m : ℕ => φ (t / 2 ^ m) + K * t / 2 * (1 - 1 / 2 ^ m))
      atTop (𝓝 (0 + K * t / 2 * (1 - 0))) := by
    have hseq : Tendsto (fun m : ℕ => t / 2 ^ m) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun m => by simp only [mem_Ioi]; positivity⟩
      have : Tendsto (fun m : ℕ => t * (1 / 2) ^ m) atTop (𝓝 (t * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul t
      simpa [div_eq_mul_inv, one_div, inv_pow] using this
    have hinv : Tendsto (fun m : ℕ => 1 / (2:ℝ) ^ m) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact (hsmall.comp hseq).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv))
  have hφt : φ t ≤ K * t / 2 := by
    have := ge_of_tendsto' hlim ind
    simpa using this
  simp only [hφ] at hφt
  rw [div_le_iff₀ ht] at hφt
  nlinarith

/-- 引理 2（矛盾）。透镜下界 `c t √t ≤ O(a+t)` 与上界 `O(a+t) ≤ K t²/2` 不能同时成立。 -/
theorem lens_contra (O : ℝ → ℝ) (a h0 K c : ℝ) (hh0 : 0 < h0) (hK : 0 ≤ K) (hc : 0 < c)
    (hup : ∀ t, 0 < t → t ≤ h0 → O (a + t) ≤ K * t ^ 2 / 2)
    (hlow : ∀ t, 0 < t → t ≤ h0 → c * t * Real.sqrt t ≤ O (a + t)) : False := by
  set t := min h0 ((c / (K + 1)) ^ 2) with htdef
  have htpos : 0 < t := lt_min hh0 (by positivity)
  have hth0 : t ≤ h0 := min_le_left _ _
  have hts : Real.sqrt t ≤ c / (K + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact min_le_right _ _
  have h1 := hup t htpos hth0
  have h2 := hlow t htpos hth0
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  -- c t √t ≤ K t² / 2  ⇒  c ≤ K √t / 2
  have h3 : c * t * Real.sqrt t ≤ K * t ^ 2 / 2 := le_trans h2 h1
  have h4 : c ≤ K * Real.sqrt t / 2 := by
    have : t * Real.sqrt t * c ≤ t * Real.sqrt t * (K * Real.sqrt t / 2) := by
      have e : K * t ^ 2 / 2 = t * Real.sqrt t * (K * Real.sqrt t / 2) := by
        rw [sq]; nth_rewrite 1 [← hsq]; ring
      nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h5 : K * Real.sqrt t / 2 ≤ K * (c / (K + 1)) / 2 := by gcongr
  have h6 : K * (c / (K + 1)) / 2 < c := by
    rw [mul_div_assoc', div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith



/-- Kneser 性质（d = 2）：对 `0 < a ≤ b`、`λ ≥ 1`，`A(λb) - A(λa) ≤ λ² (A b - A a)`。 -/
def Kneser2 (A : ℝ → ℝ) : Prop :=
  ∀ a b l : ℝ, 0 < a → a ≤ b → 1 ≤ l → A (l * b) - A (l * a) ≤ l ^ 2 * (A b - A a)

/-- 引理 3。Kneser 函数若在 0⁺ 处有非负极限 `L`，则 `A(λb) ≤ λ² A(b)`。 -/
theorem kneser_scale (A : ℝ → ℝ) (hK : Kneser2 A) {L : ℝ} (hL : 0 ≤ L)
    (h0 : Tendsto A (𝓝[>] 0) (𝓝 L)) :
    ∀ b l : ℝ, 0 < b → 1 ≤ l → A (l * b) ≤ l ^ 2 * A b := by
  intro b l hb hl
  have hlpos : 0 < l := by linarith
  have hmul : Tendsto (fun x : ℝ => l * x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
    · have : Tendsto (fun x : ℝ => l * x) (𝓝 0) (𝓝 (l * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · simp only [mem_Ioi] at hx ⊢; positivity
  have h1 : Tendsto (fun x => A (l * b) - A (l * x)) (𝓝[>] 0) (𝓝 (A (l * b) - L)) :=
    tendsto_const_nhds.sub (h0.comp hmul)
  have h2 : Tendsto (fun x => l ^ 2 * (A b - A x)) (𝓝[>] 0) (𝓝 (l ^ 2 * (A b - L))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
  have hev : ∀ᶠ x in 𝓝[>] 0, A (l * b) - A (l * x) ≤ l ^ 2 * (A b - A x) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact hK x b l hx.1 hx.2.le hl
  have := le_of_tendsto_of_tendsto h1 h2 hev
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  nlinarith

/-- 引理 4（Kneser 二阶差分上界）。 -/
theorem kneser_d2 (A : ℝ → ℝ) (hK : Kneser2 A)
    (hscale : ∀ b l : ℝ, 0 < b → 1 ≤ l → A (l * b) ≤ l ^ 2 * A b)
    (hmono : ∀ x y, 0 < x → x ≤ y → A x ≤ A y)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (hha : h ≤ a) (hA : 0 ≤ A a) :
    d2 A a h ≤ 9 * A a / a ^ 2 * h ^ 2 := by
  set L := (a + h) / a with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ ha]; linarith
  set b := a * (a + 2 * h) / (a + h) with hbdef
  have hapos : 0 < a + h := by linarith
  have hab : a ≤ b := by rw [hbdef, le_div_iff₀ hapos]; nlinarith
  have hbh : b ≤ a + h := by rw [hbdef, div_le_iff₀ hapos]; nlinarith
  have hLb : L * b = a + 2 * h := by rw [hLdef, hbdef]; field_simp
  have hLa : L * a = a + h := by rw [hLdef]; field_simp
  have k1 := hK a b L ha hab hL1
  rw [hLb, hLa] at k1
  have k2 : A b ≤ A (a + h) := hmono b (a + h) (by linarith) hbh
  have k3 : A (a + h) ≤ L ^ 2 * A a := by have := hscale a L ha hL1; rwa [hLa] at this
  have hL2 : L ^ 2 - 1 = (2 * a * h + h ^ 2) / a ^ 2 := by rw [hLdef]; field_simp; ring
  have hL2le : L ^ 2 - 1 ≤ 3 * h / a := by
    rw [hL2, div_le_div_iff₀ (by positivity) ha]
    have : h * (a * h) ≤ a * (a * h) := mul_le_mul_of_nonneg_right hha (by positivity)
    nlinarith
  have hL2nn : 0 ≤ L ^ 2 - 1 := by rw [hL2]; positivity
  have k4 : d2 A a h ≤ (L ^ 2 - 1) * (A (a + h) - A a) := by
    simp only [d2]; nlinarith
  have k5 : A (a + h) - A a ≤ (L ^ 2 - 1) * A a := by nlinarith
  calc d2 A a h ≤ (L ^ 2 - 1) * ((L ^ 2 - 1) * A a) := le_trans k4 (by gcongr)
    _ ≤ (3 * h / a) * ((3 * h / a) * A a) := by gcongr
    _ = 9 * A a / a ^ 2 * h ^ 2 := by field_simp; ring

/-- 引理 5（中值定理两次）：若 `g' ` 在 `[a, a+2h]` 上是 `B`-Lipschitz，则 `d2 g a h ≥ -2 B h²`。 -/
theorem d2_ge_of_lip (g g' : ℝ → ℝ) (a h B : ℝ) (hh : 0 < h)
    (hg : ∀ x ∈ Icc a (a + 2 * h), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a (a + 2 * h), ∀ y ∈ Icc a (a + 2 * h), |g' x - g' y| ≤ B * |x - y|) :
    -(2 * B * h ^ 2) ≤ d2 g a h := by
  have hcont : ContinuousOn g (Icc a (a + 2 * h)) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ1, hξ1, e1⟩ := exists_hasDerivAt_eq_slope g g' (show a + h < a + 2 * h by linarith)
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun x hx => hg x ⟨by linarith [hx.1], hx.2.le⟩)
  obtain ⟨ξ2, hξ2, e2⟩ := exists_hasDerivAt_eq_slope g g' (show a < a + h by linarith)
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun x hx => hg x ⟨hx.1.le, by linarith [hx.2]⟩)
  have hd1 : g (a + 2 * h) - g (a + h) = h * g' ξ1 := by
    rw [e1, show a + 2 * h - (a + h) = h by ring]; field_simp
  have hd2 : g (a + h) - g a = h * g' ξ2 := by
    rw [e2, show a + h - a = h by ring]; field_simp
  have hlip := hg' ξ1 ⟨by linarith [hξ1.1], hξ1.2.le⟩ ξ2 ⟨hξ2.1.le, by linarith [hξ2.2]⟩
  have hdist : |ξ1 - ξ2| ≤ 2 * h := by
    rw [abs_le]; constructor <;> linarith [hξ1.1, hξ1.2, hξ2.1, hξ2.2]
  have hdpos : 0 < |ξ1 - ξ2| := abs_pos.mpr (by linarith [hξ1.1, hξ2.2])
  have hB : 0 ≤ B := by
    by_contra hneg; have hneg := not_le.mp hneg
    have : B * |ξ1 - ξ2| < 0 := mul_neg_of_neg_of_pos hneg hdpos
    linarith [abs_nonneg (g' ξ1 - g' ξ2)]
  have : -(B * (2 * h)) ≤ g' ξ1 - g' ξ2 := by
    have := neg_abs_le (g' ξ1 - g' ξ2)
    have : B * |ξ1 - ξ2| ≤ B * (2 * h) := by gcongr
    linarith
  simp only [d2]
  nlinarith

/-- 引理 6：`x ↦ M x^s`（`s ≤ 2`）的二阶差分下界。 -/
theorem rpow_d2 (M s a h : ℝ) (ha : 0 < a) (hh : 0 < h) (hs : s ≤ 2) :
    -(2 * (|M * s * (s - 1)| * a ^ (s - 2)) * h ^ 2) ≤ d2 (fun x => M * x ^ s) a h := by
  set B := |M * s * (s - 1)| * a ^ (s - 2) with hB
  set g' : ℝ → ℝ := fun x => M * (s * x ^ (s - 1)) with hg'
  have hderiv : ∀ x, 0 < x → HasDerivAt (fun x => M * x ^ s) (g' x) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul M
  have hderiv2 : ∀ x, 0 < x → HasDerivAt g' (M * (s * ((s - 1) * x ^ (s - 1 - 1)))) x :=
    fun x hx => ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul s).const_mul M
  -- 单侧 Lipschitz
  have lip : ∀ x y, a ≤ x → x < y → |g' y - g' x| ≤ B * (y - x) := by
    intro x y hx hxy
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    obtain ⟨η, hη, e⟩ := exists_hasDerivAt_eq_slope g' _ hxy
      (fun z hz => (hderiv2 z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => hderiv2 z (by linarith [hz.1]))
    have hη0 : 0 < η := by linarith [hη.1]
    have hpow : η ^ (s - 1 - 1) ≤ a ^ (s - 2) := by
      rw [show s - 1 - 1 = s - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos ha (by linarith [hη.1]) (by linarith)
    have hyx : 0 < y - x := by linarith
    have : g' y - g' x = M * (s * ((s - 1) * η ^ (s - 1 - 1))) * (y - x) := by
      rw [e]; field_simp
    rw [this, abs_mul, abs_of_pos hyx]
    gcongr
    calc |M * (s * ((s - 1) * η ^ (s - 1 - 1)))|
        = |M * s * (s - 1)| * η ^ (s - 1 - 1) := by
          rw [show M * (s * ((s - 1) * η ^ (s - 1 - 1))) = M * s * (s - 1) * η ^ (s - 1 - 1) by ring,
            abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη0 _)]
      _ ≤ B := by rw [hB]; gcongr
  apply d2_ge_of_lip (fun x => M * x ^ s) g' a h B hh
  · intro x hx; exact hderiv x (by linarith [hx.1])
  · intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have := lip x y hx.1 hxy
      rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (by linarith : (0:ℝ) < y - x)]; exact this
    · simp
    · have := lip y x hy.1 hxy
      rw [abs_of_pos (by linarith : (0:ℝ) < x - y)]; exact this

/-- 引理 7（对数周期 + 极限存在 ⇒ 常数）。 -/
theorem const_of_periodic_limit (f : ℝ → ℝ) (r ε0 M : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hper : ∀ ε, 0 < ε → ε ≤ ε0 → f (r * ε) = f ε)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 M)) : ∀ ε, 0 < ε → ε ≤ ε0 → f ε = M := by
  intro ε hε hε0
  have hk : ∀ k : ℕ, f (r ^ k * ε) = f ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < r ^ k * ε := by positivity
      have hle : r ^ k * ε ≤ ε0 :=
        le_trans (mul_le_of_le_one_left hε.le (pow_le_one₀ hr0.le hr1.le)) hε0
      rw [pow_succ, mul_comm (r ^ k) r, mul_assoc, hper _ hpos hle, ih]
  have hseq : Tendsto (fun k : ℕ => r ^ k * ε) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const ε
  have h1 : Tendsto (fun k : ℕ => f (r ^ k * ε)) atTop (𝓝 M) := hlim.comp hseq
  simp only [hk] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- **抽象主定理。**
`V(ε) = λ(F_ε)`，`A(ε) = Σᵢ λ((Sᵢ F)_ε)`，`O = A - V`。假设：
* 对数周期：`ε ≤ ℓ/(2r)` 时 `V(rε)/(rε)^s = V(ε)/ε^s`；
* `A` 是 Kneser 函数、单调、非负、在 0⁺ 处有非负极限；
* `O(ℓ/2) = 0`，透镜下界 `c t √t ≤ O(ℓ/2 + t)`，且 `O(ℓ/2 + t) = o(t)`。
则 `V(ε)/ε^s` 在 `ε → 0⁺` 时没有极限（对任何 `M`），因此 `F` 不是 Minkowski 可测的。 -/
theorem not_measurable_abstract (V A O : ℝ → ℝ) (r ℓ s M c : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hℓ : 0 < ℓ) (hs : s ≤ 2)
    (hVAO : ∀ ε, 0 < ε → V ε = A ε - O ε)
    (hper : ∀ ε, 0 < ε → ε ≤ ℓ / (2 * r) → V (r * ε) / (r * ε) ^ s = V ε / ε ^ s)
    (hK : Kneser2 A) {L : ℝ} (hL : 0 ≤ L) (h0 : Tendsto A (𝓝[>] 0) (𝓝 L))
    (hmono : ∀ x y, 0 < x → x ≤ y → A x ≤ A y) (hnn : ∀ x, 0 < x → 0 ≤ A x)
    (hO0 : O (ℓ / 2) = 0) (hc : 0 < c)
    (hlow : ∀ t, 0 < t → t ≤ ℓ / 2 → c * t * Real.sqrt t ≤ O (ℓ / 2 + t))
    (hsmall : Tendsto (fun t => O (ℓ / 2 + t) / t) (𝓝[>] 0) (𝓝 0)) :
    ¬ Tendsto (fun ε => V ε / ε ^ s) (𝓝[>] 0) (𝓝 M) := by
  intro hlim
  set a := ℓ / 2 with ha_def
  have ha : 0 < a := by positivity
  have hbig : a < ℓ / (2 * r) := by
    rw [ha_def, div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  -- 在 (0, ℓ/(2r)] 上 V ε = M ε^s
  have hconst := const_of_periodic_limit (fun ε => V ε / ε ^ s) r (ℓ / (2 * r)) M hr0 hr1
    (fun ε hε hle => hper ε hε hle) hlim
  have hVform : ∀ ε, 0 < ε → ε ≤ ℓ / (2 * r) → V ε = M * ε ^ s := by
    intro ε hε hle
    have := hconst ε hε hle
    have hpos : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
    field_simp at this; linarith
  set h0' := min a ((ℓ / (2 * r) - a) / 2) with hh0'
  have hh0pos : 0 < h0' := lt_min ha (by linarith)
  set B := |M * s * (s - 1)| * a ^ (s - 2)
  set K := 9 * A a / a ^ 2 + 2 * B with hKdef
  have hKnn : 0 ≤ K := by have := hnn a ha; positivity
  have hscale := kneser_scale A hK hL h0
  -- O 的二阶差分上界
  have hd2O : ∀ h, 0 < h → 2 * h ≤ h0' → d2 O a h ≤ K * h ^ 2 := by
    intro h hh h2
    have hha : h ≤ a := by linarith [min_le_left a ((ℓ / (2 * r) - a) / 2)]
    have h2r : a + 2 * h ≤ ℓ / (2 * r) := by
      linarith [min_le_right a ((ℓ / (2 * r) - a) / 2)]
    have dA := kneser_d2 A hK hscale hmono a h ha hh hha (hnn a ha)
    have dV := rpow_d2 M s a h ha hh hs
    have eV : d2 V a h = d2 (fun x => M * x ^ s) a h := by
      simp only [d2]
      rw [hVform (a + 2 * h) (by linarith) h2r, hVform (a + h) (by linarith) (by linarith),
        hVform a ha (by linarith)]
    have eO : d2 O a h = d2 A a h - d2 V a h := by
      simp only [d2]
      rw [hVAO (a + 2 * h) (by linarith), hVAO (a + h) (by linarith), hVAO a ha]; ring
    rw [eO, eV]
    have : 9 * A a / a ^ 2 * h ^ 2 + 2 * B * h ^ 2 = K * h ^ 2 := by rw [hKdef]; ring
    linarith
  have hup := telescope O a h0' K hKnn hO0 hd2O hsmall
  exact lens_contra O a h0' K c hh0pos hKnn hc hup
    (fun t ht htle => hlow t ht (le_trans htle (min_le_left _ _)))

end FlakeDust
