import Mathlib
import FlakeDust.Flake3

/-!
# 主定理：正 n 边形尘埃不是 Minkowski 可测的
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real

namespace FlakeDust

/-- 刚体坐标：`a = -ū/‖u‖`，`c = s`（实数），则 `Re(a z + c) = -φ_u(z)/‖u‖ + s`。 -/
theorem re_rigid (u z : ℂ) (s : ℝ) :
    ((-(starRingEnd ℂ) u / (‖u‖ : ℂ)) * z + (s : ℂ)).re = -phi u z / ‖u‖ + s := by
  simp only [phi, add_re, ofReal_re, neg_div, neg_mul, neg_re]
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re, mul_comm ((starRingEnd ℂ) u) z]

theorem im_rigid_homothety (a c : ℂ) (s : ℝ) (r : ℝ) (w : ℂ) :
    (a * AffineMap.homothety c r w + (s : ℂ)).im = r * (a * w).im + (1 - r) * (a * c).im := by
  rw [homothety_apply_complex]
  simp only [add_im, ofReal_im, add_zero, mul_add, mul_sub, mul_im, mul_re, ofReal_re, sub_im, sub_re]
  ring

theorem norm_rigid_coeff {u : ℂ} (hu : u ≠ 0) : ‖-(starRingEnd ℂ) u / (‖u‖ : ℂ)‖ = 1 := by
  have : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos this, div_self this.ne']

variable {n : ℕ} [NeZero n]

/-- **主定理（Lean）.** 设 `n ≥ 2`，`0 < r < 1`，第一代小多边形 `Sᵢ(K)` 两两不相交
（`K` 为正 n 边形）。则对 `F = ⋃ Sᵢ F` 的任何非空紧集 `F`（即吸引子），
`λ(F_ε)/ε^{2-D}`（`D = log n / log(1/r)`）在 `ε → 0⁺` 时对任何 `M` 都不收敛；
特别地 `F` 不是 Minkowski 可测的。前提：Kneser 定理（`KneserTheorem`）。 -/
theorem flake_not_measurable (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hdust : ∀ i j : Fin n, i ≠ j → Disjoint (AffineMap.homothety (vtx n i) r '' hull n)
      (AffineMap.homothety (vtx n j) r '' hull n))
    (F : Set ℂ) (hFc : IsCompact F) (hFne : F.Nonempty) (hF : F = ⋃ i, piece (vtx n) r F i)
    (hKn : KneserTheorem) (M : ℝ) :
    ¬ Tendsto (fun ε => pvol F ε / ε ^ (2 - Real.log n / Real.log (1 / r))) (𝓝[>] 0) (𝓝 M) := by
  -- 间隙
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n → ℝ,
      g = fun i j => 2 * halfGap n r i j / ‖vtx n i - vtx n j‖ := ⟨_, rfl⟩
  have hune : ∀ i j : Fin n, i ≠ j → vtx n i - vtx n j ≠ 0 :=
    fun i j hij => sub_ne_zero.mpr fun h => hij (vtx_injective (NeZero.ne n) h)
  have hgpos : ∀ i j : Fin n, i ≠ j → 0 < g i j := fun i j hij => by
    rw [hg]; exact div_pos (by have := halfGap_pos hn hr0 hr1 i j hij (hdust i j hij); linarith)
      (norm_pos_iff.mpr (hune i j hij))
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin n × Fin n),
      S = (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 := ⟨_, rfl⟩
  have hmemS : ∀ i j : Fin n, (i, j) ∈ S ↔ i ≠ j := by
    intro i j; rw [hSdef, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  have hS : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), (hmemS _ _).mpr (by simp [Fin.ext_iff])⟩
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = S.inf' hS fun p => g p.1 p.2 := ⟨_, rfl⟩
  have hl_le : ∀ i j : Fin n, i ≠ j → l ≤ g i j := fun i j hij => by
    rw [hldef]; exact Finset.inf'_le (fun p => g p.1 p.2) ((hmemS i j).mpr hij)
  have hlpos : 0 < l := by
    rw [hldef, Finset.lt_inf'_iff]
    rintro ⟨i, j⟩ hp
    exact hgpos i j ((hmemS i j).mp hp)
  -- D
  set D := Real.log n / Real.log (1 / r) with hDdef
  have hlogr : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hD0 : 0 ≤ D := div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))) hlogr.le
  have hD : (Fintype.card (Fin n) : ℝ) * r ^ D = 1 := by
    rw [Fintype.card_fin, Real.rpow_def_of_pos hr0, hDdef, one_div, Real.log_inv]
    have : Real.log r * (Real.log n / -Real.log r) = -Real.log n := by
      have hlr : Real.log r ≠ 0 := by
        have : Real.log r < 0 := Real.log_neg hr0 hr1
        exact this.ne
      field_simp
    rw [this, Real.exp_neg, Real.exp_log hn0, mul_inv_cancel₀ hn0.ne']
  -- r < 1/2
  have hr2 : r < 1 / 2 := by
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have hG := halfGap_pos hn hr0 hr1 i j hij (hdust i j hij)
    have h1 : vmin (vtx n) (vtx n i - vtx n j) ≤ phi (vtx n i - vtx n j) (vtx n j) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    rw [phi_other (norm_vtx n i) (norm_vtx n j)] at h1
    have h2 : 0 < phi (vtx n i - vtx n j) (vtx n i) := by
      rw [phi_self (norm_vtx n i) (norm_vtx n j)]
      have := norm_pos_iff.mpr (hune i j hij); positivity
    rw [halfGap] at hG
    nlinarith
  refine not_measurable_ifs (vtx n) hr0 hr1 hlpos hD0 hD F hFc hF hKn ?_ ?_ ?_ M
  · -- (H1)
    intro i j hij x hx y hy
    have h := dist_ge_gap hn hr0 hr1 F hFc hFne hF i j hij x hx y hy
    have hgij : g i j = 2 * halfGap n r i j / ‖vtx n i - vtx n j‖ := by rw [hg]
    exact (hl_le i j hij).trans (hgij ▸ h)
  · -- (H2)
    obtain ⟨⟨i0, j0⟩, hp0, hl0⟩ := Finset.exists_mem_eq_inf' hS fun p => g p.1 p.2
    rw [← hldef] at hl0
    have hp0 : i0 ≠ j0 := (hmemS i0 j0).mp hp0
    set a := vtx n i0; set b := vtx n j0; set u := a - b
    obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => phi u (vtx n k)
    set p := AffineMap.homothety a r (vtx n k0)
    have hpF : p ∈ piece (vtx n) r F i0 :=
      ⟨_, vert_mem (vtx n) r F hr0 hr1 hFc hFne hF k0, rfl⟩
    obtain ⟨k', hk'⟩ := refl_vtx (NeZero.ne n) i0 j0 k0
    have hq : refl a b p ∈ piece (vtx n) r F j0 := by
      refine ⟨vtx n k', vert_mem (vtx n) r F hr0 hr1 hFc hFne hF k', ?_⟩
      rw [refl_homothety (norm_vtx n i0), hk']
    refine ⟨i0, j0, hp0, p, hpF, refl a b p, hq, ?_⟩
    have hab : a ≠ b := fun h => hp0 (vtx_injective (NeZero.ne n) h)
    have hφp : phi u p = halfGap n r i0 j0 := by
      simp only [p, phi_homothety, halfGap]; rw [← hk0]; rfl
    have hu0 : u ≠ 0 := hune i0 j0 hp0
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [dist_eq_norm, refl_formula (norm_vtx n i0) (norm_vtx n j0) hab, sub_sub_cancel, hφp, hl0]
    have huu : u * (starRingEnd ℂ) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hGpos := halfGap_pos hn hr0 hr1 i0 j0 hp0 (hdust i0 j0 hp0)
    rw [huu, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hgij : g i0 j0 = 2 * halfGap n r i0 j0 / ‖u‖ := by rw [hg]
    rw [hgij]
    field_simp
    rfl
  · -- (H3)
    intro i j hij
    by_cases hlt : l < g i j
    · left
      refine ⟨g i j - l, by linarith, fun x hx y hy => ?_⟩
      have := dist_ge_gap hn hr0 hr1 F hFc hFne hF i j hij x hx y hy
      have hgij : g i j = 2 * halfGap n r i j / ‖vtx n i - vtx n j‖ := by rw [hg]
      linarith
    · right
      have hgl : g i j = l := le_antisymm (not_lt.mp hlt) (hl_le i j hij)
      set u := vtx n i - vtx n j
      have hu0 : u ≠ 0 := hune i j hij
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set a : Circle := ⟨-(starRingEnd ℂ) u / (‖u‖ : ℂ),
        mem_sphere_zero_iff_norm.mpr (norm_rigid_coeff hu0)⟩
      have ha : (a : ℂ) = -(starRingEnd ℂ) u / (‖u‖ : ℂ) := rfl
      have hgij : g i j = 2 * halfGap n r i j / ‖u‖ := by rw [hg]
      have hG : halfGap n r i j / ‖u‖ = l / 2 := by
        rw [← hgl, hgij]; field_simp
      refine ⟨a, ((l / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
      · intro z hz
        rw [ha, re_rigid]
        have := sep_i hn hr0 hr1 F hFc hFne hF i j z hz
        have : halfGap n r i j / ‖u‖ ≤ phi u z / ‖u‖ := div_le_div_of_nonneg_right this hnu.le
        rw [neg_div]; linarith
      · intro z hz
        rw [ha, re_rigid]
        have := sep_j hn hr0 hr1 F hFc hFne hF i j hij z hz
        have : phi u z / ‖u‖ ≤ -halfGap n r i j / ‖u‖ := div_le_div_of_nonneg_right this hnu.le
        rw [neg_div] at this ⊢; linarith
      · -- 接触集长度为 0
        set μ := vmin (vtx n) u
        set Y := (fun w => ((a : ℂ) * w).im) '' {w | w ∈ F ∧ phi u w = μ}
        have hY : volume Y = 0 := by
          apply contact_null (vtx n) r F hr0 hr1 hFc hFne hF u a
          have hc := card_level_le_two (vtx n) (norm_vtx n) (vtx_injective (NeZero.ne n)) u hu0 μ
          have : ((Finset.univ.filter fun k => phi u (vtx n k) = μ).card : ℝ) ≤ 2 := by exact_mod_cast hc
          nlinarith
        have hsub : Complex.im '' ((fun z => (a : ℂ) * z + ((l / 2 : ℝ) : ℂ)) '' piece (vtx n) r F i ∩
            {z | z.re = 0}) ⊆ (fun y => r * y + (1 - r) * ((a : ℂ) * vtx n i).im) '' Y := by
          rintro _ ⟨_, ⟨⟨z, ⟨w, hw, rfl⟩, rfl⟩, hre⟩, rfl⟩
          simp only [mem_setOf_eq] at hre
          refine ⟨((a : ℂ) * w).im, ⟨w, ⟨hw, ?_⟩, rfl⟩, ?_⟩
          · rw [ha, re_rigid, phi_homothety] at hre
            have hφa : phi u (vtx n i) = phi u (vtx n i) := rfl
            have h' : (r * phi u w + (1 - r) * phi u (vtx n i)) = halfGap n r i j := by
              have e : (r * phi u w + (1 - r) * phi u (vtx n i)) / ‖u‖ = l / 2 := by
                field_simp at hre ⊢; linarith
              rw [← hG] at e
              field_simp at e
              linarith
            simp only [halfGap] at h'
            have : r * (phi u w - μ) = 0 := by simp only [μ]; linarith
            rcases mul_eq_zero.mp this with h | h
            · linarith
            · linarith
          · simp only
            rw [im_rigid_homothety]
        refine le_antisymm ?_ bot_le
        calc volume (Complex.im '' ((fun z => (a : ℂ) * z + ((l / 2 : ℝ) : ℂ)) '' piece (vtx n) r F i ∩
              {z | z.re = 0})) ≤ volume ((fun y => r * y + (1 - r) * ((a : ℂ) * vtx n i).im) '' Y) :=
              measure_mono hsub
          _ = ENNReal.ofReal r * volume Y := volume_image_affine_real hr0 _ _
          _ = 0 := by rw [hY, mul_zero]

end FlakeDust
