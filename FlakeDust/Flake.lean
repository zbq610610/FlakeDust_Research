import Mathlib
import FlakeDust.IFSLemmas

/-!
# G6-b：正 n 边形的几何

顶点 `vtx n k = ζ^k`，`ζ = exp(2πi/n)`。
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real

namespace FlakeDust

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * π * I / n)
noncomputable def vtx (n : ℕ) (k : Fin n) : ℂ := zeta n ^ (k : ℕ)

theorem zeta_prim {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem norm_zeta (n : ℕ) : ‖zeta n‖ = 1 := by
  rw [zeta, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re]

theorem norm_vtx (n : ℕ) (k : Fin n) : ‖vtx n k‖ = 1 := by
  rw [vtx, norm_pow, norm_zeta, one_pow]

theorem vtx_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (vtx n) := by
  intro i j h
  exact Fin.ext ((zeta_prim hn).pow_inj i.isLt j.isLt h)

/-- 单位复数：`a * conj a = 1`。 -/
theorem mul_conj_unit {a : ℂ} (ha : ‖a‖ = 1) : a * (starRingEnd ℂ) a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp

/-- 反射 `σ(z) = a b z̄`（`a, b` 为单位复数）。 -/
def refl (a b z : ℂ) : ℂ := a * b * (starRingEnd ℂ) z

/-- 反射把 `φ_{a-b}` 变号。 -/
theorem phi_refl {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : ℂ) :
    phi (a - b) (refl a b z) = -phi (a - b) z := by
  have h1 := mul_conj_unit ha
  have h2 := mul_conj_unit hb
  unfold phi refl
  have e : a * b * (starRingEnd ℂ) z * (starRingEnd ℂ) (a - b) =
      b * (starRingEnd ℂ) z * (a * (starRingEnd ℂ) a) - a * (starRingEnd ℂ) z * (b * (starRingEnd ℂ) b) := by
    simp only [map_sub]; ring
  rw [e, h1, h2]
  simp [mul_re, conj_re, conj_im, sub_re, sub_im]
  ring

/-- 反射公式：`σ(z) = z - (z ū + z̄ u) u / (u ū)`，`u = a - b ≠ 0`。 -/
theorem refl_formula {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (z : ℂ) :
    refl a b z = z - (2 * phi (a - b) z : ℝ) * (a - b) / ((a - b) * (starRingEnd ℂ) (a - b)) := by
  have h1 := mul_conj_unit ha
  have h2 := mul_conj_unit hb
  have hu : (a - b) * (starRingEnd ℂ) (a - b) ≠ 0 := by
    rw [Complex.mul_conj]; exact_mod_cast (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab)).ne'
  have hphi : ((2 * phi (a - b) z : ℝ) : ℂ) =
      z * (starRingEnd ℂ) (a - b) + (starRingEnd ℂ) z * (a - b) := by
    apply Complex.ext <;> simp [phi, mul_re, mul_im] <;> ring
  have ha' : (starRingEnd ℂ) a = a⁻¹ := eq_inv_of_mul_eq_one_right h1
  have hb' : (starRingEnd ℂ) b = b⁻¹ := eq_inv_of_mul_eq_one_right h2
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
  have hu' : (a - b) * (a⁻¹ - b⁻¹) ≠ 0 := by simpa [map_sub, ha', hb'] using hu
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hinv : a⁻¹ - b⁻¹ ≠ 0 := fun h => hu' (by rw [h, mul_zero])
  rw [hphi, refl]
  simp only [map_sub, ha', hb']
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hu']
  field_simp
  ring

/-- `σ` 把 `S_i` 变成 `S_j`：`σ(S_i x) = S_j(σ x)`。 -/
theorem refl_homothety {a b : ℂ} (ha : ‖a‖ = 1) (r : ℝ) (x : ℂ) :
    refl a b (AffineMap.homothety a r x) = AffineMap.homothety b r (refl a b x) := by
  have h1 := mul_conj_unit ha
  simp only [refl, homothety_apply_complex, map_add, map_mul, map_sub, Complex.conj_ofReal]
  have : a * b * (starRingEnd ℂ) a = b := by rw [mul_comm a b, mul_assoc, h1, mul_one]
  linear_combination (1 - (r : ℂ)) * this

/-- 顶点在反射下仍是顶点。 -/
theorem refl_vtx {n : ℕ} (hn : n ≠ 0) (i j k : Fin n) :
    ∃ k' : Fin n, refl (vtx n i) (vtx n j) (vtx n k) = vtx n k' := by
  have hprim := zeta_prim hn
  have hz : zeta n ^ n = 1 := hprim.pow_eq_one
  have hconj : (starRingEnd ℂ) (zeta n) = zeta n ^ (n - 1) := by
    have h1 := mul_conj_unit (norm_zeta n)
    have : zeta n * zeta n ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hz]
    have hz0 : zeta n ≠ 0 := hprim.ne_zero hn
    exact mul_left_cancel₀ hz0 (h1.trans this.symm)
  refine ⟨⟨(i + j + (n - 1) * k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, ?_⟩
  simp only [refl, vtx, map_pow, hconj, ← pow_mul, ← pow_add]
  rw [← Nat.mod_add_div (i + j + (n - 1) * k) n, pow_add, pow_mul, hz, one_pow, mul_one]
  simp only [Nat.mod_add_div]

end FlakeDust
