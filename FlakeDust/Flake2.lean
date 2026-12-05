import Mathlib
import FlakeDust.Flake

/-!
# G6-c：正 n 边形尘埃满足 (H1)–(H3)
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real

namespace FlakeDust

theorem phi_sub (u x y : ℂ) : phi u (x - y) = phi u x - phi u y := by
  simp [phi, sub_mul]

theorem phi_neg_u (u z : ℂ) : phi (-u) z = -phi u z := by
  simp [phi]

theorem abs_phi_le (u z : ℂ) : |phi u z| ≤ ‖z‖ * ‖u‖ := by
  unfold phi
  calc |(z * (starRingEnd ℂ) u).re| ≤ ‖z * (starRingEnd ℂ) u‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]

theorem phi_smul_add (u p c : ℂ) (t : ℝ) :
    phi u ((t : ℂ) * p + (1 - t : ℝ) * c) = t * phi u p + (1 - t) * phi u c := by
  simp only [phi, add_mul, add_re, mul_assoc, Complex.re_ofReal_mul]

/-- `φ_{a-b}(a) = ‖a-b‖²/2`（单位复数）。 -/
theorem phi_self {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    phi (a - b) a = ‖a - b‖ ^ 2 / 2 := by
  have h1 := mul_conj_unit ha
  have h2 := mul_conj_unit hb
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e1 : a.re * a.re + a.im * a.im = 1 := by
    have := Complex.normSq_apply a; rw [Complex.normSq_eq_norm_sq, ha] at this; linarith
  have e2 : b.re * b.re + b.im * b.im = 1 := by
    have := Complex.normSq_apply b; rw [Complex.normSq_eq_norm_sq, hb] at this; linarith
  simp only [phi, mul_re, conj_re, conj_im, sub_re, sub_im, map_sub]
  nlinarith

/-- `φ_{a-b}(b) = -φ_{a-b}(a)`。 -/
theorem phi_other {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    phi (a - b) b = -phi (a - b) a := by
  have e1 : a.re * a.re + a.im * a.im = 1 := by
    have := Complex.normSq_apply a; rw [Complex.normSq_eq_norm_sq, ha] at this; linarith
  have e2 : b.re * b.re + b.im * b.im = 1 := by
    have := Complex.normSq_apply b; rw [Complex.normSq_eq_norm_sq, hb] at this; linarith
  simp only [phi, mul_re, conj_re, conj_im, sub_re, sub_im, map_sub]
  nlinarith

section

variable {n : ℕ} (hn : 2 ≤ n)
include hn

theorem n_ne_zero : n ≠ 0 := by omega

/-- 对 `u = V i - V j`：`-φ_u(V k) ≥ vmin`。 -/
theorem neg_phi_vtx_ge (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    vmin (vtx n) (vtx n i - vtx n j) ≤ -phi (vtx n i - vtx n j) (vtx n k) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k', hk'⟩ := refl_vtx (n_ne_zero hn) i j k
  rw [← phi_refl (norm_vtx n i) (norm_vtx n j), hk']
  exact Finset.inf'_le _ (Finset.mem_univ k')

/-- 0 在凸包中。 -/
theorem zero_mem_hull : (0 : ℂ) ∈ convexHull ℝ (range (vtx n)) := by
  have hprim := zeta_prim (n_ne_zero hn)
  have hsum : ∑ k : Fin n, vtx n k = 0 := by
    simp only [vtx]
    rw [Fin.sum_univ_eq_sum_range (fun k => zeta n ^ k) n]
    exact hprim.geom_sum_eq_zero (by omega)
  have := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin n))
    (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (by simp; omega) (z := vtx n) (fun k _ => mem_range_self k)
  simpa [Finset.centerMass, hsum] using this

end

end FlakeDust
