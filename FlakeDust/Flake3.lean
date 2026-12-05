import Mathlib
import FlakeDust.Flake2

/-!
# G6-d：分离、正间隙，以及正 n 边形尘埃的主定理
-/

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real

namespace FlakeDust

variable {n : ℕ} [NeZero n]

/-- 半间隙 `G_ij = r·min_k φ_u(V k) + (1-r)·φ_u(V i)`，`u = V i - V j`。 -/
noncomputable def halfGap (n : ℕ) [NeZero n] (r : ℝ) (i j : Fin n) : ℝ :=
  r * vmin (vtx n) (vtx n i - vtx n j) + (1 - r) * phi (vtx n i - vtx n j) (vtx n i)

variable (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
  (F : Set ℂ) (hFc : IsCompact F) (hFne : F.Nonempty) (hF : F = ⋃ i, piece (vtx n) r F i)
include hn hr0 hr1 hFc hFne hF

theorem sep_i (i j : Fin n) : ∀ z ∈ piece (vtx n) r F i,
    halfGap n r i j ≤ phi (vtx n i - vtx n j) z := by
  rintro _ ⟨w, hw, rfl⟩
  rw [phi_homothety, halfGap]
  have := phi_ge_vmin (vtx n) r F hr0 hr1 hFc hFne hF (vtx n i - vtx n j) w hw
  nlinarith

theorem sep_j (i j : Fin n) (hij : i ≠ j) : ∀ z ∈ piece (vtx n) r F j,
    phi (vtx n i - vtx n j) z ≤ -halfGap n r i j := by
  rintro _ ⟨w, hw, rfl⟩
  rw [phi_homothety, halfGap, phi_other (norm_vtx n i) (norm_vtx n j)]
  set u := vtx n i - vtx n j
  have h1 := phi_ge_vmin (vtx n) r F hr0 hr1 hFc hFne hF (-u) w hw
  rw [phi_neg_u] at h1
  have h2 : vmin (vtx n) u ≤ vmin (vtx n) (-u) := by
    apply Finset.le_inf'
    intro k _
    rw [phi_neg_u]
    exact neg_phi_vtx_ge hn i j hij k
  nlinarith

theorem dist_ge_gap (i j : Fin n) (hij : i ≠ j) :
    ∀ x ∈ piece (vtx n) r F i, ∀ y ∈ piece (vtx n) r F j,
      2 * halfGap n r i j / ‖vtx n i - vtx n j‖ ≤ dist x y := by
  intro x hx y hy
  have hu : 0 < ‖vtx n i - vtx n j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (vtx_injective (NeZero.ne n) h))
  have h1 := sep_i hn hr0 hr1 F hFc hFne hF i j x hx
  have h2 := sep_j hn hr0 hr1 F hFc hFne hF i j hij y hy
  have h3 := abs_phi_le (vtx n i - vtx n j) (x - y)
  rw [phi_sub] at h3
  rw [div_le_iff₀ hu, dist_eq_norm]
  linarith [le_abs_self (phi (vtx n i - vtx n j) x - phi (vtx n i - vtx n j) y)]

/-- 凸包 `K` 与第一代小多边形。 -/
noncomputable def hull (n : ℕ) : Set ℂ := convexHull ℝ (range (vtx n))

omit hFc hFne hF in
/-- **不相交 ⇒ 正间隙。** -/
theorem halfGap_pos (i j : Fin n) (hij : i ≠ j)
    (hdisj : Disjoint (AffineMap.homothety (vtx n i) r '' hull n)
      (AffineMap.homothety (vtx n j) r '' hull n)) : 0 < halfGap n r i j := by
  by_contra hG
  push_neg at hG
  set a := vtx n i; set b := vtx n j; set u := a - b
  have ha := norm_vtx n i; have hb := norm_vtx n j
  have hab : a ≠ b := fun h => hij (vtx_injective (NeZero.ne n) h)
  -- 达到最小值的顶点
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => phi u (vtx n k)
  set p := AffineMap.homothety a r (vtx n k0)
  set c := AffineMap.homothety a r 0
  have hp : p ∈ AffineMap.homothety a r '' hull n := ⟨_, subset_convexHull ℝ _ (mem_range_self k0), rfl⟩
  have hc : c ∈ AffineMap.homothety a r '' hull n := ⟨_, zero_mem_hull hn, rfl⟩
  have hφp : phi u p = halfGap n r i j := by
    simp only [p, phi_homothety, halfGap]; rw [← hk0]; rfl
  have hφa : 0 < phi u a := by
    rw [phi_self ha hb]; have := norm_pos_iff.mpr (sub_ne_zero.mpr hab); positivity
  have hφc : phi u c = (1 - r) * phi u a := by
    simp only [c, phi_homothety]; simp [phi]
  have hφc_pos : 0 < phi u c := by rw [hφc]; nlinarith
  -- 线段上 φ = 0 的点
  set t := phi u c / (phi u c - phi u p)
  have hden : 0 < phi u c - phi u p := by linarith
  have ht0 : 0 ≤ t := div_nonneg hφc_pos.le hden.le
  have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
  set z := (t : ℂ) * p + ((1 - t : ℝ) : ℂ) * c
  have hconv : Convex ℝ (AffineMap.homothety a r '' hull n) :=
    (convex_convexHull ℝ _).affine_image _
  have hz : z ∈ AffineMap.homothety a r '' hull n := by
    have := hconv hp hc ht0 (by linarith : 0 ≤ 1 - t) (by ring)
    simpa [z, Complex.real_smul] using this
  have hne : phi u c - phi u p ≠ 0 := hden.ne'
  have hφz : phi u z = 0 := by
    rw [phi_smul_add]; simp only [t]; field_simp; ring
  -- 反射
  have hzfix : refl a b z = z := by
    rw [refl_formula ha hb hab, hφz]; simp
  obtain ⟨x, hx, hxz⟩ := hz
  have hreflx : refl a b x ∈ hull n := by
    let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℝ (a * b)).comp Complex.conjAe.toLinearMap
    have hL : ∀ w, L w = refl a b w := fun w => by simp [L, refl]; ring
    have himg : L '' hull n ⊆ hull n := by
      rw [hull, LinearMap.image_convexHull]
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      obtain ⟨k', hk'⟩ := refl_vtx (NeZero.ne n) i j k
      rw [hL, hk']
      exact subset_convexHull ℝ _ (mem_range_self k')
    have := himg ⟨x, hx, rfl⟩
    rwa [hL] at this
  have hmem : z ∈ AffineMap.homothety b r '' hull n := by
    rw [← hzfix, ← hxz, refl_homothety ha]
    exact ⟨_, hreflx, rfl⟩
  exact Set.disjoint_left.mp hdisj ⟨x, hx, hxz⟩ hmem

end FlakeDust
