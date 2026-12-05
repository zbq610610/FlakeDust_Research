import Mathlib

/-!
# 重叠函数 O = Σ μ(Yₖ) - μ(⋃ Yₖ) 的上下界
-/

open MeasureTheory Set

namespace FlakeDust

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- 下界：对 `i ≠ j`，`μ(Yᵢ ∩ Yⱼ) ≤ Σ μ(Yₖ) - μ(⋃ Yₖ)`。 -/
theorem overlap_ge_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : ι → Set α)
    (hY : ∀ k, MeasurableSet (Y k)) (hfin : ∀ k, μ (Y k) ≠ ⊤) {i j : ι} (hij : i ≠ j) :
    μ.real (Y i ∩ Y j) ≤ ∑ k, μ.real (Y k) - μ.real (⋃ k, Y k) := by
  set rest := (Finset.univ.erase i).erase j
  have hU : (⋃ k, Y k) = (Y i ∪ Y j) ∪ ⋃ k ∈ rest, Y k := by
    ext x; simp only [mem_iUnion, mem_union, rest, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl (Or.inl hk)
      by_cases hkj : k = j
      · subst hkj; exact Or.inl (Or.inr hk)
      exact Or.inr ⟨k, ⟨hkj, hki⟩, hk⟩
    · rintro ((h | h) | ⟨k, _, hk⟩)
      exacts [⟨i, h⟩, ⟨j, h⟩, ⟨k, hk⟩]
  have hfinU : μ (Y i ∪ Y j) ≠ ⊤ := (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(hfin i).lt_top, (hfin j).lt_top⟩) |>.ne
  have h1 : μ.real (⋃ k, Y k) ≤ μ.real (Y i ∪ Y j) + ∑ k ∈ rest, μ.real (Y k) := by
    rw [hU]
    calc μ.real ((Y i ∪ Y j) ∪ ⋃ k ∈ rest, Y k)
        ≤ μ.real (Y i ∪ Y j) + μ.real (⋃ k ∈ rest, Y k) :=
          measureReal_union_le _ _
      _ ≤ μ.real (Y i ∪ Y j) + ∑ k ∈ rest, μ.real (Y k) := by
          gcongr
          exact measureReal_biUnion_finset_le _ _
  have h2 : μ.real (Y i ∪ Y j) + μ.real (Y i ∩ Y j) = μ.real (Y i) + μ.real (Y j) :=
    measureReal_union_add_inter (hY j) (hfin i) (hfin j)
  have h3 : ∑ k, μ.real (Y k) = μ.real (Y i) + μ.real (Y j) + ∑ k ∈ rest, μ.real (Y k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  linarith

/-- 上界（Bonferroni）：`Σ μ(Yₖ) - μ(⋃ Yₖ) ≤ Σₖ Σ_{j ≠ k} μ(Yₖ ∩ Yⱼ)`。 -/
theorem overlap_le_pairs {ι : Type*} [DecidableEq ι] (Y : ι → Set α)
    (hY : ∀ k, MeasurableSet (Y k)) (hfin : ∀ k, μ (Y k) ≠ ⊤) (s : Finset ι) :
    ∑ k ∈ s, μ.real (Y k) - μ.real (⋃ k ∈ s, Y k) ≤
      ∑ k ∈ s, ∑ j ∈ s, (if j = k then 0 else μ.real (Y k ∩ Y j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    set U := ⋃ k ∈ s, Y k with hUdef
    have hUmeas : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ => hY k
    have hUfin : μ U ≠ ⊤ := (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun k _ => (hfin k).lt_top) |>.ne
    have hins : (⋃ k ∈ insert a s, Y k) = Y a ∪ U := by
      simp [hUdef]
    have hUA : μ.real (Y a ∪ U) + μ.real (Y a ∩ U) = μ.real (Y a) + μ.real U :=
      measureReal_union_add_inter hUmeas (hfin a) hUfin
    have hint : μ.real (Y a ∩ U) ≤ ∑ k ∈ s, μ.real (Y a ∩ Y k) := by
      rw [hUdef, inter_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    -- 展开右边
    have hR : ∑ k ∈ insert a s, ∑ j ∈ insert a s, (if j = k then 0 else μ.real (Y k ∩ Y j)) =
        ∑ j ∈ s, μ.real (Y a ∩ Y j) + ∑ k ∈ s, μ.real (Y k ∩ Y a) +
        ∑ k ∈ s, ∑ j ∈ s, (if j = k then 0 else μ.real (Y k ∩ Y j)) := by
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have e1 : ∑ j ∈ s, (if j = a then (0:ℝ) else μ.real (Y a ∩ Y j)) = ∑ j ∈ s, μ.real (Y a ∩ Y j) :=
        Finset.sum_congr rfl fun j hj => if_neg (fun h => ha (by rw [h] at hj; exact hj))
      have e2 : ∑ k ∈ s, ∑ j ∈ insert a s, (if j = k then (0:ℝ) else μ.real (Y k ∩ Y j)) =
          ∑ k ∈ s, μ.real (Y k ∩ Y a) + ∑ k ∈ s, ∑ j ∈ s, (if j = k then 0 else μ.real (Y k ∩ Y j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_insert ha, if_neg (fun h => ha (by rw [h]; exact hk))]
      rw [e1, e2, if_pos rfl]; ring
    have hnn : 0 ≤ ∑ k ∈ s, μ.real (Y k ∩ Y a) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
    rw [hR, hins, Finset.sum_insert ha]
    linarith

end FlakeDust
