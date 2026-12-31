import OMAReductions.R_Green14_W_3_25_eq_R1

/-!
# Interval-reversal symmetry (`x ↦ 657 - x`) and endpoint-color split for `W(3, 25) ≤ 656`

Refines `OMA.R_Green14_W_3_25_eq_R1.H2` (`Green14.W 3 25 ≤ 656`) by proving unconditionally:
1. Reversing any 2-coloring `c : Icc 1 656 → Fin 2` via `rev x = 657 - x` preserves all
   monochromatic arithmetic progressions of any positive length `k`.
2. Consequently, any coloring with `c 1 = 1` and `c 656 = 0` reverses to a coloring with
   `cRev 1 = 0`, unconditionally eliminating the asymmetric `(1, 0)` endpoint class.
3. Splits the upper bound `W(3, 25) ≤ 656` into two strictly smaller classes:
   * `H1`: Colorings of `[1, 656]` with red first point (`c 1 = 0`).
   * `H2`: Colorings of `[1, 656]` with both endpoints blue (`c 1 = 1 ∧ c 656 = 1`).
-/

namespace OMA.R_Green14_W_3_25_eq_R1_H2_R1

open Set

private def revPt (x : Icc (1 : ℕ) 656) : Icc (1 : ℕ) 656 :=
  ⟨657 - x.1, by rcases x.2 with ⟨hx1, hx2⟩; constructor <;> omega⟩

private def revEquiv : Icc (1 : ℕ) 656 ≃ Icc (1 : ℕ) 656 where
  toFun := revPt
  invFun := revPt
  left_inv x := Subtype.ext (by rcases x.2 with ⟨hx1, hx2⟩; dsimp [revPt]; omega)
  right_inv x := Subtype.ext (by rcases x.2 with ⟨hx1, hx2⟩; dsimp [revPt]; omega)

private lemma encard_coe_finset (t : Finset (Icc (1 : ℕ) 656)) :
    ({(x : ℕ) | x ∈ t} : Set ℕ).encard = (t.card : ℕ∞) := by
  have heq : ({(x : ℕ) | x ∈ t} : Set ℕ) = Subtype.val '' (t : Set (Icc (1 : ℕ) 656)) := by
    ext z; simp
  rw [heq, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]

private lemma rev_monoAP {k : ℕ} (hk : 0 < k) (c : Icc (1 : ℕ) 656 → Fin 2) (q : Fin 2)
    (h : ∃ s : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, c (revEquiv x) = q) :
    ∃ s' : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s'}).IsAPOfLength k ∧ ∀ x ∈ s', c x = q := by
  classical
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hc⟩ := h
  refine ⟨s.map revEquiv.toEmbedding, ?_, ?_⟩
  · have hlast_mem : a + (k - 1) * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ) := by
      rw [hset]
      refine ⟨k - 1, ?_, by simp⟩
      have : k - 1 < k := by omega
      exact_mod_cast this
    obtain ⟨x_last, _, hx_last⟩ := hlast_mem
    have hleN : a + (k - 1) * d ≤ 656 := by
      have := x_last.2.2
      omega
    have hcard_eq : _root_.ENat.card ↑({(x : ℕ) | x ∈ s.map revEquiv.toEmbedding} : Set ℕ) = k := by
      rw [_root_.ENat.card_coe_set_eq] at hcard ⊢
      rw [encard_coe_finset, Finset.card_map, ← encard_coe_finset]
      exact hcard
    refine ⟨657 - (a + (k - 1) * d), d, hcard_eq, ?_⟩
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hx_in : (x : ℕ) ∈ ({(u : ℕ) | u ∈ s} : Set ℕ) := ⟨x, hx, rfl⟩
      rw [hset] at hx_in
      obtain ⟨i, hi, hxi⟩ := hx_in
      have hik : i < k := by exact_mod_cast hi
      refine ⟨k - 1 - i, ?_, ?_⟩
      · have : k - 1 - i < k := by omega
        exact_mod_cast this
      · have hmul_sub : (k - 1 - i) * d + i * d = (k - 1) * d := by
          rw [← Nat.add_mul, show (k - 1 - i) + i = k - 1 by omega]
        simp only [smul_eq_mul, Equiv.coe_toEmbedding, revEquiv, Equiv.coe_fn_mk, revPt]
        have hxi' : (x : ℕ) = a + i * d := by simpa [smul_eq_mul] using hxi.symm
        rw [hxi']
        omega
    · rintro ⟨j, hj, rfl⟩
      have hjk : j < k := by exact_mod_cast hj
      have hi_mem : a + (k - 1 - j) * d ∈ ({(u : ℕ) | u ∈ s} : Set ℕ) := by
        rw [hset]
        refine ⟨k - 1 - j, ?_, by simp [smul_eq_mul]⟩
        have : k - 1 - j < k := by omega
        exact_mod_cast this
      obtain ⟨x, hx, hxi⟩ := hi_mem
      refine ⟨revEquiv x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      have hmul_sub : (k - 1 - j) * d + j * d = (k - 1) * d := by
        rw [← Nat.add_mul, show (k - 1 - j) + j = k - 1 by omega]
      simp only [smul_eq_mul, revEquiv, Equiv.coe_fn_mk, revPt]
      rw [hxi]
      omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hc x hx

/-- Colorings of `[1, 656]` with red first point (`c 1 = 0`) contain a red 3-AP or a blue 25-AP. -/
def H1 : Prop :=
  ∀ c : Icc (1 : ℕ) 656 → Fin 2, c ⟨1, by decide⟩ = 0 →
    (∃ s : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 25 ∧ ∀ x ∈ s, c x = 1)

/-- Colorings of `[1, 656]` with both endpoints blue (`c 1 = 1 ∧ c 656 = 1`) contain a red 3-AP or
a blue 25-AP. -/
def H2 : Prop :=
  ∀ c : Icc (1 : ℕ) 656 → Fin 2, c ⟨1, by decide⟩ = 1 → c ⟨656, by decide⟩ = 1 →
    (∃ s : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 656),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 25 ∧ ∀ x ∈ s, c x = 1)

theorem main : H1 → H2 → OMA.R_Green14_W_3_25_eq_R1.H2 := by
  intro h1 h2
  change sInf (Green14.mixedMonoAPGuaranteeSet 3 25) ≤ 656
  apply csInf_le (OrderBot.bddBelow _)
  intro c
  have hc1 : c ⟨1, by decide⟩ = 0 ∨ c ⟨1, by decide⟩ = 1 := by omega
  rcases hc1 with h0 | h1_blue
  · exact h1 c h0
  · have hcN : c ⟨656, by decide⟩ = 0 ∨ c ⟨656, by decide⟩ = 1 := by omega
    rcases hcN with hN0 | hN1
    · have hrev0 : (fun x => c (revEquiv x)) ⟨1, by decide⟩ = 0 := by
        dsimp only
        have hpt : revEquiv ⟨1, by decide⟩ = ⟨656, by decide⟩ := Subtype.ext (by decide)
        rw [hpt]
        exact hN0
      rcases h1 (fun x => c (revEquiv x)) hrev0 with hred | hblue
      · exact Or.inl (rev_monoAP (by decide) c 0 hred)
      · exact Or.inr (rev_monoAP (by decide) c 1 hblue)
    · exact h2 c h1_blue hN1

end OMA.R_Green14_W_3_25_eq_R1_H2_R1
