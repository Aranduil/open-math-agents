import OMAStatements.S_oeis_a006512

-- Credit: @econman-aristotle
namespace OMA.R_oeis_a006512_R2
open Finset

/-- A cofinal lower bound for the fixed-shift prime-power count. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ,
  let X := 2^(11*k)
  B ≤ X / 2 ∧ 2 * ((2^k+1)*(11*k+1)) <
    ((Ioc (X/2) X).filter (fun n => n+2 ≤ X ∧ n % 17864 = 3 ∧
      IsPrimePow n ∧ IsPrimePow (n+2))).card

/-- A one-variable upper bound; counts proper prime powers, not pairs. -/
def H2 : Prop := ∀ k : ℕ,
  (((range (2^(11*k)+1)).filter (fun n =>
    (n % 17864 = 3 ∨ n % 17864 = 5) ∧ IsPrimePow n ∧ ¬n.Prime))).card ≤
      (2^k+1)*(11*k+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006512.main := by
  intro hpair hpower hf
  obtain ⟨B, hB⟩ := hf.bddAbove
  obtain ⟨k, hk, hmany⟩ := hpair B
  let X : ℕ := 2^(11*k)
  let bad := (range (X+1)).filter (fun n =>
    (n % 17864 = 3 ∨ n % 17864 = 5) ∧ IsPrimePow n ∧ ¬n.Prime)
  let pairs := (Ioc (X/2) X).filter (fun n => n+2 ≤ X ∧ n % 17864 = 3 ∧
    IsPrimePow n ∧ IsPrimePow (n+2))
  change B ≤ X/2 at hk
  change 2 * ((2^k+1)*(11*k+1)) < pairs.card at hmany
  have hbad : bad.card ≤ (2^k+1)*(11*k+1) := hpower k
  have cover : pairs ⊆ bad ∪ bad.image (fun n => n-2) := by
    intro n hn
    obtain ⟨hw, hend, hr, hp, hq⟩ := mem_filter.mp hn
    have hstart := (mem_Ioc.mp hw).1
    by_cases h : n.Prime
    · have h' : ¬(n+2).Prime := by
        intro h'
        have hm : n+2 ∈ OMA.S_oeis_a006512.S :=
          ⟨by have := h.two_le; omega, h', by simpa using h⟩
        have := hB hm
        omega
      have hr' : (n+2) % 17864 = 5 := by rw [Nat.add_mod, hr]
      exact mem_union_right _ (mem_image.mpr ⟨n+2, mem_filter.mpr
        ⟨mem_range.mpr (by omega), Or.inr hr', hq, h'⟩, by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega), Or.inl hr, hp, h⟩)
  have hu := (card_le_card cover).trans (card_union_le _ _)
  have hi : (bad.image (fun n => n-2)).card ≤ bad.card := card_image_le
  omega

end OMA.R_oeis_a006512_R2
