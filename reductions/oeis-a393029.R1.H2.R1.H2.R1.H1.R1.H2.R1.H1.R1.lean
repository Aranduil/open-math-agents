import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1


/-!
A393029, the consecutive cube obstruction of @sturdy4days. We obtain
the stronger conclusion that no lower or upper endpoint is missing.
The two finite checks have different roles. The first builds the low
interval directly, and the second reuses a fixed table with minimum
exponent five, translating that table by fourth powers. Both use only
integers, bit operations and bounded loops. The proof below handles the
canonical exponent on a leading one, the two sentinel bits, strictness
in both coordinates and the endpoint bounds.

Source: https://oeis.org/A393029 (Alberto Zanoni)
Definitions by @JeremyDevs. The extension lemma is imported from
@sturdy4days, who credits @bjquinn for the original argument.
-/

open OMA.S_oeis_a393029
open OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1 (extend)


-- Minimum exponent four. The largest possible base below 10^9 is 177.
def H1 : Prop :=
  let F := (List.range 26).foldl (fun (G : ℕ → ℕ) j b =>
      (List.range (b-1)).foldl (fun (z : ℕ) i =>
        let w := (i+2)^(29-j)
        if w < 1000000000 then z ||| ((G (i+1) <<< w) % 2^1000000000) else z)
        (G b)) (fun _ => 3)
  ∀ n : ℕ, 250000000 ≤ n → n < 1000000000 → (F 177).testBit n = true

-- Minimum exponent five, followed by a translation with base at least 64.
def H2 : Prop :=
  let F := (List.range 25).foldl (fun (G : ℕ → ℕ) j b =>
      (List.range (b-1)).foldl (fun (z : ℕ) i =>
        let w := (i+2)^(29-j)
        if w < 1000000000 then z ||| ((G (i+1) <<< w) % 2^1000000000) else z)
        (G b)) (fun _ => 3)
  let out := (List.range 146).foldl (fun (z : ℕ) i =>
    z ||| (F 63 <<< (i+64)^4)) 0
  ∀ n : ℕ, 1000000000 ≤ n → n ≤ 1922375000 → out.testBit n = true

-- Recover a contributing term from any union of bitsets.
theorem union_bit (s : List ℕ) (z : ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (s.foldl (fun t i => t ||| f i) z).testBit n = true) :
    z.testBit n = true ∨ ∃ i ∈ s, (f i).testBit n = true := by
  induction s generalizing z with
  | nil => exact .inl h
  | cons i s ih =>
    rcases ih (z ||| f i) h with h | ⟨j,hj,hh⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.imp_right fun hi => ⟨i, by simp, hi⟩
    · exact .inr ⟨j, by simp [hj], hh⟩

theorem scan_bit (cut : ℕ) (s : List ℕ) (z : ℕ) (G : ℕ → ℕ) (e n : ℕ)
    (h : (s.foldl (fun (t : ℕ) i =>
      let w := (i+2)^e
      if w < 1000000000 then t ||| ((G (i+1) <<< w) % 2^cut) else t) z).testBit n = true) :
    z.testBit n = true ∨ ∃ i ∈ s, (i+2)^e ≤ n ∧ (G (i+1)).testBit (n-(i+2)^e) = true := by
  induction s generalizing z with
  | nil => exact .inl h
  | cons i s ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h | ⟨j,hj,hh⟩
    · dsimp only at h
      split at h
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl h
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true] at h
        exact .inr ⟨i, by simp, of_decide_eq_true h.2.1, h.2.2⟩
      · exact .inl h
    · exact .inr ⟨j, by simp [hj], hh⟩

-- Bits 0 and 1 stand for the empty prefix and the optional initial one.
-- Neither is used by itself as an admissible representation.
theorem attach_power (m s e : ℕ) (hs : 2 ≤ s) (he : 2 ≤ e)
    (h : 1 < m → ∃ L, Rep m L ∧ ∀ a ∈ L, a.1 < s ∧ e < a.2) :
    ∃ L, Rep (m+s^e) L ∧ ∀ a ∈ L, a.1 ≤ s ∧ e ≤ a.2 := by
  rcases show m = 0 ∨ m = 1 ∨ 1 < m by omega with h0|h1|hm
  · subst m
    refine ⟨[(s,e)], ?_⟩
    have ne : s ≠ 1 := by omega
    simp [OMA.S_oeis_a393029.Rep, ne, show 0 < s by omega, show 1 < e by omega]
  · subst m
    refine ⟨[(1,e+1),(s,e)], ?_⟩
    simp [OMA.S_oeis_a393029.Rep, show 0 < s by omega, show 1 < s by omega, show 1 ≤ s by omega,
      show 1 < e by omega, show 0 < e by omega]
    rintro x a b M rfl rfl rfl rfl
    rfl
  obtain ⟨L,hL,hb⟩ := h hm
  refine ⟨_,extend hL hm (by omega : 0 < s) (by omega : 1 < e) hb, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact ⟨(hb a ha).1.le,(hb a ha).2.le⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,le_rfl⟩

theorem table_sound (k : ℕ) (hk : k ≤ 26) :
  let F := (List.range k).foldl (fun (G : ℕ → ℕ) j b =>
      (List.range (b-1)).foldl (fun (z : ℕ) i =>
        let w := (i+2)^(29-j)
        if w < 1000000000 then z ||| ((G (i+1) <<< w) % 2^1000000000) else z)
        (G b)) (fun _ => 3)
  ∀ b n : ℕ, 1 < n → (F b).testBit n = true →
    ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ b ∧ 30-k ≤ a.2 := by
  induction k with
  | zero =>
    intro F b n hn h
    change Nat.testBit 3 n = true at h
    have hp : 3 < 2^n := lt_of_lt_of_le (by decide : 3 < 2^2)
      (Nat.pow_le_pow_right (by decide) hn)
    rw [Nat.testBit_lt_two_pow hp] at h
    contradiction
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro b n hn h
    rcases scan_bit 1000000000 _ _ _ _ _ h with hz | ⟨i, hi, hw, hG⟩
    · obtain ⟨L,hL,hb⟩ := ih (by omega) b n hn hz
      exact ⟨L,hL,fun a ha => ⟨(hb a ha).1, by have := (hb a ha).2; omega⟩⟩
    have hi' := List.mem_range.mp hi
    have aux := attach_power (n-(i+2)^(29-k)) (i+2) (29-k) (by omega) (by omega)
    rw [Nat.sub_add_cancel hw] at aux
    obtain ⟨L,hL,hb⟩ := aux (by
      intro hm
      obtain ⟨L,hL,hb⟩ := ih (by omega) (i+1) _ hm hG
      exact ⟨L,hL,fun a ha => by have := hb a ha; omega⟩)
    exact ⟨L,hL,fun a ha => by have := hb a ha; omega⟩

theorem covered (h1 : H1) (h2 : H2) (n : ℕ) (lo : 250000000 ≤ n) (hi : n ≤ 1922375000) :
    ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2 := by
  by_cases h : n < 1000000000
  · obtain ⟨L,hL,hb⟩ := table_sound 26 (by decide) 177 n (by omega) (h1 n lo h)
    exact ⟨L,hL,fun a ha => (hb a ha).2⟩
  have ht := h2 n (by omega) hi
  rcases union_bit _ _ _ _ ht with h0 | ⟨i,_,hx⟩
  · simp at h0
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hx
  have aux := attach_power (n-(i+64)^4) (i+64) 4 (by omega) (by decide)
  rw [Nat.sub_add_cancel hx.1] at aux
  obtain ⟨L,hL,hb⟩ := aux (by
    intro hm
    obtain ⟨L,hL,hb⟩ := table_sound 25 (by decide) 63 _ hm hx.2
    exact ⟨L,hL,fun a ha => by have := hb a ha; omega⟩)
  exact ⟨L,hL,fun a ha => (hb a ha).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 t ha hb
  have hlo : 1000000000 ≤ t^3 := Nat.pow_le_pow_left ha 3
  have hhi : t^3 ≤ 2197000000 := Nat.pow_le_pow_left hb 3
  have emp : {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
      ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
        ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro r ⟨hl,hn,c,_,_,hu,_⟩
    exact hn (covered h1 h2 r (by omega) (by omega))
  rw [emp, Set.ncard_empty]
  omega

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
