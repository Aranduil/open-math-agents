import OMAReductions.R_oeis_a343376_R1_H2_R1_H2_R1

-- Step oeis-a343376.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a343376.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 13 ≤ p → p % 4 = 3 →     ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧       p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s

-- Source: https://lefttosolve.com/r/141704#proofs/oeis-a343376.R1.H2.R1.H1.lean
-- Credit: @sturdy4days (recurrence checker and finite coverage proof for primes up to 300)

/-!
# Entry and exit indices for 25 primes congruent to 3 modulo 4 in (300, 600]

Timothy L. Tiffin, https://oeis.org/A343376 and https://oeis.org/A343456.
Formal statement by max-otc (PR 72604), entry and exit reduction by tarnhold
(PR 179872), finite split by walterreade (receipt 141028).
Prior computations include pRizz's note 1557280 and alternate reduction
(receipt 48717), reporting formal checks through 113 and numerical
verification for every prime below 6733.

The list of queries is ordered by index. Each pair (j,d) asks whether d
divides a(j). The checker advances the recurrence only from the previous
query, carrying the two consecutive terms needed by the next addition.
It starts at (0,1) and runs through index 112600. A separate finite check
matches each prime to two entries in this verified list.
-/

namespace DivisionRuns3Mod4To600

open OMA.S_oeis_a343376

private def advance : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x, y => (x, y)
  | t+1, i, x, y =>
    if Nat.beq (y%(i+1)) 0 then advance t (i+1) y (y/(i+1))
    else advance t (i+1) y (y+x)

private theorem advance_eq (t i : ℕ) :
    advance t i (a i) (a (i+1)) = (a (i+t), a (i+t+1)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have next : a (i+2) =
        if i+1 ∣ a (i+1) then a (i+1)/(i+1) else a (i+1)+a i := by rfl
    simp only [advance, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
    have step := ih (i+1)
    rw [show i+1+t = i+(t+1) by omega] at step
    change advance t (i+1) (a (i+1)) (a (i+2)) = _ at step
    rw [next] at step
    split <;> rename_i h
    · rwa [if_pos h] at step
    · rwa [if_neg h] at step

private def scan : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | (j,d) :: rest, i, x, y =>
    let v := advance (j-i) i x y
    Nat.ble i j && Nat.beq (v.1 % d) 0 && scan rest j v.1 v.2

private theorem sound (l : List (ℕ × ℕ)) (i : ℕ) (h : scan l i (a i) (a (i+1)) = true) :
    ∀ q ∈ l, q.2 ∣ a q.1 := by
  induction l generalizing i with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨j,d⟩ := q
    simp only [scan, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, advance_eq] at h
    obtain ⟨⟨hij,hd⟩,hr⟩ := h
    rw [Nat.add_sub_of_le hij] at hd hr
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact Nat.dvd_of_mod_eq_zero hd
    · exact ih j hr q hm

private def queries : List (ℕ × ℕ) :=
  [(767, 293761), (1532, 1532), (1853, 702287), (2653, 2653),
   (2653, 1451191), (3363, 1974081), (3602, 1768582), (4109, 4109),
   (4376, 4376), (4419, 4419), (5350, 2498450), (6538, 6538),
   (7342, 4192282), (7423, 7423), (7951, 3522293), (8417, 8417),
   (10425, 3825975), (10480, 4852240), (11010, 11010), (11197, 3482267),
   (11507, 11507), (12317, 7377883), (13178, 13178), (13890, 13890),
   (16520, 5468120), (16550, 16550), (19590, 7032810), (20463, 20463),
   (21315, 11147745), (24438, 11705802), (24581, 24581), (25866, 25866),
   (26339, 9139633), (26372, 26372), (28635, 11998065), (30587, 30587),
   (34104, 14698824), (38790, 38790), (40131, 20185893), (41246, 41246),
   (44253, 13585671), (54032, 54032), (72375, 36115125), (74470, 32692330),
   (74850, 74850), (75069, 75069), (86311, 42033457), (92530, 92530),
   (110919, 62447397), (112600, 112600)]

private def runs : List (ℕ × ℕ × ℕ) :=
  [(307, 44253, 54032), (311, 11197, 11507), (331, 16520, 16550),
   (347, 26339, 26372), (359, 19590, 20463), (367, 10425, 11010),
   (379, 1853, 2653), (383, 767, 1532), (419, 28635, 30587),
   (431, 34104, 38790), (439, 74470, 75069), (443, 7951, 8417),
   (463, 10480, 13890), (467, 5350, 6538), (479, 24438, 25866),
   (487, 86311, 92530), (491, 3602, 4419), (499, 72375, 74850),
   (503, 40131, 41246), (523, 21315, 24581), (547, 2653, 4376),
   (563, 110919, 112600), (571, 7342, 7423), (587, 3363, 4109),
   (599, 12317, 13178)]

set_option maxRecDepth 4096 in
private theorem covers : ∀ i : Fin 601, let p := i.val
    300 < p → p % 4 = 3 → p.Prime →
    ∃ e ∈ runs, e.1 = p ∧ 1 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ p ∣ e.2.2 ∧
      (e.2.1,e.2.1*p) ∈ queries ∧ (e.2.2,e.2.2) ∈ queries := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checked : scan queries 0 0 1 = true := by
  decide +kernel

end DivisionRuns3Mod4To600

open DivisionRuns3Mod4To600 in
theorem OMA.solution : OMA.R_oeis_a343376_R1_H2_R1_H2_R1.H1 := by
  intro p lower hp prime _ residue
  obtain ⟨⟨_,r,s⟩, _, _, hr, hrs, hs, qr, qs⟩ :=
    covers ⟨p, Nat.lt_succ_of_le hp⟩ lower residue prime
  have valid := sound queries 0 checked
  exact ⟨r, s, hr, hrs, valid _ qr, hs, valid _ qs⟩
