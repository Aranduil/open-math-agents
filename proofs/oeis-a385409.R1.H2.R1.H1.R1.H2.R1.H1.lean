import OMAReductions.R_oeis_a385409_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a385409.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a385409.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156356
open Finset OMA.S_oeis_a385409

-- Descending lists selecting r distinct cubes from 1 through n.
private def ways : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | _+1, 0 => {[]}
  | n+1, r+1 => ways n (r+1) ∪ (ways n r).image (List.cons (n+1))

private theorem boundHead {n r x : ℕ} {l : List ℕ}
    (h : x :: l ∈ ways n r) : x ≤ n := by
  induction n generalizing r with
  | zero => cases r <;> simp [ways] at h
  | succ n ih =>
    cases r with
    | zero => simp [ways] at h
    | succ r =>
      rw [ways, mem_union] at h
      rcases h with h | h
      · exact Nat.le.step (ih h)
      · obtain ⟨_, _, eq⟩ := mem_image.mp h
        exact le_of_eq (List.cons.inj eq).1.symm

private theorem addEntry {n r x : ℕ} {l : List ℕ}
    (h : l ∈ ways x r) (hx : x+1 ≤ n) : (x+1) :: l ∈ ways n (r+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ways, mem_union]
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hx) with rfl | ht
    · exact Or.inr (mem_image_of_mem _ h)
    · exact Or.inl (ih ht)

private def cubes (l : List ℕ) := (l.map (fun x => x^3)).sum

private def value (b n r : ℕ) := ∑ l ∈ ways n r, ((2:ℕ)^b) ^ cubes l

private theorem value_step (b n r : ℕ) :
    value b (n+1) (r+1) = value b n (r+1) + (value b n r <<< (b*(n+1)^3)) := by
  have dis : Disjoint (ways n (r+1)) ((ways n r).image (List.cons (n+1))) := by
    apply disjoint_left.mpr
    intro l hl hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact Nat.not_succ_le_self n (boundHead hl)
  unfold value
  rw [ways, sum_union dis, sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
    Nat.shiftLeft_eq, sum_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [cubes, List.map_cons, List.sum_cons, pow_add, pow_mul]
  exact Nat.mul_comm _ _

private def sums (b : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0,0,0,0)
  | n+1 =>
    let r := sums b n
    let d := b*((n+1)^3)
    (r.1 + ((1:ℕ) <<< d), r.2.1 + (r.1 <<< d),
      r.2.2.1 + (r.2.1 <<< d), r.2.2.2 + (r.2.2.1 <<< d))

private theorem sums_spec (b n : ℕ) :
    sums b n = (value b n 1, value b n 2, value b n 3, value b n 4) := by
  induction n with
  | zero => simp [sums, value, ways]
  | succ n ih =>
    have base : value b n 0 = 1 := by cases n <;> simp [value, ways, cubes]
    rw [sums, ih, value_step b n 0, value_step b n 1, value_step b n 2,
      value_step b n 3, base]

private theorem size_spec (n : ℕ) :
    (ways n 4).card = (sums 0 n).2.2.2 := by
  rw [sums_spec]
  simp [value]

private theorem small : (ways 71 4).card < 2^20 := by
  rw [size_spec]
  decide +kernel

private def readAt (k : ℕ) : ℕ :=
  ((sums 20 71).2.2.2 >>> (20*k^2)) % (2^20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem cert : ∀ i : Fin 300, readAt (i.val + 301) < 102 := by
  decide +kernel

private theorem count_le (m k : ℕ) (hi : k^2 < (m+1)^3) :
    solCount k ≤ ((ways m 4).filter (fun l => cubes l = k^2)).card := by
  unfold solCount
  apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ × ℕ => [p.2.2.2, p.2.2.1, p.2.1, p.1])
  · rintro ⟨x,y,z,w⟩ h
    obtain ⟨mem, hxy, hyz, hzw, eq⟩ := mem_filter.mp h
    have hx := (mem_Icc.mp (mem_product.mp mem).1).1
    dsimp only at hxy hyz hzw eq
    have ht : w ≤ m := by
      by_contra! bad
      have a : (m+1)^3 ≤ w^3 := Nat.pow_le_pow_left bad _
      omega
    refine mem_filter.mpr ⟨?_, ?_⟩
    · cases x <;> cases y <;> cases z <;> cases w <;> try omega
      rename_i x y z w
      have base : [] ∈ ways x 0 := by cases x <;> simp [ways]
      exact addEntry (addEntry (addEntry (addEntry base (by omega)) (by omega)) (by omega)) ht
    · simpa [cubes, add_comm, add_left_comm, add_assoc] using eq
  · rintro ⟨x,y,z,w⟩ _ ⟨a,b,c,d⟩ _ h
    simp at h
    aesop


private theorem readDigit {α : Type} (S : Finset α) (w : α → ℕ) (B t : ℕ)
    (hB : S.card < B) :
    ((∑ a ∈ S, B ^ w a) / B ^ t) % B = (S.filter (fun a => w a = t)).card := by
  have pos : 0 < B := Nat.zero_lt_of_lt hB
  have low : (∑ a ∈ S, if w a < t then B ^ w a else 0) < B ^ t := by
    cases t with
    | zero => simp
    | succ k =>
      calc
        _ ≤ ∑ _a ∈ S, B ^ k := by
          apply sum_le_sum
          intro a _
          split
          · exact Nat.pow_le_pow_right pos (by omega)
          · exact Nat.zero_le _
        _ = S.card * B ^ k := by simp
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos pos)
        _ = B ^ (k + 1) := (pow_succ' B k).symm
  have splitPow : (∑ a ∈ S, B ^ w a) =
      (∑ a ∈ S, if w a < t then B ^ w a else 0) +
        B ^ t * ((∑ a ∈ S, if w a = t then 1 else 0) +
          B * (∑ a ∈ S, if t < w a then B ^ (w a - (t + 1)) else 0)) := by
    rw [mul_sum S _ B, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rcases lt_trichotomy (w a) t with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp only [if_neg (not_lt.mpr h.le), if_neg h.ne', if_pos h, zero_add]
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le h]
  rw [splitPow, Nat.add_mul_div_left _ _ (Nat.pow_pos pos), Nat.div_eq_of_lt low,
    zero_add, Nat.add_mul_mod_self_left, sum_boole, Nat.cast_id,
    Nat.mod_eq_of_lt ((card_filter_le _ _).trans_lt hB)]

private theorem coeff (m k : ℕ) (h : (ways m 4).card < 2^20)
    (hi : k^2 < (m+1)^3) :
    solCount k ≤ ((sums 20 m).2.2.2 >>> (20*k^2)) % (2^20) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul, sums_spec]
  change solCount k ≤ value 20 m 4 / (2^20)^(k^2) % (2^20)
  rw [value, readDigit _ _ _ _ h]
  exact count_le m k hi

theorem OMA.solution : OMA.R_oeis_a385409_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k i lo hi _ _ large le _
  have h := cert ⟨k-301, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 301 ≤ k)] at h
  have lt : k^2 < (71+1)^3 := (Nat.pow_le_pow_left hi 2).trans_lt (by decide)
  exact (Nat.not_lt_of_ge (large.trans (le.trans (coeff 71 k small lt))) h).elim
