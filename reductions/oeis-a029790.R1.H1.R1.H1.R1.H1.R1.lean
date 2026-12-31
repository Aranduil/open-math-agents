import OMAReductions.R_oeis_a029790_R1_H1_R1_H1_R1
import Mathlib.Tactic.FinCases

-- Reduction oeis-a029790.R1.H1.R1.H1.R1.H1.R1 of step oeis-a029790.R1.H1.R1.H1.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A029790
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6a5d04557fee186bc2b82d9cf35ed2e58c670ad/reductions/oeis-a029790.R1.lean
-- Credit: @physbuzz for the suffix recursion and digit lemmas.

/-!
For each alphabet the first 38 levels of the suffix search are discharged
by a kernel computation split at level 16. Above that cutoff, lift a suffix
x modulo P by a block b*t with four binary decimal places. For P divisible
by 10000 the new cube block is the low four places of

    (x³ div P) + 3*u²*b*t,   where u = x mod 10000.

For each of the five possible u and every carry, this leaves at most
14 choices of t for b = 7 and 15 for b = 8, before applying the square
test. Thus even the worst-case tree per ending has at most 14^r or 15^r
nodes at level r. What remains is a collision in a high part of a power.
-/
namespace OMA.R_oeis_a029790_R1_H1_R1_H1_R1_H1_R1

open OMA.R_oeis_a029790_R1

lemma letters (b : ℕ) (hb : b < 10) (w : List ℕ) (hw : ∀ v ∈ w, v ≤ 1) :
    ∀ j : ℕ, b * Nat.ofDigits 10 w / 10^j % 10 ∈ [0,b] := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : a ≤ 1 := hw a List.mem_cons_self
    have small : b*a < 10 := by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h <;> simp [h,hb]
    intro j
    rw [Nat.ofDigits_cons, Nat.mul_add, mul_left_comm b 10]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h <;> simp [h]
    | succ j =>
      rw [pow_succ, mul_comm _ 10, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt small, zero_add]
      exact ih (fun v h => hw v (List.mem_cons_of_mem _ h)) j

lemma read_block (b n j : ℕ) (hd : ∀ i : ℕ, n / 10^i % 10 ∈ [0,b]) :
    ∃ t ∈ ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ),
      n / 10^j % 10000 = b*t := by
  have expand (i : ℕ) :
      n / 10^(j+i) % 10 = n / 10^j / 10^i % 10 := by rw [Nat.div_div_eq_div_mul,pow_add]
  have digit (i : ℕ) : n / 10^j / 10^i % 10 ∈ [0,b] := by rw [← expand]; exact hd _
  have h0 := digit 0
  have h1 := digit 1
  have h2 := digit 2
  have h3 := digit 3
  norm_num only [pow_zero, Nat.div_one, pow_one, Nat.reducePow,List.mem_cons,List.not_mem_nil,
    or_false] at h0 h1 h2 h3
  have expand4 (x : ℕ) : x%10000 = x%10 + 10*(x/10%10) + 100*(x/100%10) +
      1000*(x/1000%10) := by
    rw [show 10000 = 1000*10 by decide,Nat.mod_mul,show 1000 = 100*10 by decide,
      Nat.mod_mul,show 100 = 10*10 by decide,Nat.mod_mul]
  rw [expand4]
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3
  · exact ⟨0,by decide,by omega⟩
  · exact ⟨1000,by decide,by omega⟩
  · exact ⟨100,by decide,by omega⟩
  · exact ⟨1100,by decide,by omega⟩
  · exact ⟨10,by decide,by omega⟩
  · exact ⟨1010,by decide,by omega⟩
  · exact ⟨110,by decide,by omega⟩
  · exact ⟨1110,by decide,by omega⟩
  · exact ⟨1,by decide,by omega⟩
  · exact ⟨1001,by decide,by omega⟩
  · exact ⟨101,by decide,by omega⟩
  · exact ⟨1101,by decide,by omega⟩
  · exact ⟨11,by decide,by omega⟩
  · exact ⟨1011,by decide,by omega⟩
  · exact ⟨111,by decide,by omega⟩
  · exact ⟨1111,by decide,by omega⟩

/-- The low four places of both powers leave just five possible endings. -/
lemma ending (b n : ℕ) (hb : b ∈ ([7,8] : List ℕ)) (hn : 10^22 ≤ n)
    (hd : ∀ i : ℕ, n / 10^i % 10 ∈ [0,b])
    (hq : ∀ d ∈ [0,b], d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3)) :
    b = 7 ∧ n%10000 ∈ ([77,707,7077] : List ℕ) ∨ b = 8 ∧ n%10000 ∈ ([88,8088] : List ℕ) := by
  obtain ⟨t,ht,he⟩ := read_block b n 0 hd
  rw [pow_zero,Nat.div_one] at he
  have pass (e : ℕ) (he' : e ∈ ([2,3] : List ℕ)) (i : Fin 4) : (b*t)^e / 10^i.val % 10 ∉ [0,b] := by
    have dd : 10^i.val * 10 ∣ 10000 := by
      rw [← pow_succ]
      exact pow_dvd_pow 10 (show i.val+1 ≤ 4 from i.isLt)
    have eqn := congrArg (fun z : ℕ => z / 10^i.val)
      (((Nat.mod_modEq n 10000).pow e).of_dvd dd)
    simp only [Nat.mod_mul_right_div_self, he] at eqn
    rw [eqn]
    have lower : 10^i.val ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show i.val ≤ 22 by omega)).trans hn
    intro bad
    simp at he'
    rcases he' with rfl|rfl
    · exact (hq _ bad).1 (digit_at_mem _ _ (lower.trans (Nat.le_pow (by decide))))
    · exact (hq _ bad).2 (digit_at_mem _ _ (lower.trans (Nat.le_pow (by decide))))
  rw [he]
  have check : ∀ x ∈ ([7,8] : List ℕ),
      ∀ y ∈ ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ),
      (∀ e ∈ ([2,3] : List ℕ), ∀ i : Fin 4, (x*y)^e / 10^i.val % 10 ∉ [0,x]) →
      x = 7 ∧ x*y ∈ ([77,707,7077] : List ℕ) ∨ x = 8 ∧ x*y ∈ ([88,8088] : List ℕ) := by
    decide +kernel
  exact check b hb t ht pass

lemma linear_cube (n p u t : ℕ) (hp : 0 < p) (hd : 10000 ∣ p)
    (hu : n % 10000 = u) (ht : n / p % 10000 = t) :
    n^3 / p % 10000 = ((n%p)^3 / p % 10000 + 3*u^2*t) % 10000 := by
  let x := n%p
  let y := n/p
  have hx : x ≡ u [MOD 10000] := by
    rw [← hu]; exact ((Nat.mod_modEq n p).of_dvd hd).trans (Nat.mod_modEq n 10000).symm
  have hy : y ≡ t [MOD 10000] := by rw [← ht]; exact (Nat.mod_modEq _ _).symm
  have hz : p ≡ 0 [MOD 10000] := Nat.modEq_zero_iff_dvd.mpr hd
  have h : (3*x^2*y + p*(3*x*y^2 + p*y^3)) ≡ 3*u^2*t [MOD 10000] := by
    simpa only [zero_mul, add_zero] using (((hx.pow 2).mul_left 3).mul hy).add
      (hz.mul_right (3*x*y^2 + p*y^3))
  have eq : n^3 = x^3 + p*(3*x^2*y + p*(3*x*y^2 + p*y^3)) := by
    calc
      n^3 = (x+p*y)^3 := congrArg (· ^ 3) (Nat.mod_add_div n p).symm
      _ = _ := by ring
  rw [eq, Nat.add_mul_div_left _ _ hp]
  exact ((Nat.mod_modEq (x^3/p) 10000).symm.add h)

lemma near (n : ℕ) (hn : 0 < n) : ∃ r : ℕ, 10000^r ≤ n ∧ n < 10000^(r+1) := by
  have aux (i : ℕ) (h : n < 10000^(i+1)) : ∃ r : ℕ, 10000^r ≤ n ∧ n < 10000^(r+1) := by
    induction i with
    | zero => exact ⟨0,hn,h⟩
    | succ i ih =>
      by_cases small : n < 10000^(i+1)
      · exact ih small
      · exact ⟨i+1,le_of_not_gt small,h⟩
  apply aux n
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10000) (n+1))).le

set_option maxRecDepth 20000 in
set_option maxHeartbeats 90000000 in
lemma lift38 (b n : ℕ) (hb : b ∈ ([7,8] : List ℕ)) (hn : 10^22 ≤ n)
    (hd : ∀ j : ℕ, n / 10^j % 10 ∈ [0,b])
    (hq : ∀ d ∈ [0,b], d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3)) :
    10^38 ≤ n := by
  let known := ([7,8,77,707] : List ℕ)
  let hit (D : List ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false) (fun _ next a => a != 0 && (D.contains (a%10) || next (a/10)))
  have hit_mem (D : List ℕ) (f a : ℕ) (h : hit D f a = true) :
      ∃ d ∈ D, d ∈ Nat.digits 10 a := by
    induction f generalizing a with
    | zero => exact Bool.noConfusion (show false = true from h)
    | succ f ih =>
      change (a != 0 && (D.contains (a%10) || hit D f (a/10))) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨nz, yes⟩ := h
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero (bne_iff_ne.mp nz))]
      rcases Bool.or_eq_true_iff.mp yes with first | later
      · exact ⟨_, List.contains_iff_mem.mp first, List.mem_cons_self⟩
      · obtain ⟨d,hd,ha⟩ := ih _ later
        exact ⟨d,hd,List.mem_cons_of_mem _ ha⟩
  let scan (D : List ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ next place residue => D.all fun d =>
      let v := residue + place*d
      D.contains (v^2 / place % 10) || D.contains (v^3 / place % 10) ||
        ((hit D 76 (v^2 / (place*10)) || hit D 76 (v^3 / (place*10)) ||
          known.contains v) && next (place*10) v))
  let D := [0,b]
  let frontier (E : List ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [0]
    (fun i prev => prev.flatMap fun x => (E.map (fun d => x + 10^i*d)).filter
      (fun v => !(E.contains (v^2 / 10^i % 10) || E.contains (v^3 / 10^i % 10))))
  have survives (j : ℕ) (lower : 10^j ≤ n) : n % (10^j) ∈ frontier D j := by
    induction j with
    | zero => simp [frontier, Nat.mod_one]
    | succ i ih =>
      have small : 10^i ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ i)).trans lower
      rw [pow_succ]
      refine List.mem_flatMap.mpr ⟨n%10^i,ih small,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · exact List.mem_map.mpr ⟨_,hd i,Nat.mod_mul.symm⟩
      · have noSq : n^2 / 10^i % 10 ∉ D := fun h => (hq _ h).1
          (digit_at_mem i _ (small.trans (Nat.le_pow (by decide))))
        have noCube : n^3 / 10^i % 10 ∉ D := fun h => (hq _ h).2
          (digit_at_mem i _ (small.trans (Nat.le_pow (by decide))))
        simp only [suffix_digit, List.contains_eq_mem, decide_eq_false noSq, decide_eq_false noCube]
        rfl
  have checked : (frontier D 16).all (scan D 22 (10^16)) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have eqn : frontier D 16 = [
        7700007007700707, 70007007700707, 770007007700707, 7770007007700707, 700707007700707,
        7700707007700707, 7770707007700707, 7777777700770077, 70000770770077,
        7070000770770077, 770000770770077, 707000770770077, 700770770077, 7777700770770077,
        70777770770077, 770777770770077, 7007777770770077, 770077707077, 7000770077707077,
        7770770077707077, 7707770077707077, 700070000777077, 7700070000777077, 770000777077,
        7000770000777077, 700770000777077, 7700770000777077, 700000700777077,
        7700000700777077, 70000700777077, 7070000700777077, 7070070700777077, 770070700777077,
        7770070700777077, 770707700777077, 7770707700777077, 7007707700777077,
        7777707700777077, 7700777700777077, 70777700777077, 7707777700777077, 77777700777077,
        7077777700777077, 777777700777077, 7777777700777077] := by
        dsimp only [frontier, D]
        decide +kernel
      rw [eqn]
      apply all_halves 32
      all_goals apply all_halves 16
      all_goals apply all_halves 8
      all_goals apply all_halves 4
      all_goals apply all_halves 2
      all_goals apply all_halves 1
      all_goals dsimp only [D, known, scan, hit]
      all_goals as_aux_lemma => decide +kernel
    · have eqn : frontier D 16 = [
        8800880080008088, 80880080008088, 8080880080008088, 8080880008088, 8008080880008088,
        808080880008088, 8808080880008088, 8088080880008088, 800880880008088,
        8800880880008088, 8880008088, 8880008880008088, 8008880008088, 808008880008088,
        8808008880008088, 8080808880008088, 880808880008088, 808808880008088,
        8808808880008088, 808080008808088, 8808080008808088, 888080008808088, 8888080008808088] := by
        dsimp only [frontier, D]
        decide +kernel
      rw [eqn]
      apply all_halves 16
      all_goals apply all_halves 8
      all_goals apply all_halves 4
      all_goals apply all_halves 2
      all_goals apply all_halves 1
      all_goals dsimp only [D, known, scan, hit]
      all_goals as_aux_lemma => decide +kernel
  have lower16 : 10^16 ≤ n := le_trans (by decide) hn
  have valid := List.all_eq_true.mp checked _ (survives 16 lower16)
  have descend (fuel j : ℕ) (lower : 10^j ≤ n)
      (success : scan D fuel (10^j) (n % (10^j)) = true) :
      n ∈ known ∨ 10^(j+fuel) ≤ n := by
    induction fuel generalizing j with
    | zero => exact Or.inr lower
    | succ f ih =>
      let d := n / 10^j % 10
      let v := n % (10^j * 10)
      have digit : d ∈ D := hd j
      have entry := List.all_eq_true.mp success d digit
      have expand : n % 10^j + 10^j * d = v := Nat.mod_mul.symm
      change (D.contains ((n % 10^j + 10^j*d)^2 / 10^j % 10) ||
        D.contains ((n % 10^j + 10^j*d)^3 / 10^j % 10) ||
        ((hit D 76 ((n % 10^j + 10^j*d)^2 / (10^j*10)) ||
          hit D 76 ((n % 10^j + 10^j*d)^3 / (10^j*10)) || known.contains (n % 10^j + 10^j*d)) &&
        scan D f (10^j*10) (n % 10^j + 10^j*d))) = true at entry
      rw [expand] at entry
      have noSq : (v^2 / 10^j % 10) ∉ D := by
        rw [show v^2 / 10^j % 10 = n^2 / 10^j % 10 from suffix_digit n j 2]
        intro bad
        exact (hq _ bad).1 (digit_at_mem j (n^2) (lower.trans (Nat.le_pow (by decide))))
      have noCube : (v^3 / 10^j % 10) ∉ D := by
        rw [show v^3 / 10^j % 10 = n^3 / 10^j % 10 from suffix_digit n j 3]
        intro bad
        exact (hq _ bad).2 (digit_at_mem j (n^3) (lower.trans (Nat.le_pow (by decide))))
      simp only [List.contains_eq_mem, decide_eq_false noSq, decide_eq_false noCube, Bool.false_or,
        Bool.and_eq_true] at entry
      by_cases short : n < 10^j*10
      · have vn : v = n := Nat.mod_eq_of_lt short
        rw [vn] at entry
        rcases Bool.or_eq_true_iff.mp entry.1 with collision | listed
        · have avoid (e : ℕ) (he : ∀ c ∈ D, c ∉ Nat.digits 10 (n^e)) :
              hit D 76 (n^e / (10^j*10)) ≠ true := by
            intro yes
            obtain ⟨c, inside, seen⟩ := hit_mem D 76 (n^e / (10^j*10)) yes
            apply he c inside
            apply (digits_after (n^e) (j+1)).subset
            simpa only [show 10^(j+1) = 10^j*10 by rw [pow_succ]] using seen
          rcases Bool.or_eq_true_iff.mp collision with sq | cube
          · exact (avoid 2 (fun c hc => (hq _ hc).1) sq).elim
          · exact (avoid 3 (fun c hc => (hq _ hc).2) cube).elim
        · exact Or.inl (of_decide_eq_true listed)
      · simpa only [Nat.succ_add, Nat.add_succ] using ih (j+1) (by simpa [pow_succ] using Nat.le_of_not_gt short)
          (by simpa [pow_succ,v] using entry.2)
  rcases descend 22 16 lower16 valid with small | big
  · simp [known] at small
    norm_num at hn
    omega
  · exact big

/- Three low places settle most cases without examining the thousands carry. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma branch_table (b u c : ℕ) (hc : c < 10000)
    (hu : b = 7 ∧ u ∈ ([77,707,7077] : List ℕ) ∨ b = 8 ∧ u ∈ ([88,8088] : List ℕ)) :
    let blocks := ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ)
    let ok (z : ℕ) := z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b && z / 1000 % 10 != 0 && z / 1000 % 10 != b
    (blocks.filter (fun t => ok (c + 3*u^2*(b*t)))).length ≤ (if b = 7 then 14 else 15) := by
  intro blocks ok
  let low (z : ℕ) := z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b
  let bound := if b = 7 then 14 else 15
  have test : (List.range 1000).all (fun x =>
      decide ((blocks.filter (fun t => low (x + 3*u^2*(b*t)))).length ≤ bound) ||
      (List.range 10).all (fun y =>
        decide ((blocks.filter (fun t => ok (x + 1000*y + 3*u^2*(b*t)))).length ≤ bound))) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
    all_goals dsimp only [blocks,low,bound,ok]
    all_goals as_aux_lemma => decide +kernel
  have h := List.all_eq_true.mp test (c%1000) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rcases Bool.or_eq_true_iff.mp h with cheap | full
  · apply le_trans _ (of_decide_eq_true cheap)
    apply List.Sublist.length_le
    have mono {p q : ℕ → Bool} (l : List ℕ) (imp : ∀ z, p z = true → q z = true) :
        (l.filter p).Sublist (l.filter q) := by
      induction l with
      | nil => exact .slnil
      | cons a l ih =>
        simp only [List.filter_cons]
        by_cases h : p a = true
        · rw [if_pos h,if_pos (imp _ h)]
          exact .cons_cons _ ih
        · rw [if_neg h]
          split
          · exact .cons _ ih
          · exact ih
    apply mono
    intro t ht
    simp only [ok,low,Bool.and_eq_true,bne_iff_ne] at ht ⊢
    omega
  · have passed := List.all_eq_true.mp full (c/1000) (List.mem_range.mpr (by omega))
    rw [Nat.mod_add_div] at passed
    exact of_decide_eq_true passed

lemma check_digits (b j a z : ℕ) (ha : 10^(j+4) ≤ a)
    (hq : ∀ d ∈ [0,b], d ∉ Nat.digits 10 a) (hz : a / 10^j ≡ z [MOD 10000]) :
    (z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b && z / 1000 % 10 != 0 && z / 1000 % 10 != b) = true := by
  have each (i : ℕ) (hi : i < 4) : z / 10^i % 10 ≠ 0 ∧ z / 10^i % 10 ≠ b := by
    have dvd : 10^i * 10 ∣ 10000 := by rw [← pow_succ]; exact pow_dvd_pow 10 (show i+1 ≤ 4 from hi)
    have eq := congrArg (fun x : ℕ => x / 10^i) (hz.of_dvd dvd)
    simp only [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add] at eq
    have mem := digit_at_mem (j+i) a ((Nat.pow_le_pow_right (by decide : 0 < 10)
      (show j+i ≤ j+4 by omega)).trans ha)
    rw [eq] at mem
    exact ⟨fun h => hq _ (by simp : (0 : ℕ) ∈ [0,b]) (h ▸ mem),
      fun h => hq _ (by simp : b ∈ [0,b]) (h ▸ mem)⟩
  have h0 := each 0 (by decide)
  have h1 := each 1 (by decide)
  have h2 := each 2 (by decide)
  have h3 := each 3 (by decide)
  rw [pow_zero,Nat.div_one] at h0
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨h0,h1.1⟩,h1.2⟩,h2.1⟩,h2.2⟩,h3.1⟩,h3.2⟩

lemma length_step (L : List ℕ) (f : ℕ → List ℕ) (k : ℕ)
    (h : ∀ x : ℕ, (f x).length ≤ k) : (L.flatMap f).length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons, Nat.succ_mul]
    have := h a
    omega

/-- At depth r the new tests use only the parts of the powers above
the low 4(r+1) decimal places. Each tree starts at a single fixed ending. -/
def H1 : Prop :=
  ∀ u ∈ ([77,707,7077] : List ℕ),
    let b : ℕ := 7
    let blocks := ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ)
    let ok (z : ℕ) := z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b && z / 1000 % 10 != 0 && z / 1000 % 10 != b
    let grow (P x : ℕ) := ((blocks.filter (fun t => ok (x^3/P%10000 + 3*u^2*(b*t)))).filter
      (fun t => ok ((x+P*(b*t))^2/P))).map (fun t => x+P*(b*t))
    let T : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [u]
      (fun i prev => prev.flatMap (grow (10000^(i+1))))
    (∀ i : ℕ, (T i).length ≤ 14^i) →
    ∀ r : ℕ, 9 ≤ r → ∀ n ∈ T r, 10^38 ≤ n → 10000^r ≤ n →
      ∃ d ∈ [0,b], d ∈ Nat.digits 10 (n^2 / 10000^(r+1)) ∨ d ∈ Nat.digits 10 (n^3 / 10000^(r+1))

/-- The corresponding two trees for the alphabet {0,8}. -/
def H2 : Prop :=
  ∀ u ∈ ([88,8088] : List ℕ),
    let b : ℕ := 8
    let blocks := ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ)
    let ok (z : ℕ) := z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b && z / 1000 % 10 != 0 && z / 1000 % 10 != b
    let grow (P x : ℕ) := ((blocks.filter (fun t => ok (x^3/P%10000 + 3*u^2*(b*t)))).filter
      (fun t => ok ((x+P*(b*t))^2/P))).map (fun t => x+P*(b*t))
    let T : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [u]
      (fun i prev => prev.flatMap (grow (10000^(i+1))))
    (∀ i : ℕ, (T i).length ≤ 15^i) →
    ∀ r : ℕ, 9 ≤ r → ∀ n ∈ T r, 10^38 ≤ n → 10000^r ≤ n →
      ∃ d ∈ [0,b], d ∈ Nat.digits 10 (n^2 / 10000^(r+1)) ∨ d ∈ Nat.digits 10 (n^3 / 10000^(r+1))

/-- With the terminal level fixed, construct the path and certify the size
of every level. Shorter leading groups in n are filled out with zeroes.
The same padding is never used for its powers. -/
lemma path_exists (b u n r : ℕ)
    (hu : b = 7 ∧ u ∈ ([77,707,7077] : List ℕ) ∨ b = 8 ∧ u ∈ ([88,8088] : List ℕ))
    (tailEq : n%10000 = u) (hr : 9 ≤ r) (lo : 10000^r ≤ n) (hi : n < 10000^(r+1))
    (hd : ∀ i : ℕ, n / 10^i % 10 ∈ [0,b])
    (hq : ∀ d ∈ [0,b], d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3)) :
    let blocks := ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ)
    let ok (z : ℕ) := z % 10 != 0 && z % 10 != b && z / 10 % 10 != 0 && z / 10 % 10 != b &&
      z / 100 % 10 != 0 && z / 100 % 10 != b && z / 1000 % 10 != 0 && z / 1000 % 10 != b
    let grow (P x : ℕ) := ((blocks.filter (fun t => ok (x^3/P%10000 + 3*u^2*(b*t)))).filter
      (fun t => ok ((x+P*(b*t))^2/P))).map (fun t => x+P*(b*t))
    let T : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [u]
      (fun i prev => prev.flatMap (grow (10000^(i+1))))
    (∀ i : ℕ, (T i).length ≤ (if b = 7 then 14 else 15)^i) ∧ n ∈ T r := by
  intro blocks ok grow T
  constructor
  · intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      let P := 10000^(i+1)
      have step (x : ℕ) : (grow P x).length ≤ (if b = 7 then 14 else 15) := by
        dsimp only [grow]
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (branch_table b u (x^3/P%10000)
          (Nat.mod_lt _ (by decide)) hu)
      rw [pow_succ]
      exact (length_step (T i) (grow P) _ step).trans (Nat.mul_le_mul_right _ ih)
  · have lower : 10000^(r+1) ≤ n^2 := by
      have h : r+1 ≤ r*2 := by omega
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 10000) h)
        (by rw [pow_mul]; exact Nat.pow_le_pow_left lo 2)
    have inside (i : ℕ) (lim : i ≤ r) : n%10000^(i+1) ∈ T i := by
      induction i with
      | zero =>
        change n%10000 ∈ [u]
        rw [tailEq]
        exact List.mem_cons_self
      | succ i ih =>
        let P := 10000^(i+1)
        have base : 10^(4*(i+1)) = P := by rw [pow_mul]; rfl
        have full : 10^(4*(i+1)+4) ≤ n^2 := by
          rw [pow_add, base]
          change 10000^(i+1) * 10000 ≤ n^2
          rw [← pow_succ]
          exact (Nat.pow_le_pow_right (by decide : 0 < 10000) (Nat.succ_le_succ lim)).trans lower
        obtain ⟨t,ht,he⟩ := read_block b n (4*(i+1)) hd
        rw [base] at he
        have ext : n%P + P*(b*t) = n%(P*10000) := by rw [← he,Nat.mod_mul]
        have cube : ok ((n%P)^3/P%10000 + 3*u^2*(b*t)) = true := by
          apply check_digits b (4*(i+1)) (n^3) _ (full.trans (Nat.pow_le_pow_right
            (lt_of_lt_of_le (by positivity) lo) (by decide))) (fun d h => (hq d h).2)
          rw [base]
          exact linear_cube n P u _ (by unfold P; positivity)
            (dvd_pow_self _ (by omega)) tailEq he
        have square : ok ((n%P + P*(b*t))^2/P) = true := by
          apply check_digits b (4*(i+1)) (n^2) _ full (fun d h => (hq d h).1)
          rw [base, ext]
          have h := congrArg (fun z : ℕ => z / P) ((Nat.mod_modEq n (P*10000)).pow 2).symm
          simpa only [Nat.mod_mul_right_div_self,Nat.ModEq] using h
        rw [pow_succ 10000 (i+1)]
        exact List.mem_flatMap.mpr ⟨n%P,ih (by omega),List.mem_map.mpr ⟨t,
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht,cube⟩,square⟩,ext⟩⟩
    have member := inside r le_rfl
    rwa [Nat.mod_eq_of_lt hi] at member

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1_H1_R1_H1_R1.H1 := by
  intro seven eight b hb w hw hl _ n hn
  have little : b < 10 := by simp at hb; omega
  have hd : ∀ i : ℕ, n / 10^i % 10 ∈ [0,b] := letters _ little _ hw
  by_contra bad
  have hq (d : ℕ) (h : d ∈ [0,b]) : d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3) :=
    ⟨fun h' => bad ⟨d,h,.inl h'⟩,fun h' => bad ⟨d,h,.inr h'⟩⟩
  have lower : 10^22 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10)
    (show 22 ≤ w.length-1 by omega)).trans hn
  have big := lift38 b n hb lower hd hq
  obtain ⟨r,lo,hi⟩ := near n (lt_of_lt_of_le (by decide) lower)
  have hr : 9 ≤ r := by
    by_contra! tooSmall
    exact (lt_irrefl n) (hi.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 10000)
      (show r+1 ≤ 9 by omega)).trans (le_trans (by decide : 10000^9 ≤ 10^38) big)))
  have tail := ending b n hb lower hd hq
  obtain ⟨thin,member⟩ := path_exists b (n%10000) n r tail rfl hr lo hi hd hq
  have collision : ∃ d ∈ [0,b], d ∈ Nat.digits 10 (n^2 / 10000^(r+1)) ∨
      d ∈ Nat.digits 10 (n^3 / 10000^(r+1)) := by
    rcases tail with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact seven _ h thin r hr n member big lo
    · exact eight _ h thin r hr n member big lo
  obtain ⟨d,h,hd'⟩ := collision
  have sub (a : ℕ) : (Nat.digits 10 (a / 10000^(r+1))).Sublist (Nat.digits 10 a) := by
    have eq : 10000^(r+1) = 10^(4*(r+1)) := by rw [pow_mul]; rfl
    rw [eq]
    exact digits_after _ _
  exact hd'.elim (fun h' => (hq d h).1 ((sub _).subset h'))
    (fun h' => (hq d h).2 ((sub _).subset h'))

end OMA.R_oeis_a029790_R1_H1_R1_H1_R1_H1_R1
