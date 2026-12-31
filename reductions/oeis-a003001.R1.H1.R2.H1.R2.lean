import OMAReductions.R_oeis_a003001_R1_H1_R2

-- Credit: @dchaplinsky
-- Credit: @kumagi for count_2, nonzero_tail and head_digit in the imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373583
-- Related interval counts for arbitrary multipliers: B. Dumitru, Theorem 1.2,
-- https://hexagonmath.org/pdf/2612.03272v1 (no analytic estimate is assumed here).

/-!
Fix u and v. At scale B = 25^n look at a < 625B. Test just the last 2(n+3)
digits for zero once a is large enough. This leaves at most 2(n+3) + 23^(n+3)
choices of a, uniformly in u,v. No test on the remaining digits is used to
select this sample.

H1 and H2 ask for a bounded mean of floor(B/(1+Z)), where Z counts zeros
in a separate band of B digits, padding on the left with zeros. The split separates
digits with pure five-power denominators after cancellation from those retaining
a power of two. A single zero-free product of sufficient size costs B in
one of the two sums. The uniform suffix count makes both budgets o(B).
-/

namespace OMA.R_oeis_a003001_R1_H1_R2_H1_R2
open Finset OMA.S_oeis_a003001 OMA.R_oeis_a003001_R1_H1_R2

/-- The band from B through 2B-1, with a at least 2B. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n u v : ℕ, let B : ℕ := 25^n
    u < 625*B → v < 625*B →
    let k := n+3
    let P := fun a : ℕ => (2:ℕ)^a * 3^u * 7^v
    let T := (range (100^k)).filter (fun x => 4^k ∣ x ∧
      ∀ i ∈ range k, (x % 100^(i+1) / 100^i) % 10 ≠ 0 ∧
        (x % 100^(i+1) / 100^i) / 10 % 10 ≠ 0)
    let A := (range (625*B)).filter (fun a =>
      2*B ≤ a ∧ (a < 2*k ∨ P a % 100^k ∈ T))
    (∑ a ∈ A, B / (1 + ((range B).filter
      (fun i => P a / 10^(B+i) % 10 = 0)).card)) ≤ C * A.card

/-- The band from 2B through 3B-1, with a below 2B. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n u v : ℕ, let B : ℕ := 25^n
    u < 625*B → v < 625*B →
    let k := n+3
    let P := fun a : ℕ => (2:ℕ)^a * 3^u * 7^v
    let T := (range (100^k)).filter (fun x => 4^k ∣ x ∧
      ∀ i ∈ range k, (x % 100^(i+1) / 100^i) % 10 ≠ 0 ∧
        (x % 100^(i+1) / 100^i) / 10 % 10 ≠ 0)
    let A := (range (625*B)).filter (fun a =>
      a < 2*B ∧ (a < 2*k ∨ P a % 100^k ∈ T))
    (∑ a ∈ A, B / (1 + ((range B).filter
      (fun i => P a / 10^(2*B+i) % 10 = 0)).card)) ≤ C * A.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a020665.R1.H1.R2.lean#L76-L85 (via LTS Wiki)
-- Credit: @dchaplinsky
lemma genericFive165 (r y a n : ℕ) (hr : 1 < r) (unit : ¬5 ∣ r)
    (cls : 5 ∣ r-1) (vy : emultiplicity 5 (r-1) = y) :
    r^n ≡ 1 [MOD 5^(y+a)] ↔ 5^a ∣ n := by
  have e := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5)
    (by decide) cls unit n
  rw [one_pow,vy] at e
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero n (Nat.zero_lt_of_lt hr).ne')), pow_dvd_iff_le_emultiplicity,
    e, Nat.cast_add, ENat.add_le_add_iff_left (ENat.natCast_ne_top y),
    pow_dvd_iff_le_emultiplicity]

lemma separate (n u v a b : ℕ) (ha : a < 625 * 25^n) (hb : b < 625 * 25^n)
    (e : (2^a * 3^u * 7^v) % 100^(n+3) = (2^b * 3^u * 7^v) % 100^(n+3)) :
    a = b := by
  have div : 5^(1+(2*n+4)) ∣ 100^(n+3) := by
    have d : 5^2 ∣ 100 := by decide
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd d (n+3))
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have he : 2^a * 3^u * 7^v ≡ 2^b * 3^u * 7^v [MOD 100^(n+3)] := e
  have c := (he.of_dvd div).pow 4
  simp only [mul_pow, ← pow_mul, mul_comm a 4, mul_comm b 4] at c
  rw [pow_mul 2 4, pow_mul 2 4] at c
  have r : 16^a ≡ 16^b [MOD 5^(1+(2*n+4))] := by
    have cp7 := ((by decide : Nat.Coprime 5 7).pow_left (1+(2*n+4))).pow_right (v*4)
    have cp3 := ((by decide : Nat.Coprime 5 3).pow_left (1+(2*n+4))).pow_right (u*4)
    exact Nat.ModEq.cancel_right_of_coprime cp3 (Nat.ModEq.cancel_right_of_coprime cp7 c)
  have step (i j : ℕ) (le : i ≤ j) (hj : j < 625 * 25^n)
      (hr : 16^i ≡ 16^j [MOD 5^(1+(2*n+4))]) : i = j := by
    have hc : 16^(j-i) ≡ 1 [MOD 5^(1+(2*n+4))] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 5 16).pow_left (1+(2*n+4))).pow_right i)
      rw [mul_one, ← pow_add, Nat.add_sub_of_le le]
      exact hr.symm
    have vy : emultiplicity 5 ((16:ℕ)-1) = ((1:ℕ):ℕ∞) :=
      emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have d := (genericFive165 16 1 (2*n+4) (j-i) (by decide) (by decide)
      (by decide) vy).mp hc
    rw [pow_add, pow_mul, mul_comm] at d
    by_contra ne
    have h : 625 * 25^n ≤ j-i := Nat.le_of_dvd (by omega) d
    omega
  rcases le_total a b with l|l
  · exact step a b l hb r
  · exact (step b a l ha r.symm).symm

lemma thin (n u v : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, a < 625 * 25^n ∧ (a < 2*(n+3) ∨
      (2^a * 3^u * 7^v) % 100^(n+3) ∈ (range (100^(n+3))).filter (fun x =>
        4^(n+3) ∣ x ∧ ∀ i ∈ range (n+3), (x % 100^(i+1) / 100^i) % 10 ≠ 0 ∧
        (x % 100^(i+1) / 100^i) / 10 % 10 ≠ 0))) :
    s.card ≤ 2*(n+3) + 23^(n+3) := by
  let t := s.filter (fun a => ¬a < 2*(n+3))
  have sub : s ⊆ range (2*(n+3)) ∪ t := by
    intro a ha
    by_cases h : a < 2*(n+3)
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  apply Nat.add_le_add_left
  refine le_trans ?_ (count_2 (n+3))
  apply card_le_card_of_injOn (fun a => (2^a * 3^u * 7^v) % 100^(n+3))
  · intro a ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact (hs a h).2.resolve_left h'
  · intro a ha b hb eq
    exact separate n u v a b (hs a (mem_filter.mp ha).1).1 (hs b (mem_filter.mp hb).1).1 eq

lemma testSuffix (P a u v k : ℕ) (he : P = 2^a * 3^u * 7^v)
    (hz : p10 P ≠ 0) (long : 100^k ≤ P) :
    a < 2*k ∨ P % 100^k ∈ (range (100^k)).filter (fun x =>
      4^k ∣ x ∧ ∀ i ∈ range k, (x % 100^(i+1) / 100^i) % 10 ≠ 0 ∧
      (x % 100^(i+1) / 100^i) / 10 % 10 ≠ 0) := by
  rcases lt_or_ge a (2*k) with h|h
  · exact Or.inl h
  right
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
  · apply (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 4 ∣ 100) k)).mpr
    rw [he, show (4:ℕ)^k = 2^(2*k) from (pow_mul 2 2 k).symm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _) _
  intro i hi
  have le : i+1 ≤ k := mem_range.mp hi
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ le), pow_succ, Nat.mod_mul_right_div_self]
  have lo : 100 ≤ P / 100^i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) le).trans long)
  have nz : p10 (P / 100^i) ≠ 0 := by
    rw [show (100:ℕ)^i = 10^(2*i) from (pow_mul 10 2 i).symm]
    apply nonzero_tail hz
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 100) (Nat.le_of_lt le)).trans long
  have e0 := head_digit nz
  have e1 := head_digit (nonzero_tail nz 1 (by norm_num; omega))
  norm_num at e1
  omega

lemma squeeze (C n : ℕ) (big : 23 * (C * (6 + 23^3)) < 2*n+23) :
    C * (2*(n+3) + 23^(n+3)) < 25^n := by
  have lin : n+1 ≤ 23^n := by
    clear big
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have bern : (2*n+23)*23^n ≤ 23 * 25^n := by
    clear big lin
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.zero_le (n*23^n)]
  have lt := Nat.mul_lt_mul_of_pos_right big (show 0 < (23:ℕ)^n by positivity)
  have bound : 2*(n+3)+23^(n+3) ≤ (6+23^3)*23^n := by
    rw [pow_add]
    omega
  nlinarith [Nat.mul_le_mul_left C bound]

lemma window (u v a B w C : ℕ) (s : Finset ℕ) (ha : a ∈ s)
    (long : 10^(w+B) ≤ 2^a * 3^u * 7^v) (small : C*s.card < B)
    (avg : (∑ b ∈ s, B / (1 + ((range B).filter
      (fun i => (2^b * 3^u * 7^v) / 10^(w+i) % 10 = 0)).card)) ≤ C * s.card) :
    p10 (2^a * 3^u * 7^v) = 0 := by
  by_contra hn
  have empty : ((range B).filter
      (fun i => (2^a * 3^u * 7^v) / 10^(w+i) % 10 = 0)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hl,hd⟩ := mem_filter.mp hi
    exact head_digit (nonzero_tail hn (w+i)
      ((Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (mem_range.mp hl).le w)).trans long)) hd
  have one := (single_le_sum (f := fun b : ℕ => B / (1 + ((range B).filter
      (fun i => (2^b * 3^u * 7^v) / 10^(w+i) % 10 = 0)).card))
      (fun _ _ => Nat.zero_le _) ha).trans avg
  rw [empty,card_empty,add_zero,Nat.div_one] at one
  exact (Nat.not_lt_of_ge one) small

lemma longEnough (a u v B : ℕ) (lo : 25*B ≤ max a (max u v)) :
    10^(3*B) ≤ 2^a * 3^u * 7^v := by
  have h : 10^(3*B) ≤ 2^(25*B) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) B
  refine h.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans ?_)
  have mono : Monotone (fun i : ℕ => (2:ℕ)^i) := fun _ _ e =>
    Nat.pow_le_pow_right (by decide) e
  rw [show (2:ℕ)^max a (max u v) = max (2^a) (2^max u v) from mono.map_max,
    show (2:ℕ)^max u v = max (2^u) (2^v) from mono.map_max, max_le_iff, max_le_iff]
  have h1 : 2^a ≤ 2^a * 3^u := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : 3^u ≤ 2^a * 3^u := Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 2^a * 3^u ≤ 2^a * 3^u * 7^v := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨h1.trans h3, (Nat.pow_le_pow_left (by decide : 2 ≤ 3) u).trans (h2.trans h3),
    (Nat.pow_le_pow_left (by decide : 2 ≤ 7) v).trans (Nat.le_mul_of_pos_left _ (by positivity))⟩

/-- The two estimates would bound all zero-free products in this semigroup,
including those for which no upper bound on persistence is assumed. -/
theorem finiteProducts (h1 : H1) (h2 : H2) :
    ∃ N : ℕ, ∀ a u v : ℕ, p10 (2^a * 3^u * 7^v) ≠ 0 → 2^a * 3^u * 7^v ≤ N := by
  obtain ⟨C,hC⟩ := h1
  obtain ⟨D,hD⟩ := h2
  let L := 23*((C+D)*(6+23^3)) + 3
  let M := 25^(L+1)
  refine ⟨2^M * 3^M * 7^M, ?_⟩
  intro a u v nz
  let z := max a (max u v)
  by_cases sm : z < M
  · have all : a ≤ M ∧ u ≤ M ∧ v ≤ M := by
      unfold z at sm
      omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) all.1)
      (Nat.pow_le_pow_right (by decide) all.2.1)) (Nat.pow_le_pow_right (by decide) all.2.2)
  have hl : L+1 ≤ Nat.log 25 z := Nat.le_log_of_pow_le (by decide) (Nat.le_of_not_gt sm)
  let n := Nat.log 25 z - 1
  have hn : L ≤ n := by unfold n; omega
  have logeq : Nat.log 25 z = n+1 := by unfold n; omega
  let B := 25^n
  have lo : 25*B ≤ z := by
    have hz : z ≠ 0 := by
      have : 0 < M := by unfold M; positivity
      omega
    have e := Nat.pow_log_le_self 25 hz
    rw [logeq,pow_succ'] at e
    exact e
  have hi : z < 625*B := by
    have e := Nat.lt_pow_succ_log_self (by decide : 1 < 25) z
    rw [logeq,Nat.succ_eq_add_one,pow_succ',pow_succ',← mul_assoc] at e
    exact e
  have sz : a < 625*B ∧ u < 625*B ∧ v < 625*B := by unfold z at hi; omega
  have long := longEnough a u v B lo
  have large : 2*(n+3) ≤ 3*B := by
    have e : 2*(n+3) ≤ 3*25^n ∨ n = 0 := by
      clear * - n
      induction n with
      | zero => exact Or.inr rfl
      | succ n ih =>
        rw [pow_succ]
        have : 0 < (25:ℕ)^n := by positivity
        omega
    unfold L at hn
    exact e.resolve_right (by omega)
  have suff := testSuffix _ a u v (n+3) rfl nz (by
    rw [show (100:ℕ)^(n+3) = 10^(2*(n+3)) from (pow_mul 10 2 _).symm]
    exact (Nat.pow_le_pow_right (by decide) large).trans long)
  have bc := squeeze C n (by unfold L at hn; omega)
  have bd := squeeze D n (by unfold L at hn; omega)
  exfalso
  apply nz
  rcases le_or_gt (2*B) a with high|low
  · refine window u v a B B C _ ?_ ?_ ?_ (hC n u v sz.2.1 sz.2.2)
    · exact mem_filter.mpr ⟨mem_range.mpr sz.1, high, suff⟩
    · exact (Nat.pow_le_pow_right (by decide : 0 < 10) (show B+B ≤ 3*B by omega)).trans long
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left C (thin n u v _ ?_)) bc
      intro b hb
      obtain ⟨h,_,hs⟩ := mem_filter.mp hb
      exact ⟨mem_range.mp h,hs⟩
  · refine window u v a B (2*B) D _ ?_ ?_ ?_ (hD n u v sz.2.1 sz.2.2)
    · exact mem_filter.mpr ⟨mem_range.mpr sz.1, low, suff⟩
    · rw [show 2*B+B = 3*B by omega]
      exact long
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left D (thin n u v _ ?_)) bd
      intro b hb
      obtain ⟨h,_,hs⟩ := mem_filter.mp hb
      exact ⟨mem_range.mp h,hs⟩

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H1_R2.H1 := by
  intro h1 h2
  obtain ⟨N,hN⟩ := finiteProducts h1 h2
  refine ⟨N, ?_⟩
  intro j h _ r _ P hp h10 _
  obtain ⟨a,u,v,he,_⟩ := hp
  rw [he] at h10 ⊢
  exact hN a u v (by omega)

end OMA.R_oeis_a003001_R1_H1_R2_H1_R2

