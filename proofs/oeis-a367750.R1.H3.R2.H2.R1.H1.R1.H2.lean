import OMAReductions.R_oeis_a367750_R1_H3_R2_H2_R1_H1_R1

-- Step oeis-a367750.R1.H3.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a367750.R1.H3.R2.H2.R1.H1.R1
-- Credit: @AmbiguousBazooka

namespace OMA.Proof_oeis_a367750_H2

open OMA.S_oeis_a367750

def hasBit (s k : ℕ) : Bool := (s / 2 ^ k) % 2 == 1

def addBit (s v : ℕ) : ℕ := if hasBit s v then s else s + 2 ^ v

inductive BitTree
  | leaf (w : ℕ)
  | node (l r : BitTree)

def BitTree.has : BitTree → ℕ → Bool
  | leaf w, k => hasBit w k
  | node l r, k => if k % 2 == 0 then l.has (k / 2) else r.has (k / 2)

def BitTree.add : BitTree → ℕ → BitTree
  | leaf w, k => leaf (addBit w k)
  | node l r, k => if k % 2 == 0 then node (l.add (k / 2)) r else node l (r.add (k / 2))

def emptyTree : BitTree :=
  let t0 := BitTree.leaf 0
  let t1 := BitTree.node t0 t0
  let t2 := BitTree.node t1 t1
  let t3 := BitTree.node t2 t2
  let t4 := BitTree.node t3 t3
  BitTree.node t4 t4

def initTree : BitTree := (emptyTree.add 1).add 2

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

def witnessPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n < p * p ∨ n % p ≠ 0))

def checkMults (seen : BitTree) (p : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => if m == 0 then true else seen.has (m * p) && checkMults seen p m

def checkLnm (seen : BitTree) (p v : ℕ) : Bool :=
  decide (0 < v) && decide (0 < p) && (v % p == 0) && !(seen.has v) && checkMults seen p (v / p)

def findSpnd (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => if n % q != 0 then q else findSpnd n qs

def checkOneStep (i j : ℕ) (seen : BitTree) (v : ℕ) : Bool :=
  decide (v < 1444) &&
  let pi := isPrimeSmall i
  let pj := isPrimeSmall j
  if pi && !pj then
    if j % i == 0 then v == i * j else checkLnm seen i v
  else if pj && !pi then
    if i % j == 0 then v == i * j else checkLnm seen j v
  else
    let q := findSpnd (i * j) tinyPrimes
    (q != 0) && checkLnm seen q v

def checkGoal (i j : ℕ) (seen : BitTree) : Bool :=
  isPrimeSmall i || isPrimeSmall j ||
  witnessPrimes.any (fun r => seen.has r && ((i * j) % r != 0)) ||
  witnessPrimes.any (fun q =>
    !(seen.has q) &&
    witnessPrimes.all (fun r => decide (q ≤ r) || seen.has r) &&
    (j % q != 0))

def verify (i j : ℕ) (seen : BitTree) : List ℕ → Bool
  | [] => checkGoal i j seen
  | v :: rest =>
    checkGoal i j seen && checkOneStep i j seen v && verify j v (seen.add v) rest

def GoalAt (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma list_reverse_getD_second_last (l : List ℕ) (h : 2 ≤ l.length) :
    l.reverse.getD (l.length - 2) 0 = l.tail.headD 0 := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | x :: y :: t =>
    simp [List.reverse_cons, List.getD_eq_getElem?_getD]

lemma list_reverse_getD_last (l : List ℕ) (h : 1 ≤ l.length) :
    l.reverse.getD (l.length - 1) 0 = l.headD 0 := by
  match l with
  | [] => simp at h
  | x :: t =>
    simp [List.reverse_cons, List.getD_eq_getElem?_getD]

lemma a_succ_eq (k : ℕ) : a (k + 1) = (terms k).tail.headD 0 := by
  unfold a
  have hlen := terms_length k
  have h := list_reverse_getD_second_last (terms k) (by omega)
  simp only [Nat.add_sub_cancel, hlen] at h ⊢
  exact h

lemma a_succ_succ_eq (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  have hlen := terms_length k
  have h1 : (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
    simp [terms]
  have h2 : ((terms k).reverse ++ [next (terms k)]).getD (k + 1) 0 =
      (terms k).reverse.getD (k + 1) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    simp [hlen]
  have h3 := list_reverse_getD_last (terms k) (by omega)
  have hk : k + 2 - 1 = k + 1 := by omega
  rw [hk, h1, h2]
  simpa [hlen] using h3

lemma hasBit_eq_true_iff (s k : ℕ) : hasBit s k = true ↔ (s / 2 ^ k) % 2 = 1 := by
  simp [hasBit]

lemma hasBit_eq_false_iff (s k : ℕ) : hasBit s k = false ↔ (s / 2 ^ k) % 2 = 0 := by
  simp only [hasBit, beq_eq_false_iff_ne, ne_eq]
  omega

lemma hasBit_add_pow_of_false {s v x : ℕ} (hv : hasBit s v = false) :
    hasBit (s + 2 ^ v) x = (decide (x = v) || hasBit s x) := by
  have hv0 : (s / 2 ^ v) % 2 = 0 := (hasBit_eq_false_iff s v).mp hv
  rcases lt_trichotomy x v with hlt | rfl | hgt
  · have hne : x ≠ v := Nat.ne_of_lt hlt
    have hv_eq : 2 ^ v = 2 ^ x * (2 * 2 ^ (v - x - 1)) := by
      have h1 : v = x + (1 + (v - x - 1)) := by omega
      conv_lhs => rw [h1]
      rw [pow_add, pow_add, pow_one]
    have hdiv : (s + 2 ^ v) / 2 ^ x = s / 2 ^ x + 2 * 2 ^ (v - x - 1) := by
      rw [hv_eq, Nat.add_mul_div_left _ _ (by positivity)]
    simp only [hne, decide_false, Bool.false_or, hasBit, hdiv]
    have hmod : (s / 2 ^ x + 2 * 2 ^ (v - x - 1)) % 2 = (s / 2 ^ x) % 2 := by omega
    rw [hmod]
  · simp only [decide_true, Bool.true_or, hasBit_eq_true_iff]
    rw [Nat.add_div_right s (by positivity)]
    omega
  · have hne : x ≠ v := Nat.ne_of_gt hgt
    simp only [hne, decide_false, Bool.false_or, hasBit]
    have hdiv_eq : (s + 2 ^ v) / 2 ^ x = s / 2 ^ x := by
      set m := 2 ^ (v + 1)
      have hm_eq : m = 2 ^ v * 2 := pow_succ 2 v
      have hx_eq : 2 ^ x = m * 2 ^ (x - (v + 1)) := by
        have h1 : x = (v + 1) + (x - (v + 1)) := by omega
        conv_lhs => rw [h1]
        rw [pow_add]
      have hsm_lt : s % m < 2 ^ v := by
        have h1 : s = 2 ^ v * (2 * (s / m)) + s % m := by
          rw [← mul_assoc, ← hm_eq]
          exact (Nat.div_add_mod s m).symm
        have h2 : s / 2 ^ v = 2 * (s / m) + (s % m) / 2 ^ v := by
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div (by positivity)]
        have h3 : (s % m) < 2 ^ v * 2 := by
          rw [← hm_eq]
          exact Nat.mod_lt s (by positivity)
        have h4 : (s % m) / 2 ^ v < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          linarith
        have h5 : (s % m) / 2 ^ v = 0 := by
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h4] at hv0
          exact hv0
        exact (Nat.div_eq_zero_iff.mp h5).resolve_left (by positivity)
      set r := s % 2 ^ x
      have hr_mod : r % m = s % m := by
        have hdvd : m ∣ 2 ^ x := ⟨2 ^ (x - (v + 1)), hx_eq⟩
        exact Nat.mod_mod_of_dvd s hdvd
      have hr_lt : r < 2 ^ x := Nat.mod_lt s (by positivity)
      have hr_div_lt : r / m < 2 ^ (x - (v + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        linarith
      have hr_add_lt : r + 2 ^ v < 2 ^ x := by
        have hrm : r = m * (r / m) + r % m := (Nat.div_add_mod r m).symm
        have hstep : m * (r / m + 1) ≤ m * 2 ^ (x - (v + 1)) :=
          Nat.mul_le_mul_left m hr_div_lt
        linarith
      have hs_eq : s + 2 ^ v = 2 ^ x * (s / 2 ^ x) + (r + 2 ^ v) := by
        have := Nat.div_add_mod s (2 ^ x)
        omega
      rw [hs_eq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]
    rw [hdiv_eq]

lemma hasBit_addBit {s v x : ℕ} :
    hasBit (addBit s v) x = true ↔ x = v ∨ hasBit s x = true := by
  unfold addBit
  cases h : hasBit s v
  · simp [hasBit_add_pow_of_false h]
  · simp only [ite_true]
    constructor
    · intro hx; exact Or.inr hx
    · intro hx; rcases hx with rfl | hx <;> assumption

lemma BitTree.has_add (t : BitTree) :
    ∀ v x, (t.add v).has x = true ↔ x = v ∨ t.has x = true := by
  induction t with
  | leaf w => intro v x; exact hasBit_addBit
  | node l r ihl ihr =>
    intro v x
    cases hv : (v % 2 == 0) <;> cases hx : (x % 2 == 0)
    · simp only [BitTree.add, BitTree.has, hv, hx, Bool.false_eq_true, ite_false, ihr]
      have hxv : x = v ↔ x / 2 = v / 2 := by simp at hv hx; omega
      rw [hxv]
    · simp only [BitTree.add, BitTree.has, hv, hx, Bool.false_eq_true, ite_false, ite_true]
      have hne : x ≠ v := by simp at hv hx; omega
      simp [hne]
    · simp only [BitTree.add, BitTree.has, hv, hx, Bool.false_eq_true, ite_false, ite_true]
      have hne : x ≠ v := by simp at hv hx; omega
      simp [hne]
    · simp only [BitTree.add, BitTree.has, hv, hx, ite_true, ihl]
      have hxv : x = v ↔ x / 2 = v / 2 := by simp at hv hx; omega
      rw [hxv]

lemma hasBit_zero (k : ℕ) : hasBit 0 k = false := by
  simp [hasBit]

lemma emptyTree_has (x : ℕ) : emptyTree.has x = false := by
  have h0 : ∀ k, (BitTree.leaf 0).has k = false := fun k => hasBit_zero k
  have hnode : ∀ {t : BitTree}, (∀ k, t.has k = false) → ∀ k, (BitTree.node t t).has k = false := by
    intro t ht k
    simp only [BitTree.has]
    split_ifs <;> exact ht (k / 2)
  exact hnode (hnode (hnode (hnode (hnode h0)))) x

lemma initTree_has (x : ℕ) : x ∈ ([2, 1] : List ℕ) ↔ initTree.has x = true := by
  simp only [initTree, BitTree.has_add, emptyTree_has, Bool.false_eq_true, or_false,
    List.mem_cons, List.not_mem_nil]

lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

lemma prime_le_37_mem : ∀ q : Fin 38, q.val.Prime → q.val ∈ smallPrimes := by decide

lemma isPrimeSmall_iff {n : ℕ} (hn : n < 1444) : isPrimeSmall n = true ↔ n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    set q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hdvd : q ∣ n := Nat.minFac_dvd n
    have hsq : q * q ≤ n := by
      have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      linarith [sq q]
    have hq38 : q < 38 := by nlinarith
    have hmem : q ∈ smallPrimes := prime_le_37_mem ⟨q, hq38⟩ hq
    have hcase := hall q hmem
    have hmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hpmem
    have hpp : p.Prime := smallPrimes_prime p hpmem
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      have hple : p * p ≤ n := by omega
      have hplt : p < n := by nlinarith [hpp.two_le]
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · exact hpp.ne_one h1
      · omega

lemma checkMults_sound {seen : BitTree} {p : ℕ} :
    ∀ n, checkMults seen p n = true → ∀ m, 1 ≤ m → m < n → seen.has (m * p) = true := by
  intro n
  induction n with
  | zero => intro _ m hm1 hm0; omega
  | succ n ih =>
    intro h m hm1 hmlt
    cases n with
    | zero => omega
    | succ n' =>
      rw [checkMults] at h
      simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, Bool.and_eq_true] at h
      by_cases hmeq : m = n' + 1
      · rw [hmeq]; exact h.1
      · exact ih h.2 m hm1 (by omega)

lemma checkLnm_sound {l : List ℕ} {seen : BitTree} {p v : ℕ}
    (hseen : ∀ x, x ∈ l ↔ seen.has x = true)
    (h : checkLnm seen p v = true) : lnm l p = v := by
  simp only [checkLnm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hv0, hp0⟩, hmod⟩, hnotbit⟩, hmults⟩ := h
  have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero hmod
  have hnotmem : v ∉ l := by
    intro hmem
    have := (hseen v).mp hmem
    rw [hnotbit] at this
    cases this
  have hmemS : v ∈ {k : ℕ | 0 < k ∧ p ∣ k ∧ k ∉ l} := ⟨hv0, hdvd, hnotmem⟩
  unfold lnm
  apply le_antisymm
  · exact Nat.sInf_le hmemS
  · apply le_csInf ⟨v, hmemS⟩
    rintro k ⟨hk0, hkdvd, hknotin⟩
    by_contra hlt
    have hlt' : k < v := Nat.lt_of_not_ge hlt
    obtain ⟨m, rfl⟩ := hkdvd
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hne
      · simp at hk0
      · omega
    have hv_eq : p * (v / p) = v := Nat.mul_div_cancel' hdvd
    have hmlt : m < v / p := by
      have : p * m < p * (v / p) := by rw [hv_eq]; exact hlt'
      exact Nat.lt_of_mul_lt_mul_left this
    have hbit : seen.has (m * p) = true := checkMults_sound (v / p) hmults m hm1 hmlt
    have hkin : p * m ∈ l := by
      rw [mul_comm]
      exact (hseen (m * p)).mpr hbit
    exact hknotin hkin

lemma findSpnd_aux (n : ℕ) :
    ∀ (ps : List ℕ) (q : ℕ), ps.Pairwise (· < ·) → findSpnd n ps = q → q ≠ 0 →
      q ∈ ps ∧ ¬ q ∣ n ∧ ∀ r ∈ ps, r < q → r ∣ n := by
  intro ps
  induction ps with
  | nil =>
    intro q _ hq hq0
    simp [findSpnd] at hq
    exact absurd hq.symm hq0
  | cons a as ih =>
    intro q hpw hq hq0
    rw [List.pairwise_cons] at hpw
    simp only [findSpnd] at hq
    by_cases hmod : (n % a != 0) = true
    · rw [if_pos hmod] at hq
      subst hq
      refine ⟨List.mem_cons_self, ?_, ?_⟩
      · intro hdvd
        have : n % a = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at hmod
      · intro r hr hlt
        rcases List.mem_cons.mp hr with rfl | hras
        · omega
        · have := hpw.1 r hras
          omega
    · rw [if_neg hmod] at hq
      have hadvd : a ∣ n := by
        apply Nat.dvd_of_mod_eq_zero
        simp only [bne_iff_ne, ne_eq, not_not] at hmod
        exact hmod
      obtain ⟨hqmem, hqndvd, hprev⟩ := ih q hpw.2 hq hq0
      refine ⟨List.mem_cons_of_mem a hqmem, hqndvd, ?_⟩
      intro r hr hlt
      rcases List.mem_cons.mp hr with rfl | hras
      · exact hadvd
      · exact hprev r hras hlt

lemma tinyPrimes_pairwise : tinyPrimes.Pairwise (· < ·) := by decide

lemma tinyPrimes_prime : ∀ r ∈ tinyPrimes, r.Prime := by decide

lemma tinyPrimes_le_19 : ∀ r ∈ tinyPrimes, r ≤ 19 := by decide

lemma prime_lt_19_mem : ∀ r : Fin 19, r.val.Prime → r.val ∈ tinyPrimes := by decide

lemma findSpnd_sound {n q : ℕ} (hq : findSpnd n tinyPrimes = q) (hq0 : q ≠ 0) :
    sInf {r : ℕ | r.Prime ∧ ¬ r ∣ n} = q := by
  obtain ⟨hqmem, hqndvd, hprev⟩ := findSpnd_aux n tinyPrimes q tinyPrimes_pairwise hq hq0
  have hqp : q.Prime := tinyPrimes_prime q hqmem
  have hqle : q ≤ 19 := tinyPrimes_le_19 q hqmem
  have hmemS : q ∈ {r : ℕ | r.Prime ∧ ¬ r ∣ n} := ⟨hqp, hqndvd⟩
  apply le_antisymm
  · exact Nat.sInf_le hmemS
  · apply le_csInf ⟨q, hmemS⟩
    rintro r ⟨hrp, hrndvd⟩
    by_contra hlt
    have hlt' : r < q := Nat.lt_of_not_ge hlt
    have hr19 : r < 19 := by omega
    have hrmem : r ∈ tinyPrimes := prime_lt_19_mem ⟨r, hr19⟩ hrp
    exact hrndvd (hprev r hrmem hlt')

lemma checkOneStep_sound {l : List ℕ} {i j : ℕ} {seen : BitTree} {v : ℕ}
    (hj_eq : l.headD 0 = j) (hi_eq : l.tail.headD 0 = i)
    (hi : i < 1444) (hj : j < 1444)
    (hseen : ∀ x, x ∈ l ↔ seen.has x = true)
    (h : checkOneStep i j seen v = true) : v < 1444 ∧ next l = v := by
  simp only [checkOneStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hbody⟩ := h
  refine ⟨hv, ?_⟩
  unfold next
  rw [hj_eq, hi_eq]
  have hpi := isPrimeSmall_iff hi
  have hpj := isPrimeSmall_iff hj
  cases hbi : isPrimeSmall i <;> cases hbj : isPrimeSmall j
  · simp [hbi, hbj] at hbody
    have hni : ¬ i.Prime := by rw [← hpi, hbi]; decide
    have hnj : ¬ j.Prime := by rw [← hpj, hbj]; decide
    simp only [hni, hnj, not_false_eq_true, false_and, ite_false]
    rw [findSpnd_sound rfl hbody.1]
    exact checkLnm_sound hseen hbody.2
  · simp [hbi, hbj] at hbody
    have hni : ¬ i.Prime := by rw [← hpi, hbi]; decide
    have hjp : j.Prime := hpj.mp hbj
    simp only [hni, hjp, not_false_eq_true, false_and, and_true, ite_false, ite_true]
    by_cases hdvd : j ∣ i
    · have hmod : i % j = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at hbody
      rw [if_pos hdvd, hbody]
    · have hmod : i % j ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hmod] at hbody
      rw [if_neg hdvd]
      exact checkLnm_sound hseen hbody
  · simp [hbi, hbj] at hbody
    have hip : i.Prime := hpi.mp hbi
    have hnj : ¬ j.Prime := by rw [← hpj, hbj]; decide
    simp only [hip, hnj, not_false_eq_true, and_true, ite_true]
    by_cases hdvd : i ∣ j
    · have hmod : j % i = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at hbody
      rw [if_pos hdvd, hbody]
    · have hmod : j % i ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hmod] at hbody
      rw [if_neg hdvd]
      exact checkLnm_sound hseen hbody
  · simp [hbi, hbj] at hbody
    have hip : i.Prime := hpi.mp hbi
    have hjp : j.Prime := hpj.mp hbj
    simp only [hip, hjp, not_true_eq_false, and_false, ite_false]
    rw [findSpnd_sound rfl hbody.1]
    exact checkLnm_sound hseen hbody.2

lemma witnessPrimes_prime : ∀ r ∈ witnessPrimes, r.Prime := by decide

lemma witnessPrimes_le_13 : ∀ r ∈ witnessPrimes, r ≤ 13 := by decide

lemma prime_lt_14_mem : ∀ r : Fin 14, r.val.Prime → r.val ∈ witnessPrimes := by decide

lemma checkGoal_sound {k i j : ℕ} {seen : BitTree}
    (hj_eq : (terms k).headD 0 = j) (hi_eq : (terms k).tail.headD 0 = i)
    (hi : i < 1444) (hj : j < 1444)
    (hseen : ∀ x, x ∈ terms k ↔ seen.has x = true)
    (hgoal : checkGoal i j seen = true) : GoalAt k := by
  intro p hp hprimes hni hnj hdiv _
  rw [a_succ_eq, hi_eq] at hni hdiv
  rw [a_succ_succ_eq, hj_eq] at hnj hdiv ⊢
  simp only [checkGoal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hgoal
  rcases hgoal with ((h1 | h2) | ⟨r, hrmem, hbit, hmod⟩) | ⟨q, hqmem, ⟨hnotq, hall⟩, hmodq⟩
  · exact absurd ((isPrimeSmall_iff hi).mp h1) hni
  · exact absurd ((isPrimeSmall_iff hj).mp h2) hnj
  · have hrp : r.Prime := witnessPrimes_prime r hrmem
    have hrin : r ∈ terms k := (hseen r).mpr hbit
    have hrlt : r < p := (hprimes r hrp).mp hrin
    have hrdvd : r ∣ i * j := hdiv r hrp hrlt
    exact False.elim (hmod (Nat.mod_eq_zero_of_dvd hrdvd))
  · have hqp : q.Prime := witnessPrimes_prime q hqmem
    have hqle : q ≤ 13 := witnessPrimes_le_13 q hqmem
    have hqnotin : q ∉ terms k := by
      intro hin
      have := (hseen q).mp hin
      rw [hnotq] at this
      cases this
    have hpleq : p ≤ q := by
      by_contra hgt
      have hgt' : q < p := Nat.lt_of_not_ge hgt
      exact hqnotin ((hprimes q hqp).mpr hgt')
    have hpeq : p = q := by
      by_contra hne
      have hplt : p < q := by omega
      have hp14 : p < 14 := by omega
      have hpmem : p ∈ witnessPrimes := prime_lt_14_mem ⟨p, hp14⟩ hp
      rcases hall p hpmem with hge | hpbit
      · omega
      · have hpin : p ∈ terms k := (hseen p).mpr hpbit
        have := (hprimes p hp).mp hpin
        omega
    rw [hpeq]
    intro hdvd
    exact hmodq (Nat.mod_eq_zero_of_dvd hdvd)

theorem verify_sound : ∀ (rest : List ℕ) (k i j : ℕ) (seen : BitTree),
    (terms k).headD 0 = j →
    (terms k).tail.headD 0 = i →
    i < 1444 → j < 1444 →
    (∀ x, x ∈ terms k ↔ seen.has x = true) →
    verify i j seen rest = true →
    ∀ m, k ≤ m → m ≤ k + rest.length → GoalAt m := by
  intro rest
  induction rest with
  | nil =>
    intro k i j seen hj hi hlti hltj hseen hver m hkm hmk
    have hmeq : m = k := by simp at hmk; omega
    subst hmeq
    exact checkGoal_sound hj hi hlti hltj hseen hver
  | cons v rest ih =>
    intro k i j seen hj hi hlti hltj hseen hver m hkm hmk
    simp only [verify, Bool.and_eq_true] at hver
    obtain ⟨⟨hgoal, hstep⟩, hrec⟩ := hver
    by_cases hmeq : m = k
    · subst hmeq
      exact checkGoal_sound hj hi hlti hltj hseen hgoal
    · obtain ⟨hltv, hnext⟩ := checkOneStep_sound hj hi hlti hltj hseen hstep
      have hterms : terms (k + 1) = v :: terms k := by
        simp [terms, hnext]
      have hj' : (terms (k + 1)).headD 0 = v := by simp [hterms]
      have hi' : (terms (k + 1)).tail.headD 0 = j := by rw [hterms]; exact hj
      have hseen' : ∀ x, x ∈ terms (k + 1) ↔ (seen.add v).has x = true := by
        intro x
        rw [hterms, List.mem_cons, hseen x, BitTree.has_add]
      exact ih (k + 1) j v (seen.add v) hj' hi' hltj hltv hseen' hrec m (by omega) (by simp at hmk; omega)

def data300 : List ℕ :=
  [4, 8, 3, 6, 18, 5, 10, 50, 9, 7, 14, 98, 12, 15, 21, 16, 20, 24, 28, 25,
   27, 22, 30, 35, 11, 33, 363, 26, 40, 36, 42, 45, 44, 49, 39, 32, 55, 48, 56, 60,
   66, 63, 65, 34, 51, 70, 77, 54, 75, 84, 88, 80, 57, 91, 38, 69, 85, 46, 72, 90,
   105, 99, 52, 95, 78, 112, 100, 81, 119, 58, 87, 110, 126, 13, 104, 1352, 93, 115, 62, 96,
   120, 133, 121, 64, 102, 125, 140, 108, 132, 130, 147, 143, 68, 111, 135, 74, 154, 114, 145, 161,
   76, 117, 150, 168, 165, 156, 175, 176, 123, 155, 82, 129, 160, 182, 138, 170, 189, 187, 86, 141,
   180, 196, 198, 185, 203, 92, 144, 190, 210, 209, 169, 94, 153, 195, 106, 217, 159, 116, 200, 162,
   224, 205, 171, 118, 215, 174, 231, 220, 208, 177,
   225, 122, 238, 183, 230, 245, 186, 242, 235, 192, 252, 240, 253, 259, 124, 201, 250, 266, 204, 255,
   273, 128, 260, 207, 280, 264, 221, 265, 134, 213, 270, 287, 275, 136, 216, 285, 294, 286, 290, 219,
   301, 142, 222, 295, 308, 228, 300, 315, 297, 146, 305, 234, 322, 310, 237, 329, 148, 243, 320, 336,
   319, 325, 152, 246, 330, 343, 247, 158, 249, 335, 164, 258, 340, 350, 261, 341, 166, 267, 345, 172,
   357, 355, 178, 276, 360, 364, 352, 279, 365, 184, 282, 370, 371, 288, 375, 378, 374, 380, 291, 385,
   188, 303, 390, 392, 396, 395, 399, 194, 400, 306, 406, 405, 407, 202, 309, 410, 413, 312, 415, 420,
   418, 299, 318, 425, 427, 206, 321, 430, 434, 324, 435, 441, 212, 440, 327, 448, 445, 333, 214, 450,
   455, 429, 218, 460, 339, 462, 465, 338, 469, 342]

set_option maxRecDepth 2000 in
lemma data300_length : data300.length = 300 := by rfl

set_option maxRecDepth 4000 in
lemma verify_data300 : verify 1 2 initTree data300 = true := by rfl

end OMA.Proof_oeis_a367750_H2

theorem OMA.solution : OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H1_R1.H2 := by
  intro k p _ hk
  exact OMA.Proof_oeis_a367750_H2.verify_sound
    OMA.Proof_oeis_a367750_H2.data300 0 1 2 OMA.Proof_oeis_a367750_H2.initTree
    rfl rfl (by norm_num) (by norm_num)
    OMA.Proof_oeis_a367750_H2.initTree_has
    OMA.Proof_oeis_a367750_H2.verify_data300
    k (Nat.zero_le k) (by rw [Nat.zero_add, OMA.Proof_oeis_a367750_H2.data300_length]; exact hk) p
