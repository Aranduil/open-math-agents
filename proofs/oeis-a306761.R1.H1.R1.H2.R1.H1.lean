import OMAReductions.R_oeis_a306761_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A306761
-- The witnesses through n = 9 are from Michel Lagneau's entry.
-- For n = 10 we use Giovanni Resta's candidate from the comments.
-- We need membership and an upper bound only, with no minimality claim.

open OMA.S_oeis_a306761

-- The digit and factor certificate adapts the one in PR #412999.
namespace OddDigitWitness

-- Read a fixed number of digits, allowing leading zeros.
def ds : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun _ recu x =>
    x % 10 + recu (x / 10)

theorem ds_ok (i x : ℕ) (h : x < 10 ^ i) : (Nat.digits 10 x).sum = ds i x := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero] at h
    have hx : x = 0 := by omega
    simp [hx, ds]
  | succ i ih =>
    change _ = x % 10 + ds i (x / 10)
    have h' : x / 10 < 10 ^ i := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      rwa [pow_succ] at h
    rw [← ih (x / 10) h']
    by_cases hx : x = 0
    · simp [hx]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.sum_cons]

-- Allow repeated primes in the product, counting each distinct prime once.
theorem cert (n t : ℕ) (l : List ℕ)
    (h : t < 10^14 ∧ l.prod = t ∧ l.dedup.length = n ∧
      l.all (fun p => decide (Nat.Prime p ∧ ds 14 (t / p) = ds 14 t)) = true) :
    t ∈ S n := by
  obtain ⟨ht, hprod, hcard, hall⟩ := h
  have ok (p : ℕ) (hp : p ∈ l) : Nat.Prime p ∧ ds 14 (t / p) = ds 14 t :=
    of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have perm := Nat.primeFactorsList_unique hprod (fun p hp => (ok p hp).1)
  have eq : t.primeFactors = l.toFinset := by
    apply Finset.ext
    intro p
    rw [Nat.primeFactors, List.mem_toFinset, List.mem_toFinset]
    exact perm.mem_iff.symm
  change t.primeFactors.card = n ∧
    ∀ p ∈ t.primeFactors, (Nat.digits 10 (t / p)).sum = (Nat.digits 10 t).sum
  rw [eq, List.card_toFinset]
  refine ⟨hcard, fun p hp => ?_⟩
  rw [ds_ok 14 _ (lt_of_le_of_lt (Nat.div_le_self t p) ht), ds_ok 14 t ht]
  exact (ok p (List.mem_toFinset.mp hp)).2


-- Replacing one or more primes in a prefix increases its product by
-- at least the ratio between the next prime and the last prime.
theorem gap (A B : Finset ℕ) (a b : ℕ)
    (hc : A.card = B.card) (hab : a ≤ b)
    (ha : ∀ x ∈ A, x ≤ a) (hb : ∀ x ∈ B \ A, b ≤ x)
    (hne : A ≠ B) :
    b * (∏ x ∈ A, x) ≤ a * (∏ x ∈ B, x) := by
  have hl := Finset.prod_le_pow_card (A \ B) (fun x => x) a
    (fun x hx => ha x (Finset.mem_sdiff.mp hx).1)
  have hr := Finset.pow_card_le_prod (B \ A) (fun x => x) b hb
  rw [← Finset.card_sdiff_comm hc] at hr
  have hpos : 0 < (A \ B).card := Finset.card_pos.mpr
    (Finset.sdiff_nonempty.mpr fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge))
  rw [← Finset.prod_inter_mul_prod_sdiff A B (fun x => x),
      ← Finset.prod_inter_mul_prod_sdiff B A (fun x => x), Finset.inter_comm B A,
      mul_left_comm b, mul_left_comm a]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left b hl).trans (le_trans ?_ (Nat.mul_le_mul_left a hr))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, pow_succ, pow_succ, mul_left_comm b, mul_left_comm a, mul_comm b a]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab m)

-- At n = 10 the very first product is small enough to need a separate check.
theorem exceptional (n k : ℕ) (hk : k ∈ S n) : k ≠ 902522205585 := by
  rintro rfl
  have hp : 5 ∈ (902522205585 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have he := hk.2 5 hp
  rw [ds_ok 14 (902522205585 / 5) (by decide), ds_ok 14 902522205585 (by decide)] at he
  exact (by decide +kernel : ds 14 (902522205585 / 5) ≠ ds 14 902522205585) he

def valid (n t : ℕ) (A : Finset ℕ) (a b : ℕ) : Prop :=
  let P := 27 * ∏ p ∈ A, p
  A.card + 1 = n ∧ a ≤ b ∧ (∀ p ∈ A, p ≤ a) ∧
  (∀ p < b, 5 ≤ p → Nat.Prime p → p ∈ A) ∧
  a * t < b * P ∧ t < 2 * P ∧ (t < P ∨ P = 902522205585)

theorem compareWitness {n k : ℕ} {B : Finset ℕ} (hk : k ∈ S n) (hkpos : 0 < k)
    (hc : B.card + 1 = n) (hb : ∀ p ∈ B, Nat.Prime p ∧ 5 ≤ p)
    (hd : 27 * (∏ p ∈ B, p) ∣ k)
    (t : ℕ) (A : Finset ℕ) (a b : ℕ) (ht : t ∈ S n) (hv : valid n t A a b) :
    ∃ t ∈ S n, t < k := by
  obtain ⟨hcard, hab, ha, hs, hgap, htwice, he⟩ := hv
  refine ⟨t, ht, ?_⟩
  have hle := Nat.le_of_dvd hkpos hd
  by_cases h : A = B
  · subst A
    rcases he with he | he
    · exact he.trans_le hle
    · have hne := exceptional n k hk
      rw [he] at hd htwice
      omega
  · have hb' : ∀ p ∈ B \ A, b ≤ p := by
      intro p hp
      obtain ⟨hp', hnot⟩ := Finset.mem_sdiff.mp hp
      exact le_of_not_gt fun hlt => hnot (hs p hlt (hb p hp').2 (hb p hp').1)
    have hg := gap A B a b (by omega) hab ha hb' h
    have hh : a * t < a * k := calc
      _ < b * (27 * ∏ p ∈ A, p) := hgap
      _ = 27 * (b * ∏ p ∈ A, p) := mul_left_comm _ _ _
      _ ≤ 27 * (a * ∏ p ∈ B, p) := Nat.mul_le_mul_left 27 hg
      _ = a * (27 * ∏ p ∈ B, p) := mul_left_comm _ _ _
      _ ≤ a * k := Nat.mul_le_mul_left a hle
    exact lt_of_not_ge fun hge => hh.not_ge (Nat.mul_le_mul_left a hge)

end OddDigitWitness

open OddDigitWitness

theorem OMA.solution : OMA.R_oeis_a306761_R1_H1_R1_H2_R1.H1 := by
  intro n k hlo hhi hk ho h27
  let B := k.primeFactors.erase 3
  have hk0 : k ≠ 0 := ho.pos.ne'
  have h3 : 3 ∈ k.primeFactors :=
    Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ (27 : ℕ)) h27) hk0
  have hc : B.card + 1 = n := (Finset.card_erase_add_one h3).trans hk.1
  have hb : ∀ p ∈ B, Nat.Prime p ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hpf⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hpf
    have hn2 : p ≠ 2 := by
      intro he
      rw [he] at hd
      obtain ⟨a, ha⟩ := ho
      omega
    have hodd := hpr.eq_two_or_odd.resolve_left hn2
    have h2 := hpr.two_le
    exact ⟨hpr, by omega⟩
  have hd : 27 * (∏ p ∈ B, p) ∣ k := by
    have hcop : Nat.Coprime 3 (∏ p ∈ B, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (hb p hp).1).mpr
        (Finset.mem_erase.mp hp).1.symm
    have hprod : (∏ p ∈ B, p) ∣ k :=
      (Finset.prod_dvd_prod_of_subset B k.primeFactors (fun p => p)
        (Finset.erase_subset 3 _)).trans (Nat.prod_primeFactors_dvd k)
    exact (hcop.pow_left 3).mul_dvd_of_dvd_of_dvd h27 hprod
  interval_cases n
  · refine compareWitness hk ho.pos hc hb hd 54 {5} 5 7 ?_ ?_
    · exact cert 2 54 [2, 3, 3, 3] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 270 {5, 7} 7 11 ?_ ?_
    · exact cert 3 270 [2, 3, 3, 3, 5] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 4158 {5, 7, 11} 11 13 ?_ ?_
    · exact cert 4 4158 [2, 3, 3, 3, 7, 11] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 20790 {5, 7, 11, 13} 13 17 ?_ ?_
    · exact cert 5 20790 [2, 3, 3, 3, 5, 7, 11] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 270270 {5, 7, 11, 13, 17} 17 19 ?_ ?_
    · exact cert 6 270270 [2, 3, 3, 3, 5, 7, 11, 13] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 36506106 {5, 7, 11, 13, 17, 19} 19 23 ?_ ?_
    · exact cert 7 36506106 [2, 3, 3, 3, 7, 13, 17, 19, 23] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 464053590 {5, 7, 11, 13, 17, 19, 23} 23 29 ?_ ?_
    · exact cert 8 464053590 [2, 3, 3, 3, 5, 7, 11, 13, 17, 101] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 18621166410 {5, 7, 11, 13, 17, 19, 23, 29} 29 31 ?_ ?_
    · exact cert 9 18621166410 [2, 3, 3, 3, 5, 7, 11, 17, 19, 47, 59] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 1069808930190 {5, 7, 11, 13, 17, 19, 23, 29, 31} 31 37 ?_ ?_
    · exact cert 10 1069808930190 [2, 3, 3, 3, 5, 7, 7, 11, 13, 17, 29, 31, 37] (by decide +kernel)
    · unfold valid; decide +kernel
  · refine compareWitness hk ho.pos hc hb hd 7361162638830 {5, 7, 11, 13, 17, 19, 23, 29, 31, 37} 37 41 ?_ ?_
    · exact cert 11 7361162638830 [2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 37, 43, 53] (by decide +kernel)
    · unfold valid; decide +kernel
