import OMAStatements.S_oeis_a307764

open OMA.S_oeis_a307764
namespace EraseOneDigit
theorem appended_del {c : ℕ} (hc : 0 < c) (i k : ℕ) :
    delDigit (10^k*c) (k+i) = 10^k * delDigit c i := by
  simp [delDigit, Nat.digits_base_pow_mul (by decide : 1 < 10) hc,
    List.eraseIdx_append_of_length_le (show (List.replicate k (0:ℕ)).length ≤ k+i by simp),
    Nat.ofDigits_append, Nat.ofDigits_replicate_zero]

theorem shared_off_ten {c k i p : ℕ} (hc : 0<c) (h : IsTerm (10^k*c))
    (hi : i < (Nat.digits 10 c).length) (hp : p.Prime) (hp10 : ¬p ∣ 10)
    (hy : delDigit c i ≠ 0) : p ∣ c ↔ p ∣ delDigit c i := by
  have hh : k+i < (Nat.digits 10 (10^k*c)).length := by
    simp [Nat.digits_base_pow_mul (by decide : 1<10) hc, hi]
  have he := h.2 _ hh
  rw [appended_del hc] at he
  have hn : ¬p ∣ 10^k := fun f => hp10 (hp.dvd_of_dvd_pow f)
  have hpf (v : ℕ) (hv : v ≠ 0) :
      p ∈ (10^k*v).primeFactors ↔ p ∣ v := by
    rw [Nat.mem_primeFactors_of_ne_zero (by positivity), hp.dvd_mul]
    simp [hp, hn]
  rw [← hpf c (by omega), ← hpf _ hy, he]

-- The core c and the deletions in positions 1 and 5 share a nonzero
-- units digit d. All their prime factors divide d. If large, each is
-- divisible by one of a few prime powers exceeding a million.
private def Strong (d x : ℕ) :=
  (2 ∣ d ∧ 1048576 ∣ x) ∨ (3 ∣ d ∧ 1594323 ∣ x) ∨
  (d = 5 ∧ 1953125 ∣ x) ∨ (d = 7 ∧ 5764801 ∣ x)

private def cut (c i : ℕ) := c % 10^i + 10^i * (c / 10^(i+1))

private lemma cut_eq {c i : ℕ} (hi : i < (Nat.digits 10 c).length) :
    delDigit c i = cut c i := by
  rw [delDigit,List.eraseIdx_eq_take_drop_succ,Nat.ofDigits_append,List.length_take,
    min_eq_left hi.le,cut,Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10),
    Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 10)]

private lemma same {a b p : ℕ} (ha : p ∣ a) (hb : p ∣ b) (h : |(b:ℤ)-a| < p) : a = b :=
  Nat.ModEq.eq_of_abs_lt ((Nat.mod_eq_zero_of_dvd ha).trans (Nat.mod_eq_zero_of_dvd hb).symm) h

private lemma near {c x : ℕ} (hd : c%10 ≠ 0) (h : Strong (c%10) c)
    (hx : Strong (c%10) x) (l : |((10*x:ℕ):ℤ)-c| < 1000000) :
    c%10 = 6 ∧ (if 1048576 ∣ c then 1594323 ∣ x else 1048576 ∣ x) := by
  have ex (p : ℕ) (hp : 1000000 ≤ p) (a : p ∣ c) (b : p ∣ x) : False :=
    hd (Nat.mod_eq_zero_of_dvd ⟨x,same a (dvd_mul_of_dvd_right b 10) (by omega)⟩)
  have f := ex 1048576 (by decide)
  have g := ex 1594323 (by decide)
  have i := ex 1953125 (by decide)
  have j := ex 5764801 (by decide)
  have ht : c%10 < 10 := Nat.mod_lt _ (by decide)
  clear ex l
  unfold Strong at *
  split_ifs <;> grind

set_option maxHeartbeats 1000000 in
private lemma clash {c : ℕ} (hd : c%10 ≠ 0) (h : Strong (c%10) c)
    (h1 : Strong (c%10) (cut c 1)) (h5 : Strong (c%10) (cut c 5)) : False := by
  obtain ⟨dd,e⟩ := near hd h h1 (by unfold cut; apply abs_lt.mpr; omega)
  have f := (near hd h h5 (by unfold cut; apply abs_lt.mpr; omega)).2
  have gap : |(cut c 5:ℤ)-cut c 1| < 1000000 := by unfold cut; apply abs_lt.mpr; omega
  have eq : cut c 1 = cut c 5 := by
    split_ifs at e f <;> apply same e f <;> exact gap.trans_le (by decide)
  have dv : 32 ∣ c ∨ 32 ∣ cut c 5 := by
    split_ifs at f with a
    · exact .inl ((by decide : 32 ∣ 1048576).trans a)
    · exact .inr ((by decide : 32 ∣ 1048576).trans f)
  clear h h1 h5 e f
  have he : c % 32 = cut c 5 % 32 := by
    unfold cut
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 10^5), Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 32 ∣ 10^5) _),add_zero,Nat.mod_mod]
  have hv : 32 ∣ c ∧ 32 ∣ cut c 1 := by
    rw [eq]
    simp only [Nat.dvd_iff_mod_eq_zero, ← he] at dv ⊢
    tauto
  unfold cut at hv
  omega

private abbrev Supported (d x : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → p ∣ d

private lemma shape {x d : ℕ} (hx : x ≠ 0) (hd : d ≠ 0) (hlt : d < 10)
    (h : Supported d x) : (∃ a b : ℕ, x = 2^a * 3^b) ∨
        ((d = 5 ∨ d = 7) ∧ ∃ a : ℕ, x = d^a) := by
  by_cases e : d = 5 ∨ d = 7
  · have hp : d.Prime := by rcases e with rfl|rfl <;> decide
    exact Or.inr ⟨e,_,Nat.eq_prime_pow_of_unique_prime_dvd hx fun hq hv =>
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (h _ hq hv)⟩
  have h6 : d ∣ 6^3 := by interval_cases d <;> first | decide | omega
  obtain ⟨a,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx 2 (by decide)
  left
  refine ⟨a,b.primeFactorsList.length,congrArg (2^a * ·)
    (Nat.eq_prime_pow_of_unique_prime_dvd (by intro hh; simp [hh] at hx) ?_)⟩
  intro p hp hp'
  have hv := hp.dvd_of_dvd_pow ((h _ hp (dvd_mul_of_dvd_right hp' _)).trans h6)
  rcases hp.dvd_mul.mp (show p ∣ 2*3 from hv) with f|f
  · exact (hb (by rwa [← (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp f])).elim
  · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp f

private lemma strong {x d : ℕ} (hx : 1000000000000 ≤ x) (hd : d ≠ 0) (hlt : d < 10)
    (h : Supported d x) : Strong d x := by
  rcases shape (by omega) hd hlt h with ⟨a,b,rfl⟩ | ⟨e,a,rfl⟩
  · by_cases ha : 20 ≤ a
    · have hv : 2^20 ∣ 2^a*3^b := dvd_mul_of_dvd_left (pow_dvd_pow _ ha) _
      exact .inl ⟨h 2 (by decide) ((by decide : 2 ∣ 2^20).trans hv),hv⟩
    have hb : 13 ≤ b := by
      by_contra! h'
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 19 by omega))
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show b ≤ 12 by omega))
      omega
    have hv : 3^13 ∣ 2^a*3^b := dvd_mul_of_dvd_right (pow_dvd_pow _ hb) _
    exact .inr (.inl ⟨h 3 (by decide) ((by decide : 3 ∣ 3^13).trans hv),hv⟩)
  · have ha : 9 ≤ a := by
      by_contra! h'
      have := (Nat.pow_le_pow_right (by omega : 0 < d) (show a ≤ 8 by omega)).trans
        (Nat.pow_le_pow_left hlt.le _)
      omega
    rcases e with rfl|rfl
    · exact .inr (.inr (.inl ⟨rfl,pow_dvd_pow (5:ℕ) ha⟩))
    · exact .inr (.inr (.inr ⟨rfl,pow_dvd_pow (7:ℕ) (show 8 ≤ a by omega)⟩))

private lemma eBound {p a : ℕ} (hp : 2 ≤ p) (h : p^a ≤ 10^13) : a < 45 := by
  by_contra! e
  have := (Nat.pow_le_pow_left hp a).trans h
  have := (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans this
  exact absurd this (by decide)

private lemma cap {q d : ℕ} (hq : q ≠ 0) (hb : q ≤ 10^13) (hd : d ≠ 0)
    (h : Supported d q) : q ∣ d^44 := by
  apply (Nat.factorization_prime_le_iff_dvd hq (by positivity)).mp
  intro p hp
  by_cases ht : p ∣ q
  · rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have e := Nat.factorization_le_of_le_pow
      (hb.trans ((by decide : 10^13 ≤ 2^44).trans (Nat.pow_le_pow_left hp.two_le 44)))
    exact e.trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hd (h _ hp ht)))
  · simp [Nat.factorization_eq_zero_of_not_dvd ht]

local instance (m : ℕ) : Decidable (IsTerm m) := by unfold IsTerm; infer_instance

private def Result (c : ℕ) : Prop :=
  ¬IsTerm c ∧ ¬IsTerm (10*c) ∧ (IsTerm (100*c) ↔ c = 25 ∨ c = 36 ∨ c = 96)

local instance (c : ℕ) : Decidable (Result c) := by unfold Result; infer_instance

private def test (c : ℕ) : Prop :=
  c ≤ 10^13 → c%10 ≠ 0 → (c < 10 ∨ c/10 ∣ (10*(c%10))^44) → Result c

local instance (c : ℕ) : Decidable (test c) := by unfold test; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private lemma grid : ∀ a < 45, test (5^a) ∧ test (7^a) ∧ ∀ b < 45, test (2^a*3^b) := by
  decide +kernel

private lemma bounded (c k : ℕ) (hc : 0 < c) (hd : c%10 ≠ 0) (h : IsTerm (10^k*c)) :
    Result c := by
  have hl : 0 < (Nat.digits 10 c).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hc.ne')
  have hf (p : ℕ) (hp : p.Prime) (ht : ¬p ∣ 10) (hz : c/10 ≠ 0) :
      p ∣ c ↔ p ∣ c/10 := by
    simpa [cut_eq hl,cut,Nat.mod_one] using
      shared_off_ten hc h hl hp ht (by simpa [cut_eq hl,cut,Nat.mod_one] using hz)
  have hs : Supported (c%10) c := by
    intro p hp hv
    have hw : p ∣ 10*(c/10) := by
      by_cases ht : p ∣ 10
      · exact dvd_mul_of_dvd_left ht _
      by_cases hz : c/10 = 0
      · simp [hz]
      exact dvd_mul_of_dvd_right ((hf _ hp ht hz).mp hv) _
    exact (Nat.dvd_add_iff_left hw).mpr ((Nat.mod_add_div c 10).symm ▸ hv)
  have lt : c%10 < 10 := Nat.mod_lt _ (by decide)
  have hb : c ≤ 10^13 := by
    by_contra! hb
    have hv (i : ℕ) (hi : i ≤ 5) (hr : 1000000000000 ≤ cut c i)
        (he : cut c i % 10 = c%10) : Strong (c%10) (cut c i) := by
      have hl' : i < (Nat.digits 10 c).length := by
        by_contra! h'
        have f := (Nat.lt_base_pow_length_digits (m := c) (by decide : 1 < 10)).trans_le
          (Nat.pow_le_pow_right (by decide) (h'.trans hi))
        omega
      apply strong hr hd lt
      intro p hp hv
      by_cases ht : p ∣ 10
      · rw [← he]
        exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ht (cut c i/10))).mpr
          ((Nat.mod_add_div _ _).symm ▸ hv)
      rw [← cut_eq hl'] at hv hr
      exact hs _ hp ((shared_off_ten hc h hl' hp ht (by omega)).mpr hv)
    exact clash hd (strong (by omega) hd lt hs) (hv 1 (by decide) (by unfold cut; omega)
      (by unfold cut; omega)) (hv 5 (by decide) (by unfold cut; omega) (by unfold cut; omega))
  have t : test c := by
    rcases shape hc.ne' hd lt hs with ⟨a,b,e⟩ | ⟨u,a,e⟩
    · rw [e] at hb ⊢
      exact (grid a (eBound (by decide) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hb))).2.2
        b (eBound (by decide) ((Nat.le_mul_of_pos_left _ (by positivity)).trans hb))
    · rw [e] at hb ⊢
      rcases u with u|u <;> rw [u] at hb ⊢
      · exact (grid a (eBound (by decide) hb)).1
      · exact (grid a (eBound (by decide) hb)).2.1
  apply t hb hd
  by_cases hz : c/10 = 0
  · left; omega
  right
  apply cap hz (by omega) (by positivity)
  intro p hp hp'
  by_cases ht : p ∣ 10
  · exact dvd_mul_of_dvd_left ht _
  exact dvd_mul_of_dvd_right (hs p hp ((hf _ hp ht hz).mpr hp')) _

private theorem del_ten_zero {n : ℕ} (hn : 0 < n) : delDigit (10 * n) 0 = n := by
  simp [delDigit, Nat.digits_base_mul (by decide : 1 < 10) hn, Nat.ofDigits_digits]

private theorem del_ten_succ {n : ℕ} (hn : 0 < n) (j : ℕ) :
    delDigit (10 * n) (j+1) = 10 * delDigit n j := by
  simp [delDigit, Nat.digits_base_mul (by decide : 1 < 10) hn, Nat.ofDigits_cons]

private theorem repeat_ten_pf (v : ℕ) :
    (10 * (10 * v)).primeFactors = (10 * v).primeFactors := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · simp [Nat.primeFactors_mul, h]

private theorem divisibility_after_deletion {c : ℕ} (hc : 0 < c) (i : ℕ) :
    10 ∣ delDigit (10 * (10 * c)) i := by
  have h : 0 < 10 * c := by omega
  cases i with
  | zero => rw [del_ten_zero h]; exact dvd_mul_right ..
  | succ j => rw [del_ten_succ h]; exact dvd_mul_right ..

theorem append_zero_stable {c : ℕ} (hc : 0 < c) :
    IsTerm (10 * (100 * c)) ↔ IsTerm (100 * c) := by
  let n := 100 * c
  have hn : 0 < n := by dsimp [n]; omega
  have hlow : 10 ≤ n := by dsimp [n]; omega
  have hpf : (10 * n).primeFactors = n.primeFactors := by
    simpa [n, ← Nat.mul_assoc] using repeat_ten_pf (10*c)
  have hd (i : ℕ) : (10 * delDigit n i).primeFactors = (delDigit n i).primeFactors := by
    have he : n = 10 * (10 * c) := by dsimp [n]; omega
    obtain ⟨v,hv⟩ : 10 ∣ delDigit n i := by rw [he]; exact divisibility_after_deletion hc i
    rw [hv, repeat_ten_pf]
  change IsTerm (10*n) ↔ IsTerm n
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hlow, fun i hi => ?_⟩
    have hj : i+1 < (Nat.digits 10 (10*n)).length := by
      simpa [Nat.digits_base_mul (by decide : 1 < 10) hn] using hi
    simpa only [del_ten_succ hn, hpf, hd] using h (i+1) hj
  · rintro ⟨_,h⟩
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Nat.digits_base_mul (by decide : 1 < 10) hn, List.length_cons] at hi
    cases i with
    | zero => rw [del_ten_zero hn, hpf]
    | succ j => rw [del_ten_succ hn, hpf, hd]; exact h j (by omega)

theorem tail_stable {c : ℕ} (hc : 0 < c) (j : ℕ) :
    IsTerm (10^(j+2) * c) ↔ IsTerm (100*c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : 10^(j+1+2)*c = 10 * (100 * (10^j*c)) := by ring
    have h2 : 10^(j+2)*c = 100*(10^j*c) := by ring
    rw [h1, append_zero_stable (c := 10^j*c) (by positivity), ← h2, ih]

theorem three_families (j : ℕ) :
    IsTerm (10^(j+2)*25) ∧ IsTerm (10^(j+2)*36) ∧ IsTerm (10^(j+2)*96) := by
  rw [tail_stable (c := 25) (by decide), tail_stable (c := 36) (by decide),
    tail_stable (c := 96) (by decide)]
  decide +kernel

private theorem classify
    (m : ℕ) : IsTerm m ↔ ∃ j : ℕ,
      m = 10^(j+2)*25 ∨ m = 10^(j+2)*36 ∨ m = 10^(j+2)*96 := by
  constructor
  · intro hm
    have hmpos := hm.1
    obtain ⟨k,c,hnod,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 10 (by decide)
    have hc : 0 < c := by
      by_contra! hz
      apply hnod
      have hzero : c = 0 := by omega
      simp [hzero]
    have hmod : c % 10 ≠ 0 := fun h => hnod (Nat.dvd_of_mod_eq_zero h)
    rw [heq] at hm ⊢
    have hcases := bounded c k hc hmod hm
    unfold Result at hcases
    rcases k with _ | (_|j)
    · simp only [pow_zero, one_mul] at hm; exact (hcases.1 hm).elim
    · exact (hcases.2.1 (by simpa using hm)).elim
    · obtain h | h | h := hcases.2.2.mp ((tail_stable hc j).mp hm)
      · exact ⟨j, Or.inl (by rw [h])⟩
      · exact ⟨j, Or.inr (Or.inl (by rw [h]))⟩
      · exact ⟨j, Or.inr (Or.inr (by rw [h]))⟩
  · rintro ⟨j,h|h|h⟩
    · exact h ▸ (three_families j).1
    · exact h ▸ (three_families j).2.1
    · exact h ▸ (three_families j).2.2

private def listed (i : ℕ) : ℕ :=
  (if i % 3 = 0 then 25 else if i % 3 = 1 then 36 else 96) * 10 ^ (i / 3 + 2)

private theorem block_first (q : ℕ) : listed (3 * q) = 25 * 10 ^ (q + 2) := by
  simp [listed, show 3 * q % 3 = 0 by omega, show 3 * q / 3 = q by omega]

private theorem block_middle (q : ℕ) : listed (3 * q + 1) = 36 * 10 ^ (q + 2) := by
  simp [listed, show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega]

private theorem block_last (q : ℕ) : listed (3 * q + 2) = 96 * 10 ^ (q + 2) := by
  simp [listed, show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega]

private theorem block_cases (i : ℕ) :
    ∃ q, i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := ⟨i / 3, by omega⟩

private theorem listed_strict : StrictMono listed := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨q, rfl | rfl | rfl⟩ := block_cases i
  · rw [block_first, block_middle]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  · rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, block_middle, block_last]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by omega, block_last, block_first,
        show q + 1 + 2 = q + 2 + 1 by omega, pow_succ (10 : ℕ) (q + 2)]
    have hp : 0 < (10 : ℕ) ^ (q + 2) := by positivity
    omega

private lemma enumeration : Nat.nth IsTerm = listed := by
  have he : Set.ofPred IsTerm = Set.range listed := by
    ext m
    change IsTerm m ↔ _
    rw [classify]
    constructor
    · rintro ⟨q,rfl|rfl|rfl⟩
      · exact ⟨_,(block_first q).trans (Nat.mul_comm ..)⟩
      · exact ⟨_,(block_middle q).trans (Nat.mul_comm ..)⟩
      · exact ⟨_,(block_last q).trans (Nat.mul_comm ..)⟩
    · rintro ⟨i,rfl⟩
      refine ⟨i/3,?_⟩
      unfold listed
      split_ifs <;> simp [Nat.mul_comm]
  have hi : (Set.ofPred IsTerm).Infinite := by
    rw [he]; exact Set.infinite_range_of_injective listed_strict.injective
  exact ((Nat.nth_strictMono hi).range_inj listed_strict).mp ((Nat.range_nth_of_infinite hi).trans he)

end EraseOneDigit

open EraseOneDigit

theorem OMA.solution : type_of% @OMA.S_oeis_a307764.main := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
  simp only [a, enumeration]
  rw [show 3 * (q + 1) - 2 - 1 = 3 * q by omega,
      show 3 * (q + 1) - 1 - 1 = 3 * q + 1 by omega,
      show 3 * (q + 1) - 1 = 3 * q + 2 by omega,
      block_first, block_middle, block_last]
  exact ⟨rfl, rfl, rfl⟩
