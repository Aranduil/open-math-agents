import OMAReductions.R_oeis_a174161_R1_H2_R1_H1_R1

namespace A174161H2

def noDvdOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDvdOdd n (d + 2) fuel

lemma noDvdOdd_sound :
    ∀ (fuel n d : ℕ), Odd d → noDvdOdd n d fuel = true →
      ∀ m, d ≤ m → m * m ≤ n → Odd m → ¬ m ∣ n
  | 0, _, _, _, h => by simp [noDvdOdd] at h
  | fuel + 1, n, d, hd, h => by
    unfold noDvdOdd at h
    split_ifs at h with hlt hdvd
    · intro m hdm hmn _
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · intro m hdm hmn hm hmn_dvd
      rcases eq_or_lt_of_le hdm with rfl | hlt'
      · have h0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hmn_dvd
        simp [h0] at hdvd
      · have hd2 : d + 2 ≤ m := by
          rcases hd with ⟨a, rfl⟩
          rcases hm with ⟨b, rfl⟩
          omega
        have hodd2 : Odd (d + 2) := by
          rcases hd with ⟨a, rfl⟩
          exact ⟨a + 1, by omega⟩
        exact noDvdOdd_sound fuel n (d + 2) hodd2 h m hd2 hmn hm hmn_dvd

def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDvdOdd n 3 1000

lemma isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  split_ifs at h with hlt h2 heven
  · simp only [beq_iff_eq] at h2
    subst h2
    exact Nat.prime_two
  · simp only [beq_iff_eq] at h2 heven
    by_contra hnp
    have hn2 : 2 < n := by omega
    set m := n.minFac with hm_def
    have hm_prime : m.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : m ∣ n := Nat.minFac_dvd n
    have hm_sq : m * m ≤ n := by
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      rwa [sq] at hsq
    have hm_ne2 : m ≠ 2 := by
      intro hmeq
      rw [hmeq] at hm_dvd
      exact heven (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd m := hm_prime.odd_of_ne_two hm_ne2
    have hm_ge3 : 3 ≤ m := by
      have := hm_prime.two_le
      omega
    exact noDvdOdd_sound 1000 n 3 ⟨1, rfl⟩ h m hm_ge3 hm_sq hm_odd hm_dvd

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

lemma memNat_eq_true_iff (x : ℕ) : ∀ l : List ℕ, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, List.mem_cons, beq_iff_eq]
    split_ifs with h
    · subst h; simp
    · simp [h, memNat_eq_true_iff x ys]

def prodNat : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodNat xs

lemma prime_dvd_prodNat {r : ℕ} (hr : r.Prime) :
    ∀ l : List ℕ, r ∣ prodNat l → ∃ q ∈ l, r ∣ q
  | [], h => by
    simp only [prodNat] at h
    exact absurd (Nat.dvd_one.mp h) hr.ne_one
  | q :: qs, h => by
    simp only [prodNat] at h
    rcases hr.dvd_mul.mp h with hq | hqs
    · exact ⟨q, by simp, hq⟩
    · rcases prime_dvd_prodNat hr qs hqs with ⟨x, hx, hrx⟩
      exact ⟨x, by simp [hx], hrx⟩

def allMem (l : List ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => memNat q l && allMem l qs

lemma allMem_sound {l : List ℕ} : ∀ fs : List ℕ, allMem l fs = true → ∀ q ∈ fs, q ∈ l
  | [], _, q, hq => by simp at hq
  | x :: xs, h, q, hq => by
    simp only [allMem, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact (memNat_eq_true_iff q l).mp h.1
    · exact allMem_sound xs h.2 q hmem

def allPrimeGe (p : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => isPrimeFast q && decide (p ≤ q) && allPrimeGe p qs

lemma allPrimeGe_sound {p : ℕ} :
    ∀ fs : List ℕ, allPrimeGe p fs = true → ∀ q ∈ fs, q.Prime ∧ p ≤ q
  | [], _, q, hq => by simp at hq
  | x :: xs, h, q, hq => by
    simp only [allPrimeGe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact ⟨isPrimeFast_sound q h.1.1, h.1.2⟩
    · exact allPrimeGe_sound xs h.2 q hmem

def checkPrevKs (l : List ℕ) (prev k' : ℕ) : List (List ℕ) → Bool
  | [] => true
  | fs :: rest =>
    allMem l fs &&
    (prodNat fs == 2 * k' * prev - 1) &&
    checkPrevKs l prev (k' + 1) rest

lemma checkPrevKs_sound (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) (prev : ℕ) :
    ∀ (fss : List (List ℕ)) (k' : ℕ),
      checkPrevKs l prev k' fss = true →
      ∀ j, k' ≤ j → j < k' + fss.length →
        ∀ r, r.Prime → r ∣ 2 * j * prev - 1 → r ∈ l
  | [], k', _, j, hj1, hj2 => by simp at hj2; omega
  | fs :: rest, k', h, j, hj1, hj2 => by
    simp only [checkPrevKs, Bool.and_eq_true, beq_iff_eq] at h
    intro r hr hdvd
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · rw [← h.1.2] at hdvd
      rcases prime_dvd_prodNat hr fs hdvd with ⟨q, hqfs, hrq⟩
      have hql : q ∈ l := allMem_sound fs h.1.1 q hqfs
      have hqp : q.Prime := hl q hql
      rcases hqp.eq_one_or_self_of_dvd r hrq with h1 | rfl
      · exact absurd h1 hr.ne_one
      · exact hql
    · simp only [List.length_cons] at hj2
      exact checkPrevKs_sound l hl prev rest (k' + 1) h.2 j (by omega) (by omega) r hr hdvd

structure StepCert where
  kv : ℕ
  p : ℕ
  prevKs : List (List ℕ)
  oldAtK : List ℕ
  newGeP : List ℕ

def checkStep (l : List ℕ) (c : StepCert) : Bool :=
  let prev := l.headD 0
  (c.kv != 0) &&
  isPrimeFast c.p &&
  !(memNat c.p l) &&
  (c.prevKs.length == c.kv - 1) &&
  checkPrevKs l prev 1 c.prevKs &&
  allMem l c.oldAtK &&
  allPrimeGe c.p c.newGeP &&
  (prodNat c.oldAtK * c.p * prodNat c.newGeP == 2 * c.kv * prev - 1)

lemma checkStep_sound (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) (c : StepCert)
    (h : checkStep l c = true) :
    OMA.S_oeis_a174161.kmin l = c.kv ∧
    OMA.S_oeis_a174161.next l = c.p ∧
    c.p.Prime := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hkv, hp_b⟩, hnotmem_b⟩, hlen⟩, hprev⟩, hold⟩, hnew⟩, heq⟩
  have hp : c.p.Prime := isPrimeFast_sound c.p hp_b
  have hp_not_mem : c.p ∉ l := by
    intro hmem
    have := (memNat_eq_true_iff c.p l).mpr hmem
    rw [this] at hnotmem_b
    cases hnotmem_b
  have hp_dvd : c.p ∣ 2 * c.kv * l.headD 0 - 1 :=
    ⟨prodNat c.oldAtK * prodNat c.newGeP, by rw [← heq]; ring⟩
  have hkmin : OMA.S_oeis_a174161.kmin l = c.kv := by
    unfold OMA.S_oeis_a174161.kmin
    have hmem : c.kv ∈ {k : ℕ | 1 ≤ k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ 2 * k * l.headD 0 - 1 ∧ p ∉ l} :=
      ⟨by omega, c.p, hp, hp_dvd, hp_not_mem⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨c.kv, hmem⟩ ?_)
    intro k' hk'
    rcases hk' with ⟨hk1, r, hr, hrdvd, hrn⟩
    by_contra hlt
    have hlt' : k' < c.kv := by omega
    have hr_in : r ∈ l :=
      checkPrevKs_sound l hl (l.headD 0) c.prevKs 1 hprev k' hk1 (by omega) r hr hrdvd
    exact hrn hr_in
  have hnext : OMA.S_oeis_a174161.next l = c.p := by
    unfold OMA.S_oeis_a174161.next
    rw [hkmin]
    have hmem : c.p ∈ {p : ℕ | p.Prime ∧ p ∣ 2 * c.kv * l.headD 0 - 1 ∧ p ∉ l} :=
      ⟨hp, hp_dvd, hp_not_mem⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨c.p, hmem⟩ ?_)
    intro r hr_mem
    rcases hr_mem with ⟨hr, hrdvd, hrn⟩
    rw [← heq] at hrdvd
    rcases hr.dvd_mul.mp hrdvd with h12 | h3
    · rcases hr.dvd_mul.mp h12 with h1 | h2
      · rcases prime_dvd_prodNat hr c.oldAtK h1 with ⟨q, hq, hrq⟩
        have hql : q ∈ l := allMem_sound c.oldAtK hold q hq
        have hqp : q.Prime := hl q hql
        rcases hqp.eq_one_or_self_of_dvd r hrq with h1' | rfl
        · exact absurd h1' hr.ne_one
        · exact absurd hql hrn
      · rcases hp.eq_one_or_self_of_dvd r h2 with h1' | rfl
        · exact absurd h1' hr.ne_one
        · exact le_rfl
    · rcases prime_dvd_prodNat hr c.newGeP h3 with ⟨q, hq, hrq⟩
      obtain ⟨hqp, hpq⟩ := allPrimeGe_sound c.newGeP hnew q hq
      rcases hqp.eq_one_or_self_of_dvd r hrq with h1' | rfl
      · exact absurd h1' hr.ne_one
      · exact hpq
  exact ⟨hkmin, hnext, hp⟩

def checkTrace (l : List ℕ) : List StepCert → Bool
  | [] => true
  | c :: cs => checkStep l c && checkTrace (c.p :: l) cs

lemma checkTrace_sound :
    ∀ (cs : List StepCert) (m : ℕ) (l : List ℕ),
      OMA.S_oeis_a174161.terms m = l →
      (∀ q ∈ l, q.Prime) →
      checkTrace l cs = true →
      ∀ (i : ℕ) (hi : i < cs.length),
        OMA.S_oeis_a174161.k (m + i + 2) = (cs[i]).kv
  | [], _, _, _, _, _, _, hi => by simp at hi
  | c :: cs, m, l, hterms, hprimes, hcheck, i, hi => by
    simp only [checkTrace, Bool.and_eq_true] at hcheck
    obtain ⟨hkmin, hnext, hp⟩ := checkStep_sound l hprimes c hcheck.1
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      change OMA.S_oeis_a174161.kmin (OMA.S_oeis_a174161.terms ((m + 2) - 2)) = c.kv
      rw [Nat.add_sub_cancel, hterms, hkmin]
    | succ i' =>
      have hterms' : OMA.S_oeis_a174161.terms (m + 1) = c.p :: l := by
        simp only [OMA.S_oeis_a174161.terms, hterms, hnext]
      have hprimes' : ∀ q ∈ c.p :: l, q.Prime := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hp
        · exact hprimes q hq
      have hi' : i' < cs.length := by simp at hi; omega
      have ih := checkTrace_sound cs (m + 1) (c.p :: l) hterms' hprimes' hcheck.2 i' hi'
      have hidx : m + (i' + 1) + 2 = (m + 1) + i' + 2 := by omega
      rw [hidx]
      exact ih

def certs : List StepCert := [
  ⟨1, 3, [], [], []⟩,
  ⟨1, 5, [], [], []⟩,
  ⟨2, 19, [[3, 3]], [], []⟩,
  ⟨1, 37, [], [], []⟩,
  ⟨1, 73, [], [], []⟩,
  ⟨1, 29, [], [5], []⟩,
  ⟨2, 23, [[3, 19]], [5], []⟩,
  ⟨2, 7, [[3, 3, 5]], [], [13]⟩,
  ⟨1, 13, [], [], []⟩,
  ⟨2, 17, [[5, 5]], [3], []⟩,
  ⟨1, 11, [], [3], []⟩,
  ⟨2, 43, [[3, 7]], [], []⟩,
  ⟨3, 257, [[5, 17], [3, 3, 19]], [], []⟩,
  ⟨2, 79, [[3, 3, 3, 19]], [13], []⟩,
  ⟨1, 157, [], [], []⟩,
  ⟨1, 313, [], [], []⟩,
  ⟨2, 139, [[5, 5, 5, 5]], [3, 3], []⟩,
  ⟨1, 277, [], [], []⟩,
  ⟨2, 41, [[7, 79]], [3, 3, 3], []⟩,
  ⟨2, 163, [[3, 3, 3, 3]], [], []⟩,
  ⟨2, 31, [[5, 5, 13]], [3, 7], []⟩,
  ⟨1, 61, [], [], []⟩,
  ⟨4, 487, [[11, 11], [3, 3, 3, 3, 3], [5, 73]], [], []⟩,
  ⟨2, 59, [[7, 139]], [3, 11], []⟩,
  ⟨2, 47, [[3, 3, 13]], [5], []⟩,
  ⟨3, 281, [[3, 31], [11, 17]], [], []⟩,
  ⟨2, 1123, [[3, 11, 17]], [], []⟩,
  ⟨1, 449, [], [5], []⟩,
  ⟨2, 359, [[3, 13, 23]], [5], []⟩,
  ⟨1, 239, [], [3], []⟩,
  ⟨1, 53, [], [3, 3], []⟩,
  ⟨2, 211, [[3, 5, 7]], [], []⟩,
  ⟨1, 421, [], [], []⟩,
  ⟨3, 101, [[29, 29], [3, 3, 11, 17]], [5, 5], []⟩,
  ⟨1, 67, [], [3], []⟩,
  ⟨2, 89, [[7, 19]], [3], []⟩,
  ⟨2, 71, [[3, 59]], [5], []⟩,
  ⟨2, 283, [[3, 47]], [], []⟩,
  ⟨1, 113, [], [5], []⟩,
  ⟨3, 677, [[3, 3, 5, 5], [11, 41]], [], []⟩,
  ⟨2, 2707, [[3, 11, 41]], [], []⟩,
  ⟨1, 5413, [], [], []⟩,
  ⟨1, 433, [], [5, 5], []⟩,
  ⟨1, 173, [], [5], []⟩,
  ⟨2, 691, [[3, 5, 23]], [], []⟩,
  ⟨1, 1381, [], [], []⟩,
  ⟨1, 251, [], [11], []⟩,
  ⟨1, 167, [], [3], []⟩,
  ⟨5, 1669, [[3, 3, 37], [23, 29], [7, 11, 13], [3, 5, 89]], [], []⟩,
  ⟨5, 5563, [[47, 71], [3, 5, 5, 89], [17, 19, 31], [13, 13, 79]], [3], []⟩,
  ⟨2, 7417, [[5, 5, 5, 89]], [3], []⟩,
  ⟨3, 44501, [[7, 13, 163], [3, 11, 29, 31]], [], []⟩,
  ⟨2, 431, [[3, 3, 11, 29, 31]], [7, 59], []⟩,
  ⟨2, 1723, [[3, 7, 41]], [], []⟩,
  ⟨2, 2297, [[5, 13, 53]], [3], []⟩,
  ⟨1, 1531, [], [3], []⟩,
  ⟨1, 3061, [], [], []⟩,
  ⟨1, 6121, [], [], []⟩,
  ⟨1, 12241, [], [], []⟩,
  ⟨1, 24481, [], [], []⟩,
  ⟨1, 4451, [], [11], []⟩,
  ⟨2, 937, [[3, 3, 23, 43]], [19], []⟩,
  ⟨1, 1873, [], [], []⟩,
  ⟨1, 107, [], [5, 7], []⟩,
  ⟨3, 641, [[3, 71], [7, 61]], [], []⟩,
  ⟨2, 233, [[3, 7, 61]], [11], []⟩,
  ⟨3, 127, [[3, 5, 31], [7, 7, 19]], [11], []⟩,
  ⟨3, 761, [[11, 23], [3, 13, 13]], [], []⟩,
  ⟨2, 179, [[3, 3, 13, 13]], [17], []⟩,
  ⟨5, 1789, [[3, 7, 17], [5, 11, 13], [29, 37], [3, 3, 3, 53]], [], []⟩,
  ⟨3, 10733, [[7, 7, 73], [3, 3, 3, 5, 53]], [], []⟩,
  ⟨2, 6133, [[3, 3, 3, 3, 5, 53]], [7], []⟩,
  ⟨1, 223, [], [5, 11], []⟩,
  ⟨3, 191, [[5, 89], [3, 3, 3, 3, 11]], [7], []⟩,
  ⟨2, 109, [[3, 127]], [7], []⟩,
  ⟨3, 653, [[7, 31], [3, 5, 29]], [], []⟩,
  ⟨2, 373, [[3, 3, 5, 29]], [7], []⟩,
  ⟨1, 149, [], [5], []⟩,
  ⟨4, 397, [[3, 3, 3, 11], [5, 7, 17], [19, 47]], [3], []⟩,
  ⟨3, 2381, [[13, 61], [3, 23, 23]], [], []⟩,
  ⟨3, 2857, [[3, 3, 23, 23], [89, 107]], [5], []⟩,
  ⟨1, 197, [], [29], []⟩,
  ⟨1, 131, [], [3], []⟩,
  ⟨2, 523, [[3, 3, 29]], [], []⟩,
  ⟨3, 3137, [[5, 11, 19], [3, 17, 41]], [], []⟩,
  ⟨2, 12547, [[3, 3, 17, 41]], [], []⟩,
  ⟨1, 1091, [], [23], []⟩,
  ⟨1, 727, [], [3], []⟩,
  ⟨1, 1453, [], [], []⟩,
  ⟨1, 83, [], [5, 7], []⟩,
  ⟨2, 331, [[3, 5, 11]], [], []⟩,
  ⟨1, 661, [], [], []⟩,
  ⟨1, 1321, [], [], []⟩,
  ⟨2, 587, [[19, 139]], [3, 3], []⟩,
  ⟨2, 2347, [[3, 17, 23]], [], []⟩,
  ⟨3, 14081, [[13, 19, 19], [3, 3, 7, 149]], [], []⟩,
  ⟨2, 151, [[3, 3, 3, 7, 149]], [373], []⟩,
  ⟨3, 181, [[7, 43], [3, 3, 67]], [5], []⟩,
  ⟨2, 241, [[19, 19]], [3], []⟩,
  ⟨7, 3373, [[13, 37], [3, 3, 107], [5, 17, 17], [41, 47], [3, 11, 73], [7, 7, 59]], [], []⟩,
  ⟨2, 1499, [[5, 19, 71]], [3, 3], []⟩,
  ⟨4, 571, [[3, 3, 3, 3, 37], [5, 11, 109], [17, 23, 23]], [3, 7], []⟩,
  ⟨3, 137, [[7, 163], [3, 761]], [5, 5], []⟩,
  ⟨2, 547, [[3, 7, 13]], [], []⟩,
  ⟨1, 1093, [], [], []⟩,
  ⟨4, 1249, [[5, 19, 23], [3, 31, 47], [79, 83]], [7], []⟩,
  ⟨1, 227, [], [11], []⟩,
  ⟨2, 907, [[3, 151]], [], []⟩,
  ⟨3, 5441, [[7, 7, 37], [3, 3, 13, 31]], [], []⟩,
  ⟨2, 3109, [[3, 3, 3, 13, 31]], [7], []⟩,
  ⟨1, 6217, [], [], []⟩,
  ⟨1, 12433, [], [], []⟩,
  ⟨1, 4973, [], [5], []⟩,
  ⟨2, 19891, [[3, 3, 5, 13, 17]], [], []⟩,
  ⟨1, 5683, [], [7], []⟩,
  ⟨1, 2273, [], [5], []⟩,
  ⟨2, 9091, [[3, 3, 5, 101]], [], []⟩,
  ⟨1, 18181, [], [], []⟩,
  ⟨1, 2797, [], [13], []⟩,
  ⟨3, 97, [[7, 17, 47], [3, 3, 11, 113]], [173], []⟩,
  ⟨1, 193, [], [], []⟩,
  ⟨4, 1543, [[5, 7, 11], [3, 257], [13, 89]], [], []⟩,
  ⟨1, 617, [], [5], []⟩,
  ⟨2, 2467, [[3, 3, 137]], [], []⟩,
  ⟨1, 4933, [], [], []⟩,
  ⟨1, 1973, [], [5], []⟩,
  ⟨1, 263, [], [3, 5], []⟩,
  ⟨2, 1051, [[3, 5, 5, 7]], [], []⟩,
  ⟨2, 467, [[11, 191]], [3, 3], []⟩,
  ⟨1, 311, [], [3], []⟩,
  ⟨4, 829, [[3, 3, 3, 23], [11, 113], [5, 373]], [3], []⟩,
  ⟨1, 1657, [], [], []⟩,
  ⟨1, 3313, [], [], []⟩,
  ⟨2, 631, [[5, 5, 5, 53]], [3, 7], []⟩,
  ⟨3, 757, [[13, 97], [3, 29, 29]], [5], []⟩,
  ⟨2, 1009, [[17, 89]], [3], []⟩,
  ⟨1, 2017, [], [], []⟩,
  ⟨2, 2689, [[37, 109]], [3], []⟩,
  ⟨4, 439, [[19, 283], [3, 3, 5, 239], [13, 17, 73]], [7, 7], []⟩,
  ⟨1, 877, [], [], []⟩,
  ⟨1, 1753, [], [], []⟩,
  ⟨1, 701, [], [5], []⟩,
  ⟨2, 2803, [[3, 467]], [], []⟩,
  ⟨4, 1319, [[5, 19, 59], [3, 37, 101], [67, 251]], [17], []⟩,
  ⟨1, 293, [], [3, 3], []⟩,
  ⟨2, 1171, [[3, 3, 5, 13]], [], []⟩,
  ⟨1, 2341, [], [], []⟩,
  ⟨2, 3121, [[31, 151]], [3], []⟩,
  ⟨4, 24967, [[79, 79], [3, 3, 19, 73], [5, 5, 7, 107]], [], []⟩,
  ⟨2, 33289, [[13, 23, 167]], [3], []⟩,
  ⟨1, 9511, [], [7], []⟩,
  ⟨1, 827, [], [23], []⟩,
  ⟨2, 3307, [[3, 19, 29]], [], []⟩,
  ⟨1, 389, [], [17], []⟩,
  ⟨3, 2333, [[3, 7, 37], [5, 311]], [], []⟩,
  ⟨3, 13997, [[3, 5, 311], [7, 31, 43]], [], []⟩,
  ⟨2, 55987, [[3, 7, 31, 43]], [], []⟩,
  ⟨1, 111973, [], [], []⟩,
  ⟨1, 44789, [], [5], []⟩,
  ⟨1, 269, [], [3, 3, 37], []⟩,
  ⟨3, 1613, [[3, 179], [5, 5, 43]], [], []⟩,
  ⟨2, 6451, [[3, 5, 5, 43]], [], []⟩,
  ⟨3, 7741, [[7, 19, 97], [3, 3, 47, 61]], [5], []⟩,
  ⟨2, 10321, [[113, 137]], [3], []⟩,
  ⟨1, 20641, [], [], []⟩,
  ⟨1, 41281, [], [], []⟩,
  ⟨1, 82561, [], [], []⟩,
  ⟨1, 883, [], [11, 17], []⟩,
  ⟨1, 353, [], [5], []⟩,
  ⟨4, 941, [[3, 5, 47], [17, 83], [29, 73]], [3], []⟩,
  ⟨3, 1129, [[3, 3, 11, 19], [53, 71]], [5], []⟩,
  ⟨3, 521, [[37, 61], [3, 5, 7, 43]], [13], []⟩,
  ⟨1, 347, [], [3], []⟩,
  ⟨3, 2081, [[3, 3, 7, 11], [19, 73]], [], []⟩,
  ⟨5, 20809, [[3, 19, 73], [7, 29, 41], [5, 11, 227], [3, 31, 179]], [], []⟩,
  ⟨1, 41617, [], [], []⟩,
  ⟨1, 83233, [], [], []⟩,
  ⟨2, 110977, [[5, 13, 13, 197]], [3], []⟩,
  ⟨1, 221953, [], [], []⟩,
  ⟨1, 1153, [], [5, 7, 11], []⟩,
  ⟨1, 461, [], [5], []⟩,
  ⟨1, 307, [], [3], []⟩,
  ⟨1, 613, [], [], []⟩,
  ⟨3, 3677, [[5, 5, 7, 7], [3, 19, 43]], [], []⟩,
  ⟨3, 1697, [[3, 3, 19, 43], [7, 11, 191]], [13], []⟩,
  ⟨3, 10181, [[3, 3, 13, 29], [11, 617]], [], []⟩,
  ⟨3, 643, [[3, 11, 617], [193, 211]], [5, 19], []⟩,
  ⟨2, 857, [[5, 257]], [3], []⟩,
  ⟨4, 457, [[3, 571], [23, 149], [53, 97]], [3, 5], []⟩,
  ⟨3, 2741, [[11, 83], [3, 3, 7, 29]], [], []⟩,
  ⟨2, 577, [[3, 3, 3, 7, 29]], [19], []⟩,
  ⟨2, 769, [[1153]], [3], []⟩,
  ⟨3, 659, [[29, 53], [3, 5, 5, 41]], [7], []⟩,
  ⟨5, 599, [[3, 439], [5, 17, 31], [59, 67], [3, 7, 251]], [11], []⟩,
  ⟨2, 479, [[3, 3, 7, 19]], [5], []⟩,
  ⟨2, 383, [[3, 11, 29]], [5], []⟩,
  ⟨4, 1021, [[3, 3, 5, 17], [1531], [2297]], [3], []⟩,
  ⟨2, 1361, [[13, 157]], [3], []⟩,
  ⟨2, 5443, [[3, 907]], [], []⟩,
  ⟨4, 43543, [[5, 7, 311], [3, 3, 41, 59], [17, 17, 113]], [], []⟩,
  ⟨1, 17417, [], [5], []⟩,
  ⟨1, 683, [], [3, 17], []⟩,
  ⟨2, 2731, [[3, 5, 7, 13]], [], []⟩,
  ⟨5, 9103, [[43, 127], [3, 11, 331], [5, 29, 113], [7, 3121]], [3], []⟩,
  ⟨2, 229, [[5, 11, 331]], [3, 53], []⟩,
  ⟨3, 1373, [[457], [3, 5, 61]], [], []⟩,
  ⟨3, 8237, [[3, 3, 5, 61], [17, 17, 19]], [], []⟩,
  ⟨6, 1019, [[3, 17, 17, 19], [47, 701], [73, 677], [3, 5, 23, 191], [7, 7, 41, 41]], [97], []⟩,
  ⟨3, 6113, [[3, 7, 97], [5, 5, 163]], [], []⟩,
  ⟨2, 499, [[3, 5, 5, 163]], [7, 7], []⟩,
  ⟨1, 997, [], [], []⟩,
  ⟨1, 1993, [], [], []⟩,
  ⟨1, 797, [], [5], []⟩,
  ⟨2, 3187, [[3, 3, 3, 59]], [], []⟩,
  ⟨1, 6373, [], [], []⟩,
  ⟨1, 2549, [], [5], []⟩,
  ⟨1, 1699, [], [3], []⟩,
  ⟨3, 10193, [[43, 79], [3, 3, 5, 151]], [], []⟩,
  ⟨2, 40771, [[3, 3, 3, 5, 151]], [], []⟩,
  ⟨1, 1117, [], [73], []⟩,
  ⟨2, 1489, [[7, 11, 29]], [3], []⟩,
  ⟨3, 8933, [[13, 229], [3, 5, 397]], [], []⟩,
  ⟨2, 35731, [[3, 3, 5, 397]], [], []⟩,
  ⟨3, 809, [[13, 23, 239], [3, 11, 61, 71]], [5, 53], []⟩,
  ⟨2, 647, [[3, 7, 7, 11]], [5], []⟩,
  ⟨2, 199, [[3, 431]], [13], []⟩,
  ⟨3, 1193, [[397], [3, 5, 53]], [], []⟩,
  ⟨2, 367, [[3, 3, 5, 53]], [13], []⟩,
  ⟨1, 733, [], [], []⟩,
  ⟨2, 977, [[5, 293]], [3], []⟩,
  ⟨2, 3907, [[3, 3, 7, 31]], [], []⟩,
  ⟨1, 601, [], [13], []⟩,
  ⟨1, 1201, [], [], []⟩,
  ⟨2, 1601, [[7, 7, 7, 7]], [3], []⟩,
  ⟨2, 337, [[3, 11, 97]], [19], []⟩,
  ⟨1, 673, [], [], []⟩,
  ⟨5, 2243, [[5, 269], [3, 3, 13, 23], [11, 367], [7, 769]], [3], []⟩,
  ⟨2, 8971, [[3, 5, 13, 23]], [], []⟩,
  ⟨2, 443, [[7, 11, 233]], [3, 3, 3, 3], []⟩,
  ⟨3, 2657, [[3, 5, 59], [7, 11, 23]], [], []⟩,
  ⟨2, 10627, [[3, 7, 11, 23]], [], []⟩,
  ⟨1, 401, [], [53], []⟩,
  ⟨4, 1069, [[3, 3, 89], [7, 229], [5, 13, 37]], [3], []⟩,
  ⟨1, 2137, [], [], []⟩,
  ⟨1, 4273, [], [], []⟩,
  ⟨1, 1709, [], [5], []⟩,
  ⟨2, 1367, [[3, 17, 67]], [5], []⟩,
  ⟨1, 911, [], [3], []⟩,
  ⟨1, 607, [], [3], []⟩,
  ⟨1, 1213, [], [], []⟩,
  ⟨7, 16981, [[5, 5, 97], [3, 3, 7, 7, 11], [19, 383], [31, 313], [3, 13, 311], [5, 41, 71]], [], []⟩,
  ⟨1, 33961, [], [], []⟩,
  ⟨2, 45281, [[7, 31, 313]], [3], []⟩,
  ⟨1, 30187, [], [3], []⟩,
  ⟨1, 60373, [], [], []⟩,
  ⟨3, 362237, [[5, 19, 31, 41], [3, 101, 797]], [], []⟩,
  ⟨2, 1448947, [[3, 3, 101, 797]], [], []⟩,
  ⟨1, 2897893, [], [], []⟩,
  ⟨1, 8461, [], [5, 137], []⟩,
  ⟨1, 16921, [], [], []⟩,
  ⟨1, 787, [], [43], []⟩,
  ⟨2, 1049, [[11, 11, 13]], [3], []⟩,
  ⟨2, 839, [[3, 3, 233]], [5], []⟩,
  ⟨3, 719, [[3, 13, 43], [5, 11, 61]], [7], []⟩,
  ⟨6, 8627, [[3, 479], [5, 5, 5, 23], [19, 227], [3, 3, 3, 3, 71], [7, 13, 79]], [], []⟩,
  ⟨3, 271, [[3, 3, 3, 3, 3, 71], [11, 3137]], [191], []⟩,
  ⟨1, 541, [], [], []⟩,
  ⟨2, 103, [[23, 47]], [3, 7], []⟩,
  ⟨4, 823, [[5, 41], [3, 137], [617]], [], []⟩,
  ⟨2, 1097, [[5, 7, 47]], [3], []⟩,
  ⟨3, 6581, [[3, 17, 43], [41, 107]], [], []⟩,
  ⟨2, 2393, [[3, 41, 107]], [11], []⟩,
  ⟨2, 563, [[3, 5, 11, 29]], [17], []⟩,
  ⟨2, 2251, [[3, 3, 5, 5, 5]], [], []⟩,
  ⟨2, 3001, [[7, 643]], [3], []⟩,
  ⟨2, 4001, [[17, 353]], [3], []⟩,
  ⟨2, 1231, [[3, 3, 7, 127]], [13], []⟩,
  ⟨6, 14771, [[23, 107], [3, 3, 547], [5, 7, 211], [43, 229], [3, 11, 373]], [], []⟩,
  ⟨2, 59083, [[3, 43, 229]], [], []⟩,
  ⟨1, 23633, [], [5], []⟩,
  ⟨2, 94531, [[3, 5, 23, 137]], [], []⟩,
  ⟨1, 189061, [], [], []⟩,
  ⟨1, 3469, [], [109], []⟩,
  ⟨1, 991, [], [7], []⟩,
  ⟨4, 7927, [[7, 283], [3, 1321], [5, 29, 41]], [], []⟩,
  ⟨5, 26423, [[83, 191], [3, 3, 13, 271], [199, 239], [5, 11, 1153]], [3], []⟩,
  ⟨2, 105691, [[3, 5, 13, 271]], [], []⟩,
  ⟨2, 557, [[29, 37, 197]], [3, 11, 23], []⟩,
  ⟨5, 5569, [[3, 7, 53], [17, 131], [13, 257], [3, 3, 3, 3, 5, 11]], [], []⟩,
  ⟨3, 33413, [[7, 37, 43], [3, 3, 3, 3, 5, 5, 11]], [], []⟩,
  ⟨4, 89101, [[3, 3, 3, 3, 3, 5, 5, 11], [7, 61, 313], [29, 31, 223]], [3], []⟩,
  ⟨2, 118801, [[19, 83, 113]], [3], []⟩,
  ⟨3, 3853, [[7, 7, 13, 373], [3, 23, 71, 97]], [5, 37], []⟩,
  ⟨3, 23117, [[5, 23, 67], [3, 11, 467]], [], []⟩,
  ⟨2, 92467, [[3, 3, 11, 467]], [], []⟩,
  ⟨2, 123289, [[7, 29, 911]], [3], []⟩,
  ⟨1, 246577, [], [], []⟩,
  ⟨1, 29009, [], [17], []⟩,
  ⟨3, 15823, [[3, 83, 233], [5, 23, 1009]], [11], []⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
lemma trace_ok : checkTrace [2] certs = true := rfl

set_option maxRecDepth 50000 in
lemma kvs_le_7 : certs.all (fun c => decide (c.kv ≤ 7)) = true := rfl

set_option maxRecDepth 50000 in
lemma certs_len : certs.length = 299 := rfl

set_option maxRecDepth 50000 in
lemma wit1 : (certs[0]'(by rw [certs_len]; omega)).kv = 1 := rfl
set_option maxRecDepth 50000 in
lemma wit2 : (certs[2]'(by rw [certs_len]; omega)).kv = 2 := rfl
set_option maxRecDepth 50000 in
lemma wit3 : (certs[12]'(by rw [certs_len]; omega)).kv = 3 := rfl
set_option maxRecDepth 50000 in
lemma wit4 : (certs[22]'(by rw [certs_len]; omega)).kv = 4 := rfl
set_option maxRecDepth 50000 in
lemma wit5 : (certs[48]'(by rw [certs_len]; omega)).kv = 5 := rfl
set_option maxRecDepth 50000 in
lemma wit6 : (certs[207]'(by rw [certs_len]; omega)).kv = 6 := rfl
set_option maxRecDepth 50000 in
lemma wit7 : (certs[99]'(by rw [certs_len]; omega)).kv = 7 := rfl

end A174161H2

theorem OMA.solution : OMA.R_oeis_a174161_R1_H2_R1_H1_R1.H2 := by
  intro n j hn150 hn300 hn2 hj1 hjk
  have htrace := A174161H2.checkTrace_sound A174161H2.certs 0 [2] rfl
    (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact Nat.prime_two)
    A174161H2.trace_ok
  have hlen := A174161H2.certs_len
  have hni : n - 2 < A174161H2.certs.length := by omega
  have hkn : OMA.S_oeis_a174161.k n = (A174161H2.certs[n - 2]'hni).kv := by
    have h := htrace (n - 2) hni
    have heq : 0 + (n - 2) + 2 = n := by omega
    rwa [heq] at h
  have hle7 : OMA.S_oeis_a174161.k n ≤ 7 := by
    rw [hkn]
    have hall := List.all_eq_true.mp A174161H2.kvs_le_7
    exact of_decide_eq_true (hall _ (List.getElem_mem hni))
  have hj7 : j ≤ 7 := le_trans hjk hle7
  interval_cases j
  · exact ⟨2, by omega, (htrace 0 (by omega)).trans A174161H2.wit1⟩
  · exact ⟨4, by omega, (htrace 2 (by omega)).trans A174161H2.wit2⟩
  · exact ⟨14, by omega, (htrace 12 (by omega)).trans A174161H2.wit3⟩
  · exact ⟨24, by omega, (htrace 22 (by omega)).trans A174161H2.wit4⟩
  · exact ⟨50, by omega, (htrace 48 (by omega)).trans A174161H2.wit5⟩
  · exact ⟨209, by omega, (htrace 207 (by omega)).trans A174161H2.wit6⟩
  · exact ⟨101, by omega, (htrace 99 (by omega)).trans A174161H2.wit7⟩
