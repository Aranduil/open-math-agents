import OMAReductions.R_oeis_a014945_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

namespace A014945_H1

private def powModAux (b e m acc : ℕ) : ℕ → ℕ
  | 0 => acc % m
  | fuel + 1 =>
    if e = 0 then acc % m
    else
      powModAux (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc % m) fuel

private lemma powModAux_eq :
    ∀ fuel b e m acc, e < 2 ^ fuel → powModAux b e m acc fuel = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | fuel + 1, b, e, m, acc, he => by
    unfold powModAux
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [powModAux_eq fuel _ _ _ _ hhalf]
      have he_eq : e = 2 * (e / 2) + 1 := by omega
      calc
        ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
            = ((acc * b) * (b * b) ^ (e / 2)) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = (acc * b ^ e) % m := by
              congr 1
              conv_rhs => rw [he_eq, pow_add, pow_one, pow_mul, sq]
              ring
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [powModAux_eq fuel _ _ _ _ hhalf]
      have he_eq : e = 2 * (e / 2) := by omega
      calc
        ((acc % m) * (b * b % m) ^ (e / 2)) % m
            = (acc * (b * b) ^ (e / 2)) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = (acc * b ^ e) % m := by
              congr 1
              conv_rhs => rw [he_eq, pow_mul, sq]

private def facProd (facs : List (ℕ × ℕ)) : ℕ :=
  facs.foldr (fun x acc => x.1 ^ x.2 * acc) 1

private lemma prime_mem_of_dvd_facProd {q : ℕ} (hq : q.Prime) :
    ∀ facs : List (ℕ × ℕ), (∀ x ∈ facs, x.1.Prime) → q ∣ facProd facs → ∃ x ∈ facs, q = x.1
  | [], _, hdvd => by
    simp [facProd] at hdvd
    exact False.elim (hq.ne_one hdvd)
  | x :: rest, hpr, hdvd => by
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hd1 | hd2
    · have hd1' : q ∣ x.1 := hq.dvd_of_dvd_pow hd1
      have hx : x.1.Prime := hpr x List.mem_cons_self
      rcases (Nat.dvd_prime hx).mp hd1' with h1 | hEq
      · exact False.elim (hq.ne_one h1)
      · exact ⟨x, List.mem_cons_self, hEq⟩
    · obtain ⟨y, hy, hEq⟩ :=
        prime_mem_of_dvd_facProd hq rest (fun z hz => hpr z (List.mem_cons_of_mem x hz)) hd2
      exact ⟨y, List.mem_cons_of_mem x hy, hEq⟩

private lemma prime_of_lucas {p a : ℕ} {facs : List (ℕ × ℕ)}
    (hp1 : 1 < p) (hp90 : p < 2 ^ 90)
    (hfac : facProd facs = p - 1)
    (hpr : ∀ x ∈ facs, x.1.Prime)
    (hpow1 : powModAux a (p - 1) p 1 90 = 1)
    (hpow_ne : ∀ x ∈ facs, powModAux a ((p - 1) / x.1) p 1 90 ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have hmod : a ^ (p - 1) % p = 1 := by
      have h := powModAux_eq 90 a (p - 1) p 1 (by omega)
      rw [one_mul] at h
      exact h.symm.trans hpow1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hmod]
    simp
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨x, hx, hqx⟩ := prime_mem_of_dvd_facProd hq facs hpr hdvd
    have hne := hpow_ne x hx
    rw [← hqx] at hne
    have hdiv_lt : (p - 1) / q < 2 ^ 90 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod : a ^ ((p - 1) / q) % p ≠ 1 := by
      have h := powModAux_eq 90 a ((p - 1) / q) p 1 hdiv_lt
      rw [one_mul] at h
      intro heq
      exact hne (h.trans heq)
    intro heq
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = (1 : ZMod p) := by
      simpa using heq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1] at hval
    exact hmod hval

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 61, 67, 73, 127, 157, 163, 191, 193, 269, 283, 337,
   439, 571, 617]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def prattTable : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [ (1289, 6, [(2, 3), (7, 1), (23, 1)]),
    (2593, 7, [(2, 5), (3, 4)]),
    (3229, 6, [(2, 2), (3, 1), (269, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (14197, 11, [(2, 2), (3, 1), (7, 1), (13, 2)]),
    (17191, 3, [(2, 1), (3, 2), (5, 1), (191, 1)]),
    (27409, 13, [(2, 4), (3, 1), (571, 1)]),
    (70687, 5, [(2, 1), (3, 3), (7, 1), (11, 1), (17, 1)]),
    (71119, 3, [(2, 1), (3, 4), (439, 1)]),
    (87211, 13, [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)]),
    (92737, 5, [(2, 6), (3, 2), (7, 1), (23, 1)]),
    (135433, 5, [(2, 3), (3, 4), (11, 1), (19, 1)]),
    (174763, 17, [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]),
    (262657, 5, [(2, 9), (3, 3), (19, 1)]),
    (602999, 11, [(2, 1), (11, 1), (27409, 1)]),
    (649657, 5, [(2, 3), (3, 2), (7, 1), (1289, 1)]),
    (699053, 2, [(2, 2), (174763, 1)]),
    (748819, 3, [(2, 1), (3, 3), (7, 2), (283, 1)]),
    (3393713, 3, [(2, 4), (7, 1), (157, 1), (193, 1)]),
    (97685839, 6, [(2, 1), (3, 4), (602999, 1)]),
    (272010961, 11, [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)]),
    (77158673929, 11, [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]),
    (147192338057, 3, [(2, 3), (23, 1), (29, 2), (67, 1), (14197, 1)]),
    (4363953127297, 5, [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]),
    (4432676798593, 5, [(2, 7), (3, 2), (7, 2), (43, 1), (337, 1), (5419, 1)]),
    (6417545220131, 2, [(2, 1), (5, 1), (11, 1), (17191, 1), (3393713, 1)]),
    (26032885845392093851, 7,
      [(2, 1), (3, 2), (5, 2), (7, 2), (13, 1), (617, 1), (147192338057, 1)]),
    (2741672362528725535068727, 3,
      [(2, 1), (3, 1), (7, 2), (61, 1), (337, 1), (70687, 1), (6417545220131, 1)]) ]

private def checkCert (known : List ℕ) (entry : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let p := entry.1
  let a := entry.2.1
  let facs := entry.2.2
  decide (1 < p) && decide (p < 2 ^ 90) &&
    (facProd facs == p - 1) &&
    facs.all (fun x => known.any (fun r => r == x.1)) &&
    (powModAux a (p - 1) p 1 90 == 1) &&
    facs.all (fun x => powModAux a ((p - 1) / x.1) p 1 90 != 1)

private def checkTable (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | e :: rest => checkCert known e && checkTable (e.1 :: known) rest

private lemma checkTable_sound :
    ∀ table known, checkTable known table = true → (∀ q ∈ known, q.Prime) →
      ∀ q ∈ known ++ table.map Prod.fst, q.Prime
  | [], known, _, hkn, q, hq => by
    simp only [List.map_nil, List.append_nil] at hq
    exact hkn q hq
  | e :: rest, known, hchk, hkn, q, hq => by
    simp only [checkTable, Bool.and_eq_true] at hchk
    obtain ⟨hcert, hrest⟩ := hchk
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.any_eq_true, bne_iff_ne] at hcert
    obtain ⟨⟨⟨⟨⟨hp1, hp90⟩, hfac⟩, hmem⟩, hpow1⟩, hpow_ne⟩ := hcert
    have hpr_facs : ∀ x ∈ e.2.2, x.1.Prime := by
      intro x hx
      obtain ⟨r, hr, hreq⟩ := hmem x hx
      rw [← hreq]
      exact hkn r hr
    have he_prime : e.1.Prime :=
      prime_of_lucas hp1 hp90 hfac hpr_facs hpow1 hpow_ne
    have hkn' : ∀ r ∈ e.1 :: known, r.Prime := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact he_prime
      · exact hkn r hr'
    have hih := checkTable_sound rest (e.1 :: known) hrest hkn'
    apply hih q
    simp only [List.mem_append, List.map_cons, List.mem_cons] at hq ⊢
    rcases hq with hq | rfl | hq
    · exact Or.inl (Or.inr hq)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hq

private lemma pratt_ok : checkTable smallPrimes prattTable = true := by
  decide +kernel

private def allPrimes : List ℕ :=
  smallPrimes ++ prattTable.map Prod.fst

private lemma allPrimes_prime : ∀ q ∈ allPrimes, q.Prime :=
  checkTable_sound prattTable smallPrimes pratt_ok smallPrimes_prime

private lemma prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ ps : List ℕ, (∀ q ∈ ps, q.Prime) → p ∣ ps.prod → p ∈ ps
  | [], _, hdvd => by
    simp at hdvd
    exact False.elim (hp.ne_one hdvd)
  | q :: rest, hpr, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hd1 | hd2
    · have hq : q.Prime := hpr q List.mem_cons_self
      rcases (Nat.dvd_prime hq).mp hd1 with h1 | rfl
      · exact False.elim (hp.ne_one h1)
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem q
        (prime_mem_of_dvd_prod hp rest (fun r hr => hpr r (List.mem_cons_of_mem q hr)) hd2)

private lemma not_sq_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ ps : List ℕ, ps.Nodup → (∀ q ∈ ps, q.Prime) → ¬ p ^ 2 ∣ ps.prod
  | [], _, _, hdvd => by
    simp only [List.prod_nil] at hdvd
    have h1 : p ∣ 1 := dvd_trans ⟨p, sq p⟩ hdvd
    exact hp.not_dvd_one h1
  | q :: rest, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons] at hdvd
    have hq : q.Prime := hpr q List.mem_cons_self
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem q hr)
    by_cases hpq : p = q
    · subst hpq
      rw [sq] at hdvd
      have hd : p ∣ rest.prod := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      exact hnd.1 (prime_mem_of_dvd_prod hp rest hrest hd)
    · have hcop : Nat.Coprime (p ^ 2) q :=
        ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
      have hd : p ^ 2 ∣ rest.prod := hcop.dvd_of_dvd_mul_left hdvd
      exact not_sq_dvd_prod hp rest hnd.2 hrest hd

private def kFactors : List (ℕ × List ℕ) :=
  [ (1, [3]),
    (3, [3, 7]),
    (9, [3, 7, 19, 73]),
    (21, [3, 7, 43, 127, 337, 5419]),
    (27, [3, 7, 19, 73, 87211, 262657]),
    (63, [3, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]),
    (81, [3, 7, 19, 73, 163, 2593, 71119, 87211, 135433, 262657, 97685839, 272010961]),
    (147, [3, 7, 43, 127, 337, 5419, 748819, 4363953127297, 4432676798593,
           26032885845392093851, 2741672362528725535068727]) ]

private def validKs : List ℕ := [1, 3, 9, 21, 27, 63, 81, 147]

private lemma checkValidKs :
    (List.range 150).all (fun i =>
      let k := i + 1
      (k != 1 && powModAux 4 k k 1 10 != 1) || validKs.any (fun v => v == k)) = true := by
  decide +kernel

private lemma checkKFactors :
    kFactors.all (fun e =>
      decide e.2.Nodup &&
      e.2.all (fun q => allPrimes.any (fun r => r == q)) &&
      (e.1 * e.2.prod + 1 == 4 ^ e.1)) = true := by
  decide +kernel

private lemma kFactors_cover :
    validKs.all (fun k => kFactors.any (fun e => e.1 == k)) = true := by
  decide +kernel

private lemma not_sq_dvd_quot {k p : ℕ} (hkhi : k ≤ 150) (hkpos : 0 < k)
    (hdvd : k ∣ 4 ^ k - 1) (hp : p.Prime) : ¬ p ^ 2 ∣ (4 ^ k - 1) / k := by
  have hk_mem : k ∈ validKs := by
    have hchk := (List.all_eq_true.mp checkValidKs) (k - 1) (List.mem_range.mpr (by omega))
    have hsub : k - 1 + 1 = k := by omega
    simp only [hsub, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
      beq_iff_eq] at hchk
    rcases hchk with ⟨hk1, hpow⟩ | ⟨v, hv, rfl⟩
    · exfalso
      have h1le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have hmod0 : (4 ^ k - 1) % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdiv := Nat.div_add_mod (4 ^ k - 1) k
      rw [hmod0, add_zero] at hdiv
      have h4 : 4 ^ k = k * ((4 ^ k - 1) / k) + 1 := by omega
      have hmod1 : 4 ^ k % k = 1 := by
        rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hpm := powModAux_eq 10 4 k k 1 (by omega)
      rw [one_mul, hmod1] at hpm
      exact hpow hpm
    · exact hv
  have hex := (List.all_eq_true.mp kFactors_cover) k hk_mem
  rw [List.any_eq_true] at hex
  obtain ⟨e, he_mem, he_k⟩ := hex
  rw [beq_iff_eq] at he_k
  have hok := (List.all_eq_true.mp checkKFactors) e he_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hnd, hpr_mem⟩, hprod⟩ := hok
  rw [he_k] at hprod
  have hquot : (4 ^ k - 1) / k = e.2.prod := by
    have hsub : 4 ^ k - 1 = k * e.2.prod := by omega
    rw [hsub, Nat.mul_div_cancel_left _ hkpos]
  rw [hquot]
  refine not_sq_dvd_prod hp e.2 hnd (fun q hq => ?_)
  obtain ⟨r, hr, rfl⟩ := hpr_mem q hq
  exact allPrimes_prime r hr

end A014945_H1

theorem OMA.solution : OMA.R_oeis_a014945_R1_H1_R1_H1_R1.H1 := by
  intro k p hkhi hkpos hdvd hp _ _ _ _
  exact A014945_H1.not_sq_dvd_quot hkhi hkpos hdvd hp
