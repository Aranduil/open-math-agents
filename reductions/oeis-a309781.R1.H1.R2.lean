import OMAReductions.R_oeis_a309781_R1

-- Reduction oeis-a309781.R1.H1.R2 of step oeis-a309781.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a309781_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a309781.R1.lean
-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma exists_finset_primes_mod_three (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ ∀ q ∈ S, q.Prime ∧ 7 ≤ q ∧ q % 3 = 1 := by
  induction n with
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨S, hcard, hS⟩
    let B : ℕ := max 6 (S.sup id)
    obtain ⟨p, hpB, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq B (q := 3) (a := 1) (by omega) (by decide)
    have hp7 : 7 ≤ p := by
      have : 6 ≤ B := le_max_left 6 (S.sup id)
      omega
    have hp_not_mem : p ∉ S := by
      intro hmem
      have hle1 : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      have hle2 : S.sup id ≤ B := le_max_right 6 (S.sup id)
      omega
    refine ⟨insert p S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact ⟨hp_prime, hp7, hp_mod⟩
      · exact hS q hqS

private lemma prod_mod_three_eq_one {S : Finset ℕ} (hS : ∀ q ∈ S, q % 3 = 1) :
    (∏ q ∈ S, q) % 3 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hS a (Finset.mem_insert_self a s),
        ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

private lemma a_set_nonempty (n : ℕ) :
    {m : ℕ | Even m ∧ (OMA.S_oeis_a309781.oddPF m).card = n ∧
      ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p}.Nonempty := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_primes_mod_three n
  let P : ℕ := ∏ q ∈ S, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hS q hq).1.pos
  let m : ℕ := 4 * P
  have hoddPF : OMA.S_oeis_a309781.oddPF m = S := by
    unfold OMA.S_oeis_a309781.oddPF
    have hpf : m.primeFactors = (4 : ℕ).primeFactors ∪ S := by
      dsimp [m, P]
      rw [Nat.primeFactors_mul (by omega) (by omega),
          Nat.primeFactors_prod (fun q hq => (hS q hq).1)]
    rw [hpf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨h4 | hpS, hp2⟩
      · exfalso
        have hp_dvd_2 : p ∣ 2 ^ 2 := h4.2.1
        have hp_dvd : p ∣ 2 := h4.1.dvd_of_dvd_pow hp_dvd_2
        rcases (Nat.prime_two).eq_one_or_self_of_dvd p hp_dvd with h | h
        · exact h4.1.ne_one h
        · exact hp2 h
      · exact hpS
    · intro hpS
      have hp7 : 7 ≤ p := (hS p hpS).2.1
      exact ⟨Or.inr hpS, by omega⟩
  refine ⟨m, ⟨2 * P, by dsimp [m]; ring⟩, ?_, ?_⟩
  · rw [hoddPF, hcard]
  · intro p hp_mem
    rw [hoddPF] at hp_mem
    obtain ⟨hp_prime, hp7, hp_mod⟩ := hS p hp_mem
    refine ⟨p - 3, by omega, by omega, ?_⟩
    have hP_erase : p * (∏ q ∈ S.erase p, q) = P :=
      Finset.mul_prod_erase S id hp_mem
    let Q : ℕ := 4 * ∏ q ∈ S.erase p, q
    have hm_eq : m = p * Q := by
      dsimp [m, Q]
      rw [← hP_erase]
      ring
    have hQ_mod : Q % 3 = 1 := by
      dsimp [Q]
      rw [Nat.mul_mod, prod_mod_three_eq_one (fun q hq => (hS q (Finset.mem_of_mem_erase hq)).2.2)]
    have hQ_ge1 : 1 ≤ Q := by
      have : 0 < ∏ q ∈ S.erase p, q :=
        Finset.prod_pos fun q hq => (hS q (Finset.mem_of_mem_erase hq)).1.pos
      dsimp [Q]
      omega
    have h3dvd : 3 ∣ Q - 1 := by omega
    rcases h3dvd with ⟨t, ht⟩
    refine ⟨(p : ℤ) * (t : ℤ) + 1, ?_⟩
    have hsub_p : (p : ℤ) - ((p - 3 : ℕ) : ℤ) = 3 := by omega
    have hm_sub : (m : ℤ) - ((p - 3 : ℕ) : ℤ) = 3 * ((p : ℤ) * (t : ℤ) + 1) := by
      have hQz : (Q : ℤ) = 3 * (t : ℤ) + 1 := by omega
      have hmz : (m : ℤ) = (p : ℤ) * (Q : ℤ) := by exact_mod_cast hm_eq
      have hp3z : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
      rw [hmz, hQz, hp3z]
      ring
    rw [hsub_p, hm_sub]

private lemma a_spec (n : ℕ) :
    Even (OMA.S_oeis_a309781.a n) ∧
    (OMA.S_oeis_a309781.oddPF (OMA.S_oeis_a309781.a n)).card = n ∧
    ∀ p ∈ OMA.S_oeis_a309781.oddPF (OMA.S_oeis_a309781.a n),
      OMA.S_oeis_a309781.Good (OMA.S_oeis_a309781.a n) p :=
  Nat.sInf_mem (a_set_nonempty n)

private lemma a_le_of_mem {n m : ℕ} (heven : Even m)
    (hcard : (OMA.S_oeis_a309781.oddPF m).card = n)
    (hgood : ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p) :
    OMA.S_oeis_a309781.a n ≤ m :=
  Nat.sInf_le ⟨heven, hcard, hgood⟩

private lemma a_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < OMA.S_oeis_a309781.a n := by
  by_contra h0
  have ha0 : OMA.S_oeis_a309781.a n = 0 := by omega
  have hcard := (a_spec n).2.1
  rw [ha0] at hcard
  unfold OMA.S_oeis_a309781.oddPF at hcard
  simp at hcard
  omega

private lemma mem_oddPF_iff {m p : ℕ} (hm : m ≠ 0) :
    p ∈ OMA.S_oeis_a309781.oddPF m ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  unfold OMA.S_oeis_a309781.oddPF
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
  tauto

private lemma not_three_dvd_of_even_good {m : ℕ} (hm_pos : 0 < m) (heven : Even m)
    (hgood : ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p) :
    ¬ 3 ∣ m := by
  intro h3
  have hmem : 3 ∈ OMA.S_oeis_a309781.oddPF m :=
    (mem_oddPF_iff (by omega)).mpr ⟨by norm_num, by omega, h3⟩
  obtain ⟨k, hk0, hk3, hdvd⟩ := hgood 3 hmem
  have hk1 : k = 1 := by omega
  subst hk1
  rcases heven with ⟨r, rfl⟩
  rcases hdvd with ⟨t, ht⟩
  omega

private lemma not_three_dvd_a {n : ℕ} (hn : 1 ≤ n) :
    ¬ 3 ∣ OMA.S_oeis_a309781.a n :=
  not_three_dvd_of_even_good (a_pos_of_pos hn) (a_spec n).1 (a_spec n).2.2


open OMA.S_oeis_a309781

private lemma radical_sq (m : ℕ) : Squarefree (∏ p ∈ m.primeFactors, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq ne
    have h := (Nat.mem_primeFactors.mp hp).1
    have k := (Nat.mem_primeFactors.mp hq).1
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes h k).mpr ne)
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.prime.squarefree

private lemma residue_three {m p : ℕ} (hp : 3 < p) (h : m % 3 = p % 3) : Good m p := by
  refine ⟨p-3, by omega, by omega, ?_⟩
  rw [show (p:ℤ) - ((p-3:ℕ):ℤ) = 3 by omega]
  omega

private lemma incompatible {m : ℕ} (pos : 0 < m) (he : Even m)
    (ok : ∀ p ∈ oddPF m, Good m p) : ¬ 35 ∣ m := by
  intro h
  obtain ⟨k,hk,hu,hd⟩ := ok 5 ((mem_oddPF_iff pos.ne').mpr ⟨by decide,by decide,by omega⟩)
  obtain ⟨l,hl,hv,hd'⟩ := ok 7 ((mem_oddPF_iff pos.ne').mpr ⟨by decide,by decide,by omega⟩)
  obtain ⟨t,ht⟩ := he
  have hk3 : k ≤ 3 := by omega
  have hl5 : l ≤ 5 := by omega
  interval_cases k <;> norm_num at hd <;> try omega
  all_goals interval_cases l <;> norm_num at hd' <;> omega

/-- One residue class. A competitor only needs to beat 2B. -/
def H1 : Prop :=
  ∀ B : ℕ, 0 < B → Even B → Squarefree B → ¬ 3 ∣ B → 3 ≤ (oddPF B).card →
    (∀ p ∈ oddPF B, p % 3 = (2*B) % 3) → (∃ p ∈ oddPF B, ¬ Good B p) →
    ∃ t : ℕ, t < 2*B ∧ Even t ∧ (oddPF t).card = (oddPF B).card ∧
      ∀ p ∈ oddPF t, Good t p

/-- Mixed residues. Only the first successful multiplier for each fixed
set of prime divisors has to be beaten. -/
def H2 : Prop :=
  ∀ B d : ℕ, 0 < B → Even B → Squarefree B → ¬ 3 ∣ B → ¬ 35 ∣ B →
    3 ≤ (oddPF B).card →
    (∃ p ∈ oddPF B, p % 3 = 1) → (∃ q ∈ oddPF B, q % 3 = 2) →
    1 < d → d.primeFactors ⊆ B.primeFactors →
    (∀ p ∈ oddPF B, Good (B*d) p) →
    (∀ c : ℕ, 0 < c → c < d → c.primeFactors ⊆ B.primeFactors →
      ∃ p ∈ oddPF B, ¬ Good (B*c) p) →
    ∃ t : ℕ, t < B*d ∧ Even t ∧ (oddPF t).card = (oddPF B).card ∧
      ∀ p ∈ oddPF t, Good t p

theorem main : H1 → H2 → OMA.R_oeis_a309781_R1.H1 := by
  intro h1 h2 n hn
  let m := a n
  let B := ∏ p ∈ m.primeFactors, p
  have hm : 0 < m := a_pos_of_pos (by omega)
  obtain ⟨he, hc, ok⟩ := a_spec n
  change Even m at he
  change (oddPF m).card = n at hc
  change ∀ p ∈ oddPF m, Good m p at ok
  have hs : Squarefree B := radical_sq m
  have pos : 0 < B := Nat.pos_of_ne_zero hs.ne_zero
  have fac : B.primeFactors = m.primeFactors := Nat.primeFactors_prod_primeFactors m
  have pf : oddPF B = oddPF m := by unfold oddPF; rw [fac]
  have card : (oddPF B).card = n := by rw [pf,hc]
  have htwo : 2 ∈ B.primeFactors := by
    rw [fac]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hm.ne'⟩
  have even : Even B := even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp htwo).2.1
  have div : B ∣ m := Nat.prod_primeFactors_dvd m
  have h3 : ¬ 3 ∣ B := fun h => not_three_dvd_a (by omega : 1 ≤ n) (h.trans div)
  have h35 : ¬ 35 ∣ B := fun h => incompatible hm he ok (h.trans div)
  have larger (t : ℕ) (ht : Even t) (hct : (oddPF t).card = (oddPF B).card)
      (htp : ∀ p ∈ oddPF t, Good t p) : m ≤ t :=
    a_le_of_mem ht (hct.trans card) htp
  obtain ⟨d, hd⟩ := div
  by_cases hd1 : d = 1
  · change Squarefree m
    rw [hd, hd1, mul_one]
    exact hs
  have dl : 1 < d := by
    have dz : d ≠ 0 := by intro e; rw [e,mul_zero] at hd; omega
    omega
  have fail (c : ℕ) (cp : 0 < c) (cl : c < d) (sub : c.primeFactors ⊆ B.primeFactors) :
      ∃ p ∈ oddPF B, ¬ Good (B*c) p := by
    by_contra! pass
    have eq : oddPF (B*c) = oddPF B := by
      unfold oddPF
      rw [Nat.primeFactors_mul pos.ne' cp.ne', Finset.union_eq_left.mpr sub]
    have bound := larger (B*c) (even.mul_right _) (by rw [eq]) (by rw [eq]; exact pass)
    rw [hd] at bound
    exact (Nat.mul_lt_mul_of_pos_left cl pos).not_ge bound
  have primeinfo (p : ℕ) (h : p ∈ oddPF B) : 3 < p ∧ p%3 ≠ 0 := by
    obtain ⟨hpr,hne,hdiv⟩ := (mem_oddPF_iff pos.ne').mp h
    have hp3 : ¬ 3 ∣ p := fun h => h3 (h.trans hdiv)
    have := hpr.two_le
    omega
  by_cases mixed : (∃ p ∈ oddPF B, p%3 = 1) ∧ (∃ p ∈ oddPF B, p%3 = 2)
  · have sd : d.primeFactors ⊆ B.primeFactors := by
      rw [fac]
      exact Nat.primeFactors_mono (by rw [hd]; exact dvd_mul_left d B : d ∣ m) hm.ne'
    obtain ⟨t,lt,et,ct,vt⟩ := h2 B d pos even hs h3 h35 (by omega)
      mixed.1 mixed.2 dl sd (by rw [← hd,pf]; exact ok) fail
    have le := larger t et ct vt
    rw [hd] at le
    exact False.elim (lt.not_ge le)
  have miss : ∃ p ∈ oddPF B, ¬ Good B p := by
    simpa using fail 1 (by decide) dl (by simp)
  obtain ⟨p,hp,hnp⟩ := miss
  have info := primeinfo p hp
  have neq : B%3 ≠ p%3 := fun h => hnp (residue_three info.1 h)
  have uniform (q : ℕ) (hq : q ∈ oddPF B) : q%3 = (2*B)%3 := by
    have iq := primeinfo q hq
    have alt : p%3 ≠ 1 ∨ q%3 ≠ 2 := by
      by_contra! h
      exact mixed ⟨⟨p,hp,h.1⟩, ⟨q,hq,h.2⟩⟩
    have alt' : q%3 ≠ 1 ∨ p%3 ≠ 2 := by
      by_contra! h
      exact mixed ⟨⟨q,hq,h.1⟩, ⟨p,hp,h.2⟩⟩
    rw [Nat.mul_mod]
    rcases (show B%3 = 1 ∨ B%3 = 2 by omega) with h | h <;> rw [h] <;> norm_num <;> omega
  have d2 : d = 2 := by
    by_contra hne
    have sub : (2:ℕ).primeFactors ⊆ B.primeFactors := Nat.primeFactors_mono (even_iff_two_dvd.mp even) pos.ne'
    obtain ⟨q,hq,bad⟩ := fail 2 (by decide) (by omega) sub
    rw [mul_comm] at bad
    exact bad (residue_three (primeinfo q hq).1 (uniform q hq).symm)
  obtain ⟨t,lt,et,ct,vt⟩ := h1 B pos even hs h3 (by omega) uniform ⟨p,hp,hnp⟩
  have le : 2*B ≤ m := by rw [hd,d2,mul_comm]
  exact False.elim (lt.not_ge (le.trans (larger t et ct vt)))

end OMA.R_oeis_a309781_R1_H1_R2
