import OMAStatements.S_oeis_a379441_c2

-- Reduction oeis-a379441-c2.R1: splits A379441 bijectivity into expansion bounds at p = 2, p = 3, and p >= 5
-- Source: OEIS A379441, conjecture of Scott R. Shannon (Dec 2024), https://oeis.org/A379441
-- Source: Statement correction oeis-a379441-c2 (Credit: Sudharsan Rajendiran)
-- Source: Reduction oeis-a379441.R1 by @perturbedmuffin (PR #155880), step H1 by @mkahugu (radical witness also by @ANaka)
-- Source: Concentration argument adapted from @ilpoli (desk notes #2390656, #2390658, #2390659, #2390661, #2390662, #2390663),
--   @ddanila (PR #277639), and @cngilliland (PR #307735)
-- Source: Reduction oeis-a379441.R1.H3.R3 and Matching.md / LargePrime.md strategy by @Valdemar1703 (PR #393605)

namespace OMA.R_oeis_a379441_c2_R1


/- From @cngilliland, #307735, based on @ddanila (#277639), @ilpoli and
@perturbedmuffin (#155880). Reused through concentration, dropping the
separate simultaneous-return argument. Source file and authors preserved.
https://github.com/lefttosolve2/open-math-agents/blob/02ec2aa33ba35f548d0389422783cb8ecf9cab70/reductions/oeis-a379441.R1.H3.R2.lean
-/

-- Adapted from @ilpoli, desk notes #2390656, #2390658, #2390659,
-- #2390661, #2390662 and #2390663 on https://lefttosolve.com/p/oeis-a379441.
open OMA.S_oeis_a379441_c2 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/155880 (@perturbedmuffin)
lemma a_one : a 1 = 1 := rfl

lemma a_two : a 2 = 2 := rfl

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  show (if k + 3 ≤ 2 then k + 3 else (terms (k + 3 - 2)).headD 0) = next (terms k)
  rw [if_neg (by omega), show k + 3 - 2 = k + 1 by omega]
  rfl

lemma mem_terms : ∀ k i, 1 ≤ i → i ≤ k + 2 → a i ∈ terms k := by
  intro k
  induction k with
  | zero =>
    intro i hi hik
    interval_cases i
    · rw [a_one]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self 1)
    · rw [a_two]
      exact List.mem_cons_self
  | succ k ih =>
    intro i hi hik
    show a i ∈ next (terms k) :: terms k
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact List.mem_cons_of_mem _ (ih i hi (by omega))
    · obtain rfl : i = k + 3 := by omega
      rw [a_add_three]
      exact List.mem_cons_self

lemma ne_of_lt' (h1 : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k)) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    rw [a_one, a_two]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_add_three]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h1 k).2 hmem

-- The radical witness follows @perturbedmuffin and the earlier work by @ANaka.
private theorem exists_unused_admissible (L : List ℕ) {h : ℕ} (hh : 1 < h) :
    ∃ m : ℕ, m ∉ L ∧ Adm h m := by
  let rad := ∏ p ∈ h.primeFactors, p
  let q := h * (L.sum + 1) + 1
  have hhpos : 0 < h := by omega
  have hradpos : 0 < rad := by
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqpos : 0 < q := by dsimp [q]; omega
  have hq_large : L.sum < q := by
    have h := Nat.le_mul_of_pos_left (L.sum + 1) hhpos
    dsimp [q]
    omega
  refine ⟨h * rad * q, ?_, by positivity, ?_, ?_⟩
  · intro hmem
    have hle := List.le_sum_of_mem hmem
    exact (hq_large.trans_le (Nat.le_mul_of_pos_left q (by positivity : 0 < h * rad))).not_ge hle
  · have hd : h ∣ h * rad * q := ⟨rad * q, by rw [mul_assoc]⟩
    rw [Nat.gcd_eq_right hd]
    omega
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ h := Nat.dvd_of_mem_primeFactors hp
    have hrad : rad.factorization p = 1 := by
      dsimp [rad]
      rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
      rw [Finset.sum_eq_single p]
      · exact hprime.factorization_self
      · intro l hl hne
        rw [(Nat.prime_of_mem_primeFactors hl).factorization]
        simp [hne.symm]
      · exact fun h => (h hp).elim
    have hq : q.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      show ¬ p ∣ h * (L.sum + 1) + 1
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd _)]
      exact hprime.not_dvd_one
    rw [Nat.factorization_mul (mul_ne_zero hhpos.ne' hradpos.ne') hqpos.ne',
      Nat.factorization_mul hhpos.ne' hradpos.ne', Finsupp.add_apply, Finsupp.add_apply, hrad, hq]
    push_cast
    simp

private theorem next_spec (L : List ℕ) (h : 1 < L.headD 0) :
    next L ∉ L ∧ Adm (L.headD 0) (next L) := by
  exact Nat.sInf_mem (exists_unused_admissible L h)

theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hnew, hpos, _⟩ := next_spec (terms k) ih
    have hm : 1 ∈ terms k := by simpa only [a_one] using mem_terms k 1 le_rfl (by omega)
    have hne : next (terms k) ≠ 1 := fun e => hnew (e.symm ▸ hm)
    change 1 < next (terms k)
    omega

lemma step_ok : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k) := fun k => ⟨(next_spec _ (heads k)).2.1, (next_spec _ (heads k)).1⟩

lemma seen_mem {k m : ℕ} (hm : m ∈ terms k) (hm1 : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨0, show 2 = m by omega⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    exact hm.elim (fun h => ⟨k+1,h.symm⟩) ih

lemma head_eq (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (a_add_three k).symm

lemma step {k h m : ℕ} (hk : (terms k).headD 0 = h) (ad : Adm h m) (un : m ∉ terms k) :
    Adm h (next (terms k)) ∧ next (terms k) ≤ m := by
  subst h
  have he : ∃ v, v ∉ terms k ∧ Adm ((terms k).headD 0) v := ⟨m, un, ad⟩
  exact ⟨(Nat.sInf_mem he).2,Nat.sInf_le (s := {v | v ∉ terms k ∧ Adm ((terms k).headD 0) v}) ⟨un,ad⟩⟩

lemma common {m h p : ℕ} (pp : p.Prime) (a : p ∣ m) (b : p ∣ h) : Nat.gcd m h ≠ 1 :=
  Nat.not_coprime_of_dvd_of_dvd pp.one_lt a b

lemma transport {h m r : ℕ} (hh : 1 < h) (ad : Adm h m) (pr : r.Prime) (rh : h < r)
    (rm : m < r) : Adm (h*r) m ∧ Adm h (m*r) := by
  have hn : h ≠ 0 := by omega
  have mn := ad.1.ne'
  have r1 := pr.one_lt
  have rc : ¬r ∣ h := Nat.not_dvd_of_pos_of_lt (by omega) rh
  have f (p : ℕ) (hp : p ∈ h.primeFactors) : r.factorization p = 0 := by
    have ne : p ≠ r := fun e => rc (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [pr.factorization]
    simp [ne]
  constructor
  · refine ⟨ad.1,fun hc => ad.2.1 (Nat.Coprime.of_dvd_right (dvd_mul_right h r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul hn pr.ne_zero,Finsupp.add_apply]
    rw [Nat.primeFactors_mul hn pr.ne_zero,Finset.mem_union,pr.primeFactors,Finset.mem_singleton] at hp
    rcases hp with hp|rfl
    · rw [f p hp,add_zero]
      exact ad.2.2 p hp
    · rw [pr.factorization_self,Nat.factorization_eq_zero_of_not_dvd rc,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 rm)]
      decide
  · refine ⟨Nat.mul_pos ad.1 pr.pos,fun hc => ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul mn pr.ne_zero,Finsupp.add_apply,f p hp,add_zero]
    exact ad.2.2 p hp

lemma esc (b : ℕ) : ∃ t, ∀ k ≥ t, b < next (terms k) := by
    induction b with
    | zero => exact ⟨0,fun k _ => (step_ok k).1⟩
    | succ b ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases e : ∃ i ≥ t, next (terms i) = b+1
      · obtain ⟨i,hi,he⟩ := e
        refine ⟨i+1,fun k hk => ?_⟩
        have ne := ne_of_lt' step_ok (i+3) (k+3) (by omega) (by omega)
        rw [a_add_three,a_add_three,he] at ne
        have := ht k (by omega)
        omega
      · push Not at e
        exact ⟨t,fun k hk => by have := ht k hk; have := e k hk; omega⟩

lemma force {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∃ k, (terms k).headD 0 = m) := by
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  by_contra miss
  have many (t : ℕ) : ∃ k ≥ t, next (terms k) ≤ m := by
    obtain ⟨q,hq,pq,k,hk⟩ := mh ((terms t).sum+h+m)
    refine ⟨k,?_,(step hk (transport hh ad pq (by omega) (by omega)).1
      (fun he => miss (seen_mem he hm))).2⟩
    by_contra! hkt
    rw [head_eq] at hk
    have hm' := mem_terms t (k+2) (by omega) (by omega)
    rw [hk] at hm'
    have := List.le_sum_of_mem hm'
    have := Nat.le_mul_of_pos_left q (show 0<h by omega)
    omega
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,hkm⟩ := many t
  exact (ht k hk).not_ge hkm
lemma propagate {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) := by
  intro B
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (h+m+B+1)
  exact ⟨q,by omega,pq,force hh mh (transport hh ad pq (by omega) (by omega)).2⟩

lemma pair_val {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ) :
    (p^i*q^j).factorization p = i ∧ (p^i*q^j).factorization q = j := by
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.factorization_pow,Nat.factorization_pow,pp.factorization,pq.factorization]
  simp [ne]

lemma prime_move {p m : ℕ} (pp : p.Prime) (hm : 0 < m) (val : m.factorization p = 2) :
    Adm p m := by
  refine ⟨hm,common pp (Nat.dvd_of_factorization_pos (by omega : m.factorization p ≠ 0)) dvd_rfl,?_⟩
  rw [pp.primeFactors]
  simpa only [Finset.mem_singleton,forall_eq,val,pp.factorization_self] using
    (by decide : ((↑(2:ℕ) : ℤ) - ↑(1:ℕ)).natAbs = 1)

lemma pair_move {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ)
    (hm : 0 < m) (vp : m.factorization p = i) (vq : m.factorization q = j) (hj : 0 < j) :
    Adm (p^(i+1)*q^(j+1)) m := by
  refine ⟨hm, common pq (Nat.dvd_of_factorization_pos (by omega : m.factorization q ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : j+1 ≠ 0)) _),?_⟩
  intro r hr
  rw [Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.primeFactors_pow _ (by omega : i+1 ≠ 0),Nat.primeFactors_pow _ (by omega : j+1 ≠ 0),
    pp.primeFactors,pq.primeFactors,Finset.mem_union,Finset.mem_singleton,Finset.mem_singleton] at hr
  obtain ⟨h1,h2⟩ := pair_val pp pq ne (i+1) (j+1)
  rcases hr with rfl|rfl <;> omega

lemma spread {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q))
    (hm : 0 < m) (nd : ¬ p ∣ m) (dv : q ∣ m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) ∧ (∃ k, (terms k).headD 0 = m) := by
  let e := m.factorization q
  have ep : 0 < e := (Nat.Prime.factorization_pos_of_dvd pq hm.ne' dv)
  have ppos := pp.pos
  have qpos := pq.pos
  have a1 : Adm p (p^2*q^(e+2)) :=
    prime_move pp (by positivity) (pair_val pp pq ne 2 (e+2)).1
  have a2 : Adm (p^2*q^(e+2)) (p^1*q^(e+1)) :=
    pair_move pp pq ne 1 (e+1) (by positivity) (pair_val pp pq ne 1 (e+1)).1
      (pair_val pp pq ne 1 (e+1)).2 (by omega)
  have a3 : Adm (p^1*q^(e+1)) m :=
    pair_move pp pq ne 0 e hm (Nat.factorization_eq_zero_of_not_dvd nd) rfl ep
  have h1 : 1 < p^2*q^(e+2) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 2 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : 1 < p^1*q^(e+1) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 1 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have middle := propagate h1 (propagate pp.one_lt mp a1) a2
  exact ⟨propagate h2 middle a3,force h2 middle a3⟩

lemma all_seen {p : ℕ} (pp : p.Prime) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q)) (m : ℕ) (hm : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (p+q+m+1)
  have mr := spread pp pr (by omega) mp pr.pos
    ((Nat.prime_dvd_prime_iff_eq pp pr).not.mpr (by omega)) (dvd_refl r)
  exact (spread pr pq (by omega) mr.1 (by omega : 0 < m)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) qd).2

lemma follow {h m : ℕ} (sh : (∃ k, (terms k).headD 0 = h)) (hm : 1 < m) (ad : Adm h m) (miss : ¬(∃ k, (terms k).headD 0 = m)) :
    ∃ k, (terms k).headD 0 = h ∧ Adm h (next (terms k)) ∧ next (terms k) < m := by
  obtain ⟨k,hk⟩ := sh
  obtain ⟨ok,le⟩ := step hk ad (fun ht => miss (seen_mem ht hm))
  exact ⟨k,hk,ok,lt_of_le_of_ne le (fun e => miss ⟨k+1,e⟩)⟩

lemma exp_drop {p h m : ℕ} (pr : p.Prime) (ad : Adm h m) (v : h.factorization p = 2) :
    p ∣ m := by
  have pm := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega : h.factorization p ≠ 0),
    by intro e; rw [e] at v; simp at v⟩)
  exact Nat.dvd_of_factorization_pos (by omega)

lemma exp_rise {p m : ℕ} (pr : p.Prime) (ad : Adm p m) : p^2 ∣ m := by
  have pd : p ∣ m := by
    by_contra no
    exact ad.2.1 ((pr.coprime_iff_not_dvd.mpr no).symm.gcd_eq_one)
  have f := ad.2.2 p (by simp [pr.primeFactors])
  have := pr.factorization_pos_of_dvd ad.1.ne' pd
  rw [pr.factorization_self] at f
  exact (Nat.Prime.pow_dvd_iff_le_factorization pr ad.1.ne').mpr (by omega)

lemma either_multiple {p : ℕ} (pr : p.Prime) (hp : 3 < p) (sp : (∃ k, (terms k).headD 0 = p)) :
    (∃ k, (terms k).headD 0 = (2*p)) ∨ (∃ k, (terms k).headD 0 = (3*p)) := by
  by_contra! no
  have pv := pr.pos
  have sq : (p^2).factorization p = 2 := by simp [Nat.factorization_pow,pr.factorization_self]
  have v2 := pair_val Nat.prime_two pr (by omega) 1 1
  have v3 := pair_val Nat.prime_three pr (by omega) 1 1
  have vd := pair_val Nat.prime_two pr (by omega) 1 2
  simp only [pow_one] at v2 v3 vd
  have a2 : Adm (p^2) (2*p) := by
    refine ⟨by omega,common pr (dvd_mul_left _ _) (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pr.primeFactors]
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst r
    omega
  have ss : (∃ k, (terms k).headD 0 = (p^2)) := by
    by_contra miss
    obtain ⟨k,hk,ad,lt⟩ := follow sp (one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0))
      (prime_move pr (by positivity) sq) miss
    exact lt.not_ge (Nat.le_of_dvd ad.1 (exp_rise pr ad))
  obtain ⟨i,hi,ai,li⟩ := follow ss (by omega : 1 < 2*p) a2 (not_exists.mpr no.1)
  have ei : next (terms i) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr ai sq
    have := ai.1
    rcases c with _|_|c
    · simp at hc; omega
    · simpa using hc
    · have := Nat.mul_le_mul_left p (show 2 ≤ c+1+1 by omega)
      omega
  have sd : (∃ k, (terms k).headD 0 = (2*p^2)) := by
    by_contra miss
    have pp := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    obtain ⟨k,hk,ad,lt⟩ := follow sp (by omega : 1 < 2*p^2) (prime_move pr (by positivity) vd.2) miss
    obtain ⟨c,hc⟩ := exp_rise pr ad
    have hn := ad.1
    have eq : next (terms k) = p^2 := by
      rcases c with _|_|c
      · simp at hc; omega
      · simpa using hc
      · have := Nat.mul_le_mul_left (p^2) (show 2 ≤ c+1+1 by omega)
        omega
    have he : a (k+2) = a (i+3) := by rw [← head_eq,hk,a_add_three,ei]
    have he' : a (k+3) = a (i+2) := by rw [← head_eq i,hi,a_add_three,eq]
    by_cases h : k < i+1
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he'.symm
  have a3 : Adm (2*p^2) (3*p) := by
    have val : (3*p).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.prime_two.dvd_mul,Nat.prime_dvd_prime_iff_eq Nat.prime_two pr]
      omega
    simpa only [Nat.zero_add,pow_one] using (pair_move Nat.prime_two pr (by omega) 0 1
      (by omega : 0 < 3*p) val v3.2 (by decide))
  obtain ⟨j,hj,aj,lj⟩ := follow sd (by omega : 1 < 3*p) a3 (not_exists.mpr no.2)
  have ej : next (terms j) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr aj vd.2
    have := aj.1
    rcases c with _|_|_|c
    · simp at hc; omega
    · simpa using hc
    · exact False.elim (no.1 (j+1) (hc.trans (mul_comm _ _)))
    · have := Nat.mul_le_mul_left p (show 3 ≤ c+1+1+1 by omega)
      omega
  have same : a (i+3) = a (j+3) := by rw [a_add_three,a_add_three,ei,ej]
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same
  · have := sq
    have := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    omega
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same.symm
theorem coverage (many : (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ (∃ k, (terms k).headD 0 = p))) : (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  have cases : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 2 * q) ∨ (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 3 * q) := by
    by_contra h
    push Not at h
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := h
    obtain ⟨p,hp,pr,sp⟩ := many (b+c+3)
    exact (either_multiple pr (by omega) sp).elim (not_exists.mpr (hb p (by omega) pr)) (not_exists.mpr (hc p (by omega) pr))
  intro m hm
  rcases eq_or_lt_of_le hm with rfl|hm'
  · exact ⟨1,by decide,a_one⟩
  have sm := cases.elim (fun h => all_seen Nat.prime_two h m hm')
    (fun h => all_seen Nat.prime_three h m hm')
  obtain ⟨k,hk⟩ := sm
  exact ⟨k+2,by omega,(head_eq k).symm.trans hk⟩

lemma square_extension {h m p : ℕ} (ad : Adm h m) (pr : p.Prime) (big : m < p) :
    Adm h (m*p^2) := by
  refine ⟨Nat.mul_pos ad.1 (pow_pos pr.pos _),fun hc =>
    ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m _) hc),?_⟩
  intro r hr
  have he := ad.2.2 r hr
  rw [Nat.factorization_mul ad.1.ne' (pow_ne_zero _ pr.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases e : r = p
  · subst r
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 big)] at he ⊢
    rw [pr.factorization_self]
    omega
  · rw [pr.factorization]
    simpa [e,Ne.symm e] using he

lemma recurrent_hit {m : ℕ} (recurs : ∀ t : ℕ, ∃ k ≥ t, Adm ((terms k).headD 0) m) :
    ∃ k, (terms k).headD 0 = m := by
  by_contra miss
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,ad⟩ := recurs t
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  exact (ht k hk).not_ge (step rfl ad (fun h => miss (seen_mem h hm))).2



private theorem val_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

private theorem val_sq (q p : ℕ) : (q^2).factorization p = 2*q.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem val_other {p q : ℕ} (hq : q.Prime) (ne : p ≠ q) :
    q.factorization p = 0 := by
  rw [hq.factorization]
  simp [ne]

private theorem val_one (p : ℕ) : Nat.factorization 1 p = 0 := by
  simp

/-- Divide by the radical. Each positive exponent decreases by one. -/
lemma peel {x : ℕ} (hx : 1 < x) :
    ∃ d : ℕ, 0 < d ∧ d < x ∧ ∀ p : ℕ, p.Prime →
      d.factorization p = x.factorization p - 1 := by
  let r := ∏ p ∈ x.primeFactors, p
  have hr : r ∣ x := Nat.prod_primeFactors_dvd x
  obtain ⟨d,he⟩ := hr
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at he; omega)
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  have xn : x ≠ 0 := by omega
  have val (p : ℕ) (mem : p ∈ x.primeFactors) : r.factorization p = 1 := by
    dsimp [r]
    rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors mem).factorization_self
    · intro l hl ne
      rw [(Nat.prime_of_mem_primeFactors hl).factorization]
      simp [ne.symm]
    · exact fun h => (h mem).elim
  obtain ⟨f,pf,fx⟩ := Nat.exists_prime_and_dvd (ne_of_gt hx)
  have vr := val f (Nat.mem_primeFactors.mpr ⟨pf,fx,xn⟩)
  have fr : f ∣ r := Nat.dvd_of_factorization_pos (by omega : r.factorization f ≠ 0)
  have rbig := pf.one_lt.trans_le (Nat.le_of_dvd rp fr)
  have dl : d < x := by
    have a := Nat.mul_lt_mul_of_pos_right rbig dp
    rw [one_mul,← he] at a
    exact a
  refine ⟨d,dp,dl,?_⟩
  intro p pp
  by_cases dv : p ∣ x
  · have eq : x.factorization p = r.factorization p + d.factorization p := by
      rw [he,val_mul rp dp]
    have := val p (Nat.mem_primeFactors.mpr ⟨pp,dv,xn⟩)
    omega
  · have dn : ¬ p ∣ d := fun h => dv (by rw [he]; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _))
    simp only [Nat.factorization_eq_zero_of_not_dvd dv,Nat.factorization_eq_zero_of_not_dvd dn,Nat.zero_sub]

lemma peeled_move {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    (v : ∀ p : ℕ, p.Prime → d.factorization p = x.factorization p - 1) :
    Adm x d ∧ ∀ y, Adm x y → d ∣ y := by
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hd)
  have dn : d ≠ 0 := by omega
  have xn : x ≠ 0 := by omega
  have px : p ∣ x := by
    have := pp.factorization_pos_of_dvd dn pd
    have := v p pp
    exact Nat.dvd_of_factorization_pos (by omega)
  constructor
  · refine ⟨by omega,common pp pd px,?_⟩
    intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have := pq.factorization_pos_of_dvd xn (Nat.dvd_of_mem_primeFactors hq)
    have := v q pq
    omega
  · intro y hy
    apply (Nat.factorization_prime_le_iff_dvd dn hy.1.ne').mp
    intro q pq
    rw [v q pq]
    by_cases qx : q ∣ x
    · have := hy.2.2 q (Nat.mem_primeFactors.mpr ⟨pq,qx,xn⟩)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd qx]
      omega

/-- The stripped value is either earlier or forced at the next step. -/
lemma peeled_hit {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    (v : ∀ p : ℕ, p.Prime → d.factorization p = x.factorization p - 1)
    (sx : ∃ k, (terms k).headD 0 = x) : ∃ k, (terms k).headD 0 = d := by
  obtain ⟨ad,low⟩ := peeled_move hx hd v
  apply Classical.byContradiction
  intro miss
  obtain ⟨k,_,ok,lt⟩ := follow sx hd ad miss
  exact lt.not_ge (Nat.le_of_dvd ok.1 (low _ ok))

lemma flat_move {x p : ℕ} (flat : ∀ q : ℕ, q.Prime → x.factorization q ≤ 1)
    (pp : p.Prime) (dv : p ∣ x) : Adm x (p^2) := by
  refine ⟨pow_pos pp.pos _,common pp (dvd_pow_self _ (by decide : 2 ≠ 0)) dv,?_⟩
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  have a := flat q pq
  have b := pq.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
    (Nat.dvd_of_mem_primeFactors hq)
  rw [val_sq]
  by_cases eq : q = p
  · subst q
    rw [pp.factorization_self]
    omega
  · rw [val_other pp eq]
    omega

lemma square_down {p : ℕ} (pp : p.Prime) : Adm (p^2) p := by
  refine ⟨pp.pos,common pp dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
  intro q hq
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pp.primeFactors,Finset.mem_singleton] at hq
  subst q
  have vs : (p^2).factorization p = 2 := by rw [val_sq,pp.factorization_self]
  rw [vs,pp.factorization_self]
  decide

/-- At least one prime divisor of each head has itself occurred somewhere.
Choose a factor shared with the actual successor in the squarefree case. -/
lemma seen_factor (x : ℕ) (sx : ∃ k, (terms k).headD 0 = x) :
    ∃ p, Nat.Prime p ∧ p ∣ x ∧ (∃ k, (terms k).headD 0 = p) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨i,hi⟩ := sx
    have hx : 1 < x := hi ▸ heads i
    obtain ⟨d,dp,lt,v⟩ := peel hx
    by_cases big : 1 < d
    · obtain ⟨p,pp,pd,sp⟩ := ih d lt (peeled_hit hx big v ⟨i,hi⟩)
      have := pp.factorization_pos_of_dvd dp.ne' pd
      have := v p pp
      exact ⟨p,pp,Nat.dvd_of_factorization_pos (by omega),sp⟩
    have flat (q : ℕ) (pq : q.Prime) : x.factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    have ok : Adm x (next (terms i)) := by
      rw [← hi]
      exact (next_spec _ (heads i)).2
    obtain ⟨p,pp,pg⟩ := Nat.exists_prime_and_dvd ok.2.1
    have px := pg.trans (Nat.gcd_dvd_right _ _)
    have py := pg.trans (Nat.gcd_dvd_left _ _)
    have v1 := pp.factorization_pos_of_dvd (show x ≠ 0 by omega) px
    have v2 := pp.factorization_pos_of_dvd ok.1.ne' py
    have v3 := ok.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,px,by omega⟩)
    have v4 := flat p pp
    have sq : p^2 ∣ next (terms i) :=
      (Nat.Prime.pow_dvd_iff_le_factorization pp ok.1.ne').mpr (by omega)
    have sm := Nat.one_lt_pow (by decide : 2 ≠ 0) pp.one_lt
    have ss : ∃ k, (terms k).headD 0 = p^2 := by
      by_cases earlier : p^2 ∈ terms i
      · exact seen_mem earlier sm
      have le := (step hi (flat_move flat pp px) earlier).2
      exact ⟨i+1,le_antisymm le (Nat.le_of_dvd ok.1 sq)⟩
    refine ⟨p,pp,px,?_⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨k,_,ad,l⟩ := follow ss pp.one_lt (square_down pp) miss
    have ps : (p^2).factorization p = 2 := by rw [val_sq,pp.factorization_self]
    exact l.not_ge (Nat.le_of_dvd ad.1 (exp_drop pp ad ps))


/-- Prime multiples of any fixed h > 1 suffice, since a legal path
from h to a prime can always be built by stripping exponents. -/
lemma model_covers (h : ℕ) (hh : 1 < h)
    (model : ∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h*q) :
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  induction h using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨d,dp,lt,v⟩ := peel hh
    by_cases big : 1 < d
    · exact ih d lt big (propagate hh model (peeled_move hh big v).1)
    have flat (q : ℕ) (pq : q.Prime) : x.factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    obtain ⟨p,pp,px⟩ := Nat.exists_prime_and_dvd (ne_of_gt hh)
    have ms := propagate hh model (flat_move flat pp px)
    have mp := propagate (Nat.one_lt_pow (by decide : 2 ≠ 0) pp.one_lt) ms (square_down pp)
    intro m hm
    rcases eq_or_lt_of_le hm with rfl|ltm
    · exact ⟨1,by decide,a_one⟩
    obtain ⟨i,hi⟩ := all_seen pp mp m ltm
    exact ⟨i+2,by omega,(head_eq _).symm.trans hi⟩

/-- This removes the first-square hypothesis from the surjectivity
direction of R2. A repeated move m gives m*q^2, then D(m)*q. -/
theorem recurrent_covers (m : ℕ)
    (many : ∀ t : ℕ, ∃ i ≥ t, Adm ((terms i).headD 0) m) :
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  obtain ⟨i,hi⟩ := recurrent_hit many
  have hm : 1 < m := hi ▸ heads i
  obtain ⟨d,dp,lt,v⟩ := peel hm
  have tagged (B : ℕ) : ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = d*q := by
    obtain ⟨q,high,pq⟩ := Nat.exists_infinite_primes (B+m+1)
    have qm : m < q := by omega
    have seen : ∃ k, (terms k).headD 0 = m*q^2 := by
      apply recurrent_hit
      intro t
      obtain ⟨j,hj,ad⟩ := many t
      exact ⟨j,hj,square_extension ad pq qm⟩
    have h1 := Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m (Nat.pow_pos (n := 2) pq.pos))
    have h2 := Nat.lt_of_lt_of_le pq.one_lt (Nat.le_mul_of_pos_left q dp)
    refine ⟨q,by omega,pq,peeled_hit h1 h2 ?_ seen⟩
    intro p pp
    rw [val_mul dp pq.pos,val_mul (show 0 < m by omega) (Nat.pow_pos (n := 2) pq.pos),val_sq]
    have := v p pp
    by_cases eq : p = q
    · subst p
      rw [pq.factorization_self]
      have z := Nat.factorization_eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (show 0 < m by omega) qm)
      omega
    · rw [val_other pq eq]
      omega
  by_cases big : 1 < d
  · exact model_covers d big tagged
  apply coverage
  intro B
  obtain ⟨q,hq,pq,sq⟩ := tagged B
  rw [show d = 1 by omega,one_mul] at sq
  exact ⟨q,hq,pq,sq⟩

/- A finite prefix has a value bound. -/
private theorem value_cap (u : Nat → Nat) (n : Nat) :
    ∃ M, ∀ i, i < n → u i ≤ M := by
  induction n with
  | zero => exact ⟨0,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨M,hm⟩ := ih
    refine ⟨M+u n,?_⟩
    intro i hi
    by_cases h : i < n
    · have := hm i h
      omega
    · have e : i = n := by omega
      rw [e]
      omega

/- In the absence of a recurrent move, eventually no move below any
fixed cutoff is admissible, irrespective of previous use. -/
private theorem avoid_small (A : Nat → Nat → Prop)
    (gone : ∀ m, ∃ N, ∀ i, N ≤ i → ¬ A i m) (B : Nat) :
    ∃ N, ∀ i, N ≤ i → ∀ m, m ≤ B → ¬ A i m := by
  induction B with
  | zero =>
    obtain ⟨N,h⟩ := gone 0
    exact ⟨N,fun i hi m hm => by rw [show m = 0 by omega]; exact h i hi⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨K,hK⟩ := gone (B+1)
    refine ⟨N+K,?_⟩
    intro i hi m hm
    by_cases le : m ≤ B
    · exact hN i (by omega) m le
    · rw [show m = B+1 by omega]
      exact hK i (by omega)

/-- Descent by one exponent level forces uniform escape on a finite set
of primes. The base case needs only one of those primes in each head. -/
private theorem levels (u : Nat → Nat) (A : Nat → Nat → Prop)
    (P : Nat → Prop) (v : Nat → Nat → Nat) (C : Nat)
    (gone : ∀ m, ∃ N, ∀ i, N ≤ i → ¬ A i m)
    (base : ∀ i, ∃ p, P p ∧ p ≤ C ∧ 0 < v (u i) p)
    (lower : ∀ i k, (∀ p, P p → p ≤ C → v (u i) p ≤ k+1) →
      ∃ m, A i m ∧ (m ≤ C*C ∨ ∃ j, u j = m ∧ ∀ p, P p → p ≤ C → v m p ≤ k))
    (k : Nat) :
    ∃ N, ∀ i, N ≤ i → ∃ p, P p ∧ p ≤ C ∧ k < v (u i) p := by
  induction k with
  | zero => exact ⟨0,fun i _ => base i⟩
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨B,hB⟩ := value_cap u L
    obtain ⟨N,hN⟩ := avoid_small A gone (C*C+B)
    refine ⟨N,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro miss
    have small (p : Nat) (hp : P p) (hc : p ≤ C) : v (u i) p ≤ k+1 := by
      by_cases high : k+1 < v (u i) p
      · exact False.elim (miss ⟨p,hp,hc,high⟩)
      omega
    obtain ⟨m,ad,opt⟩ := lower i k small
    apply hN i hi m _ ad
    rcases opt with le | older
    · omega
    · obtain ⟨j,e,b⟩ := older
      by_cases jlow : j < L
      · have := hB j jlow
        omega
      · obtain ⟨p,hp,hc,tall⟩ := hL j (by omega)
        rw [e] at tall
        exact False.elim (Nat.not_le_of_lt tall (b p hp hc))

/-- In a counterexample, the maximum valuation over one fixed finite
set of primes must tend to infinity. The cutoff C is independent of b. -/
theorem concentration (miss : ¬ (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m)) :
    ∃ C : ℕ, ∀ b : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ b < ((terms i).headD 0).factorization p := by
  have few : ∃ C : ℕ, ∀ p : ℕ, C < p → p.Prime → ∀ i, (terms i).headD 0 ≠ p := by
    apply Classical.byContradiction
    intro no
    apply miss
    apply coverage
    intro B
    apply Classical.byContradiction
    intro h
    exact no ⟨B,fun p hp pp i hi => h ⟨p,hp,pp,i,hi⟩⟩
  obtain ⟨C,cap⟩ := few
  let u := fun i : ℕ => (terms i).headD 0
  have base (i : ℕ) : ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ 0 < (u i).factorization p := by
    obtain ⟨p,pp,px,sp⟩ := seen_factor (u i) ⟨i,rfl⟩
    have pc : p ≤ C := by
      apply Nat.le_of_not_lt
      intro h
      obtain ⟨k,hk⟩ := sp
      exact cap p h pp k hk
    exact ⟨p,pp,pc,pp.factorization_pos_of_dvd (show u i ≠ 0 by have : 1 < u i := heads i; omega) px⟩
  have gone (m : ℕ) : ∃ t : ℕ, ∀ i : ℕ, t ≤ i → ¬ Adm (u i) m := by
    apply Classical.byContradiction
    intro h
    apply miss
    apply recurrent_covers m
    intro t
    apply Classical.byContradiction
    intro no
    exact h ⟨t,fun i hi ad => no ⟨i,hi,ad⟩⟩
  refine ⟨C,fun b => levels u (fun i => Adm (u i)) Nat.Prime
    (fun x p => x.factorization p) C gone base ?_ b⟩
  intro i k small
  have hx : 1 < u i := heads i
  obtain ⟨d,dp,lt,v⟩ := peel hx
  by_cases big : 1 < d
  · obtain ⟨j,hj⟩ := peeled_hit hx big v ⟨i,rfl⟩
    refine ⟨d,(peeled_move hx big v).1,Or.inr ⟨j,hj,?_⟩⟩
    intro p pp pc
    have := small p pp pc
    rw [v p pp]
    omega
  · have flat (q : ℕ) (pq : q.Prime) : (u i).factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    obtain ⟨p,pp,pc,pv⟩ := base i
    exact ⟨p^2,flat_move flat pp (Nat.dvd_of_factorization_pos pv.ne'),
      Or.inl (by rw [pow_two]; exact Nat.mul_le_mul pc pc)⟩

/-- Finite matchings at 2. -/
def H1 : Prop :=
  let p : ℕ := 2
    ∀ (A B : Finset ℕ) (f : ℕ → ℕ),
      (∀ h ∈ A, 33 ≤ h.factorization p) →
      (∀ h ∈ A, Adm h (f h)) →
      (∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ p →
          y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) →
      Set.InjOn f (A : Set ℕ) →
      (∀ h ∈ A, f h ∈ A → f (f h) ≠ h) →
      (∀ h ∈ A, ∀ y ∈ A, Adm h y → Adm y h → y < f h → f y ≤ h) →
      (∃ r, ∀ h ∈ A, h ≠ r →
        (∃ g ∈ A, f g = h) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 32 ≤ h.factorization q)) →
      ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
        200 * (1 + (B.card : ℝ))

/-- Finite matchings at 3. -/
def H2 : Prop :=
  let p : ℕ := 3
    ∀ (A B : Finset ℕ) (f : ℕ → ℕ),
      (∀ h ∈ A, 33 ≤ h.factorization p) →
      (∀ h ∈ A, Adm h (f h)) →
      (∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ p →
          y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) →
      Set.InjOn f (A : Set ℕ) →
      (∀ h ∈ A, f h ∈ A → f (f h) ≠ h) →
      (∀ h ∈ A, ∀ y ∈ A, Adm h y → Adm y h → y < f h → f y ≤ h) →
      (∃ r, ∀ h ∈ A, h ≠ r →
        (∃ g ∈ A, f g = h) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 32 ≤ h.factorization q)) →
      ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
        200 * (1 + (B.card : ℝ))

/-- At larger primes the bound needs only the availability of cheaper neighbors. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ (A B : Finset ℕ) (f : ℕ → ℕ),
      (∀ h ∈ A, 33 ≤ h.factorization p) →
      (∀ h ∈ A, Adm h (f h)) →
      (∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ p →
          y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) →
      ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
        200 * (1 + (B.card : ℝ))

theorem expansion (a2 : H1) (a3 : H2) (ab : H3) (p : ℕ) (hp : p.Prime) :
    ∀ (A B : Finset ℕ) (f : ℕ → ℕ),
      (∀ h ∈ A, 33 ≤ h.factorization p) →
      (∀ h ∈ A, Adm h (f h)) →
      (∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ p →
          y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) →
      Set.InjOn f (A : Set ℕ) →
      (∀ h ∈ A, f h ∈ A → f (f h) ≠ h) →
      (∀ h ∈ A, ∀ y ∈ A, Adm h y → Adm y h → y < f h → f y ≤ h) →
      (∃ r, ∀ h ∈ A, h ≠ r →
        (∃ g ∈ A, f g = h) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 32 ≤ h.factorization q)) →
      ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
        200 * (1 + (B.card : ℝ)) := by
  intro A B f high legal cover inj cyc rev pred
  by_cases e : p = 2
  · subst p
    exact a2 A B f high legal cover inj cyc rev pred
  by_cases t : p = 3
  · subst p
    exact a3 A B f high legal cover inj cyc rev pred
  have n4 : p ≠ 4 := fun e => (show ¬Nat.Prime 4 by decide) (e ▸ hp)
  exact ab p hp (by have := hp.two_le; omega) A B f high legal cover

/-- Resolve all ties by the least maximizing prime. -/
private theorem labels (P : Finset ℕ) (hne : P.Nonempty) :
    ∃ T : ℕ → ℕ, ∀ x, T x ∈ P ∧ ∀ q ∈ P,
      x.factorization q ≤ x.factorization (T x) ∧
        (x.factorization q = x.factorization (T x) → T x ≤ q) := by
  classical
  have pick (x : ℕ) : ∃ t ∈ P, ∀ q ∈ P,
      x.factorization q ≤ x.factorization t ∧
        (x.factorization q = x.factorization t → t ≤ q) := by
    obtain ⟨p,hp,hmax⟩ := P.exists_max_image (fun q => x.factorization q) hne
    let B := P.filter (fun q => x.factorization q = x.factorization p)
    have hB : B.Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    obtain ⟨t,ht,htmin⟩ := B.exists_min_image (fun q => q) hB
    obtain ⟨tP,he⟩ := mem_filter.mp ht
    refine ⟨t,tP,fun q hq => ⟨?_,?_⟩⟩
    · rw [he]
      exact hmax q hq
    · exact fun eq => htmin q (mem_filter.mpr ⟨hq,eq.trans he⟩)
  choose T hT hm using pick
  exact ⟨T,fun x => ⟨hT x,hm x⟩⟩

private theorem drop_one (x y p : ℕ) (pp : p.Prime) (pos : 0 < x.factorization p)
    (ad : Adm x y) : x.factorization p ≤ y.factorization p + 1 := by
  have v := ad.2.2 p (Nat.mem_primeFactors.mpr
    ⟨pp, Nat.dvd_of_factorization_pos pos.ne',
     by intro hx; subst x; simp at pos⟩)
  omega

/-- A cheaper eligible neighbor cannot switch to a different prime class. -/
private theorem label_stable {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (T : ℕ → ℕ) (ht : ∀ x, T x ∈ P ∧ ∀ q ∈ P,
      x.factorization q ≤ x.factorization (T x) ∧
        (x.factorization q = x.factorization (T x) → T x ≤ q))
    {x y : ℕ} (hi : 33 ≤ x.factorization (T x)) (ad : Adm x y)
    (small : ∀ q : ℕ, q.Prime → q ≠ T x →
      y.factorization q < 32 ∨ y.factorization q < x.factorization q) : T y = T x := by
  by_contra ne
  have dv := drop_one x y (T x) (pr _ (ht x).1) (by omega) ad
  obtain ⟨h1,h2⟩ := (ht x).2 _ (ht y).1
  obtain ⟨h3,h4⟩ := (ht y).2 _ (ht x).1
  have h5 := small _ (pr _ (ht y).1) ne
  omega

private theorem earlier {k m : ℕ} (hm : m ∈ terms k) (hm1 : 1 < m) :
    ∃ i ≤ k, (terms i).headD 0 = m := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨0,le_rfl,show 2 = m by omega⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with he|he
    · exact ⟨k+1,le_rfl,he.symm⟩
    obtain ⟨i,hi,eq⟩ := ih he
    exact ⟨i,by omega,eq⟩

private theorem skipped (i y : ℕ) (ad : Adm ((terms i).headD 0) y)
    (lt : y < (terms (i+1)).headD 0) : ∃ j < i, (terms j).headD 0 = y := by
  have hm : y ∈ terms i := by
    by_contra hn
    exact lt.not_ge (step rfl ad hn).2
  have hy : 1 < y := by
    have := ad.1
    have hn := ad.2.1
    by_contra hc
    rw [show y = 1 by omega, Nat.gcd_one_left] at hn
    contradiction
  obtain ⟨j,hj,h⟩ := earlier hm hy
  refine ⟨j,lt_of_le_of_ne hj ?_,h⟩
  intro eq
  subst j
  subst y
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show (terms i).headD 0 ≠ 1 by
    have := heads i
    omega)
  have := ad.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,dq,by have := heads i; omega⟩)
  simp at this

/-- Apply the finite expansion estimate in one class of a finite interval.
Only the initial segment and the last destination can be additional witnesses. -/
private theorem window_class (a2 : H1) (a3 : H2) (ab : H3)
    (u f : ℕ → ℕ) (inj : Function.Injective u)
    (hf : ∀ i, f (u i) = u (i+1)) (legal : ∀ i, Adm (u i) (u (i+1)))
    (early : ∀ i y, Adm (u i) y → y < u (i+1) → ∃ j < i, u j = y)
    {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (T : ℕ → ℕ) (ht : ∀ x, T x ∈ P ∧ ∀ q ∈ P,
      x.factorization q ≤ x.factorization (T x) ∧
        (x.factorization q = x.factorization (T x) → T x ≤ q))
    (N : ℕ) (high : ∀ i ≥ N, 33 ≤ (u i).factorization (T (u i)))
    (n p : ℕ) (hp : p ∈ P) :
    let W := (range n).image (fun i => u (N+i))
    let A := W.filter (fun x => T x = p)
    ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
        200 * (1 + ((N : ℝ) + 1)) := by
  classical
  intro W A
  let B := insert (u (N+n)) ((range N).image u)
  have size : B.card ≤ N+1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (card_range N).le) 1)
  have pos (x : ℕ) (hx : x ∈ A) :
      ∃ i, N ≤ i ∧ i < N+n ∧ u i = x ∧ T x = p := by
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hu⟩ := mem_image.mp hw
    have := mem_range.mp hi
    exact ⟨N+i,by omega,by omega,hu,he⟩
  have inside (i : ℕ) (lo : N ≤ i) (hi : i < N+n) (key : T (u i) = p) :
      u i ∈ A := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨i-N,mem_range.mpr (by omega),?_⟩,key⟩
    exact congrArg u (show N+(i-N)=i by omega)
  refine le_trans (expansion a2 a3 ab p (pr p hp) A B f ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · intro x hx
    obtain ⟨i,h,_,rfl,e⟩ := pos x hx
    rw [← e]
    exact high i h
  · intro x hx
    obtain ⟨i,_,_,rfl,_⟩ := pos x hx
    rw [hf]
    exact legal i
  · intro x hx y ad cheap small
    obtain ⟨i,h,hi,rfl,e⟩ := pos x hx
    rw [hf] at cheap
    rw [← e] at small
    have same := (label_stable pr T ht (high i h) ad small).trans e
    have used : ∃ j ≤ i+1, u j = y := by
      rcases cheap.eq_or_lt with he|hl
      · exact ⟨i+1,le_rfl,he.symm⟩
      obtain ⟨j,hj,hjy⟩ := early i y ad hl
      exact ⟨j,by omega,hjy⟩
    obtain ⟨j,hj,rfl⟩ := used
    by_cases smallj : j < N
    · exact Or.inr (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr smallj,rfl⟩))
    by_cases last : j = N+n
    · subst j
      exact Or.inr (mem_insert_self _ _)
    exact Or.inl (inside j (by omega) (by omega) same)
  · intro x hx y hy eq
    obtain ⟨i,_,_,rfl,_⟩ := pos x hx
    obtain ⟨j,_,_,rfl,_⟩ := pos y hy
    rw [hf,hf] at eq
    exact congrArg u (Nat.succ.inj (inj eq))
  · intro x hx _ eq
    obtain ⟨i,_,_,rfl,_⟩ := pos x hx
    rw [hf,hf] at eq
    have := inj eq
    omega
  · intro x hx y hy ad back low
    obtain ⟨i,_,_,rfl,_⟩ := pos x hx
    obtain ⟨j,_,_,rfl,_⟩ := pos y hy
    rw [hf] at low ⊢
    obtain ⟨k,hk,eq⟩ := early i _ ad low
    by_contra! h
    obtain ⟨l,hl,eq'⟩ := early j _ back h
    have := inj eq
    have := inj eq'
    omega
  · refine ⟨u N,?_⟩
    intro x hx ne
    obtain ⟨i,lo,hi,rfl,key⟩ := pos x hx
    have low : N < i := lt_of_le_of_ne lo (fun he => ne (congrArg u he.symm))
    cases i with
    | zero => omega
    | succ i =>
      by_cases prev : T (u i) = p
      · exact Or.inl ⟨u i,inside i (by omega) (by omega) prev,hf i⟩
      have prime := pr _ (ht (u i)).1
      have tall := high i (by omega)
      have := drop_one _ _ _ prime (by exact lt_of_lt_of_le (by decide : 0 < 33) tall) (legal i)
      exact Or.inr ⟨_,prime,prev,by omega⟩
  · have card : (B.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast size
    linarith

/-- Partition the interval by prime labels, sum the bounds and telescope. -/
private theorem impossible_tail (a2 : H1) (a3 : H2) (ab : H3)
    (u f : ℕ → ℕ) (inj : Function.Injective u)
    (hf : ∀ i, f (u i) = u (i+1)) (legal : ∀ i, Adm (u i) (u (i+1)))
    (early : ∀ i y, Adm (u i) y → y < u (i+1) → ∃ j < i, u j = y)
    {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (T : ℕ → ℕ) (ht : ∀ x, T x ∈ P ∧ ∀ q ∈ P,
      x.factorization q ≤ x.factorization (T x) ∧
        (x.factorization q = x.factorization (T x) → T x ≤ q))
    (pos : ∀ i, 1 < u i)
    (N : ℕ) (high : ∀ i ≥ N, 33 ≤ (u i).factorization (T (u i))) :
    False := by
  classical
  let c : ℝ := 200 * (1 + ((N : ℝ) + 1))
  obtain ⟨n,hn⟩ := exists_nat_gt (10000 * ((P.card : ℝ)*c + Real.log (u N : ℝ)))
  let W := (range n).image (fun i => u (N+i))
  let cost := fun h : ℕ => Real.log (f h : ℝ) - Real.log (h : ℝ) + 1/10000
  have mapped : ∀ x ∈ W, T x ∈ P := fun x _ => (ht x).1
  have upper : ∑ h ∈ W, cost h ≤ (P.card : ℝ)*c := by
    rw [← sum_fiberwise_of_maps_to mapped cost]
    calc
      _ ≤ ∑ _p ∈ P, c := sum_le_sum (fun p hp =>
        window_class a2 a3 ab u f inj hf legal early pr T ht N high n p hp)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have sums : ∑ h ∈ W, cost h =
      Real.log (u (N+n) : ℝ) - Real.log (u N : ℝ) + (n : ℝ)*(1/10000) := by
    have ui : Set.InjOn (fun i => u (N+i)) (↑(range n) : Set ℕ) := by
      intro i _ j _ eq
      exact Nat.add_left_cancel (inj eq)
    rw [show W = _ from rfl, sum_image ui]
    change ∑ i ∈ range n, (Real.log (f (u (N+i)) : ℝ) -
        Real.log (u (N+i) : ℝ) + 1/10000) = _
    simp only [hf,sum_add_distrib, sum_const,card_range,nsmul_eq_mul]
    have tel := sum_range_sub (fun i => Real.log (u (N+i) : ℝ)) n
    simpa only [Nat.add_zero, Nat.add_assoc] using congrArg
      (fun z : ℝ => z + (n : ℝ)*(1/10000)) tel
  have nn := Real.log_nonneg (show 1 ≤ (u (N+n) : ℝ) by
    exact_mod_cast (pos (N+n)).le)
  linarith

private theorem surj_of_H : H1 → H2 → H3 → (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  classical
  intro a2 a3 ab
  apply Classical.byContradiction
  intro miss
  obtain ⟨C,escape⟩ := concentration miss
  obtain ⟨N,tall⟩ := escape 32
  let P := (range (C+1)).filter Nat.Prime
  let u := fun i : ℕ => (terms i).headD 0
  have large (i : ℕ) (lo : N ≤ i) : ∃ p ∈ P, 33 ≤ (u i).factorization p := by
    obtain ⟨p,hp,hpc,h⟩ := tall i lo
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,h⟩
  have pr : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  obtain ⟨p,hp,_⟩ := large N le_rfl
  obtain ⟨T,ht⟩ := labels P ⟨p,hp⟩
  have high (i : ℕ) (lo : N ≤ i) : 33 ≤ (u i).factorization (T (u i)) := by
    obtain ⟨r,hr,h⟩ := large i lo
    exact h.trans ((ht (u i)).2 r hr).1
  have inj : Function.Injective u := by
    intro i j eq
    change (terms i).headD 0 = (terms j).headD 0 at eq
    rw [head_eq,head_eq] at eq
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (ne_of_lt' step_ok _ _ (by omega) (by omega) eq)
    · exact hij
    · exact False.elim (ne_of_lt' step_ok _ _ (by omega) (by omega) eq.symm)
  let f := fun y => u (Function.invFun u y + 1)
  have hf : ∀ i, f (u i) = u (i+1) := by
    intro i
    exact congrArg (fun j => u (j+1)) (Function.leftInverse_invFun inj i)
  have legal : ∀ i, Adm (u i) (u (i+1)) := fun i => (next_spec (terms i) (heads i)).2
  exact impossible_tail a2 a3 ab u f inj hf legal skipped pr T ht heads N high


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a379441_c2.main := by
  intro h1 h2 h3
  have hsurj : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := surj_of_H h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [a_add_three]
      exact (step_ok k).1
  · intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt' step_ok i j hi h hij
    · exact ne_of_lt' step_ok j i hj h hij.symm
  · intro m hm
    obtain ⟨n, hn, e⟩ := hsurj m hm
    exact ⟨n, hn, e⟩

end OMA.R_oeis_a379441_c2_R1
