import OMAStatements.S_oeis_a257862

/-!
A257862 uses prime-support comparability two terms apart. H1 partitions the primes into
two classes whose monochromatic integers all appear. H2 asks whether two coprime
integers whose powers each occur separately can be seen as joint divisors of a term.
Taking large powers of the target moves such a joint divisor beyond any prescribed prefix.
The prefix lemmas follow the R1 reduction by @perturbedmuffin.
-/

namespace OMA.R_oeis_a257862_R2

open OMA.S_oeis_a257862

-- The prefix and injectivity lemmas are adapted from @perturbedmuffin's upstream R1.
private lemma pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private lemma pre_last (n : ℕ) : (pre (n + 1)).getLastD 0 = a n := by
  rw [pre, List.getLastD_concat]
  rfl

private lemma pre_drop_last (n : ℕ) : (pre (n + 1)).dropLast = pre n := by
  simp [pre]

lemma greedy_formula (n : ℕ) (hn : 1 ≤ n) :
    a (n + 2) =
      sInf {m | 0 < m ∧ m ∉ pre (n + 2) ∧ m.Coprime (a (n + 1)) ∧
        (m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)} := by
  have hlen : ¬ (pre (n + 2)).length < 3 := by rw [pre_length]; omega
  change next (pre (n + 2)) = _
  simp only [next, if_neg hlen, pre_last, pre_drop_last]

private lemma mem_pre_of_lt {i n : ℕ} (hi : i < n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pre, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (by simp [a])

private lemma choose_candidate (n : ℕ) (hn : 1 ≤ n)
    (hx : 0 < a n) (hy : 0 < a (n + 1)) (hc : (a n).Coprime (a (n + 1))) :
    0 < a (n + 2) ∧ a (n + 2) ∉ pre (n + 2) ∧
      (a (n + 2)).Coprime (a (n + 1)) := by
  let s := (pre (n + 2)).toFinset
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (s.sup id + 1)
  have hlarge {k : ℕ} (hk : k ∈ pre (n + 2)) : k < p := by
    have hle : k ≤ s.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hk)
    omega
  have hp_large : a (n + 1) < p := hlarge (mem_pre_of_lt (by omega))
  have hpos : 0 < a n * p := Nat.mul_pos hx hprime.pos
  have hnew : a n * p ∉ pre (n + 2) := by
    intro hm
    exact (not_lt_of_ge (Nat.le_of_dvd hpos (dvd_mul_left p (a n)))) (hlarge hm)
  have hcop : (a n * p).Coprime (a (n + 1)) :=
    hc.mul_left (Nat.coprime_of_lt_prime hy.ne' hp_large hprime)
  have hadm : {m : ℕ | 0 < m ∧ m ∉ pre (n + 2) ∧ m.Coprime (a (n + 1)) ∧
      (m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)}.Nonempty :=
    ⟨a n * p, hpos, hnew, hcop,
      Or.inr (Nat.primeFactors_mono (dvd_mul_right (a n) p) hpos.ne')⟩
  have hchoice := Nat.sInf_mem hadm
  rw [← greedy_formula n hn] at hchoice
  exact ⟨hchoice.1, hchoice.2.1, hchoice.2.2.1⟩

lemma local_invariants (n : ℕ) :
    0 < a n ∧ 0 < a (n + 1) ∧ (a n).Coprime (a (n + 1)) := by
  induction n with
  | zero => norm_num [a, pre, next, Nat.Coprime]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [a, pre, next, Nat.Coprime]
    · obtain ⟨hpos, _, hcop⟩ := choose_candidate n (by omega) ih.1 ih.2.1 ih.2.2
      exact ⟨ih.2.1, hpos, hcop.symm⟩

lemma sequence_injective : Function.Injective a := by
  have hfresh (n : ℕ) : a n ∉ pre n := by
    by_cases h : 3 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨hpos, hpos', hcop⟩ := local_invariants k
      exact (choose_candidate k (by omega) hpos hpos' hcop).2.1
    · interval_cases n <;> norm_num [a, pre, next]
  intro i j hij
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hfresh j (hij ▸ mem_pre_of_lt hlt)
  · exact hfresh i (hij.symm ▸ mem_pre_of_lt hgt)

lemma bound_index (M : ℕ) : ∃ N : ℕ, ∀ i, a i ≤ M → i ≤ N := by
  obtain ⟨N, hN⟩ := (Set.finite_Iic M |>.preimage sequence_injective.injOn).bddAbove
  exact ⟨N, fun _ hi => hN hi⟩

lemma appeared {k m : ℕ} (h : m ∈ pre k) : ∃ i, a i = m := by
  induction k with
  | zero => simp [pre] at h
  | succ k ih =>
    rw [pre, List.mem_append] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨k, by simpa [a, eq_comm] using h⟩

lemma occurrence_below {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    (hc : m.Coprime (a (n+1)))
    (hs : m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)
    (hlt : m < a (n+2)) : ∃ i, a i = m := by
  by_cases h : m ∈ pre (n+2)
  · exact appeared h
  · have hle : a (n+2) ≤ m := by
      rw [greedy_formula n hn]
      exact Nat.sInf_le ⟨hm,h,hc,hs⟩
    omega

lemma supported_occurrence {i m : ℕ} (hi : 1 ≤ i) (hm : 0 < m)
    (hs : m.primeFactors ⊆ (a i).primeFactors) (hlt : m < a (i+2)) : ∃ j, a j = m := by
  apply occurrence_below hi hm _ (Or.inl hs) hlt
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  have hd := Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩))
  exact hp.not_dvd_one ((local_invariants i).2.2.gcd_eq_one ▸ Nat.dvd_gcd hd hpa)

/-- Split an integer into the parts supported on each color. -/
private lemma split_colors (c : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u*v=n ∧
      (∀ p ∈ u.primeFactors, c p = false) ∧ (∀ p ∈ v.primeFactors, c p = true) := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1,1,by simp⟩
  | prime p hp =>
    cases h : c p with
    | false => exact ⟨p,1,by simp [hp.pos,hp,h]⟩
    | true => exact ⟨1,p,by simp [hp.pos,hp,h]⟩
  | mul a b ha hb =>
    obtain ⟨u,v,hu,hv,rfl,hu',hv'⟩ := ha (Nat.pos_of_mul_pos_right hn)
    obtain ⟨x,y,hx,hy,rfl,hx',hy'⟩ := hb (Nat.pos_of_mul_pos_left hn)
    refine ⟨u*x,v*y,Nat.mul_pos hu hx,Nat.mul_pos hv hy,by ring,?_,?_⟩
    · rw [Nat.primeFactors_mul hu.ne' hx.ne']
      exact fun p hp => (Finset.mem_union.mp hp).elim (hu' p) (hx' p)
    · rw [Nat.primeFactors_mul hv.ne' hy.ne']
      exact fun p hp => (Finset.mem_union.mp hp).elim (hv' p) (hy' p)

def H1 : Prop := ∃ c : ℕ → Bool, ∀ m, 0 < m →
    (∃ b, ∀ p ∈ m.primeFactors, c p = b) → ∃ i, a i = m

/-- Two coprime numbers whose powers each occur separately divide some term jointly. -/
def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
    (∀ e : ℕ, ∃ i, a i = u^e) → (∀ e : ℕ, ∃ i, a i = v^e) →
    ∃ j, u*v ∣ a j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257862.main := by
  rintro ⟨c,hc⟩ hmix
  refine ⟨fun i => (local_invariants i).1,sequence_injective,?_⟩
  intro m hm
  by_cases hm1 : m = 1
  · exact ⟨0, by simp [a,pre,next,hm1]⟩
  obtain ⟨N,hN⟩ := bound_index m
  let H := (Finset.range (N+2)).sup a
  let w := m^(H+1)
  have hw : 0 < w := pow_pos hm _
  have hbig : H < w := by
    have := Nat.lt_pow_self (n := H+1) (a := m) (by omega : 1 < m)
    omega
  obtain ⟨u,v,hu,hv,he,hfalse,htrue⟩ := split_colors c w hw
  have powers (x : ℕ) (hx : 0 < x) (b : Bool) (hb : ∀ p ∈ x.primeFactors, c p = b)
      (e : ℕ) : ∃ i, a i = x^e := by
    apply hc _ (pow_pos hx _) ⟨b,?_⟩
    cases e with
    | zero => simp
    | succ e => simpa only [Nat.primeFactors_pow_succ] using hb
  have hcop : u.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have hf := hfalse p (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu.ne'⟩)
    have ht := htrue p (Nat.mem_primeFactors.mpr ⟨hp,hpv,hv.ne'⟩)
    simp_all
  obtain ⟨j,hj⟩ := hmix u v hu hv hcop (powers u hu false hfalse) (powers v hv true htrue)
  rw [he] at hj
  have hlarge := hbig.trans_le (Nat.le_of_dvd (local_invariants j).1 hj)
  have hlate : N+2 ≤ j := by
    by_contra! hearly
    exact hlarge.not_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr hearly))
  apply supported_occurrence (i := j) (by omega) hm
  · exact Nat.primeFactors_mono ((dvd_pow_self m (Nat.succ_ne_zero H)).trans hj) (local_invariants j).1.ne'
  · by_contra! hearly
    have := hN (j+2) hearly
    omega

end OMA.R_oeis_a257862_R2
