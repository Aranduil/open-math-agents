import OMAStatements.S_oeis_a095258

-- Reduction oeis-a095258.R2 of A095258.
-- Credit: @Valdemar1703
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a095258_R2

open Finset Filter OMA.S_oeis_a095258
open scoped BigOperators Topology

/-!
# A095258 by residues at odd prime powers

Write d = a(i+1), T = 2 + sum of the first i terms, and q = T/d.
First we prove unconditionally that q is unbounded, that smooth neighbors
are bounded (Størmer's theorem), and then that infinitely many primes p
have 2p among the terms. The last theorem starts the residue induction.

At a step with 2p dividing d we may sample d, T or T+d. At the threshold
n = r^k let b be the LCM of the odd numbers below n. Keep the samples
divisible by 2pb and divide them by 2pb. We require more than half of r
classes up to sign whenever samples exist for arbitrarily large prime
labels p. This forces the zero residue, so the LCM can gain a factor r.
Between odd prime powers the LCM does not change. H1 handles k = 1,
H2 handles k ≥ 2. Both are open. Conversely the permutation gives both
tests just by sampling terms (tests_of_coverage).

Background and credit
* https://oeis.org/A095258 and its inverse question A095259.
* @ordinarybob PR 138782 and @survexman R1 for the greedy lemmas.
* @vavo LTS notes 2806764–5 on infinitely many prime terms,
  2806963–5 on lifting odd coverage, 2807102 on whole jumps.
* @rothsa 1064376, @wzwzwz9394 2386916 and @brennanmceachran
  2556916–21 on the inverse problem, even terms and logarithmic growth.
* See the argument for the unconditional theorem and the standalone file
  https://github.com/Valdemar1703/open-math-agents/tree/f69b8a9ba7a2455e7e1f1fd699b34fadc914ab03/research/oeis-a095258/MultiplesFormal/
-/

/-- New-prime test. At a term divisible by twice a large prime p, inspect that
term and its two adjacent totals. Divide any multiple of 2pb among the three
by 2pb. If such samples exist for arbitrarily large prime labels, the sampled
residues modulo the new prime r occupy all classes up to sign on every tail.
Here b is the LCM of the earlier odd numbers. -/
def H1 : Prop := ∀ r : ℕ, Nat.Prime r → 2 < r →
  let b := ((range r).filter (fun j => ¬2 ∣ j)).lcm id
  let sample := fun K x : ℕ => ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
    (a (i+1) = 2*p*b*x ∨ 2 + (prefixList i).sum = 2*p*b*x ∨
      2 + (prefixList (i+1)).sum = 2*p*b*x)
  (∀ K, ∃ x, sample K x) →
  ∀ K, ∃ s : Finset ℕ, (∀ x ∈ s, sample K x) ∧
    r < 2*(s.image (fun x => min (x%r) (r-x%r))).card

/-- Carry the same test across the next power of a prime already dividing b.
At the threshold r^(e+2), the odd LCM gains one more factor r. -/
def H2 : Prop := ∀ r e : ℕ, Nat.Prime r → 2 < r →
  let b := ((range (r^(e+2))).filter (fun j => ¬2 ∣ j)).lcm id
  let sample := fun K x : ℕ => ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
    (a (i+1) = 2*p*b*x ∨ 2 + (prefixList i).sum = 2*p*b*x ∨
      2 + (prefixList (i+1)).sum = 2*p*b*x)
  (∀ K, ∃ x, sample K x) →
  ∀ K, ∃ s : Finset ℕ, (∀ x ∈ s, sample K x) ∧
    r < 2*(s.image (fun x => min (x%r) (r-x%r))).card

-- Greediness and prefix facts adapted from the sibling reductions.
-- Credit: @ordinarybob, https://github.com/lefttosolve2/open-math-agents/pull/138782
-- Credit: @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f26620abf366f2fa645ebb80e5aac23d299038d/reductions/oeis-a095258.R1.lean
theorem prefix_snoc (index : ℕ) :
    prefixList (index+1) = prefixList index ++ [a (index+1)] := by
  cases index with
  | zero => rfl
  | succ index => simp [a, prefixList]

private theorem greedy (index : ℕ) :
    0 < a (index+1) ∧ a (index+1) ∉ prefixList index ∧
    a (index+1) ∣ 2 + (prefixList index).sum ∧
    ∀ value : ℕ, 0 < value → value ∉ prefixList index → value ∣ 2 + (prefixList index).sum →
      a (index+1) ≤ value := by
  cases index with
  | zero => simp [a, prefixList]; exact fun _ positive _ => positive
  | succ index =>
    let previous := prefixList (index+1)
    let choices : Set ℕ := {value | 1 ≤ value ∧ value ∉ previous ∧ value ∣ 2 + previous.sum}
    have existsChoice : choices.Nonempty := by
      refine ⟨2+previous.sum, by omega, ?_, dvd_rfl⟩
      intro member
      have := List.le_sum_of_mem member
      omega
    have selected : a (index+1+1) = sInf choices := by simp [a, prefixList, choices, previous]
    rw [selected]
    obtain ⟨positive, fresh, divides⟩ := Nat.sInf_mem existsChoice
    exact ⟨positive, fresh, divides, fun value pos unused divisor => Nat.sInf_le ⟨pos, unused, divisor⟩⟩

theorem in_prefix {value : ℕ} (horizon : ℕ) :
    value ∈ prefixList horizon ↔ ∃ index < horizon, a (index+1) = value := by
  induction horizon with
  | zero => simp [prefixList]
  | succ horizon ih =>
    rw [prefix_snoc, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨index, before, equal⟩ | equal)
      · exact ⟨index, by omega, equal⟩
      · exact ⟨horizon, by omega, equal.symm⟩
    · rintro ⟨index, before, equal⟩
      by_cases last : index = horizon
      · exact Or.inr (last ▸ equal.symm)
      · exact Or.inl ⟨index, by omega, equal⟩

private theorem distinct_terms : Function.Injective fun index : ℕ => a (index+1) := by
  intro first second equal
  rcases lt_trichotomy first second with lower | same | higher
  · exact False.elim ((greedy second).2.1 ((in_prefix second).2 ⟨first, lower, equal⟩))
  · exact same
  · exact False.elim ((greedy first).2.1 ((in_prefix first).2 ⟨second, higher, equal.symm⟩))

private theorem runaway : Tendsto (fun i => a (i+1)) atTop atTop := by
  simpa [Nat.cofinite_eq_atTop] using distinct_terms.tendsto_cofinite

private theorem eqstep (i : ℕ) :
    2 + (prefixList (i+1)).sum = (2 + (prefixList i).sum) + a (i+1) := by
  rw [prefix_snoc]
  simp [add_assoc]

private theorem older {i r : ℕ} (h : r ∣ 2 + (prefixList i).sum)
    (hr : 0 < r) (lt : r < a (i+1)) : ∃ j < i, a (j+1) = r := by
  rw [← in_prefix]
  exact Classical.byContradiction fun no => lt.not_ge ((greedy i).2.2.2 r hr no h)

private theorem div_closed {i r : ℕ} (h : r ∣ a (i+1)) (ne : r ≠ a (i+1)) :
    ∃ j < i, a (j+1) = r :=
  older (h.trans (greedy i).2.2.1) (Nat.pos_of_dvd_of_pos h (greedy i).1)
    (lt_of_le_of_ne (Nat.le_of_dvd (greedy i).1 h) ne)

private theorem total_incr : StrictMono (fun i => 2 + (prefixList i).sum) :=
  strictMono_nat_of_lt_succ fun i => by
    change 2 + (prefixList i).sum < 2 + (prefixList (i+1)).sum
    rw [eqstep]
    exact Nat.lt_add_of_pos_right (greedy i).1

private theorem prop_dvd (i : ℕ) {r : ℕ} (h : r ∣ a (i+1)) :
    ∃ j, a (j+1) = r := by
  by_cases e : r = a (i+1)
  · exact ⟨i,e.symm⟩
  obtain ⟨j,_,hj⟩ := div_closed h e
  exact ⟨j,hj⟩

private theorem eq_tot {i : ℕ} : a (i+1) * ((2 + (prefixList i).sum) / a (i+1)) =
    2 + (prefixList i).sum := Nat.mul_div_cancel' (greedy i).2.2.1

private theorem next_tot (i : ℕ) :
    2 + (prefixList (i+1)).sum = a (i+1) * (((2 + (prefixList i).sum) / a (i+1)) + 1) := by
  rw [eqstep, mul_add, eq_tot, mul_one]

-- Compare @rothsa #1064376 on the inverse sequence A095259.
private theorem next_bnd (i : ℕ) {r : ℕ} (hr : 1 < r)
    (hd : r ∣ ((2 + (prefixList i).sum) / a (i+1)) + 1) :
    a (i+1+1) ≤ a (i+1) * r := by
  have ag := (greedy i).1
  apply (greedy (i+1)).2.2.2 _ (by positivity)
  · intro hm
    obtain ⟨j,hj,h⟩ := (in_prefix _).1 hm
    have d : a (i+1) ∣ a (j+1) := h.symm ▸ dvd_mul_right _ _
    have ne : a (i+1) ≠ a (j+1) := by rw [h]; nlinarith
    obtain ⟨s,hs,k⟩ := div_closed d ne
    have := distinct_terms k
    omega
  · rw [next_tot]
    exact Nat.mul_dvd_mul_left _ hd

-- Reversing a run of whole-total jumps. Compare @vavo, note 2807102.
private theorem whole {i b : ℕ} (hb : 0 < b) (e : ℕ)
    (h : a (i+1) = b * 2^e) (ht : 2 + (prefixList i).sum = a (i+1)) :
    2 ≤ b ∧ ∀ j < i, ¬ b ∣ a (j+1) → a (j+1) < b := by
  induction e generalizing i with
  | zero =>
    simp only [pow_zero,mul_one] at h
    refine ⟨by omega, fun j hj _ => ?_⟩
    have u := total_incr hj
    change 2 + (prefixList j).sum < 2 + (prefixList i).sum at u
    have v := Nat.le_of_dvd (by omega : 0 < 2 + (prefixList j).sum) (greedy j).2.2.1
    omega
  | succ e ih =>
    rw [pow_succ,← mul_assoc] at h
    have pos : 0 < b * 2^e := by positivity
    obtain ⟨j,hj,hv⟩ := older (show b * 2^e ∣ 2 + (prefixList i).sum by rw [ht,h]; exact dvd_mul_right _ _) pos (by omega)
    have step := eqstep j
    have le := total_incr.monotone (show j+1 ≤ i from hj)
    change 2 + (prefixList (j+1)).sum ≤ 2 + (prefixList i).sum at le
    have u := Nat.le_of_dvd (by omega : 0 < 2 + (prefixList j).sum) (greedy j).2.2.1
    have ij : j+1 = i := total_incr.injective (by omega)
    obtain ⟨hb2, hi⟩ := ih hv (by omega)
    refine ⟨hb2, fun t lt nd => hi t ?_ nd⟩
    have : t ≠ j := by
      rintro rfl
      exact nd (hv.symm ▸ dvd_mul_right _ _)
    omega

private theorem no_whole {i b e : ℕ} (hb : 0 < b) (ho : ¬ 2 ∣ b)
    (lt : b < 2^e) (h : a (i+1) = b * 2^e) (ht : 2 + (prefixList i).sum = a (i+1)) : False := by
  obtain ⟨hb2,hj⟩ := whole hb _ h ht
  have pos : 0 < 2^e := by positivity
  obtain ⟨j,le,eq⟩ := div_closed (show 2^e ∣ a (i+1) by rw [h]; exact dvd_mul_left _ _) (by nlinarith)
  have no : ¬ b ∣ a (j+1) := by
    rw [eq]
    intro bd
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp bd
    cases k with
    | zero => simp at hb2
    | succ k => exact ho (dvd_pow_self _ (by omega))
  exact lt.not_ge (eq ▸ (hj j le no).le)

-- A single very late hit suffices. Either *neighboring* total may contain the divisor.
private theorem hit_near {m i : ℕ} (hm : 0 < m)
    (hi : m ≤ a (i+1)) (hi' : m ≤ a (i+1+1))
    (h : m ∣ 2 + (prefixList i).sum ∨ m ∣ 2 + (prefixList (i+1)).sum) :
    ∃ j, a (j+1) = m := by
  have aux (t : ℕ) (u : m ≤ a (t+1)) (v : m ∣ 2 + (prefixList t).sum) :
      ∃ j, a (j+1) = m := by
    rcases u.eq_or_lt with he|hl
    · exact ⟨t,he.symm⟩
    obtain ⟨j,_,hj⟩ := older v hm hl
    exact ⟨j,hj⟩
  exact h.elim (aux _ hi) (aux _ hi')

-- All powers of any prime would already force all powers of two.
private theorem twice_lift {p b : ℕ} (hp : 1 < p) (hb : 0 < b)
    (h : ∀ k : ℕ, ∃ i, a (i+1) = b * p^k) (k : ℕ) :
    ∃ i, a (i+1) = 2*b*p^k := by
  let m := 2*b*p^k
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually (eventually_ge_atTop m))
  let t := 2 + (prefixList N).sum + k
  obtain ⟨i,hi⟩ := h t
  have ge : N ≤ i := by
    by_contra! hlt
    have le := total_incr hlt
    change 2 + (prefixList i).sum < 2 + (prefixList N).sum at le
    have hd := Nat.le_of_dvd (by omega : 0 < 2 + (prefixList i).sum) (greedy i).2.2.1
    have ht := Nat.lt_pow_self (n := t) hp
    have hz : p^t ≤ b*p^t := Nat.le_mul_of_pos_left _ hb
    unfold t at *
    omega
  have div : b*p^k ∣ a (i+1) :=
    hi.symm ▸ (Nat.mul_dvd_mul_left b (pow_dvd_pow p (by unfold t; omega : k ≤ t)))
  apply hit_near (by unfold m; positivity : 0 < m) (hN _ ge) (hN (i+1) (by omega))
  let q := (2+(prefixList i).sum)/a (i+1)
  have he : a (i+1)*q = 2 + (prefixList i).sum := eq_tot
  have h2 : 2 ∣ q ∨ 2 ∣ (q+1) := by omega
  unfold m
  rw [mul_assoc, mul_comm 2]
  rcases h2 with hn|hn
  · exact Or.inl (he ▸ Nat.mul_dvd_mul div hn)
  · exact Or.inr ((next_tot i).symm ▸ Nat.mul_dvd_mul div hn)

private theorem pure_two {p : ℕ} (hp : p.Prime)
    (h : ∀ k : ℕ, ∃ i, a (i+1) = p^k) (e : ℕ) :
    ∃ i, a (i+1) = 2^e := by
  suffices hh : ∀ k : ℕ, ∃ i, a (i+1) = 2^e * p^k by simpa using hh 0
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ']
    exact twice_lift hp.one_lt (by positivity) ih

private theorem powers_or_bound (C : ℕ)
    (small : ∀ p : ℕ, p.Prime → (∃ i, a (i+1) = p) → p ≤ C) :
    ∀ e : ℕ, ∃ i, a (i+1) = 2^e := by
  by_contra fail
  have cut (p : ℕ) : ∃ k : ℕ, p.Prime → ¬ ∃ i, a (i+1) = p^k := by
    by_cases hp : p.Prime
    · by_contra! hn
      exact fail (pure_two hp (fun k => (hn k).2))
    exact ⟨0,fun h => False.elim (hp h)⟩
  choose h gate using cut
  let A := ∏ p ∈ range (C+1), (max p 1)^(h p)
  obtain ⟨i,lt⟩ := (runaway.eventually (eventually_gt_atTop A)).exists
  change A < a (i+1) at lt
  have hA : 0 < A := by unfold A; positivity
  apply lt.not_ge
  apply Nat.le_of_dvd hA
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  rcases k with _ | k
  · simp
  have pc := small p hp (prop_dvd i ((dvd_pow_self _ (by omega : k+1 ≠ 0)).trans hd))
  have hk : k+1 ≤ h p := by
    by_contra! hh
    exact gate p hp (prop_dvd i ((pow_dvd_pow p hh.le).trans hd))
  have hu : p^(h p) ∣ A := by
    have hdv := Finset.dvd_prod_of_mem (fun p => (max p 1)^(h p))
      (s := range (C+1)) (show p ∈ range (C+1) by simp; omega)
    rw [max_eq_left hp.pos] at hdv
    exact hdv
  exact (pow_dvd_pow p hk).trans hu

-- Every odd coefficient supporting an entire tower b, 2b, 4b, ... has
-- a strictly larger odd multiple supporting one, if the cofactors are bounded.
private theorem tower_step {C b : ℕ} (bound : ∀ i, (2 + (prefixList i).sum)/a (i+1) ≤ C)
    (hb : 0 < b) (ho : ¬2 ∣ b) (h : ∀ k : ℕ, ∃ i, a (i+1) = b * 2^k) :
    ∃ c : ℕ, b < c ∧ ¬2 ∣ c ∧ ∀ k : ℕ, ∃ i, a (i+1) = c * 2^k := by
  let R := fun r (e : ℕ) => ∃ i, a (i+1) = b * 2^e ∧ 1 < r ∧ ¬ 2 ∣ r ∧
    (r ∣ (2 + (prefixList i).sum)/a (i+1) ∨ r ∣ (2 + (prefixList i).sum)/a (i+1) + 1)
  have hits : ∃ᶠ (e : ℕ) in atTop, ∃ r ∈ range (C+2), R r e := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop b] with e he
    obtain ⟨i,hi⟩ := h e
    let q := (2 + (prefixList i).sum)/a (i+1)
    have hq : 1 < q := by
      have u : a (i+1) * q = 2 + (prefixList i).sum := eq_tot
      by_contra! less
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp less with hz|hz
      · rw [hz,mul_zero] at u; omega
      rw [hz,mul_one] at u
      exact no_whole hb ho (lt_of_le_of_lt he Nat.lt_two_pow_self) hi u.symm
    have hc : q ≤ C := bound _
    by_cases h2 : 2 ∣ q
    · exact ⟨q+1,mem_range.2 (by omega), i,hi, by omega,by omega, Or.inr dvd_rfl⟩
    exact ⟨q,mem_range.2 (by omega), i,hi, hq,h2,Or.inl dvd_rfl⟩
  obtain ⟨r,_,hf⟩ := (frequently_exists_finset (range (C+2)) (p := R)).1 hits
  obtain ⟨_,_,_,hr,hr2,_⟩ := hf.exists
  refine ⟨r*b, by nlinarith, fun h2 => ((Nat.prime_two.dvd_mul.mp h2).elim hr2 ho), ?_⟩
  intro k
  let m := r*b*2^k
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually (eventually_ge_atTop m))
  obtain ⟨e,⟨i,hi,_,_,hd⟩,he⟩ := (hf.and_eventually (eventually_ge_atTop
    (2 + (prefixList N).sum + k))).exists
  have ge : N ≤ i := by
    by_contra! hlt
    have le := total_incr hlt
    change 2 + (prefixList i).sum < 2 + (prefixList N).sum at le
    have hdv := Nat.le_of_dvd (by omega : 0 < 2 + (prefixList i).sum) (greedy i).2.2.1
    have ht := Nat.lt_two_pow_self (n := e)
    have hz : 2^e ≤ b*2^e := Nat.le_mul_of_pos_left _ hb
    omega
  have div : b*2^k ∣ a (i+1) :=
    hi.symm ▸ (Nat.mul_dvd_mul_left b (pow_dvd_pow 2 (by omega : k ≤ e)))
  apply hit_near (by unfold m; positivity : 0 < m) (hN _ ge) (hN (i+1) (by omega))
  unfold m
  rw [mul_assoc, mul_comm r]
  rcases hd with hn|hn
  · exact Or.inl (eq_tot ▸ Nat.mul_dvd_mul div hn)
  · exact Or.inr ((next_tot i).symm ▸ Nat.mul_dvd_mul div hn)

private theorem annulus {b X : ℕ} (hb : 0 < b) (hbX : b ≤ X) :
    ∃ e : ℕ, X ≤ b*2^e ∧ b*2^e ≤ 2*X := by
  have h : ∃ e : ℕ, X ≤ b*2^e :=
    ⟨X,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hb)⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases ht : Nat.find h with
  | zero => simp; omega
  | succ e =>
    have u := Nat.find_min h (show e < Nat.find h by omega)
    rw [pow_succ,← mul_assoc]
    omega

private theorem slots {X i j : ℕ} (pos : 0 < X) (hi : X ≤ a (i+1))
    (hij : i < j) : (2 + (prefixList i).sum)/X < (2 + (prefixList j).sum)/X := by
  have h := total_incr.monotone (show i+1 ≤ j from hij)
  change 2 + (prefixList (i+1)).sum ≤ 2 + (prefixList j).sum at h
  rw [eqstep] at h
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Nat.add_div_right _ pos]
  exact Nat.div_le_div_right (by omega)

private theorem odd_le {b c u v : ℕ} (hc : 0 < c) (hb : ¬2 ∣ b)
    (h : b * 2^u = c * 2^v) : b ≤ c := by
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr hb).symm.pow_right v
  exact Nat.le_of_dvd hc (cop.dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _))

-- Each complete tower contributes a term to [X,2X]. If q ≤ C, the
-- corresponding totals are at most 2CX and separated by at least X.
private theorem no_packing {C : ℕ} (bound : ∀ i, (2 + (prefixList i).sum)/a (i+1) ≤ C)
    (h : ∀ k : ℕ, ∃ i, a (i+1) = 2^k) : False := by
  let B : Set ℕ := { b | 0 < b ∧ ¬2 ∣ b ∧ ∀ k : ℕ, ∃ i, a (i+1) = b * 2^k }
  have inf : B.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    induction n with
    | zero => exact ⟨1,⟨by decide,by decide,by simpa using h⟩,by decide⟩
    | succ n ih =>
      obtain ⟨b,⟨pos,ho,ht⟩,gt⟩ := ih
      obtain ⟨c,bc,hc,hct⟩ := tower_step bound pos ho ht
      exact ⟨c,⟨by omega,hc,hct⟩,by omega⟩
  obtain ⟨s,sub,card⟩ := inf.exists_subset_card_eq (2*C+2)
  obtain ⟨X,sX,hX⟩ := s.exists_max_image (fun x => x) (card_pos.mp (by omega))
  have pos := (sub sX).1
  have pick (b : ℕ) (hb : b ∈ s) :
      ∃ i, X ≤ a (i+1) ∧ a (i+1) ≤ 2*X ∧ ∃ e : ℕ, a (i+1) = b*2^e := by
    obtain ⟨p,_,u⟩ := sub hb
    obtain ⟨e,ge,le⟩ := annulus p (hX b hb)
    obtain ⟨i,hi⟩ := u e
    exact ⟨i,hi.symm ▸ ge,hi.symm ▸ le,e,hi⟩
  choose! j gate using pick
  have u : s.card ≤ (range (2*C+1)).card := by
    apply card_le_card_of_injOn (fun b => (2 + (prefixList (j b)).sum)/X)
    · intro b hb
      have le := Nat.mul_le_mul (gate b hb).2.1 (bound (j b))
      rw [eq_tot, mul_right_comm] at le
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right le).trans
        (by rw [Nat.mul_div_cancel _ pos])))
    intro b hb c hc eq
    have same : j b = j c := by
      rcases lt_trichotomy (j b) (j c) with lt|same|gt
      · exact False.elim ((slots pos (gate b hb).1 lt).ne eq)
      · exact same
      exact False.elim ((slots pos (gate c hc).1 gt).ne eq.symm)
    obtain ⟨eb,hb'⟩ := (gate b hb).2.2
    obtain ⟨ec,hc'⟩ := (gate c hc).2.2
    rw [same,hc'] at hb'
    exact le_antisymm (odd_le (sub hc).1 (sub hb).2.1 hb'.symm)
      (odd_le (sub hb).1 (sub hc).2.1 hb')
  rw [card_range] at u
  omega

private theorem prior_dvd {i : ℕ} (p : (a (i+1+1)).Prime) :
    a (i+1) ∣ (2 + (prefixList (i+1)).sum)/a (i+1+1) := by
  have cop : (a (i+1+1)).Coprime (a (i+1)) := by
    apply p.coprime_iff_not_dvd.mpr
    intro hd
    have ne : a (i+1+1) ≠ a (i+1) := fun h => (by omega : i+1 ≠ i) (distinct_terms h)
    obtain ⟨j,hj,h⟩ := div_closed hd ne
    have := distinct_terms h
    omega
  apply cop.symm.dvd_of_dvd_mul_left
  rw [eq_tot,next_tot]
  exact dvd_mul_right _ _

theorem unbounded_cofactors (C : ℕ) :
    ∃ i, C < (2 + (prefixList i).sum)/a (i+1) := by
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually (eventually_gt_atTop C))
  apply no_packing h
  apply powers_or_bound (2 + (prefixList (N+1)).sum)
  rintro p hp ⟨i,rfl⟩
  have le : i ≤ N+1 := by
    cases i with
    | zero => omega
    | succ i =>
      by_contra! hi
      have pos := Nat.div_pos (Nat.le_of_dvd (by omega) (greedy (i+1)).2.2.1) (greedy (i+1)).1
      exact (hN i (by omega)).not_ge ((Nat.le_of_dvd pos (prior_dvd hp)).trans (h (i+1)))
  exact (Nat.le_of_dvd (by omega) (greedy i).2.2.1).trans (total_incr.monotone le)

/-! ## Størmer's theorem via Pell equations -/

open Pell

-- A congruence modulo y³ is enough, including at the prime 2.
private theorem pell_expansion {D : ℤ} (u : Solution₁ D) (n : ℕ) :
    (∃ z : ℤ, (u^(n+1)).x = u.x^(n+1) + u.y^2*z) ∧
    (∃ z : ℤ, (u^(n+1)).y = u.y * (((n:ℤ)+1)*u.x^n + u.y^2*z)) := by
  induction n with
  | zero => exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨r,hx⟩,⟨s,hy⟩⟩ := ih
    rw [pow_succ _ (n+1), Solution₁.x_mul, Solution₁.y_mul, hx, hy]
    refine ⟨⟨r*u.x+D*(((n:ℤ)+1)*u.x^n + u.y^2*s),?_⟩,⟨r+s*u.x,?_⟩⟩ <;>
      push_cast <;> ring

private theorem pell_multiple {D : ℤ} (u : Solution₁ D) (n : ℕ) : u.y ∣ (u^n).y := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨z,h⟩ := (pell_expansion u n).2
    exact h.symm ▸ dvd_mul_right _ _

private theorem drop_unit {p e : ℕ} (hp : p.Prime) {A w : ℤ}
    (hw : ¬(p:ℤ) ∣ w) (h : (p:ℤ)^e ∣ A*w) : (p:ℤ)^e ∣ A := by
  rw [← Nat.cast_pow,Int.natCast_dvd] at h ⊢
  rw [Int.natAbs_mul] at h
  exact (hp.coprime_pow_of_not_dvd (mt Int.natCast_dvd.mpr hw)).symm.dvd_of_dvd_mul_right h

private theorem pell_lift {p e : ℕ} (hp : p.Prime) {D : ℤ} (n : ℕ)
    (u : Solution₁ D) (hy : (p:ℤ) ∣ u.y) (t : ℤ)
    (h : (p:ℤ)^e ∣ t*(u^n).y) : (p:ℤ)^e ∣ t*n*u.y := by
  induction n using Nat.recOnMul generalizing u t with
  | zero => simp
  | one => simpa using h
  | mul a b ha hb =>
    rw [pow_mul] at h
    have d := ha u hy (t*b) (hb _ (hy.trans (pell_multiple u a)) t h)
    convert d using 1
    push_cast
    ring
  | prime r prime =>
    have px : ¬ (p:ℤ) ∣ u.x := by
      intro hx
      have hh := dvd_sub (dvd_pow hx (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) D)
      rw [u.prop] at hh
      exact hp.not_dvd_one (by exact_mod_cast hh)
    have powx : ¬ (p:ℤ) ∣ u.x^(r-1) := fun hd =>
      px ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
    obtain ⟨z,hz⟩ := (pell_expansion u (r-1)).2
    have er : r-1+1 = r := by have := prime.pos; omega
    rw [er, ← Nat.cast_add_one, er] at hz
    rw [hz] at h
    by_cases hr : p = r
    · subst r
      obtain ⟨a,ha⟩ := hy
      have nd : ¬ (p:ℤ) ∣ u.x^(p-1) + p*(a^2*z) := by
        intro hd
        exact powx ((dvd_add_left (dvd_mul_right _ _)).mp hd)
      apply drop_unit hp nd
      convert h using 1
      rw [ha]
      ring
    have nd : ¬ (p:ℤ) ∣ r*u.x^(r-1) + u.y^2*z := by
      intro hd
      have dd := (dvd_add_left (dvd_mul_of_dvd_left (dvd_pow hy (by decide : 2 ≠ 0)) _)).mp hd
      have pr := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp dd
      exact hr ((Nat.prime_dvd_prime_iff_eq hp prime).mp
        (Int.natCast_dvd_natCast.mp (pr.resolve_right powx)))
    rw [mul_right_comm t]
    exact dvd_mul_of_dvd_left (drop_unit hp nd (by rwa [mul_assoc])) _

private theorem pell_growth {D : ℤ} {u : Solution₁ D} (hu : IsFundamental u) (n : ℕ) :
    (n:ℤ)+1 ≤ (u^n).x ∧ (n:ℤ)^2 ≤ (u^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := hu.d_pos
    have ux := hu.1
    have uy := hu.2.1
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
    push_cast
    obtain ⟨hx,hy⟩ := ih
    have hn : (0:ℤ) ≤ n := by positivity
    have yg : 0 ≤ (u^n).y := le_trans (sq_nonneg _) hy
    constructor
    · nlinarith [mul_nonneg H.le (mul_nonneg yg uy.le)]
    · have hsq : (n:ℤ) ≤ (n:ℤ)^2 := by
        rcases Nat.eq_zero_or_pos n with rfl|hp
        · simp
        nlinarith [show (1:ℤ) ≤ n by omega]
      nlinarith

private theorem pell_linear {D : ℤ} {u : Solution₁ D} (hu : IsFundamental u) (L : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, (u^n).y.natAbs ∈ Nat.smoothNumbers L → n ≤ B := by
  have pick (p : ℕ) : ∃ c : ℕ, 0 < c ∧
      ∀ n e : ℕ, 0 < n → p.Prime → p ∣ (u^n).y.natAbs → p^e ∣ (u^n).y.natAbs → p^e ∣ n*c := by
    by_cases h : ∃ k : ℕ, 0 < k ∧ (p:ℤ) ∣ (u^k).y
    · obtain ⟨k,hk,hp⟩ := h
      have pos : 0 < (u^k).y := lt_of_lt_of_le (by positivity) (pell_growth hu k).2
      refine ⟨(u^k).y.natAbs,Int.natAbs_pos.mpr pos.ne',fun n e _ prime _ hd => ?_⟩
      have hd' : (p:ℤ)^e ∣ ((u^k)^n).y := by
        rw [← pow_mul, mul_comm, pow_mul]
        apply dvd_trans _ (pell_multiple _ k)
        rwa [← Nat.cast_pow,Int.natCast_dvd]
      have h' := pell_lift prime n (u^k) hp 1 (by simpa using hd')
      rwa [one_mul,← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h'
    exact ⟨1,by decide,fun n _ hn _ hd _ =>
      False.elim (h ⟨n,hn,Int.natCast_dvd.mpr hd⟩)⟩
  choose c hc step using pick
  let B := ∏ p ∈ range L, c p
  refine ⟨B,fun n hs => ?_⟩
  by_cases hn : n = 0
  · omega
  have pos : 0 < n := Nat.pos_of_ne_zero hn
  have bd : (u^n).y.natAbs ∣ n*B := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    have dvd := (dvd_pow_self p he).trans hd
    have pm := (Nat.mem_smoothNumbers'.mp hs) p hp dvd
    exact (step p n e pos hp dvd hd).trans
      (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_range.mpr pm)))
  have hb : 0 < B := prod_pos fun p _ => hc p
  have le : n*n ≤ (u^n).y.natAbs := by
    have eq := (pell_growth hu n).2
    rw [sq] at eq
    exact_mod_cast eq.trans Int.le_natAbs
  exact Nat.le_of_mul_le_mul_left (le.trans (Nat.le_of_dvd (by positivity) bd)) pos

private theorem pell_bound (D : ℤ) (L : ℕ) :
    ∃ B : ℕ, ∀ v : Solution₁ D, 1 < v.x → 0 < v.y → v.y.natAbs ∈ Nat.smoothNumbers L →
      v.x.natAbs ≤ B := by
  by_cases h : ∃ v : Solution₁ D, 1 < v.x
  · obtain ⟨v,hv⟩ := h
    obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare
      (Solution₁.d_pos_of_one_lt_x hv) (Solution₁.d_nonsquare_of_one_lt_x hv)
    obtain ⟨B,hB⟩ := pell_linear hu L
    refine ⟨(range (B+1)).sup (fun n => (u^n).x.natAbs), fun w hx hy hw => ?_⟩
    obtain ⟨n,rfl⟩ := hu.eq_pow_of_nonneg (by omega : 0 < w.x) hy.le
    exact le_sup (f := fun n => (u^n).x.natAbs) (mem_range.mpr (Nat.lt_succ_of_le (hB n hw)))
  exact ⟨0,fun v hv _ _ => False.elim (h ⟨v,hv⟩)⟩

-- Størmer's theorem, with the finite set of primes given by a cutoff.
theorem stormer {L : ℕ} (hL : 2 < L) :
    ∃ C : ℕ, ∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C := by
  choose B hB using fun s : Finset ℕ => pell_bound (↑(s.prod id)) L
  refine ⟨(Nat.primesBelow L).powerset.sup B,fun q hq hq' => ?_⟩
  have sm := Nat.mul_mem_smoothNumbers hq hq'
  have nz := Nat.ne_zero_of_mem_smoothNumbers hq
  obtain ⟨s,hs,m,hm⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers sm
  have mnz : m ≠ 0 := by
    rintro rfl
    simp [nz] at hm
  have dv : m ∣ q*(q+1) := by rw [hm, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have sub := Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by decide : 0 < 2) hL)
    (Nat.mem_smoothNumbers_of_dvd sm dv)
  let v : Solution₁ (↑(s.prod id)) := Solution₁.mk (2*(q:ℤ)+1) (2*(m:ℤ)) (by
    have hh := congrArg (Nat.cast : ℕ → ℤ) hm
    push_cast at hh ⊢
    nlinarith)
  have bd := hB s v (by simp [v]; omega) (by simp [v]; omega)
    (by simpa [v,Int.natAbs_mul] using sub)
  exact (show q ≤ v.x.natAbs by simp [v]; omega).trans (bd.trans (le_sup hs))

/-! ## The growth estimate -/

open Real

private theorem inv_sqrt_smooth (L : ℕ) :
    Summable (fun n : Nat.smoothNumbers L => (√((n.val : ℕ):ℝ))⁻¹) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (√(n:ℝ))⁻¹
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv] }
  have h {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(√(p:ℝ))⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) h L).2.summable

-- Multiply by a fixed harmonic sum. The products p*k are distinct for
-- primes p > M and 1 ≤ k ≤ M. This avoids all prime number estimates.
private theorem prime_scale {s : Finset ℕ} {M X : ℕ} (h : ∀ p ∈ s, p.Prime ∧ M < p ∧ p ≤ X)
    (hM : 0 < M) (hX : 0 < X) :
    (∑ p ∈ s, (p:ℝ)⁻¹) * (harmonic M : ℝ) ≤ 1 + Real.log M + Real.log X := by
  let f := fun u : ℕ × ℕ => u.1*u.2
  let A := s ×ˢ Icc 1 M
  have maps : A.image f ⊆ Icc 1 (M*X) := by
    intro z hz
    obtain ⟨⟨p,k⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,hk⟩ := mem_product.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    have hu := h p hs
    exact mem_Icc.mpr ⟨Nat.mul_pos hu.1.pos h1, (mul_comm M X).symm ▸ Nat.mul_le_mul hu.2.2 h2⟩
  have inj : Set.InjOn f A := by
    rintro ⟨p,k⟩ h₁ ⟨q,j⟩ h₂ he
    obtain ⟨ps,pk⟩ := mem_product.mp h₁
    obtain ⟨qs,qj⟩ := mem_product.mp h₂
    obtain ⟨pj,jm⟩ := mem_Icc.mp qj
    obtain ⟨hp,pm,_⟩ := h p ps
    change p*k=q*j at he
    have d : p ∣ q*j := he ▸ dvd_mul_right _ _
    have pq := (Nat.prime_dvd_prime_iff_eq hp (h q qs).1).mp
      ((hp.dvd_mul.mp d).resolve_right (fun nd => pm.not_ge ((Nat.le_of_dvd pj nd).trans jm)))
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)
  calc
    _ = ∑ n ∈ A.image f, (n:ℝ)⁻¹ := by
        rw [sum_image inj, harmonic_eq_sum_Icc]
        simp only [A, f, sum_product, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_mul,
          mul_sum, Nat.cast_mul, mul_inv]
        exact sum_comm
    _ ≤ ∑ n ∈ Icc 1 (M*X), (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg maps (by intros; positivity)
    _ = (harmonic (M*X):ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := by
        have le := harmonic_le_one_add_log (M*X)
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at le
        linarith

private theorem weights (L M : ℕ) (hm : 0 < M) (H : ℝ)
    (he : H = harmonic M) (hp : 0 < H) :
    ∃ (w : ℕ → ℝ) (B : ℝ), (∀ n, 0 ≤ w n) ∧
      (∀ X : ℕ, 0 < X → (∑ n ∈ Icc 1 X, w n) * H ≤ B + Real.log X) ∧
      (∀ n A q : ℕ, 0 < n → 0 < q →
        ((n ∈ Nat.smoothNumbers L ∧ n ≤ (A*q)^2) ∨ (n.Prime ∧ n ≤ A*q)) →
          (q:ℝ)⁻¹ ≤ A*w n) := by
  classical
  let R := L+M+1
  let f := fun n : Nat.smoothNumbers R => (√(n.val:ℝ))⁻¹
  let w := fun n : ℕ => (if n ∈ Nat.smoothNumbers R then (√(n:ℝ))⁻¹ else 0) +
    (if n.Prime ∧ M < n then (n:ℝ)⁻¹ else 0)
  refine ⟨w, (∑' n, f n)*H+(1+Real.log M), ?_, ?_, ?_⟩
  · intro n
    unfold w
    split_ifs <;> positivity
  · intro X hX
    let s := (Icc 1 X).filter (· ∈ Nat.smoothNumbers R)
    let e : (↥s) ↪ Nat.smoothNumbers R :=
      ⟨fun n => ⟨n.1,(mem_filter.mp n.2).2⟩,fun a b eq => Subtype.ext (congrArg (fun z : Nat.smoothNumbers R => z.val) eq)⟩
    have le : (∑ n ∈ s, (√(n:ℝ))⁻¹) ≤ ∑' n, f n := by
      have hh := (inv_sqrt_smooth R).sum_le_tsum (s.attach.map e) (by intros; positivity)
      rw [sum_map] at hh
      rw [← sum_attach]
      exact hh
    have pr := prime_scale (s := (Icc 1 X).filter (fun n => n.Prime ∧ M < n)) (X := X) (by
      intro p h
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
      exact ⟨h2,h3,(mem_Icc.mp h1).2⟩) hm hX
    rw [← he] at pr
    unfold w
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, add_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right le hp.le) pr).trans (by linarith)
  intro n A q hn hq h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  by_cases sm : n ∈ Nat.smoothNumbers R
  · have le : n ≤ (A*q)^2 := by
      rcases h with h | h
      · exact h.2
      have hh : 1 ≤ A*q := le_trans hn h.2
      exact h.2.trans (by nlinarith)
    have root : √(n:ℝ) ≤ A*(q:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast le⟩
    have lo : (√(n:ℝ))⁻¹ ≤ w n := by
      unfold w
      rw [if_pos sm]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg A))
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hq' (by positivity)).mpr (by simpa using root)
  have ex : n.Prime ∧ n ≤ A*q := h.resolve_left fun hx =>
    sm (Nat.mem_smoothNumbers'.mpr (fun p pp pd => by
      have := Nat.mem_smoothNumbers'.mp hx.1 p pp pd
      unfold R
      omega))
  have mn : M < n := by
    by_contra! hmn
    exact sm (Nat.mem_smoothNumbers_of_lt hn (by unfold R; omega))
  unfold w
  rw [if_neg sm, if_pos (And.intro ex.1 mn), zero_add, ← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hq' hn').mpr
  rw [one_mul]
  exact_mod_cast ex.2

private theorem no_charge {γ : Type} [Fintype γ] {K A L : ℕ} (T q : ℕ → ℕ)
    (ht : StrictMono T) (tp : ∀ i, 0 < T i) (qp : ∀ i, 0 < q i)
    (recurrence : ∀ i, T (i+1) * q i = T i * (q i+1))
    (F : ℕ → ℕ × γ) (unique : Set.InjOn F (Set.Ici K))
    (step : ∀ i ≥ K, 0 < (F i).1 ∧ (F i).1 ≤ T (i+1) ∧
      (((F i).1 ∈ Nat.smoothNumbers L ∧ (F i).1 ≤ (A*q i)^2) ∨
       ((F i).1.Prime ∧ (F i).1 ≤ A*q i))) : False := by
  classical
  let G := (A:ℝ) * (Fintype.card γ : ℝ)
  have G0 : 0 ≤ G := by unfold G; positivity
  obtain ⟨M,hm,hM⟩ := ((eventually_gt_atTop 0).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop G))).exists
  change G < Real.log M at hM
  let H := (harmonic M:ℝ)
  have hH : G < H := by
    refine hM.trans_le ((Real.log_le_log (by positivity) ?_).trans (log_add_one_le_harmonic M))
    exact_mod_cast Nat.le_succ M
  have hp := G0.trans_lt hH
  obtain ⟨w,B,wn,wb,wstep⟩ := weights L M hm H rfl hp
  let R := (G*B+Real.log (T K)*H)/(H-G)
  obtain ⟨N,hn,hN⟩ := ((eventually_ge_atTop K).and
    ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp ht.tendsto_atTop)).eventually
        (eventually_gt_atTop R))).exists
  change (G*B+Real.log (T K)*H)/(H-G) < Real.log (T N) at hN
  have hsub : (Ico K N).image F ⊆ Icc 1 (T N) ×ˢ (univ : Finset γ) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    have hu := step i lo
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hu.1,hu.2.1.trans (ht.monotone lt)⟩,mem_univ _⟩
  have hsmall : Real.log (T N) - Real.log (T K) ≤ G * ∑ n ∈ Icc 1 (T N), w n := by
    calc
      _ = ∑ i ∈ Ico K N, (Real.log (T (i+1)) - Real.log (T i)) :=
        (sum_Ico_sub (fun i => Real.log (T i)) hn).symm
      _ ≤ ∑ e ∈ (Ico K N).image F, (A:ℝ)*w e.1 := by
        rw [sum_image (unique.mono (show (↑(Ico K N) : Set ℕ) ⊆ Set.Ici K
          from fun i hi => (mem_Ico.mp hi).1))]
        apply sum_le_sum
        intro i hi
        have h := step i (mem_Ico.mp hi).1
        apply le_trans _ (wstep _ A (q i) h.1 (qp i) h.2.2)
        have tq := tp i
        have ts := tp (i+1)
        have qs := qp i
        rw [← Real.log_div (by positivity) (by positivity)]
        apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
        have eq : (T (i+1) : ℝ)*q i = T i*((q i:ℝ)+1) := by exact_mod_cast recurrence i
        apply le_of_eq
        field_simp
        linarith
      _ ≤ ∑ e ∈ Icc 1 (T N) ×ˢ (univ : Finset γ), (A:ℝ)*w e.1 :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg (by positivity) (wn _)
      _ = _ := by
        rw [sum_product, mul_sum]
        apply sum_congr rfl
        intro i _
        simp [G]
        ring
  have u := mul_le_mul_of_nonneg_right hsmall hp.le
  have b := mul_le_mul_of_nonneg_left (wb _ (tp N)) G0
  linarith [(div_lt_iff₀ (sub_pos.mpr hH)).mp hN]

/-! ## Terms of the form twice a prime -/

-- Even totals under the contradictory assumption that 2p never occurs for p ≥ L.
private theorem qpos (i : ℕ) : 0 < ((2 + (prefixList i).sum)/a (i+1)) :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (greedy i).2.2.1) (greedy i).1

private theorem next_div (i : ℕ) : a (i+1) ∣ (2 + (prefixList (i+1)).sum) := by
  rw [next_tot]
  exact dvd_mul_right _ _

private theorem before {i : ℕ} (h : ¬2 ∣ (2 + (prefixList (i+1)).sum)) : 2 ∣ (2 + (prefixList i).sum) := by
  by_contra ht
  have hn : ¬ 2 ∣ a (i+1) := fun hd => ht (hd.trans (greedy i).2.2.1)
  rw [eqstep] at h
  omega

private theorem after {i : ℕ} (h : ¬2 ∣ (2 + (prefixList i).sum)) : 2 ∣ (2 + (prefixList (i+1)).sum) := by
  by_contra ht
  exact h (before ht)

private theorem next_q {r : ℕ} (i : ℕ) (hr : 1 < r) (hd : r ∣ ((2 + (prefixList i).sum)/a (i+1))+1) :
    ((2 + (prefixList i).sum)/a (i+1))+1 ≤ r*((2 + (prefixList (i+1)).sum)/a (i+1+1)) := by
  apply Nat.le_of_mul_le_mul_left _ (greedy i).1
  rw [← next_tot, ← mul_assoc]
  exact le_trans (eq_tot (i := i+1)).symm.le (Nat.mul_le_mul_right _ (next_bnd i hr hd))

private theorem foreign_factor {L n : ℕ} (h : n ∉ Nat.smoothNumbers L) :
    ∃ p : ℕ, p.Prime ∧ L ≤ p ∧ p ∣ n := by
  simp only [Nat.mem_smoothNumbers'] at h
  push Not at h
  obtain ⟨p,hp,hd,hl⟩ := h
  exact ⟨p,hp,hl,hd⟩

private theorem avoids {L p n : ℕ} (hp : p.Prime) (hl : L ≤ p)
    (hs : n ∈ Nat.smoothNumbers L) : ¬ p ∣ n :=
  fun hd => hl.not_gt (Nat.mem_smoothNumbers'.mp hs p hp hd)

private theorem half {L i p : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (even : 2 ∣ (2 + (prefixList i).sum)) (hp : p.Prime) (hl : L ≤ p) (hd : p ∣ (2 + (prefixList i).sum)) :
    a (i+1) < 2*p := by
  have cop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)
  apply lt_of_le_of_ne _ (missed p hp hl i)
  apply (greedy i).2.2.2 (2*p) (by omega) _ (cop.mul_dvd_of_dvd_of_dvd even hd)
  rw [in_prefix]
  exact fun ⟨j,_,hj⟩ => missed p hp hl j hj

private theorem even_prime {L i : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (even : 2 ∣ (2 + (prefixList i).sum)) (ns : a (i+1) ∉ Nat.smoothNumbers L) : (a (i+1)).Prime ∧ L ≤ a (i+1) := by
  obtain ⟨p,hp,hl,hd⟩ := foreign_factor ns
  have le := half hL missed even hp hl (hd.trans (greedy i).2.2.1)
  have he : a (i+1) = p := by
    obtain ⟨m,hm⟩ := hd
    have pos := (greedy i).1
    have pm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [hm,e,mul_zero] at pos; omega)
    rw [hm,mul_comm 2] at le
    have := Nat.lt_of_mul_lt_mul_left le
    rw [hm, show m = 1 by omega, mul_one]
  rw [he]
  exact ⟨hp,hl⟩

private theorem foreign_next {i p : ℕ} (hp : p.Prime)
    (hx : ¬ p ∣ a (i+1)) (ht : p ∣ (2 + (prefixList (i+1)).sum)) : p ∣ ((2 + (prefixList i).sum)/a (i+1))+1 := by
  rw [next_tot] at ht
  exact (hp.dvd_mul.mp ht).resolve_left hx

private theorem close_bound {L j R : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (even : 2 ∣ (2 + (prefixList j).sum)) (le : a (j+1) ≤ R) :
    (a (j+1) ∈ Nat.smoothNumbers L ∧ a (j+1) ≤ R^2) ∨ ((a (j+1)).Prime ∧ a (j+1) ≤ R) := by
  by_cases sm : a (j+1) ∈ Nat.smoothNumbers L
  · have := (greedy j).1
    exact Or.inl ⟨sm,by nlinarith⟩
  exact Or.inr ⟨(even_prime hL missed even sm).1,le⟩

private theorem chain_prime {i b : ℕ} (h : a (i+1+1) = a (i+1)*b) : b.Prime := by
  have pos := (greedy (i+1)).1
  have nb : b ≠ 1 := by
    rintro rfl
    rw [mul_one] at h
    exact (by omega : i+1 ≠ i) (distinct_terms h)
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd nb
  have bq : b ∣ ((2 + (prefixList i).sum)/a (i+1))+1 := by
    have d := (greedy (i+1)).2.2.1
    rw [h,next_tot] at d
    exact Nat.dvd_of_mul_dvd_mul_left (greedy i).1 d
  have le := next_bnd i hr.one_lt (hd.trans bq)
  rw [h] at le
  have hp : 0 < b := Nat.pos_of_ne_zero (fun e => by rw [h,e,mul_zero] at pos; omega)
  rwa [le_antisymm (Nat.le_of_mul_le_mul_left le (greedy i).1) (Nat.le_of_dvd hp hd)]

-- At an odd total write x,z,y for the terms of the preceding, current and
-- following step. Either a nearby small or smooth term pays for 1/q, or z
-- consists of a single foreign prime times a smooth factor, with q bounded.
set_option maxHeartbeats 800000 in
private theorem nonsmooth {L C i : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (ns : a (i+1+1) ∉ Nat.smoothNumbers L) :
    (∃ j, i ≤ j ∧ j ≤ i+2 ∧
      ((a (j+1) ∈ Nat.smoothNumbers L ∧ a (j+1) ≤ (4*L*((2 + (prefixList (i+1)).sum)/a (i+1+1)))^2) ∨
       ((a (j+1)).Prime ∧ a (j+1) ≤ 4*L*((2 + (prefixList (i+1)).sum)/a (i+1+1))))) ∨
    (((2 + (prefixList (i+1)).sum)/a (i+1+1)) ≤ C ∧ ∃ P g : ℕ, P.Prime ∧ L ≤ P ∧ g ∈ Nat.smoothNumbers L ∧ a (i+1+1) = P*g) := by
  let q := ((2 + (prefixList (i+1)).sum)/a (i+1+1))
  have qp : 0 < q := qpos _
  have qs : a (i+1+1) * q = (2 + (prefixList (i+1)).sum) := eq_tot
  have qt : (2 + (prefixList (i+1+1)).sum) = a (i+1+1) * (q+1) := next_tot _
  have hq : 2*(q+1) ≤ 4*L*q := by nlinarith
  by_cases ev : 2 ∣ (2 + (prefixList (i+1)).sum)
  · have prim := (even_prime hL missed ev ns).1
    by_cases sm : q ∈ Nat.smoothNumbers L
    · have dd : a (i+1) ∣ q := prior_dvd prim
      have le := Nat.le_of_dvd qp dd
      have ub : q ≤ (4*L*q)^2 := by nlinarith
      exact Or.inl ⟨i,le_rfl,by omega,Or.inl ⟨Nat.mem_smoothNumbers_of_dvd sm dd,le.trans ub⟩⟩
    obtain ⟨r,hr,hl,hd⟩ := foreign_factor sm
    have le := half hL missed ev hr hl (hd.trans (qs ▸ dvd_mul_left _ _))
    exact Or.inl ⟨i+1,by omega,by omega,Or.inr ⟨prim,
      le.le.trans ((Nat.mul_le_mul_left 2 (Nat.le_of_dvd qp hd)).trans (le_trans (by omega) hq))⟩⟩
  have prev := before ev
  have nxt := after ev
  have small : a (i+1+1+1) ≤ 4*L*q → ∃ j, i ≤ j ∧ j ≤ i+2 ∧
      ((a (j+1) ∈ Nat.smoothNumbers L ∧ a (j+1) ≤ (4*L*q)^2) ∨ ((a (j+1)).Prime ∧ a (j+1) ≤ 4*L*q)) :=
    fun h => ⟨i+1+1,by omega,le_rfl,close_bound hL missed nxt h⟩
  by_cases sq : q+1 ∈ Nat.smoothNumbers L
  case neg =>
    obtain ⟨r,hr,hl,hd⟩ := foreign_factor sq
    have le := half hL missed nxt hr hl (hd.trans (qt.symm ▸ dvd_mul_left _ _))
    exact Or.inl (small (le.le.trans ((Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd)).trans hq)))
  have sy : a (i+1+1+1) ∈ Nat.smoothNumbers L := by
    by_contra hn
    obtain ⟨p,hp⟩ := even_prime hL missed nxt hn
    have d := (greedy (i+1+1)).2.2.1
    rw [qt] at d
    have dz := (p.dvd_mul.mp d).resolve_right (avoids p hp sq)
    have ne : a (i+1+1+1) ≠ a (i+1+1) := fun e => (by omega : i+1+1 ≠ i+1) (distinct_terms e)
    obtain ⟨j,hj,h⟩ := div_closed dz ne
    have := distinct_terms h
    omega
  by_cases sx : a (i+1) ∈ Nat.smoothNumbers L
  case neg =>
    obtain ⟨px,lx⟩ := even_prime hL missed prev sx
    by_cases dx : a (i+1) ∣ a (i+1+1)
    case neg =>
      have d := next_div i
      rw [← qs] at d
      have le := Nat.le_of_dvd qp ((px.dvd_mul.mp d).resolve_left dx)
      exact Or.inl ⟨i,le_rfl,by omega,Or.inr ⟨px,le.trans (le_trans (by omega) hq)⟩⟩
    obtain ⟨b,hb⟩ := dx
    have pb := chain_prime hb
    have cop := (px.coprime_iff_not_dvd.mpr (avoids px lx sy)).symm
    have d := (greedy (i+1+1)).2.2.1
    rw [qt,hb,mul_assoc] at d
    have dy := cop.dvd_of_dvd_mul_left d
    apply Or.inl
    apply small
    by_cases lb : L ≤ b
    · have dd := (pb.coprime_iff_not_dvd.mpr (avoids pb lb sy)).symm.dvd_of_dvd_mul_left dy
      exact (Nat.le_of_dvd (by omega) dd).trans (by omega)
    have ub := Nat.le_of_dvd (Nat.mul_pos pb.pos (by omega)) dy
    exact ub.trans (by nlinarith)
  obtain ⟨P,hP,lP,g,hg⟩ := foreign_factor ns
  have Pz : P ∣ a (i+1+1) := ⟨g,hg⟩
  have Ptot := Pz.trans (greedy (i+1)).2.2.1
  have Ph := foreign_next hP (avoids hP lP sx) Ptot
  have yP := half hL missed nxt hP lP (Pz.trans (next_div (i+1)))
  by_cases S : q ∈ Nat.smoothNumbers L
  case neg =>
    obtain ⟨r,hr,hl,hd⟩ := foreign_factor S
    have rh := foreign_next hr (avoids hr hl sx) (hd.trans (qs ▸ dvd_mul_left _ _))
    have Ple := (Nat.le_of_dvd (Nat.succ_pos _) Ph).trans (next_q i hr.one_lt rh)
    have Ple' : P ≤ q*q := Ple.trans (Nat.mul_le_mul_right q (Nat.le_of_dvd qp hd))
    have yy : a (i+1+1+1) ≤ (4*L*q)^2 := by nlinarith [Nat.mul_le_mul hq hq]
    exact Or.inl ⟨i+1+1,by omega,le_rfl,Or.inl ⟨sy,yy⟩⟩
  by_cases sg : g ∈ Nat.smoothNumbers L
  · exact Or.inr ⟨sc _ S sq,P,g,hP,lP,sg,hg⟩
  obtain ⟨r,hr,hl,hd⟩ := foreign_factor sg
  have cop := (hP.coprime_iff_not_dvd.mpr (avoids hP lP sx)).mul_left
    (hr.coprime_iff_not_dvd.mpr (avoids hr hl sx))
  have dr : P*r ∣ a (i+1+1) := hg.symm ▸ Nat.mul_dvd_mul_left _ hd
  have drt := dr.trans (greedy (i+1)).2.2.1
  rw [next_tot] at drt
  have drh := cop.dvd_of_dvd_mul_left drt
  have ub := (Nat.le_of_dvd (Nat.succ_pos _) drh).trans (next_q i hP.one_lt Ph)
  have rq : r ≤ q := Nat.le_of_mul_le_mul_left ub hP.pos
  have le := half hL missed nxt hr hl ((hd.trans (show g ∣ a (i+1+1) by rw [hg]; exact dvd_mul_left _ _)).trans (next_div _))
  exact Or.inl (small (by omega))

private theorem prior_cost {i j r : ℕ} (hj : j < i) (hd : a (i+1) = a (j+1)*r) :
    ((2 + (prefixList j).sum)/a (j+1)) < r*((2 + (prefixList i).sum)/a (i+1)) := by
  apply Nat.lt_of_mul_lt_mul_left
    (a := a (j+1))
  rw [eq_tot, ← mul_assoc, ← hd, eq_tot]
  exact total_incr hj

private theorem factor_down {i b g : ℕ} (hd : a (i+1) = b*g) (hg : g ≠ 1) :
    ∃ r h j, r.Prime ∧ g = r*h ∧ j < i ∧ a (j+1) = b*h ∧ ((2 + (prefixList j).sum)/a (j+1)) < r*((2 + (prefixList i).sum)/a (i+1)) := by
  obtain ⟨r,hr,h,he⟩ := Nat.exists_prime_and_dvd hg
  have eq : a (i+1) = b*h*r := by rw [hd,he]; ring
  have pos := (greedy i).1
  have hb : 0 < b*h := Nat.pos_of_ne_zero (fun e => by rw [eq,e,zero_mul] at pos; omega)
  obtain ⟨j,hj,hv⟩ := div_closed (show b*h ∣ a (i+1) by rw [eq]; exact dvd_mul_right _ _)
    (by have := hr.one_lt; nlinarith)
  exact ⟨r,h,j,hr,he,hj,hv,prior_cost hj (by rw [hv,eq])⟩

private theorem avoid_late {L C : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (A : ℕ) :
    ∀ᶠ i in atTop, ((2 + (prefixList i).sum)/a (i+1)) ≤ A → a (i+1) ∈ Nat.smoothNumbers L := by
  let B := max A (L*C)
  let R := 4*L*B
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually
    (eventually_gt_atTop (R^2+R+C)))
  have split (i : ℕ) (hi : N ≤ i) (h : ((2 + (prefixList (i+1)).sum)/a (i+1+1)) ≤ B) (ns : a (i+1+1) ∉ Nat.smoothNumbers L) :
      ((2 + (prefixList (i+1)).sum)/a (i+1+1)) ≤ C ∧ ∃ P g : ℕ, P.Prime ∧ L ≤ P ∧ g ∈ Nat.smoothNumbers L ∧ a (i+1+1) = P*g := by
    rcases nonsmooth hL missed sc ns with ⟨j,hj,_,hj'⟩|u
    · have ub : 4*L*((2 + (prefixList (i+1)).sum)/a (i+1+1)) ≤ R := Nat.mul_le_mul_left _ h
      have gt : R^2+R+C < a (j+1) := hN j (hi.trans hj)
      rcases hj' with hj'|hj'
      · have := hj'.2.trans (Nat.pow_le_pow_left ub 2)
        omega
      have := hj'.2.trans ub
      omega
    exact u
  let X := (2 + (prefixList (N+1)).sum)
  have no (P : ℕ) (hp : P.Prime) (hl : L ≤ P) (hx : X < P) (g i : ℕ)
      (sm : g ∈ Nat.smoothNumbers L) (hd : a (i+1) = P*g) (hc : ((2 + (prefixList i).sum)/a (i+1)) ≤ B) : False := by
    induction g using Nat.strong_induction_on generalizing i with
    | h g ih =>
      have dv : P ∣ a (i+1) := ⟨g,hd⟩
      have late : N+1 < i := by
        by_contra! h
        have le : (2 + (prefixList i).sum) ≤ X := total_incr.monotone h
        exact hx.not_ge ((Nat.le_of_dvd (by omega) (dv.trans (greedy i).2.2.1)).trans le)
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have qc := (split t (by omega) hc (fun u => avoids hp hl u dv)).1
      by_cases hg : g = 1
      · rw [hg,mul_one] at hd
        have dd := prior_dvd (i := t) (hd.symm ▸ hp)
        have le := (Nat.le_of_dvd (qpos _) dd).trans qc
        have gt : R^2+R+C < a (t+1) := hN _ (by omega)
        omega
      obtain ⟨r,k,j,hr,he,_,hj,hq⟩ := factor_down hd hg
      have lr := Nat.mem_smoothNumbers'.mp sm r hr ⟨k,he⟩
      have sub := Nat.mem_smoothNumbers_of_dvd sm (show k ∣ g by rw [he]; exact dvd_mul_left _ _)
      have kp := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sub)
      apply ih k (by have := hr.one_lt; nlinarith) j sub hj
      exact hq.le.trans ((Nat.mul_le_mul lr.le qc).trans (le_max_right _ _))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (runaway.eventually (eventually_gt_atTop (2*X)))
  filter_upwards [eventually_ge_atTop (M+N+1)] with i hi
  intro small
  by_contra ns
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have bd := small.trans (le_max_left A (L*C))
  obtain ⟨_,P,g,hp,hl,sm,hd⟩ := split j (by omega) bd ns
  apply no P hp hl _ g (j+1) sm hd bd
  have dv : P ∣ a (j+1+1) := ⟨g,hd⟩
  by_cases ev : 2 ∣ (2 + (prefixList (j+1)).sum)
  · have le := half hL missed ev hp hl (dv.trans (greedy (j+1)).2.2.1)
    have gt : 2*X < a (j+1+1) := hM _ (by omega)
    omega
  have le := half hL missed (after ev) hp hl (dv.trans (next_div _))
  have gt : 2*X < a (j+1+1+1) := hM _ (by omega)
  omega

private theorem even_term {L C i : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (ev : 2 ∣ a (i+1)) (large : C < ((2 + (prefixList i).sum)/a (i+1))) :
    ∃ j, i ≤ j ∧ j ≤ i+1 ∧ 2 ∣ (2 + (prefixList j).sum) ∧ a (j+1) ≤ 4*((2 + (prefixList i).sum)/a (i+1)) := by
  have pos := qpos i
  by_cases sm : ((2 + (prefixList i).sum)/a (i+1)) ∈ Nat.smoothNumbers L
  · have hs : ((2 + (prefixList i).sum)/a (i+1))+1 ∉ Nat.smoothNumbers L := fun u => large.not_ge (sc _ sm u)
    obtain ⟨p,hp,hl,hd⟩ := foreign_factor hs
    have e := ev.trans (next_div i)
    have le := half hL missed e hp hl (hd.trans (show ((2 + (prefixList i).sum)/a (i+1))+1 ∣ (2 + (prefixList (i+1)).sum) by
      rw [next_tot]; exact dvd_mul_left _ _))
    exact ⟨i+1,by omega,le_rfl,e,by have := Nat.le_of_dvd (Nat.succ_pos _) hd; omega⟩
  obtain ⟨p,hp,hl,hd⟩ := foreign_factor sm
  have e := ev.trans (greedy i).2.2.1
  have d : ((2 + (prefixList i).sum)/a (i+1)) ∣ (2 + (prefixList i).sum) := (dvd_mul_left _ _).trans (eq_tot (i := i)).dvd
  have le := half hL missed e hp hl (hd.trans d)
  exact ⟨i,le_rfl,by omega,e,by have := Nat.le_of_dvd pos hd; omega⟩

private theorem late_even {L C : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (A : ℕ) :
    ∀ᶠ i in atTop, 2 ∣ a (i+1) → ((2 + (prefixList i).sum)/a (i+1)) ≤ A → ((2 + (prefixList i).sum)/a (i+1)) ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually (eventually_gt_atTop (4*A)))
  filter_upwards [eventually_ge_atTop N] with i hi
  intro even small
  by_contra! h
  obtain ⟨j,hj,_,_,le⟩ := even_term hL missed sc even h
  exact (hN j (hi.trans hj)).not_ge (le.trans (Nat.mul_le_mul_left 4 small))

private theorem prior_even {L i : ℕ} (ev : 2 ∣ (2 + (prefixList i).sum)) (odd : ¬ 2 ∣ a (i+1))
    (sm : a (i+1) ∈ Nat.smoothNumbers L) (big : 1 < a (i+1)) :
    ∃ j p : ℕ, j < i ∧ p < L ∧ 2 ∣ a (j+1) ∧ 2*a (i+1) = p*a (j+1) ∧ ((2 + (prefixList j).sum)/a (j+1)) ≤ L*((2 + (prefixList i).sum)/a (i+1)) := by
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd big.ne'
  have pp := hp.two_le
  have pl := Nat.mem_smoothNumbers'.mp sm p hp ⟨b,hb⟩
  have p3 : 2 < p := by
    have ne : p ≠ 2 := fun e => odd ⟨b,by rw [hb,e]⟩
    omega
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬ 2 ∣ b from fun d => odd (d.trans (hb.symm ▸ dvd_mul_left _ _)))
  have d : b ∣ (2 + (prefixList i).sum) := (show b ∣ a (i+1) by rw [hb]; exact dvd_mul_left _ _).trans (greedy i).2.2.1
  have pb := Nat.pos_of_dvd_of_pos d (by omega)
  obtain ⟨j,hj,hv⟩ := older (cop.mul_dvd_of_dvd_of_dvd ev d) (by positivity)
    (by rw [hb]; exact Nat.mul_lt_mul_of_pos_right p3 pb)
  refine ⟨j,p,hj,pl,hv.symm ▸ dvd_mul_right _ _,by rw [hv,hb]; ring,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (greedy j).1
  rw [eq_tot,← mul_assoc]
  have lt : (2 + (prefixList j).sum) < (2 + (prefixList i).sum) := total_incr hj
  apply le_trans lt.le
  exact le_trans (eq_tot (i := i)).symm.le
    (Nat.mul_le_mul_right _ (by rw [hb,hv]; nlinarith))

private theorem prior_smooth {L i : ℕ} (sm : a (i+1+1) ∈ Nat.smoothNumbers L) :
    ((2 + (prefixList i).sum)/a (i+1)) ≤ L*((2 + (prefixList (i+1)).sum)/a (i+1+1)) := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ p < L ∧ p ∣ ((2 + (prefixList i).sum)/a (i+1))+1
  · obtain ⟨p,hp,hl,hd⟩ := h
    exact (Nat.le_succ _).trans ((next_q i hp.one_lt hd).trans (Nat.mul_le_mul_right _ hl.le))
  have cop : Nat.Coprime (a (i+1+1)) (((2 + (prefixList i).sum)/a (i+1))+1) := by
    by_contra hn
    obtain ⟨p,hp,hd,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h ⟨p,hp,Nat.mem_smoothNumbers'.mp sm p hp hd,hq⟩
  have d := (greedy (i+1)).2.2.1
  rw [next_tot] at d
  have dd := cop.dvd_of_dvd_mul_right d
  obtain ⟨j,hj,hv⟩ := div_closed dd (fun e => (by omega : i+1 ≠ i) (distinct_terms e))
  have := distinct_terms hv
  omega

-- Every sufficiently late step of the indicated kinds would admit a
-- charge if there were only finitely many even choices with small quotient.
private theorem local_charge {L C : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (few : ∀ᶠ i in atTop, 2 ∣ a (i+1) → C < ((2 + (prefixList i).sum)/a (i+1))) :
    ∀ᶠ i in atTop, 2 ∣ (2 + (prefixList i).sum) ∨ a (i+1) ∉ Nat.smoothNumbers L →
      ∃ j k p : ℕ, k ≤ i ∧ p < L ∧ 2*a (i+1) = p*a (k+1) ∧ k ≤ j+1 ∧ j ≤ k+1 ∧
        ((a (j+1) ∈ Nat.smoothNumbers L ∧ a (j+1) ≤ (4*L*((2 + (prefixList i).sum)/a (i+1)))^2) ∨
         ((a (j+1)).Prime ∧ a (j+1) ≤ 4*L*((2 + (prefixList i).sum)/a (i+1)))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 few
  filter_upwards [avoid_late hL missed sc C,runaway.eventually
    (eventually_gt_atTop (L*(2 + (prefixList N).sum))),eventually_gt_atTop 0] with i clear gt pos
  intro gate
  by_cases sm : a (i+1) ∈ Nat.smoothNumbers L
  case neg =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rcases nonsmooth hL missed sc sm with ⟨j,hj,hj',w⟩|u
    · exact ⟨j,t+1,2,le_rfl,hL,rfl,by omega,hj',w⟩
    exact False.elim (sm (clear u.1))
  have ev := gate.resolve_right (not_not.mpr sm)
  have get : ∃ k p : ℕ, k ≤ i ∧ p < L ∧ 2*a (i+1) = p*a (k+1) ∧ 2 ∣ a (k+1) ∧
      ((2 + (prefixList k).sum)/a (k+1)) ≤ L*((2 + (prefixList i).sum)/a (i+1)) := by
    by_cases h : 2 ∣ a (i+1)
    · exact ⟨i,2,le_rfl,hL,rfl,h,Nat.le_mul_of_pos_left _ (by omega)⟩
    have big : 1 < a (i+1) := lt_of_le_of_lt (Nat.mul_pos (by omega : 0 < L) (by omega : 0 < 2+(prefixList N).sum)) gt
    obtain ⟨j,p,hj,hp,e,a,b⟩ := prior_even ev h sm big
    exact ⟨j,p,hj.le,hp,a,e,b⟩
  obtain ⟨k,p,hk,hp,eq,e,ub⟩ := get
  have large : N ≤ k := by
    by_contra! h
    have le : (2 + (prefixList k).sum) ≤ (2 + (prefixList N).sum) := total_incr.monotone h.le
    have u := Nat.mul_le_mul hp.le ((Nat.le_of_dvd (by omega) (greedy k).2.2.1).trans le)
    change L*(2 + (prefixList N).sum) < a (i+1) at gt
    omega
  obtain ⟨j,hj,hj',ev',bd⟩ := even_term hL missed sc e (hN k large e)
  refine ⟨j,k,p,hk,hp,eq,by omega,hj',close_bound hL missed ev' ?_⟩
  rw [mul_assoc]
  exact bd.trans (Nat.mul_le_mul_left 4 ub)

private theorem local_source {L i : ℕ} (hL : 2 < L) (hi : 0 < i) :
    ∃ t : ℕ, t ≤ i ∧ i ≤ t+1 ∧ ((2 + (prefixList t).sum)/a (t+1)) ≤ L*((2 + (prefixList i).sum)/a (i+1)) ∧
      (2 ∣ (2 + (prefixList t).sum) ∨ a (t+1) ∉ Nat.smoothNumbers L) := by
  by_cases h : 2 ∣ (2 + (prefixList i).sum) ∨ a (i+1) ∉ Nat.smoothNumbers L
  · exact ⟨i,le_rfl,by omega,Nat.le_mul_of_pos_left _ (by omega),h⟩
  push Not at h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ⟨t,by omega,le_rfl,prior_smooth h.2,Or.inl (before h.1)⟩

-- Record two offsets and the small multiplier. With these marks the
-- charged integer determines its source step uniquely.
private theorem many_even {L C : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) : ∃ᶠ i in atTop, 2 ∣ a (i+1) ∧ ((2 + (prefixList i).sum)/a (i+1)) ≤ C := by
  classical
  by_contra hf
  have few : ∀ᶠ i in atTop, 2 ∣ a (i+1) → C < ((2 + (prefixList i).sum)/a (i+1)) := by
    filter_upwards [not_frequently.mp hf] with i hi ev
    exact lt_of_not_ge (fun h => hi ⟨ev,h⟩)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (local_charge hL missed sc few)
  let A := 4*L*L
  have get (i : ℕ) (hi : K+1 ≤ i) :
      ∃ (j k t : ℕ) (p : Fin L) (u : Fin 2) (v : Fin 3),
        j ≤ i+1 ∧ i = t+u.val ∧ j+1 = k+v.val ∧ 2*a (t+1) = p.val*a (k+1) ∧
        ((a (j+1) ∈ Nat.smoothNumbers L ∧ a (j+1) ≤ (A*((2 + (prefixList i).sum)/a (i+1)))^2) ∨
         ((a (j+1)).Prime ∧ a (j+1) ≤ A*((2 + (prefixList i).sum)/a (i+1)))) := by
    obtain ⟨t,ht,ht',ub,gate⟩ := local_source hL (by omega : 0 < i)
    obtain ⟨j,k,p,hk,hp,eq,hj,hj',w⟩ := hK t (by omega) gate
    refine ⟨j,k,t,⟨p,hp⟩,⟨i-t,by omega⟩,⟨j+1-k,by omega⟩,by omega,?_,?_,eq,?_⟩
    · simp only; omega
    · simp only; omega
    have le : 4*L*((2 + (prefixList t).sum)/a (t+1)) ≤ A*((2 + (prefixList i).sum)/a (i+1)) := by
      unfold A
      rw [mul_assoc (4*L)]
      exact Nat.mul_le_mul_left _ ub
    exact w.imp (fun h => ⟨h.1,h.2.trans (Nat.pow_le_pow_left le _)⟩)
      (fun h => ⟨h.1,h.2.trans le⟩)
  let _ : Nonempty (Fin L) := ⟨⟨0,by omega⟩⟩
  choose! j k t p u v cert using get
  let F : ℕ → ℕ × Fin L × Fin 2 × Fin 3 := fun i => (a (j i+1),p i,u i,v i)
  apply no_charge (K := K+1) (A := A) (L := L)
    (fun i => (2 + (prefixList i).sum)) (fun i => ((2 + (prefixList i).sum)/a (i+1))) total_incr (fun _ => by omega) qpos _ F
  · intro a₁ h₁ a₂ h₂ eq
    obtain ⟨_,i₁,j₁,e₁,_⟩ := cert a₁ h₁
    obtain ⟨_,i₂,j₂,e₂,_⟩ := cert a₂ h₂
    simp only [F,Prod.mk.injEq] at eq
    obtain ⟨dEq,pEq,uEq,vEq⟩ := eq
    have jEq := distinct_terms dEq
    have kEq : k a₁ = k a₂ := by omega
    have tEq : t a₁ = t a₂ := distinct_terms (Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (by rw [e₁,e₂,pEq,kEq]))
    omega
  · intro i hi
    have h := cert i hi
    exact ⟨(greedy _).1,(Nat.le_of_dvd (by omega) (greedy _).2.2.1).trans
      (total_incr.monotone h.1),h.2.2.2.2⟩
  intro i
  rw [next_tot]
  exact (mul_right_comm _ _ _).trans (congrArg (fun x => x * (((2 + (prefixList i).sum)/a (i+1))+1)) eq_tot)

-- Dickson's lemma applied to exponent vectors in a fixed finite set of primes.
private theorem smooth_pair {L : ℕ} {P : ℕ → Prop}
    (h : ∃ᶠ i in atTop, a (i+1) ∈ Nat.smoothNumbers L ∧ P i) :
    ∃ i j : ℕ, i < j ∧ a (i+1) ∣ a (j+1) ∧ P i ∧ P j ∧ a (j+1) ∈ Nat.smoothNumbers L := by
  obtain ⟨f,hf,hs⟩ := extraction_of_frequently_atTop h
  obtain ⟨r,s,lt,le⟩ := wellQuasiOrdered_le (fun n (p : Fin L) => (a (f n+1)).factorization p.val)
  refine ⟨f r,f s,hf lt,?_,(hs r).2,(hs s).2,(hs s).1⟩
  apply (Nat.factorization_le_iff_dvd (greedy _).1.ne' (greedy _).1.ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases pl : p < L
    · exact le ⟨p,pl⟩
    rw [Nat.factorization_eq_zero_of_not_dvd (avoids hp (le_of_not_gt pl) (hs r).1)]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

private theorem down_even {L C N A : ℕ} (cut : ∀ i ≥ N, 2 ∣ a (i+1) → ((2 + (prefixList i).sum)/a (i+1)) ≤ L*(C+A) → ((2 + (prefixList i).sum)/a (i+1)) ≤ C)
    (b : ℕ) (ev : 2 ∣ b) (late : (2 + (prefixList N).sum) < b) (g i : ℕ)
    (sm : g ∈ Nat.smoothNumbers L) (hd : a (i+1) = b*g) (bd : ((2 + (prefixList i).sum)/a (i+1)) ≤ L*(C+A)) :
    ∃ j, a (j+1) = b ∧ ((2 + (prefixList j).sum)/a (j+1)) ≤ C := by
  induction g using Nat.strong_induction_on generalizing i with
  | h g ih =>
    have div : b ∣ a (i+1) := ⟨g,hd⟩
    have le : N ≤ i := by
      by_contra! h
      exact late.not_ge ((Nat.le_of_dvd (by omega) (div.trans (greedy i).2.2.1)).trans
        (total_incr.monotone h.le))
    have small := cut i le (ev.trans div) bd
    by_cases eq : g = 1
    · exact ⟨i,by simpa [eq] using hd,small⟩
    obtain ⟨r,k,j,hr,he,_,hj,hq⟩ := factor_down hd eq
    have lr := Nat.mem_smoothNumbers'.mp sm r hr ⟨k,he⟩
    have sub := Nat.mem_smoothNumbers_of_dvd sm (show k ∣ g by rw [he]; exact dvd_mul_left _ _)
    have kp := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sub)
    apply ih k (by have := hr.one_lt; nlinarith) j sub hj
    exact hq.le.trans (Nat.mul_le_mul lr.le (small.trans (Nat.le_add_right C A)))

private theorem even_cut {L C : ℕ} (hL : 2 < L) (missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p))
    (sc : (∀ q : ℕ, q ∈ Nat.smoothNumbers L → q+1 ∈ Nat.smoothNumbers L → q ≤ C)) (A : ℕ) :
    ∀ᶠ i in atTop, 2 ∣ (2 + (prefixList i).sum) → ((2 + (prefixList i).sum)/a (i+1)) ≤ A →
      a (i+1) ∈ Nat.smoothNumbers L ∧ ((2 + (prefixList i).sum)/a (i+1)) ≤ 2*C := by
  obtain ⟨N,cut⟩ := eventually_atTop.1 (late_even hL missed sc (L*(C+A)))
  by_contra hn
  have bad : ∃ᶠ i in atTop, a (i+1) ∈ Nat.smoothNumbers L ∧ (2 ∣ (2 + (prefixList i).sum) ∧ ¬2 ∣ a (i+1) ∧
      2*C < ((2 + (prefixList i).sum)/a (i+1)) ∧ ((2 + (prefixList i).sum)/a (i+1)) ≤ A ∧ (2 + (prefixList N).sum) < a (i+1)) := by
    apply (((not_eventually.mp hn).and_eventually (avoid_late hL missed sc A)).and_eventually
      ((late_even hL missed sc A).and (runaway.eventually (eventually_gt_atTop (2 + (prefixList N).sum))))).mono
    intro i hi
    obtain ⟨⟨fail,sm⟩,ev,lt⟩ := hi
    push Not at fail
    obtain ⟨e,bd,h⟩ := fail
    have si := sm bd
    have gl := h si
    exact ⟨si,e,fun he => gl.not_ge ((ev he bd).trans (by omega)),gl,bd,lt⟩
  obtain ⟨i,j,hij,⟨m,hm⟩,⟨_,_,big,_,late⟩,⟨ev,odd,_,bound,_⟩,sm⟩ := smooth_pair bad
  have ne : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hij.ne (distinct_terms hm.symm)
  obtain ⟨p,hp,g,hg⟩ := Nat.exists_prime_and_dvd ne
  have eq : a (j+1) = p*(a (i+1)*g) := by rw [hm,hg]; ring
  have div : p ∣ a (j+1) := ⟨_,eq⟩
  have pl := Nat.mem_smoothNumbers'.mp sm p hp div
  have p3 : 2 < p := by
    have ne : p ≠ 2 := fun e => odd (e ▸ div)
    have := hp.two_le
    omega
  have dv : a (i+1)*g ∣ a (j+1) := by rw [eq]; exact dvd_mul_left _ _
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => odd (h.trans dv))
  have pos := Nat.pos_of_dvd_of_pos dv (greedy j).1
  obtain ⟨k,hk,hv⟩ := older (cop.mul_dvd_of_dvd_of_dvd ev (dv.trans (greedy j).2.2.1))
    (by positivity) (by rw [eq]; exact Nat.mul_lt_mul_of_pos_right p3 pos)
  have bd : ((2 + (prefixList k).sum)/a (k+1)) ≤ L*(C+A) := by
    apply Nat.le_of_mul_le_mul_left _ (greedy k).1
    rw [eq_tot, ← mul_assoc]
    have lt : (2 + (prefixList k).sum) < (2 + (prefixList j).sum) := total_incr hk
    refine le_trans lt.le ((eq_tot (i := j)).symm.le.trans (Nat.mul_le_mul ?_ (bound.trans (by omega))))
    rw [hv,eq]
    nlinarith
  have sg := Nat.mem_smoothNumbers_of_dvd sm ((dvd_mul_left _ _).trans dv)
  rw [← mul_assoc] at hv
  obtain ⟨r,hr,hq⟩ := down_even cut (2*a (i+1)) (dvd_mul_right _ _) (by omega) g k sg hv bd
  have ir : i < r := by
    have hd : a (i+1) ∣ a (r+1) := by rw [hr]; exact dvd_mul_left _ _
    obtain ⟨t,ht,he⟩ := div_closed hd (by have := (greedy i).1; omega)
    exact (distinct_terms he) ▸ ht
  have qlt := prior_cost ir (r := 2) (by rw [hr,mul_comm])
  omega

-- Odd totals are isolated. A single bound therefore propagates all the
-- way back: tighten it before crossing an even total, or just after.
theorem arbitrarily_large_twice_primes (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M ≤ p ∧ ∃ i, a (i+1) = 2*p := by
  by_contra! h
  let L := M+3
  have hL : 2 < L := by unfold L; omega
  have missed : (∀ p : ℕ, p.Prime → L ≤ p → ∀ i, a (i+1) ≠ 2*p) := fun p hp hl => h p hp (by unfold L at hl; omega)
  obtain ⟨C,sc⟩ := stormer hL
  let B := L*(2*C)
  have cb : 2*C ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have bl : B ≤ L*B := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((avoid_late hL missed sc B).and (even_cut hL missed sc (L*B)))
  have down (i : ℕ) (hi : N ≤ i) (small : ((2 + (prefixList (i+1)).sum)/a (i+1+1)) ≤ B) : ((2 + (prefixList i).sum)/a (i+1)) ≤ B := by
    have le := prior_smooth ((hN (i+1) (by omega)).1 small)
    by_cases e : 2 ∣ (2 + (prefixList (i+1)).sum)
    · have hq := ((hN (i+1) (by omega)).2 e (small.trans bl)).2
      exact le.trans (Nat.mul_le_mul_left _ hq)
    have hq := ((hN i hi).2 (before e) (le.trans (Nat.mul_le_mul_left _ small))).2
    exact hq.trans cb
  obtain ⟨i,gt⟩ := unbounded_cofactors ((2 + (prefixList N).sum)+B)
  have ni : N ≤ i := by
    by_contra! hi
    have le : (2 + (prefixList i).sum) ≤ (2 + (prefixList N).sum) := total_incr.monotone hi.le
    exact gt.not_ge ((Nat.div_le_self _ _).trans (le.trans (Nat.le_add_right _ _)))
  obtain ⟨k,hk,_,small⟩ := frequently_atTop.mp (many_even hL missed sc) i
  have tail : ∀ t ≤ k, N ≤ t → ((2 + (prefixList t).sum)/a (t+1)) ≤ B := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self => exact fun _ => small.trans ((by omega : C ≤ 2*C).trans cb)
    | of_succ j _ ih => exact fun hn => down j hn (ih (by omega))
  exact gt.not_ge ((tail i hk ni).trans (Nat.le_add_left _ _))

/-! ## Lifting the odd LCM and obtaining all terms -/

private theorem zero_sample {r : ℕ} (hr : 2 < r) (s : Finset ℕ)
    (rich : r < 2*(s.image (fun x => min (x%r) (r-x%r))).card) :
    ∃ x ∈ s, r ∣ x := by
  by_contra! h
  have sub : s.image (fun x => min (x%r) (r-x%r)) ⊆ Icc 1 (r/2) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have ne : x%r ≠ 0 := mt Nat.dvd_of_mod_eq_zero (h x hx)
    have le := Nat.mod_lt x (by omega : 0 < r)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have le := card_le_card sub
  rw [Nat.card_Icc] at le
  omega

private theorem pool_mono {b c : ℕ} (hd : c ∣ b) (h : (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*b ∣ a (i+1) ∨ 2*p*b ∣ 2+(prefixList i).sum ∨
       2*p*b ∣ 2+(prefixList (i+1)).sum))) : (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*c ∣ a (i+1) ∨ 2*p*c ∣ 2+(prefixList i).sum ∨
       2*p*c ∣ 2+(prefixList (i+1)).sum)) := by
  intro K
  obtain ⟨p,hp,pr,i,div,w⟩ := h K
  have d := Nat.mul_dvd_mul_left (2*p) hd
  refine ⟨p,hp,pr,i,div,?_⟩
  exact w.imp d.trans (Or.imp d.trans d.trans)

private theorem pool_new (h₁ : H1) (h₂ : H2) {r k : ℕ} (hr : r.Prime) (lt : 2 < r)
    (h : (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum))) :
      (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*((((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id)*r) ∣ a (i+1) ∨
       2*p*((((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id)*r) ∣ 2+(prefixList i).sum ∨
       2*p*((((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id)*r) ∣ 2+(prefixList (i+1)).sum)) := by
  let b := (((range (r^(k+1))).filter (fun j => ¬2 ∣ j)).lcm id)
  let sample := fun K x : ℕ => ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
    (a (i+1) = 2*p*b*x ∨ 2 + (prefixList i).sum = 2*p*b*x ∨ 2 + (prefixList (i+1)).sum = 2*p*b*x)
  have hits (K : ℕ) : ∃ x, sample K x := by
    obtain ⟨p,hp,pr,i,d,w⟩ := h K
    rcases w with ⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩
    · exact ⟨x,p,hp,pr,i,d,Or.inl hx⟩
    · exact ⟨x,p,hp,pr,i,d,Or.inr (Or.inl hx)⟩
    exact ⟨x,p,hp,pr,i,d,Or.inr (Or.inr hx)⟩
  intro K
  have test : ∃ s : Finset ℕ, (∀ x ∈ s, sample K x) ∧
      r < 2*(s.image (fun x => min (x%r) (r-x%r))).card := by
    cases k with
    | zero =>
      unfold sample b at hits ⊢
      simp only [zero_add,pow_one] at hits ⊢
      exact h₁ r hr lt hits K
    | succ k => exact h₂ r k hr lt hits K
  obtain ⟨s,hs,rich⟩ := test
  obtain ⟨x,hx,y,hy⟩ := zero_sample lt s rich
  obtain ⟨p,hp,pr,i,d,u⟩ := hs x hx
  have dv : 2*p*(b*r) ∣ 2*p*b*x := by
    exact ⟨y,by rw [hy]; ring⟩
  refine ⟨p,hp,pr,i,d,?_⟩
  rcases u with h|h|h
  · exact Or.inl (h.symm ▸ dv)
  · exact Or.inr (Or.inl (h.symm ▸ dv))
  exact Or.inr (Or.inr (h.symm ▸ dv))

private theorem level_mem {m n : ℕ} (hm : ¬2 ∣ m) (lt : m < n) :
    m ∣ (((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) := dvd_lcm (f := id) (mem_filter.mpr ⟨mem_range.mpr lt,hm⟩)

private theorem level_step {n z : ℕ} (h : (((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ z) (u : ¬ 2 ∣ n → n ∣ z) :
    (((range (n+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ z := by
  apply Finset.lcm_dvd
  intro m hm
  obtain ⟨lt,odd⟩ := mem_filter.mp hm
  rcases (Nat.le_of_lt_succ (mem_range.mp lt)).eq_or_lt with rfl|e
  · exact u odd
  exact (level_mem odd e).trans h

private theorem pool_step (h₁ : H1) (h₂ : H2) (n : ℕ) :
    (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum)) → (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (n+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (n+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (n+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum)) := by
  have aux (m : ℕ) (u : ¬2 ∣ m → m ∣ (((range (m)).filter (fun j => ¬2 ∣ j)).lcm id)) (h : (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (m)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (m)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (m)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum))) :
      (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (m+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (m+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (m+1)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum)) :=
    pool_mono (level_step dvd_rfl u) h
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact aux _ (by simp)
  | one => exact aux _ (by simp)
  | coprime a b ha hb cop _ _ =>
    apply aux
    intro odd
    have oa : ¬2 ∣ a := fun e => odd (e.trans (dvd_mul_right _ _))
    have ob : ¬2 ∣ b := fun e => odd (e.trans (dvd_mul_left _ _))
    exact cop.mul_dvd_of_dvd_of_dvd (level_mem oa (by nlinarith)) (level_mem ob (by nlinarith))
  | prime_pow p n hp hn =>
    intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_cases two : 2 ∣ p
    · exact aux _ (fun ne => False.elim (ne (two.trans (dvd_pow_self _ hn.ne')))) h
    have lt : 2 < p := by
      have := hp.two_le
      have ne : p ≠ 2 := fun e => two (by rw [e])
      omega
    apply pool_mono _ (pool_new h₁ h₂ hp lt h)
    apply level_step (dvd_mul_right _ _)
    intro odd
    have ok : ¬ 2 ∣ p^k := fun d => two (Nat.prime_two.dvd_of_dvd_pow d)
    have less : p^k < p^(k+1) := by
      rw [pow_succ]
      nlinarith [pow_pos hp.pos k]
    exact dvd_trans (pow_succ p k).dvd (Nat.mul_dvd_mul (level_mem ok less) dvd_rfl)

private theorem pool_levels (h₁ : H1) (h₂ : H2) (n : ℕ) : (∀ K : ℕ, ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
      (2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ a (i+1) ∨
       2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList i).sum ∨
       2*p*(((range (n)).filter (fun j => ¬2 ∣ j)).lcm id) ∣ 2+(prefixList (i+1)).sum)) := by
  induction n with
  | zero =>
    intro K
    obtain ⟨p,hp,pr,i,eq⟩ := arbitrarily_large_twice_primes K
    refine ⟨p,pr,hp,i,eq.symm ▸ dvd_rfl,Or.inl ?_⟩
    simp [eq]
  | succ n ih => exact pool_step h₁ h₂ n ih

private theorem odd_coverage (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : ¬2 ∣ m) :
    ∃ i, a (i+1) = m := by
  have pos : 0 < m := Nat.pos_of_ne_zero (fun e => hm (by rw [e]; simp))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (runaway.eventually (eventually_ge_atTop m))
  have hs := pool_mono (level_mem hm (Nat.lt_succ_self m)) (pool_levels h₁ h₂ (m+1))
  obtain ⟨p,hp,_,i,di,w⟩ := hs ((2 + (prefixList N).sum)+1)
  have ni : N ≤ i := by
    by_contra! h
    have le : (2 + (prefixList i).sum) ≤ (2 + (prefixList N).sum) := total_incr.monotone h.le
    have dv : p ∣ a (i+1) := (dvd_mul_left _ _).trans di
    have := (Nat.le_of_dvd (by omega) (dv.trans (greedy i).2.2.1)).trans le
    omega
  apply hit_near pos (hN i ni) (hN (i+1) (by omega))
  have d : m ∣ 2*p*m := dvd_mul_left _ _
  rcases w with t|t|t
  · exact Or.inl (d.trans (t.trans (greedy _).2.2.1))
  · exact Or.inl (d.trans t)
  exact Or.inr (d.trans t)

-- Odd coverage suffices. For a fixed odd b apply the neighboring-total
-- argument on b*3^k, then 2*b*3^k, etc. Compare @vavo #2806963–5.
private theorem coverage (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 0 < m) :
    ∃ i, a (i+1) = m := by
  obtain ⟨e,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have nz : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  suffices hh : ∀ k : ℕ, ∃ i, a (i+1) = (2^e*b)*3^k by simpa using hh 0
  clear hm
  induction e with
  | zero =>
    intro k
    apply odd_coverage h₁ h₂
    simp only [pow_zero,one_mul]
    exact fun h => (Nat.not_even_iff_odd.mpr (hb.mul (Odd.pow (by decide : Odd (3:ℕ)))))
      (even_iff_two_dvd.mpr h)
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    exact twice_lift (by decide : 1 < 3) (by positivity) ih

-- Both tests are necessary as well. If every value occurs, one can take
-- all samples from the chosen terms at a single sufficiently large prime.
private theorem sample_test (cover : ∀ m : ℕ, 0 < m → ∃ i, a (i+1) = m)
    (n r : ℕ) (hr : 2 < r) :
  let b := ((range n).filter (fun j => ¬2 ∣ j)).lcm id
  let sample := fun K x : ℕ => ∃ p ≥ K, Nat.Prime p ∧ ∃ i : ℕ, 2*p ∣ a (i+1) ∧
    (a (i+1) = 2*p*b*x ∨ 2 + (prefixList i).sum = 2*p*b*x ∨
      2 + (prefixList (i+1)).sum = 2*p*b*x)
  (∀ K, ∃ x, sample K x) →
  ∀ K, ∃ s : Finset ℕ, (∀ x ∈ s, sample K x) ∧
    r < 2*(s.image (fun x => min (x%r) (r-x%r))).card := by
  intro b sample _ K
  have bnz : b ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    have := (mem_filter.mp hx).2
    exact fun e => this (by change x = 0 at e; rw [e]; simp)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes K
  let s := (range (r/2+1)).image (fun j => r+j)
  refine ⟨s,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have pp := prime.pos
    obtain ⟨i,hi⟩ := cover (2*p*b*(r+j)) (by positivity)
    refine ⟨p,hp,prime,i,?_,Or.inl hi⟩
    rw [hi]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have sub : range (r/2+1) ⊆ s.image (fun x => min (x%r) (r-x%r)) := by
    intro j hj
    have le := mem_range.mp hj
    refine mem_image.mpr ⟨r+j,mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < r)]
    omega
  have := card_le_card sub
  rw [card_range] at this
  omega

theorem tests_of_coverage (cover : ∀ m : ℕ, 0 < m → ∃ i, a (i+1) = m) : H1 ∧ H2 :=
  ⟨fun r _ hr => sample_test cover r r hr, fun r e _ hr => sample_test cover (r^(e+2)) r hr⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095258.main := by
  intro h₁ h₂ m hm
  obtain ⟨i,hi⟩ := coverage h₁ h₂ m hm
  refine ⟨i+1,⟨by omega,hi⟩,?_⟩
  rintro n ⟨hn,eq⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact congrArg Nat.succ (distinct_terms (eq.trans hi.symm))

end OMA.R_oeis_a095258_R2
