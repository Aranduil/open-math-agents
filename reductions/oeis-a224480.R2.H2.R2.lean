import OMAReductions.R_oeis_a224480_R2

-- Credit: @kumagi
-- Source: OEIS A224480, odd-degree branch of @thread3d's PR #327139.
namespace OMA.R_oeis_a224480_R2_H2_R2

open Polynomial OMA.S_oeis_a224480
open scoped Classical

/-- A lower bound for primes at which the n-th Frobenius iterate
fixes the residue class of X. The correction 48/(8n) allows for
small degrees, in particular the two split cubics at n = 3. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
  let S := (Finset.Icc 2 ((n+4)*(n+5)+1)).filter Nat.Prime
  (S.card + 48) / (8*n) < (S.filter fun q =>
    (P n).map (Int.castRingHom (ZMod q)) ∣ X^(q^n) - X).card

/-- Upper bound involving only maximal proper subfields. There is
no full-iterate test in this estimate. Repetitions in the product
can overcount primes for which the reduction is not squarefree. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
  let S := (Finset.Icc 2 ((n+4)*(n+5)+1)).filter Nat.Prime
  (S.filter fun q =>
    let f := (P n).map (Int.castRingHom (ZMod q))
    f ∣ ∏ p ∈ n.primeFactors, (X^(q^(n/p)) - X)).card ≤
      (S.card + 48) / (8*n)

lemma degree_P (n q : ℕ) (hn : 1 ≤ n) [Fact q.Prime] :
    ((P n).map (Int.castRingHom (ZMod q))).natDegree = n := by
  unfold P
  rw [Polynomial.map_add, Polynomial.map_pow, map_X,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  refine lt_of_le_of_lt natDegree_map_le ?_
  apply lt_of_le_of_lt _ (show n-1 < n by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply le_trans (natDegree_C_mul_le _ _)
  rw [natDegree_X_pow]
  have := (Finset.mem_Icc.mp hi).1
  omega

lemma maximal_subfield {d n : ℕ} (h : d ∣ n) (hlt : d < n) :
    ∃ p ∈ n.primeFactors, d ∣ n / p := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro he
    rw [he, mul_one] at hk
    omega)
  obtain ⟨a, ha⟩ := hpk
  have he : n = p*(d*a) := by rw [hk, ha]; ring
  refine ⟨p,hp.mem_primeFactors (show p ∣ n by rw [he]; exact dvd_mul_right _ _) (by omega),?_⟩
  rw [he, Nat.mul_div_cancel_left _ hp.pos]
  exact dvd_mul_right _ _

lemma squarefree_cover {K : Type*} [Field K] (f g : K[X])
    (hs : Squarefree f) (hall : ∀ r : K[X], Irreducible r → r ∣ f → r ∣ g) :
    f ∣ g := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs.ne_zero rfl).elim
  | unit u hu => exact hu.dvd
  | mul a p _ hp ih =>
    obtain ⟨hpa,_,ha⟩ := squarefree_mul_iff.mp hs
    exact hpa.mul_dvd (hall p hp (dvd_mul_right _ _))
      (ih ha fun r hr hd => hall r hr (dvd_mul_of_dvd_right hd _))

/-- Exact local test, including repeated factors and degree one. -/
lemma local_test {q n : ℕ} [Fact q.Prime] (hn : 1 ≤ n)
    (f : (ZMod q)[X]) (hd : f.natDegree = n) :
    Irreducible f ↔ f ∣ X^(q^n) - X ∧
      ¬ f ∣ ∏ p ∈ n.primeFactors, (X^(q^(n/p)) - X) := by
  have test {r : (ZMod q)[X]} (hr : Irreducible r) (k : ℕ) :
      r.natDegree ∣ k ↔ r ∣ X^(q^k) - X := by
    simpa only [Nat.card_zmod] using hr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)
  constructor
  · intro hf
    refine ⟨(test hf n).mp (hd ▸ dvd_refl _), ?_⟩
    intro h
    obtain ⟨p,hp,hdiv⟩ := hf.prime.exists_mem_finset_dvd h
    have hdn := (test hf (n/p)).mpr hdiv
    rw [hd] at hdn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hl := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
      hpp.pos) hdn
    exact (not_le.mpr (Nat.div_lt_self hn hpp.one_lt)) hl
  · rintro ⟨hfull,havoid⟩
    by_contra hf
    have hf0 : f ≠ 0 := by
      intro hz
      rw [hz,natDegree_zero] at hd
      omega
    have hs : Squarefree (X^(q^n) - X : (ZMod q)[X]) :=
      (galois_poly_separable q (q^n) (dvd_pow_self q (by omega))).squarefree
    apply havoid
    apply squarefree_cover _ _ (hs.squarefree_of_dvd hfull)
    intro r hr hrf
    have hdvd := (test hr n).mpr (hrf.trans hfull)
    have hlt : r.natDegree < n := by
      by_contra! hge
      exact hf ((associated_of_dvd_of_natDegree_le hrf hf0
        (hd.le.trans hge)).irreducible_iff.mp hr)
    obtain ⟨p,hp,hdiv⟩ := maximal_subfield hdvd hlt
    exact ((test hr _).mp hdiv).trans
      (Finset.dvd_prod_of_mem (fun p => (X^(q^(n/p)) - X : (ZMod q)[X])) hp)

/-- All the iterates in the second estimate are at most one third
of the length of the full one, since the degree is odd. -/
lemma short_iterate {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    3 * (n/p) ≤ n := by
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := by
    rintro rfl
    exact ho.not_two_dvd_nat hpn
  have hl : 3 ≤ p := by have := hpr.two_le; omega
  exact (Nat.mul_le_mul_right (n/p) hl).trans (Nat.mul_div_le n p)

/-- Exact count for an arbitrary finite set of primes. -/
theorem count_identity (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) :
    let full := fun q => (P n).map (Int.castRingHom (ZMod q)) ∣ X^(q^n) - X
    let short := fun q => (P n).map (Int.castRingHom (ZMod q)) ∣
      ∏ p ∈ n.primeFactors, (X^(q^(n/p)) - X)
    (S.filter fun q => full q ∧ short q).card +
      (S.filter fun q => Irreducible ((P n).map (Int.castRingHom (ZMod q)))).card =
      (S.filter full).card := by
  intro full short
  have e : (S.filter fun q => Irreducible ((P n).map (Int.castRingHom (ZMod q)))) =
      (S.filter full).filter fun q => ¬ short q := by
    ext q
    simp only [Finset.mem_filter]
    by_cases hq : q ∈ S
    · let _ : Fact q.Prime := ⟨hS q hq⟩
      rw [local_test hn _ (degree_P n q hn), and_assoc]
    · simp [hq]
  rw [e, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not short

/-- The estimates actually guarantee a lower bound on the number of
successful primes equal to the gap between the two counts. -/
theorem main : H1 → H2 → OMA.R_oeis_a224480_R2.H2 := by
  intro h1 h2 n hn ho
  let S := (Finset.Icc 2 ((n+4)*(n+5)+1)).filter Nat.Prime
  let full := fun q => (P n).map (Int.castRingHom (ZMod q)) ∣ X^(q^n) - X
  let short := fun q => (P n).map (Int.castRingHom (ZMod q)) ∣
      ∏ p ∈ n.primeFactors, (X^(q^(n/p)) - X)
  let good := fun q => Irreducible ((P n).map (Int.castRingHom (ZMod q)))
  have hl : (S.filter short).card < (S.filter full).card :=
    lt_of_le_of_lt (h2 n hn ho) (h1 n hn ho)
  have hu : (S.filter fun q => full q ∧ short q).card ≤ (S.filter short).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hm,_,hs⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm,hs⟩
  have he : (S.filter fun q => full q ∧ short q).card + (S.filter good).card =
      (S.filter full).card :=
    count_identity n hn S (fun q hq => (Finset.mem_filter.mp hq).2)
  have hg : 0 < (S.filter good).card := by omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hg
  obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hq
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hs
  exact ⟨q,hp,(Finset.mem_Icc.mp hb).2,hi⟩

end OMA.R_oeis_a224480_R2_H2_R2
