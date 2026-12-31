import OMAReductions.R_oeis_a141781_R1

-- Reduction of oeis-a141781.R1.H2
-- Credit: @PythonProgrammer77
/-!
One certificate for an entire block. Put S(n) = ∑ (1+pᵢ) over the first n primes
and N(n) = S(n) - 1. For a block [a,b] and a prime q let c count the indices i<a
with q ∣ 1+pᵢ. If q is the smallest prime factor of a counterexample in the block,
then q^(3+c) ≤ N(b). We need only one hit when q^4 > N(b).

The formula in R1 and OEIS A120292 follows here from scaling the rows and using
the matrix determinant lemma. The prime progression idea appears in the desk
notes of @perturbedmuffin. Here we keep three extra powers in the obstruction
and use the left endpoint to cover every index through the right endpoint.
-/

namespace OMA.R_oeis_a141781_R1_H2_R1
open OMA.S_oeis_a141781
open Finset Matrix ArithmeticFunction

lemma scaled_det (n : ℕ) (p : ℕ → ℕ) :
    ((Matrix.of fun i j : Fin n =>
      if i = j then (p i : ℚ) / (1 + (p i : ℚ)) else (1 : ℚ)).det) *
      ((-1 : ℚ)^n * ↑(∏ i ∈ range n, (1+p i))) =
        1 - ↑(∑ i ∈ range n, (1+p i)) := by
  let w : Fin n → ℚ := fun i => -(1+(p i : ℚ))
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    if i = j then (p i : ℚ) / (1 + (p i : ℚ)) else (1 : ℚ)
  have hm : diagonal w * M =
      1 + replicateCol Unit w * replicateRow Unit (fun _ => (1:ℚ)) := by
    ext i j
    rw [diagonal_mul, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    by_cases h : i = j
    · subst j
      simp [M,w]
      field_simp
      ring
    · simp [M,w,h]
  have hd : (diagonal w).det = (-1 : ℚ)^n * ↑(∏ i ∈ range n, (1+p i)) := by
    rw [det_diagonal]
    unfold w
    rw [prod_neg,card_univ,Fintype.card_fin,← Fin.prod_univ_eq_prod_range]
    push_cast
    rfl
  have he := congrArg Matrix.det hm
  rw [det_mul,hd,det_one_add_replicateCol_mul_replicateRow] at he
  change M.det * _ = _
  rw [mul_comm,he,← Fin.sum_univ_eq_sum_range]
  simp [dotProduct,w,sub_eq_add_neg]
  rw [← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  ring

lemma balance (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, (A120292 n).Coprime d ∧
      A120292 n * (∏ i ∈ range n, (1+Nat.nth Nat.Prime i)) =
      ((∑ i ∈ range n, (1+Nat.nth Nat.Prime i)) - 1) * d := by
  let p := Nat.nth Nat.Prime
  let S := ∑ i ∈ range n, (1+p i)
  let P := ∏ i ∈ range n, (1+p i)
  let x : ℚ := (Matrix.of fun i j : Fin n =>
    if i = j then (p i : ℚ) / (1 + (p i : ℚ)) else (1 : ℚ)).det
  have hs : 1 ≤ S := le_trans (by omega : 1 ≤ 1 + p 0)
    (single_le_sum (f := fun i => 1+p i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hn))
  have hx : x * ((-1 : ℚ)^n * P) = 1 - S := scaled_det n p
  rw [← Rat.num_div_den x, div_mul_eq_mul_div] at hx
  have h' := (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp hx
  have hi : x.num * ((-1 : ℤ)^n * (P : ℤ)) = (1 - (S : ℤ)) * x.den := by
    exact_mod_cast h'
  have hab := congrArg Int.natAbs hi
  have hsub : ((1:ℤ) - (S : ℤ)).natAbs = S - 1 := by omega
  refine ⟨x.den,x.reduced,?_⟩
  change x.num.natAbs * P = (S-1)*x.den
  simpa [Int.natAbs_mul,Int.natAbs_pow,hsub] using hab

lemma many_factors (M : ℕ) (hM : 1 < M) (hc : ¬ M.Prime) (hb : cardFactors M ≠ 2) :
    M.minFac ^ 3 ≤ M := by
  have hp := cardFactors_pos_iff_one_lt.mpr hM
  have hh : cardFactors M ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hc
  have h3 : 3 ≤ M.primeFactorsList.length := by rw [← cardFactors_apply]; omega
  have aux (l : List ℕ) (hl : ∀ p ∈ l, M.minFac ≤ p) : M.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (hl x (by simp)) (ih (fun p h => hl p (by simp [h])))
  have hmin (p) (h : p ∈ M.primeFactorsList) : M.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h)
  exact (Nat.pow_le_pow_right (Nat.minFac_pos M) h3).trans
    ((aux M.primeFactorsList hmin).trans_eq (Nat.prod_primeFactorsList (by omega)))

lemma hits_dvd (a n q : ℕ) (ha : a ≤ n) :
    q ^ #((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i) ∣
      ∏ i ∈ range n, (1 + Nat.nth Nat.Prime i) := by
  let I := (range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i
  have sub : I ⊆ range n := (filter_subset _ _).trans (range_mono ha)
  rw [← prod_const]
  exact dvd_trans (prod_dvd_prod_of_dvd (fun _ => q) (fun i => 1 + Nat.nth Nat.Prime i) (fun i hi => (mem_filter.mp hi).2))
    (prod_dvd_prod_of_subset I _ (fun i => 1 + Nat.nth Nat.Prime i) sub)

/-- The least factor of any counterexample must pass this test. -/
lemma obstruction (a b n : ℕ) (hn : 1 ≤ n) (hlo : a ≤ n) (hhi : n ≤ b)
    (hM : 1 < A120292 n) (hc : ¬ (A120292 n).Prime) (hb : cardFactors (A120292 n) ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ^ (3 + #((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i))
      ≤ (∑ i ∈ range b, (1 + Nat.nth Nat.Prime i)) - 1 := by
  let M := A120292 n
  let q := M.minFac
  let c := #((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i)
  let N := (∑ i ∈ range n, (1 + Nat.nth Nat.Prime i)) - 1
  let P := ∏ i ∈ range n, (1 + Nat.nth Nat.Prime i)
  obtain ⟨d,hcop,hbal⟩ := balance n hn
  change M * P = N * d at hbal
  have hq : q.Prime := Nat.minFac_prime (show M ≠ 1 by unfold M; omega)
  have hqp : q.Coprime d := Nat.Coprime.of_dvd_left (Nat.minFac_dvd M) hcop
  have hdiv : M * q^c ∣ N := by
    apply (hcop.mul_left (hqp.pow_left c)).dvd_of_dvd_mul_right
    rw [← hbal]
    exact Nat.mul_dvd_mul_left _ (hits_dvd a n q hlo)
  have hN : 0 < N := by
    have hP : 0 < P := prod_pos (fun i _ => by omega)
    have hM' : 0 < M := by unfold M; omega
    have hpos := Nat.mul_pos hM' hP
    rw [hbal] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hmono : N ≤ (∑ i ∈ range b, (1 + Nat.nth Nat.Prime i)) - 1 :=
    Nat.sub_le_sub_right (sum_le_sum_of_subset_of_nonneg (range_mono hhi)
      (fun _ _ _ => Nat.zero_le _)) 1
  refine ⟨q,hq,?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul_right (q^c) (many_factors M hM hc hb)).trans
    ((Nat.le_of_dvd hN hdiv).trans hmono)

lemma cover (n : ℕ) (hn : 60000 < n) :
    ∃ k : ℕ, 60001 * 2^k ≤ n ∧ n ≤ 60001 * 2^(k+1) := by
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near (show 1 ≤ n/60001 by omega) (show 1 < (2 : ℕ) by decide)
  exact ⟨k,by omega,by omega⟩

/-- The smaller primes need enough hits to get past the end of the block. -/
def H1 : Prop := ∀ k q : ℕ, q.Prime →
  let a := 60001 * 2^k
  let N := (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1
  q^4 ≤ N →
  N < q^(3 + #((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i))

/-- Between the fourth and cube roots a single prime in the class -1 suffices. -/
def H2 : Prop := ∀ k q : ℕ, q.Prime →
  let a := 60001 * 2^k
  let N := (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1
  q^3 ≤ N → N < q^4 → ∃ i < a, q ∣ 1 + Nat.nth Nat.Prime i

theorem main : H1 → H2 → OMA.R_oeis_a141781_R1.H2 := by
  intro h1 h2 n hn hM hc
  by_contra hb
  obtain ⟨k,hl,hu⟩ := cover n hn
  let a := 60001 * 2^k
  let N := (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1
  have hu' : n ≤ 2*a := by unfold a; rw [pow_succ] at hu; omega
  obtain ⟨q,hq,hle⟩ := obstruction a (2*a) n (by omega) hl hu' hM hc hb
  let I := (range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i
  change q^(3 + #I) ≤ N at hle
  rcases le_or_gt (q^4) N with small|large
  · exact (h1 k q hq small).not_ge hle
  have h3 : q^3 ≤ N := (Nat.pow_le_pow_right hq.pos (by omega : 3 ≤ 3 + #I)).trans hle
  obtain ⟨i,hi,hd⟩ := h2 k q hq h3 large
  have hpos : 0 < #I := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hd⟩⟩
  exact large.not_ge ((Nat.pow_le_pow_right hq.pos (by omega : 4 ≤ 3 + #I)).trans hle)

end OMA.R_oeis_a141781_R1_H2_R1
