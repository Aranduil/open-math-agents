import OMAStatements.S_oeis_a347531

-- Reduction oeis-a347531.R1 of A347531: First of three consecutive primes p,q,r such that r^2-p^2+p, r^2-p^2+q and r^2-p^2+r are consecutive primes.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a347531_R1

-- In a factorization n = d*m with 2 ≤ d ≤ m, any further splitting
-- would force n ≥ minFac(n)^3. Both factors therefore have to be prime.
lemma small_divisor_unique {n d : ℕ} (hn : 2 ≤ n) (hs : n^3 < n.minFac^7)
    (hd : 2 ≤ d) (hdn : d ∣ n) (hl : d * d ≤ n) : d = n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hpd := Nat.minFac_le_of_dvd hd hdn
  obtain ⟨m, hm⟩ := hdn
  have hdm : d ≤ m := by
    exact le_of_mul_le_mul_left (hl.trans_eq hm) (by omega : 0 < d)
  have aux : ∀ u : ℕ, d ≤ u → u ≤ m → u ∣ n → u.Prime := by
    intro u hu hum hud
    by_contra h
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (show u ≠ 1 by omega)).two_le
      (dvd_trans (Nat.minFac_dvd u) hud)
    have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have hub : d*u ≤ n := (Nat.mul_le_mul_left d hum).trans_eq hm.symm
    have hh : n.minFac ^ 3 ≤ n := by
      rw [show n.minFac ^ 3 = n.minFac * n.minFac ^ 2 by ring]
      exact (Nat.mul_le_mul hpd hsq).trans hub
    have ht := Nat.pow_le_pow_left hh 3
    rw [← pow_mul] at ht
    exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos (by decide : 7 ≤ 3*3)))
      (lt_of_le_of_lt ht hs)
  have pd := aux d le_rfl hdm ⟨m, hm⟩
  have pm := aux m hdm le_rfl ⟨d, hm.trans (Nat.mul_comm ..)⟩
  have hf : n.minFac ∣ d * m := (Nat.minFac_dvd n).trans (dvd_of_eq hm)
  rcases hp.dvd_mul.mp hf with h | h
  · rcases (Nat.dvd_prime pd).mp h with ha | ha <;> have := hp.two_le <;> omega
  · rcases (Nat.dvd_prime pm).mp h with ha | ha <;> have := hp.two_le <;> omega

lemma divisor_bound {n : ℕ} (hn : 2 ≤ n) (hs : n^3 < n.minFac^7) :
    ((Finset.Icc 2 n.sqrt).filter fun d => d ∣ n).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt] at ha hb
  exact (small_divisor_unique hn hs ha.1.1 ha.2 ha.1.2).trans
    (small_divisor_unique hn hs hb.1.1 hb.2 hb.1.2).symm

lemma no_divisor_prime {n : ℕ} (hn : 2 ≤ n)
    (hz : ((Finset.Icc 2 n.sqrt).filter fun d => d ∣ n).card = 0) : n.Prime := by
  by_contra hp
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
  rw [pow_two] at hs
  have hh : n.minFac ∈ ((Finset.Icc 2 n.sqrt).filter fun d => d ∣ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.minFac_prime (by omega : n ≠ 1)).two_le, Nat.le_sqrt.mpr hs⟩, Nat.minFac_dvd n⟩
  exact (Finset.card_pos.mpr ⟨_,hh⟩).ne' hz

lemma seed_row (x : ℕ) (hx : 2 ≤ x) :
    (2 ≤ x.minFac ∨ x ^ 3 < x.minFac ^ 7) ∧
    (2 ≤ (x+1).minFac ∨ (x+1) ^ 3 < (x+1).minFac ^ 7) ∧
    (2 ≤ (x+2).minFac ∨ (x+2) ^ 3 < (x+2).minFac ^ 7) ∧
    ∀ i ∈ Finset.Ioo x (x+2), i ≠ x+1 → i.minFac ^ 7 ≤ i ^ 3 := by
  refine ⟨Or.inl (Nat.minFac_prime (by omega)).two_le,
    Or.inl (Nat.minFac_prime (by omega)).two_le,
    Or.inl (Nat.minFac_prime (by omega)).two_le, ?_⟩
  intro i hi hne
  have := Finset.mem_Ioo.mp hi
  omega

lemma terminal_divisor_bound {n N : ℕ} (hn : 2 ≤ n) (hu : n ≤ N^2)
    (hN : 2 ≤ N) (hp : N ≤ n.minFac ∨ n^3 < n.minFac^7) :
    ((Finset.Icc 2 n.sqrt).filter fun d => d ∣ n).card ≤ 1 := by
  refine divisor_bound hn (hp.elim (fun h => ?_) id)
  calc
    n^3 ≤ (N^2)^3 := Nat.pow_le_pow_left hu 3
    _ = N^6 := by ring
    _ < N^7 := Nat.pow_lt_pow_right hN (by decide)
    _ ≤ _ := Nat.pow_le_pow_left h 7

-- The cubic (1-k)(3-k)(4-k) is 12 at zero and nonpositive at 1 through 6.
-- Moving its negative terms to the right keeps all arithmetic in ℕ.
lemma clean_signal {k : ℕ} (hk : k ≤ 6) :
    12 + 5 * (k*(k-1)) ≤ 12*k + k*(k-1)*(k-2) + (if k = 0 then 12 else 0) := by
  interval_cases k <;> decide

lemma clean_bound {α : Type} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, k a ≤ 6) :
    12 * s.card + 5 * (∑ a ∈ s, k a * (k a - 1)) ≤
      12 * (∑ a ∈ s, k a) + (∑ a ∈ s, k a * (k a - 1) * (k a - 2)) +
      12 * (s.filter fun a => k a = 0).card := by
  have hh := Finset.sum_le_sum (s:=s) (fun a ha => clean_signal (hk a ha))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_comm 12] using hh

-- The three factorial moment bounds give a positive fraction without
-- any estimates involving four or more marked divisors at once.
lemma hundred_bound {α : Type} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, k a ≤ 6)
    (hD : 15 * (∑ a ∈ s, k a) ≤ 22 * s.card)
    (hJ : (∑ a ∈ s, k a) ≤ ∑ a ∈ s, k a * (k a - 1))
    (hT : 10 * (∑ a ∈ s, k a * (k a - 1) * (k a - 2)) ≤
      11 * (∑ a ∈ s, k a * (k a - 1))) :
    s.card ≤ 100 * (s.filter fun a => k a = 0).card := by
  have := clean_bound s k hk
  omega

lemma double_exp_large (K B : ℕ) (hK : 1 ≤ K) :
    ∃ n : ℕ, B * K^n < 2^(2^n : ℕ) := by
  let t := B * K ^ K
  refine ⟨K + t, ?_⟩
  have hu : 2*K ≤ 2^(2^K : ℕ) := calc
    _ ≤ 2^K * 2 := by have := Nat.lt_two_pow_self (n := K); omega
    _ = 2^(K+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self (n := K))
  calc
    B * K ^ (K+t) = t * K ^ t := by rw [pow_add, ← mul_assoc]
    _ < 2^t * K^t := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = (2*K)^t := (mul_pow ..).symm
    _ ≤ (2^(2^K : ℕ))^t := Nat.pow_le_pow_left hu _
    _ ≤ (2^(2^K : ℕ))^(2^t : ℕ) :=
      Nat.pow_le_pow_right (by positivity) Nat.lt_two_pow_self.le
    _ = 2^(2^(K+t) : ℕ) := by rw [← pow_mul, pow_add]

lemma loss_chain (C : ℕ → ℕ) {K : ℕ}
    (h : ∀ b : ℕ, 2 ≤ b → C b ≤ K * C (b^2))
    (j : ℕ) : C 2 ≤ K^j * C (2^(2^j : ℕ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_trans ih
    have hb : 2 ≤ 2^(2^j : ℕ) :=
      Nat.le_self_pow (by positivity : (2:ℕ)^j ≠ 0) 2
    rw [pow_succ K, mul_assoc, pow_succ 2 j, pow_mul]
    exact Nat.mul_le_mul_left (K^j) (h _ hb)

-- After j squarings the cutoff is N = 2^(2^j). The loss K^j in the
-- weighted estimate cannot absorb the initial quadratic growth in N.
lemma unbounded_mass (C : ℕ → ℕ → ℕ)
    (hb : ∀ N, N ≤ C N 2 + 4)
    {K : ℕ} (hK : 1 ≤ K)
    (h : ∀ N b : ℕ, 2 ≤ b →
      b * (C N b + 1)^2 ≤ K * (b^2 * (C N (b^2) + 1)^2))
    (B : ℕ) : ∃ N, B < N ∧ B < C N N := by
  obtain ⟨j,hj⟩ := double_exp_large K (2 * (B+1)^2 + B + 8) hK
  let N : ℕ := 2^(2^j : ℕ)
  change (2 * (B+1)^2 + B + 8) * K ^ j < N at hj
  have hp : 0 < K^j := by positivity
  have hm := Nat.le_mul_of_pos_right (2 * (B+1)^2 + B + 8) hp
  have hc := loss_chain (fun z => z * (C N z + 1)^2) (h N) j
  change 2 * (C N 2 + 1)^2 ≤ K^j * (N * (C N N + 1)^2) at hc
  refine ⟨N, by omega, ?_⟩
  by_contra! hf
  have hsmall : 2 * (B+1)^2 * K^j < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hj
  have hseed : N ≤ 2 * (C N 2 + 1) := by have := hb N; omega
  have hpos : 0 < N := by omega
  have hbad : N^2 < N^2 := calc
    _ ≤ (2 * (C N 2 + 1))^2 := Nat.pow_le_pow_left hseed _
    _ = 2 * (2 * (C N 2 + 1)^2) := by ring
    _ ≤ 2 * (K^j * (N * (C N N + 1)^2)) := Nat.mul_le_mul_left _ hc
    _ ≤ 2 * (K^j * (N * (B+1)^2)) := by gcongr
    _ = 2 * (B+1)^2 * K^j * N := by ring
    _ < N * N := Nat.mul_lt_mul_of_pos_right hsmall hpos
    _ = N^2 := (pow_two N).symm
  exact (lt_irrefl _) hbad

lemma isolated_chain {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (py : y.Prime) (pz : z.Prime)
    (holes : ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3) :
    OMA.S_oeis_a347531.IsNextPrime x y ∧ OMA.S_oeis_a347531.IsNextPrime y z := by
  have aux : ∀ i, x < i → i < z → i ≠ y → ¬i.Prime := by
    intro i h1 h2 h3 pi
    have hi := holes i (Finset.mem_Ioo.mpr ⟨h1,h2⟩) h3
    rw [(Nat.prime_def_minFac.mp pi).2] at hi
    exact (not_lt_of_ge hi) (Nat.pow_lt_pow_right pi.one_lt (by decide))
  exact ⟨⟨py, hxy, fun i a b => aux i a (b.trans hyz) b.ne⟩,
    pz, hyz, fun i a b => aux i (hxy.trans a) b a.ne'⟩

lemma next_unique {p q s : ℕ} (hq : OMA.S_oeis_a347531.IsNextPrime p q)
    (hs : OMA.S_oeis_a347531.IsNextPrime p s) : q = s := by
  exact le_antisymm (le_of_not_gt fun h => hq.2.2 s hs.2.1 h hs.1)
    (le_of_not_gt fun h => hs.2.2 q hq.2.1 h hq.1)

-- Count starting primes by injectivity of the first projection.
lemma many_distinct
    (G : ℕ → Finset (ℕ × ℕ × ℕ))
    (hcount : ∀ b : ℕ, ∃ N, b < (G N).card)
    (hvalid : ∀ N, ∀ t ∈ G N, t.1 ∈ OMA.S_oeis_a347531.a347531Set ∧
      OMA.S_oeis_a347531.IsNextPrime t.1 t.2.1 ∧ OMA.S_oeis_a347531.IsNextPrime t.2.1 t.2.2) :
    OMA.S_oeis_a347531.a347531Set.Infinite := by
  intro hfin
  obtain ⟨N,hN⟩ := hcount hfin.toFinset.card
  apply (not_le_of_gt hN)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro t ht
    exact hfin.mem_toFinset.mpr (hvalid N t ht).1
  · rintro ⟨p,q,r⟩ ht ⟨u,v,w⟩ ht' he
    obtain ⟨_,h1,h2⟩ := hvalid N _ ht
    obtain ⟨_,h3,h4⟩ := hvalid N _ ht'
    change p = u at he
    subst u
    have heq : q = v := next_unique h1 h3
    subst v
    have her : r = w := next_unique h2 h4
    subst w
    rfl

/-
Call an integer n ≥ 2 rough here if its least prime factor exceeds n^(3/7).
S N b considers every ordered triple below N together with its translate.
In each interval every interior position except the middle entry must fail
roughness. This condition is fixed throughout the sieve. At the six marked
positions, a small factor below b is allowed only for a rough number.

At b = 2 we can use every triple of adjacent integers. At b = N all six
entries must be rough, since the shifted entries are at most N².
The first estimate limits the loss on squaring the cutoff. The added unit
allows for empty sets, and the weight b allows a loss of order √b.
-/
def H1 : Prop :=
  let S := fun (N b : ℕ) =>
    let pass := fun n : ℕ => b ≤ n.minFac ∨ n ^ 3 < n.minFac ^ 7
    let row := fun x y z : ℕ => pass x ∧ pass y ∧ pass z ∧
      ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3
    ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
      let (p, q, r) := t
      let d := r ^ 2 - p ^ 2
      2 ≤ p ∧ p < q ∧ q < r ∧ row p q r ∧ row (d+p) (d+q) (d+r)
  let W := fun N b => b * ((S N b).card + 1)^2
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N b : ℕ, 2 ≤ b → W N b ≤ K * W N (b^2)

-- Bound the total number of divisors in [2, √n] over the six marked positions.
-- Each position contributes at most one such divisor after sieving.
def H2 : Prop :=
  let S := fun (N b : ℕ) =>
    let pass := fun n : ℕ => b ≤ n.minFac ∨ n ^ 3 < n.minFac ^ 7
    let row := fun x y z : ℕ => pass x ∧ pass y ∧ pass z ∧
      ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3
    ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
      let (p, q, r) := t
      let d := r ^ 2 - p ^ 2
      2 ≤ p ∧ p < q ∧ q < r ∧ row p q r ∧ row (d+p) (d+q) (d+r)
  let k := fun t : ℕ × ℕ × ℕ =>
    let (p, q, r) := t
    let d := r ^ 2 - p ^ 2
    let f := fun n : ℕ => ((Finset.Icc 2 n.sqrt).filter fun a => a ∣ n).card
    f p + f q + f r + f (d+p) + f (d+q) + f (d+r)
  ∃ L : ℕ, ∀ N ≥ L, 15 * (∑ t ∈ S N N, k t) ≤ 22 * (S N N).card

-- Lower bound the count of ordered pairs of distinct divisor occurrences.
def H3 : Prop :=
  let S := fun (N b : ℕ) =>
    let pass := fun n : ℕ => b ≤ n.minFac ∨ n ^ 3 < n.minFac ^ 7
    let row := fun x y z : ℕ => pass x ∧ pass y ∧ pass z ∧
      ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3
    ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
      let (p, q, r) := t
      let d := r ^ 2 - p ^ 2
      2 ≤ p ∧ p < q ∧ q < r ∧ row p q r ∧ row (d+p) (d+q) (d+r)
  let k := fun t : ℕ × ℕ × ℕ =>
    let (p, q, r) := t
    let d := r ^ 2 - p ^ 2
    let f := fun n : ℕ => ((Finset.Icc 2 n.sqrt).filter fun a => a ∣ n).card
    f p + f q + f r + f (d+p) + f (d+q) + f (d+r)
  ∃ L : ℕ, ∀ N ≥ L, (∑ t ∈ S N N, k t) ≤ ∑ t ∈ S N N, k t * (k t - 1)

-- Upper bound the number of extensions of ordered pairs to ordered triples.
def H4 : Prop :=
  let S := fun (N b : ℕ) =>
    let pass := fun n : ℕ => b ≤ n.minFac ∨ n ^ 3 < n.minFac ^ 7
    let row := fun x y z : ℕ => pass x ∧ pass y ∧ pass z ∧
      ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3
    ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
      let (p, q, r) := t
      let d := r ^ 2 - p ^ 2
      2 ≤ p ∧ p < q ∧ q < r ∧ row p q r ∧ row (d+p) (d+q) (d+r)
  let k := fun t : ℕ × ℕ × ℕ =>
    let (p, q, r) := t
    let d := r ^ 2 - p ^ 2
    let f := fun n : ℕ => ((Finset.Icc 2 n.sqrt).filter fun a => a ∣ n).card
    f p + f q + f r + f (d+p) + f (d+q) + f (d+r)
  ∃ L : ℕ, ∀ N ≥ L, 10 * (∑ t ∈ S N N, k t * (k t - 1) * (k t - 2)) ≤
    11 * (∑ t ∈ S N N, k t * (k t - 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a347531.main := by
  intro h1 h2 h3 h4
  let S := fun (N b : ℕ) =>
    let pass := fun n : ℕ => b ≤ n.minFac ∨ n ^ 3 < n.minFac ^ 7
    let row := fun x y z : ℕ => pass x ∧ pass y ∧ pass z ∧
      ∀ i ∈ Finset.Ioo x z, i ≠ y → i.minFac ^ 7 ≤ i ^ 3
    ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
      let (p, q, r) := t
      let d := r ^ 2 - p ^ 2
      2 ≤ p ∧ p < q ∧ q < r ∧ row p q r ∧ row (d+p) (d+q) (d+r)
  let k := fun t : ℕ × ℕ × ℕ =>
    let (p, q, r) := t
    let d := r ^ 2 - p ^ 2
    let f := fun n : ℕ => ((Finset.Icc 2 n.sqrt).filter fun a => a ∣ n).card
    f p + f q + f r + f (d+p) + f (d+q) + f (d+r)
  have hb : ∀ N, N ≤ (S N 2).card + 4 := by
    intro N
    have hh : (Finset.range (N-4)).card ≤ (S N 2).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => (i+2,i+3,i+4))
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        change (i+2,i+3,i+4) ∈ S N 2
        refine Finset.mem_filter.mpr ⟨?_, by omega, by omega, by omega, seed_row (i+2) (by omega), ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]; omega
        · let d := (i+4)^2 - (i+2)^2
          simpa only [Nat.add_assoc] using seed_row (d+(i+2)) (by omega)
      · intro i _ j _ he
        exact Nat.add_right_cancel (congrArg Prod.fst he)
    rw [Finset.card_range] at hh
    omega
  have hk : ∀ N, ∀ t ∈ S N N, k t ≤ 6 := by
    intro N t ht
    rcases t with ⟨p,q,r⟩
    obtain ⟨hrng,hp,hq,hr,⟨h1,h2,h3,_⟩,h4,h5,h6,_⟩ := Finset.mem_filter.mp ht
    have hrN : r < N := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hrng).2).2
    have hu : r^2 - p^2 + r ≤ N^2 := by nlinarith [Nat.sub_le (r^2) (p^2)]
    have hi : 2 ≤ N := by omega
    have hu1 := terminal_divisor_bound (n:=p) hp (by omega) hi h1
    have hu2 := terminal_divisor_bound (n:=q) (by omega) (by omega) hi h2
    have hu3 := terminal_divisor_bound (n:=r) (by omega) (by omega) hi h3
    have hu4 := terminal_divisor_bound (n:=r^2-p^2+p) (by omega) (by omega) hi h4
    have hu5 := terminal_divisor_bound (n:=r^2-p^2+q) (by omega) (by omega) hi h5
    have hu6 := terminal_divisor_bound (n:=r^2-p^2+r) (by omega) hu hi h6
    dsimp only [k]
    omega
  obtain ⟨K,hK,hstep⟩ := h1
  obtain ⟨L₂,hD⟩ := h2
  obtain ⟨L₃,hJ⟩ := h3
  obtain ⟨L₄,hT⟩ := h4
  apply many_distinct (fun N => (S N N).filter fun t => k t = 0)
  · intro b
    obtain ⟨N,hN,hM⟩ := unbounded_mass (fun N z => (S N z).card) hb hK hstep
      (100*b + L₂ + L₃ + L₄)
    have he := hundred_bound (S N N) k (hk N) (hD N (by omega))
      (hJ N (by omega)) (hT N (by omega))
    refine ⟨N, ?_⟩
    change 100*b + L₂ + L₃ + L₄ < (S N N).card at hM
    omega
  · rintro N ⟨p,q,r⟩ ht
    obtain ⟨hs,hz⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,hp,hq,hr,⟨_,_,_,gap⟩,_,_,_,gap'⟩ := Finset.mem_filter.mp hs
    dsimp only [k] at hz
    have px := no_divisor_prime hp (by omega)
    have py := no_divisor_prime (n:=q) (by omega) (by omega)
    have pz := no_divisor_prime (n:=r) (by omega) (by omega)
    have px' := no_divisor_prime (n:=r^2-p^2+p) (by omega) (by omega)
    have py' := no_divisor_prime (n:=r^2-p^2+q) (by omega) (by omega)
    have pz' := no_divisor_prime (n:=r^2-p^2+r) (by omega) (by omega)
    have ch := isolated_chain hq hr py pz gap
    have ch' := isolated_chain (x:=r^2-p^2+p) (by omega) (by omega) py' pz' gap'
    exact ⟨⟨px,q,r,ch.1,ch.2,px',ch'⟩,ch⟩

end OMA.R_oeis_a347531_R1

