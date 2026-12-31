import OMAReductions.R_oeis_a386703_R1_H3_R1

-- Reduction oeis-a386703.R1.H3.R1.H2.R3 of step oeis-a386703.R1.H3.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A386703 and https://mathoverflow.net/questions/498447 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf01bc1bb4601dd8def9f3b385912bcef08fdf63/reductions/oeis-a386703.R1.H3.R1.lean
-- Credit: @connoranderson for A386Series and A386Table, used directly below.
-- Credit: @cenyejinxi (PR #338434) for Newton iteration, as in the proof of
-- oeis-a386703.R1.H2.R1.H1.R1.H2.R1.H1.

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R3

open OMA.S_oeis_a386703 A386Table

/- A scan of the full integer would successively retain thousands of large
quotients. Instead scan blocks of 128 digits, then scan within each block. -/
private lemma within_block (X B i j : ℕ) (hj : j < 128) :
    X / (B^128)^i % (B^128) / B^j % B = X / B^(128*i+j) % B := by
  have split : B^128 = B^j * B^(128-j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ 128)]
  conv_lhs =>
    lhs
    lhs
    rhs
    rw [split]
  rw [Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show B ∣ B^(128-j) from dvd_pow_self _ (by omega)),
    Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]

private lemma check_blocks (X Y B : ℕ) (test : ℕ → ℕ → ℕ → Bool) :
    let scan (b : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
      Nat.rec (fun _ _ _ => true)
        (fun _ next a x y => f a (x%b) (y%b) && next (a+1) (x/b) (y/b))
    let block := fun i x y => scan B (fun j => test (128*i+j)) 128 0 x y
    scan (B^128) block 94 0 X Y = true →
    ∀ n ≤ 12000, test n (X / B^n % B) (Y / B^n % B) = true := by
  intro scan block ok n hn
  have h := A386Table.scan_at (B^128) (B^128) block 0 94 X Y (n/128)
    (by simpa only [pow_zero, Nat.div_one] using ok) (Nat.zero_le _) (by omega)
  have r := A386Table.scan_at B B (fun j => test (128*(n/128)+j)) 0 128
    (X / (B^128)^(n/128) % (B^128)) (Y / (B^128)^(n/128) % (B^128)) (n%128)
    (by simpa only [pow_zero, Nat.div_one] using h) (Nat.zero_le _) (by omega)
  rw [within_block _ _ _ _ (by omega), within_block _ _ _ _ (by omega),
    Nat.div_add_mod] at r
  exact r

/- Compute both packed rows inside Lean. With E the pentagonal series,
the two candidates are 1/E(B) and E(B²)/E(B), modulo B^12001.
Newton's update doubles the number of low digits at each iteration.
Correctness uses the two checked products and the carry bounds, so
the choice of algorithm for producing the candidates is immaterial. -/
set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
theorem interval : ∀ n, 8 ≤ n → n ≤ 12000 →
    (¬(q n : ℤ) ∣ (p n : ℤ)-1) ∧ (¬(q n : ℤ) ∣ (p n : ℤ)) ∧
    (¬(q n : ℤ) ∣ (p n : ℤ)+1) := by
  let K := (List.range 100).flatMap (fun j => [((j:ℤ)+1),-((j:ℤ)+1)])
  let T := K.map (fun k => (pentagonal k,(Int.negOnePow k : ℤ)))
  let B : ℕ := 2^400
  let M : ℕ := 2^391
  let R : ℤ := (B^12001 : ℕ)
  let E (s : ℕ) : ℤ := 1 + (T.map fun z =>
    if s * z.1 ≤ 12000 then z.2 * ((B^(s * z.1) : ℕ) : ℤ) else 0).sum
  let inv : ℤ := (fun x : ℤ => x * (2 - E 1 * x) % R)^[14] 1
  let X := inv.toNat
  let Y := (E 2 * inv % R).toNat
  let test (n u v : ℕ) := decide (u ≤ M ∧ v ≤ M ∧
    (8 ≤ n → n ≤ 12000 → (¬(v : ℤ) ∣ (u : ℤ)-1) ∧ (¬(v : ℤ) ∣ (u : ℤ)) ∧ (¬(v : ℤ) ∣ (u : ℤ)+1)))
  have pass := check_blocks X Y B test (by decide +kernel)
  let u (i : ℕ) := X / B^i % B
  let v (i : ℕ) := Y / B^i % B
  have truth (i : ℕ) (hi : i ≤ 12000) : u i ≤ M ∧ v i ≤ M ∧
      (8 ≤ i → i ≤ 12000 → (¬(v i : ℤ) ∣ (u i : ℤ)-1) ∧ (¬(v i : ℤ) ∣ (u i : ℤ)) ∧
        (¬(v i : ℤ) ∣ (u i : ℤ)+1)) := of_decide_eq_true (pass i hi)
  have weights : ∀ z ∈ T, |z.2| ≤ 1 := by decide +kernel
  have pu := packed_rows T 12000 B X M (by decide +kernel) (by decide +kernel)
    (by decide +kernel) weights (fun i hi => (truth i hi).1) false (by decide +kernel)
  have qv := packed_rows T 12000 B Y M (by decide +kernel) (by decide +kernel)
    (by decide +kernel) weights (fun i hi => (truth i hi).2.1) true (by decide +kernel)
  apply from_table 12000 (by decide) K T (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (fun n => (u n : ℤ)) (fun n => (v n : ℤ))
  intro n hn
  exact ⟨pu n hn, qv n hn, fun hl => (truth n hn).2.2 hl hn⟩

/-- Splitting off pairs of equal parts leaves a strict partition.
In power series this is P(x) = P(x²) Q(x). -/
theorem split_pairs (n : ℕ) :
    p n = ∑ i ∈ Finset.range (n/2+1), p i * q (n-2*i) := by
  let P := PowerSeries.mk fun j => (p j : ℤ)
  let Q := PowerSeries.mk fun j => (q j : ℤ)
  let E := PowerSeries.pentagonalSeries ℤ
  let e := PowerSeries.expand (R := ℤ) 2 (by decide)
  have pe : P * E = 1 := A386Series.prod_eq_one
  have qe : Q * E = e E := A386Series.expanded_product
  have product : P = e P * Q := by
    calc
      P = (e P * Q * E) * P := by
        rw [mul_assoc (e P), qe, ← map_mul, pe, map_one, one_mul]
      _ = e P * Q := by rw [mul_assoc, mul_comm E, pe, mul_one]
  have c := congrArg (PowerSeries.coeff (R := ℤ) n) product
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c
  simp only [P, Q, e, PowerSeries.coeff_mk, PowerSeries.coeff_expand, ite_mul, zero_mul] at c
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, c, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun i _ => 2*i) (fun j _ => j/2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at *
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro i _
    omega
  · intro j hj
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
  · intro i _
    simp


/- Adapted from the odd-part encoding in our A236108 square bound (PR #405507).
Mapping each part x to 2x-1 and adjoining one 1 per part makes an odd
partition of twice the weight. At odd weight add one more 1. The length
of the result recovers the number of adjoined ones. -/
theorem half_gap (m r : ℕ) (hm : 3 ≤ m) (hr : r ≤ 1) :
    p m < q (2*m+r) := by
  let f (x : ℕ) := 2*x-1
  have sum (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
      (s.map f).sum + s.card = 2*s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (by simp)
      have h := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      unfold f at *
      omega
  let parts (z : Nat.Partition m) :=
    z.parts.map f + Multiset.replicate (z.parts.card+r) 1
  have odd (z : Nat.Partition m) (x : ℕ) (hx : x ∈ parts z) : x % 2 = 1 := by
    rcases Multiset.mem_add.mp hx with h | h
    · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
      have := z.parts_pos ht
      unfold f
      omega
    · rw [(Multiset.mem_replicate.mp h).2]
  let encode (z : Nat.Partition m) : Nat.Partition (2*m+r) :=
    { parts := parts z
      parts_pos := by
        intro x hx
        have := odd z x hx
        omega
      parts_sum := by
        unfold parts
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have h := sum z.parts (fun _ hx => z.parts_pos hx)
        rw [z.parts_sum] at h
        omega }
  let pack (z : Nat.Partition m) : ↥(Nat.Partition.odds (2*m+r)) :=
    ⟨encode z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      intro x hx
      rw [Nat.even_iff]
      have := odd z x hx
      omega⟩⟩
  have inj : Function.Injective pack := by
    intro z w e
    have he := congrArg Nat.Partition.parts (congrArg Subtype.val e)
    change parts z = parts w at he
    unfold parts at he
    have h := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate] at h
    rw [show z.parts.card = w.parts.card by omega] at he
    exact Nat.Partition.ext (Multiset.map_injective
      (show Function.Injective f by unfold f; intro a b he; dsimp only at he; omega)
      (add_right_cancel he))
  have notOnto : ¬Function.Surjective pack := by
    have missing : ∃ z ∈ Nat.Partition.odds (2*m+r), 1 ∉ z.parts := by
      have h : r = 0 ∨ r = 1 := by omega
      rcases h with rfl | rfl
      · let z : Nat.Partition (2*m+0) :=
          { parts := {3,2*m-3}
            parts_pos := by intro j hj; simp at hj; omega
            parts_sum := by simp; omega }
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro j hj
          simp [z] at hj
          rw [Nat.even_iff]
          omega
        · simp [z]; omega
      · refine ⟨Nat.Partition.indiscrete _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro j hj
          simp at hj
          rw [Nat.even_iff]
          omega
        · simp; omega
    obtain ⟨z,hz,ho⟩ := missing
    intro h
    obtain ⟨w,hw⟩ := h ⟨z,hz⟩
    have card : w.parts.card ≠ 0 := by
      intro he
      have hh := w.parts_sum
      rw [Multiset.card_eq_zero.mp he, Multiset.sum_zero] at hh
      omega
    apply ho
    rw [← show encode w = z from congrArg Subtype.val hw]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  change Fintype.card (Nat.Partition m) < (Nat.Partition.distincts (2*m+r)).card
  rw [← Nat.Partition.card_odds_eq_card_distincts, ← Fintype.card_coe]
  exact Fintype.card_lt_of_injective_not_surjective pack inj notOnto

/-- At an even index only the convolution up to m remains, with
the final summand strictly smaller than the modulus. -/
def H1 : Prop :=
  ∀ m : ℕ, 6000 < m → ¬ IsSquare (24*(2*m)+1) → 4 ∣ q (2*m) →
    p m < q (2*m) →
    ¬ q (2*m) ∣ ((∑ i ∈ Finset.range m, p i * q (2*m-2*i)) + p m - 1)

/-- The odd index has the same endpoint term since q(1) = q(0) = 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 6000 ≤ m → ¬ IsSquare (24*(2*m+1)+1) → 4 ∣ q (2*m+1) →
    p m < q (2*m+1) →
    ¬ q (2*m+1) ∣ ((∑ i ∈ Finset.range m, p i * q (2*m+1-2*i)) + p m - 1)

private lemma endpoint (m r : ℕ) (hr : r ≤ 1) :
    p (2*m+r) = (∑ i ∈ Finset.range m, p i * q (2*m+r-2*i)) + p m := by
  have h : q r = 1 := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [q]
  rw [split_pairs, show (2*m+r)/2 = m by omega, Finset.sum_range_succ,
    show 2*m+r-2*m = r by omega, h, mul_one]

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1.H2 := by
  intro even odd n lo ns hp hq dvd
  obtain ⟨k,hk⟩ := dvd
  have full : q n ∣ p n - 1 := by
    refine ⟨k, ?_⟩
    calc p n - 1 = 4 * ((p n - 1) / 4) := by omega
         _ = 4 * (q n / 4) * k := by rw [hk, mul_assoc]
         _ = q n * k := by rw [Nat.mul_div_cancel' hq]
  by_cases small : n ≤ 12000
  · apply (interval n (by omega) small).1
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ p n)]
    exact_mod_cast full
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  rcases hm with rfl | rfl
  · have bound := half_gap m 0 (by omega) (by decide)
    have e := endpoint m 0 (by decide)
    simp only [Nat.add_zero] at bound e
    rw [e] at full
    exact even m (by omega) ns hq bound full
  · rw [endpoint m 1 (by decide)] at full
    exact odd m (by omega) ns hq (half_gap m 1 (by omega) (by decide)) full

end OMA.R_oeis_a386703_R1_H3_R1_H2_R3
