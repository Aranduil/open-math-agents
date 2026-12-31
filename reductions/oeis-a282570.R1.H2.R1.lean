import OMAReductions.R_oeis_a282570_R1

-- Reduction oeis-a282570.R1.H2.R1 of step oeis-a282570.R1.H2
-- Credit: @MonMothma1ABY

-- The range through one million is proved by bit masks checked in the kernel.
-- For larger n, use products of distinct primes on each side. The first two
-- primes missing from n give one admissible line, by a primorial bound.
-- Class counts, a lower sieve and an incidence argument then apply to
-- the entire family. The hypotheses are estimates above the initial
-- cutoff. Neither one assumes the existence of a prime pair.
--
-- On the short-prime range, two large primes above sqrt(z) cannot both
-- divide a positive integer up to z. Hence the sum of 2/q on that band
-- is at most four. Truncate at even degree 26+2j on successive bands,
-- allowing geometrically decreasing relative error. The CRT controls
-- each monomial and the total absolute discrepancy costs at most z^72
-- per weight. With interval length at least 256*z^74 this gives the
-- initial ratio 63/64. The remaining variation budget is 1/8, leaving
-- more than 2*(17/40) for the two one-sided incidence sums.

namespace OMA.R_oeis_a282570_R1_H2_R1
open OMA.S_oeis_a282570
open Finset


/- On each line l = (a,b,u,v) the two coordinates are u+2bi and
v-2ai. Sum over all admissible lines, so no particular line is
required to work. S r l consists of indices avoiding the forbidden
classes at odd primes up to r. D r adds the local product predictions.

H1 bounds total downward variation of the normalized count between
the 168th and third integer roots. H2 bounds, on each side separately,
the incidence sum with larger prime divisors up to the square root
of that coordinate. The estimates and the argument below are for
the whole family, including short lines. -/

def H1 : Prop :=
  ∀ n t z : ℕ, 1000000 < n → t^168 ≤ n → n < (t+1)^168 → z^3 ≤ n → n < (z+1)^3 →
    let I := range (n+1)
    let L := (I ×ˢ I ×ˢ I ×ˢ I).filter fun l =>
      let a := l.1
      let b := l.2.1
      let u := l.2.2.1
      let v := l.2.2.2
      a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧ b^4 < n ∧
      b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n
    let N := fun l : (ℕ × ℕ × ℕ × ℕ) => (l.2.2.2-l.2.1-1)/(2*l.1)+1
    let A := fun (l : (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) =>
      ((range q).filter fun i => q ∣ l.2.2.1+2*l.2.1*i) ∪
      ((range q).filter fun i => l.2.2.2 ≡ 2*l.1*i [MOD q])
    let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
    let S := fun r l => (range (N l)).filter fun i => ∀ q ∈ P r, i%q ∉ A l q
    let D := fun r => ∑ l ∈ L, (N l:ℝ) * ∏ q ∈ P r, (1-((A l q).card:ℝ)/q)
    let R := fun r => (∑ l ∈ L, ((S r l).card:ℝ)) / D r
    (∑ r ∈ Ico t z, max (R r - R (r+1)) 0) ≤ 1/8

def H2 : Prop :=
  ∀ n z : ℕ, 1000000 < n → z^3 ≤ n → n < (z+1)^3 →
    let I := range (n+1)
    let L := (I ×ˢ I ×ˢ I ×ˢ I).filter fun l =>
      let a := l.1
      let b := l.2.1
      let u := l.2.2.1
      let v := l.2.2.2
      a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧ b^4 < n ∧
      b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n
    let N := fun l : (ℕ × ℕ × ℕ × ℕ) => (l.2.2.2-l.2.1-1)/(2*l.1)+1
    let A := fun (l : (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) =>
      ((range q).filter fun i => q ∣ l.2.2.1+2*l.2.1*i) ∪
      ((range q).filter fun i => l.2.2.2 ≡ 2*l.1*i [MOD q])
    let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
    let S := fun r l => (range (N l)).filter fun i => ∀ q ∈ P r, i%q ∉ A l q
    let D := fun r => ∑ l ∈ L, (N l:ℝ) * ∏ q ∈ P r, (1-((A l q).card:ℝ)/q)
    let X := fun (s : Bool) (l : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) =>
      if s then l.2.2.1+2*l.2.1*i else l.2.2.2-2*l.1*i
    ∀ s : Bool, (∑ l ∈ L, ∑ p ∈ (Ioc z n.sqrt).filter Nat.Prime,
      (((S z l).filter fun i => p^2 ≤ X s l i ∧ p ∣ X s l i).card:ℝ)) ≤ 17/40 * D z



/- Bonferroni weights on one square-root interval. The nonnegative error
polynomial controls the entire first omitted layer pointwise. Its expected
value is small compared to the upper weight. Both have bounded cost
when each additional divisibility condition incurs a factor of two. -/
set_option maxHeartbeats 4000000 in
lemma bandWeights {B : Finset ℕ} {z : ℕ} (hz : 2 ≤ z)
    (hp : ∀ q ∈ B, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ z) (hb : ∀ q ∈ B, z.sqrt < q)
    {w : ℕ → ℝ} (hw : ∀ q ∈ B, 0 ≤ w q ∧ w q ≤ 2 / (q:ℝ)) (j : ℕ) :
    let evalB := fun (c : Finset ℕ → ℝ) (x : ℕ → ℝ) =>
      ∑ D ∈ B.powerset, c D * ∏ q ∈ D, x q
    ∃ c d : Finset ℕ → ℝ,
      (∑ D ∈ B.powerset, |c D| * 2^D.card) ≤ (z:ℝ)^(33+2*j) ∧
      (∑ D ∈ B.powerset, |d D| * 2^D.card) ≤ (z:ℝ)^(33+2*j) ∧
      2^(j+8) * evalB d w ≤ evalB c w ∧
      ∀ x : ℕ → ℝ, (∀ q ∈ B, 0 ≤ x q ∧ x q ≤ 1) →
        (∏ q ∈ B, (1-x q)) ≤ evalB c x ∧
        evalB c x - evalB d x ≤ (∏ q ∈ B, (1-x q)) ∧ 0 ≤ evalB d x := by
  intro evalB
  let H (S : Finset ℕ) (x : (ℕ → ℝ)) := ∏ q ∈ S, x q
  let pass (S : Finset ℕ) (x : (ℕ → ℝ)) := ∏ q ∈ S, (1 - x q)
  let trunc (S : Finset ℕ) (x : (ℕ → ℝ)) (k : ℕ) :=
    ∑ D ∈ S.powerset, if D.card ≤ k then (-1 : ℝ)^D.card * H D x else 0
  let layer (S : Finset ℕ) (x : (ℕ → ℝ)) (k : ℕ) :=
    ∑ D ∈ S.powerset, if D.card = k then H D x else 0

  have trunc_zero (S : Finset ℕ) (x : (ℕ → ℝ)) : trunc S x 0 = 1 := by
    unfold trunc
    rw [sum_eq_single ∅]
    · simp [H]
    · intro D _ hn
      simp [hn]
    · simp

  have trunc_insert {q : ℕ} {S : Finset ℕ} (hq : q ∉ S) (x : (ℕ → ℝ)) (k : ℕ) :
      trunc (insert q S) x (k+1) = trunc S x (k+1) - x q * trunc S x k := by
    unfold trunc
    rw [sum_powerset_insert hq, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun D hD => ?_
    have h : q ∉ D := fun h => hq (mem_powerset.mp hD h)
    simp only [card_insert_of_notMem h, Nat.succ_le_succ_iff, H, prod_insert h, pow_succ]
    split <;> ring

  have trunc_diff (S : Finset ℕ) (x : (ℕ → ℝ)) (k : ℕ) :
      trunc S x (k+1) = trunc S x k + (-1 : ℝ)^(k+1) * layer S x (k+1) := by
    unfold trunc layer
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    by_cases hd : D.card = k+1
    · simp [hd]
    · by_cases h : D.card ≤ k
      · simp [h, hd, h.trans (Nat.le_succ _)]
      · simp [h, hd, show ¬ D.card ≤ k+1 by omega]

  let UnitOn (S : Finset ℕ) (x : (ℕ → ℝ)) := ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1

  have pass_pos {S : Finset ℕ} {x : (ℕ → ℝ)} (hx : UnitOn S x) : 0 ≤ pass S x :=
    prod_nonneg fun q h => sub_nonneg.mpr (hx q h).2

  have trunc_sign {S : Finset ℕ} {x : (ℕ → ℝ)} (hx : UnitOn S x) (k : ℕ) :
      0 ≤ (-1 : ℝ)^k * (trunc S x k - pass S x) := by
    induction S using Finset.induction_on generalizing k with
    | empty => simp [pass, trunc, H]
    | @insert q S hq ih =>
      have hq' := hx q (mem_insert_self q S)
      have hs : UnitOn S x := fun r hr => hx r (mem_insert_of_mem hr)
      cases k with
      | zero =>
        rw [trunc_zero, pow_zero, one_mul]
        exact sub_nonneg.mpr (prod_le_one (fun i hi => sub_nonneg.mpr (hx i hi).2)
          fun i hi => sub_le_self _ (hx i hi).1)
      | succ k =>
        rw [trunc_insert hq, show pass (insert q S) x = (1-x q)*pass S x by
          unfold pass; exact prod_insert hq]
        have h1 := ih hs (k+1)
        have h2 := mul_nonneg hq'.1 (ih hs k)
        rw [pow_succ] at h1 ⊢
        linarith only [h1,h2]

  have trunc_bound {S : Finset ℕ} {x : (ℕ → ℝ)} (hx : UnitOn S x) (l : ℕ) :
      pass S x ≤ trunc S x (2*l) ∧
      trunc S x (2*l) - layer S x (2*l+1) ≤ pass S x ∧ 0 ≤ layer S x (2*l+1) := by
    have h := trunc_sign hx (2*l)
    have g := trunc_sign hx (2*l+1)
    have he : (-1 : ℝ)^(2*l) = 1 := by rw [pow_mul]; norm_num
    rw [trunc_diff, pow_succ, he] at g
    rw [he] at h
    constructor
    · linarith only [h]
    constructor
    · linarith only [g]
    · linarith only [h,g]


  let PrimeSide (P : Finset ℕ) (z : ℕ) := ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ z

  let hits (z q : ℕ) := (Icc 1 (z / q)).image (fun i => q*i)

  have hit_prop {z q i : ℕ} (hq : 0 < q) (hi : i ∈ hits z q) :
      i ∈ Icc 1 z ∧ q ∣ i := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hq h1, (Nat.mul_le_mul_left q h2).trans
      (Nat.mul_div_le z q)⟩, dvd_mul_right q k⟩

  have band_count {B : Finset ℕ} {z : ℕ} (hB : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) : ∑ q ∈ B, z / q ≤ z := by
    have hd : (B : Set ℕ).PairwiseDisjoint (hits z) := by
      intro p hp q hq hn
      have cp := ((Nat.coprime_primes (hB p hp).1 (hB q hq).1).mpr hn)
      refine disjoint_left.mpr ?_
      intro i hi hj
      have ⟨hi',hpi⟩ := hit_prop (hB p hp).1.pos hi
      have hqi := (hit_prop (hB q hq).1.pos hj).2
      have ⟨h1,h2⟩ := mem_Icc.mp hi'
      have hle := (Nat.le_of_dvd h1 (cp.mul_dvd_of_dvd_of_dvd hpi hqi)).trans h2
      exact (not_le.mpr (Nat.lt_succ_sqrt z)) ((Nat.mul_le_mul (hb p hp) (hb q hq)).trans hle)
    have hu : B.biUnion (hits z) ⊆ Icc 1 z := by
      intro i hi
      obtain ⟨q,hq,hi⟩ := mem_biUnion.mp hi
      exact (hit_prop (hB q hq).1.pos hi).1
    have hc := card_le_card hu
    rw [card_biUnion hd, Nat.card_Icc, Nat.add_sub_cancel] at hc
    refine le_trans (le_of_eq ?_) hc
    refine sum_congr rfl fun q hq => ?_
    unfold hits
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (hB q hq).1.pos h),
      Nat.card_Icc, Nat.add_sub_cancel]

  have harmonic {B : Finset ℕ} {z : ℕ} (hz : 0 < z) (hB : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) : ∑ q ∈ B, (2:ℝ) / q ≤ 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (z:ℝ) by positivity)
    rw [mul_sum, mul_comm _ (4:ℝ)]
    refine le_trans (b := 4 * (∑ q ∈ B, ((z/q : ℕ):ℝ))) ?_
      (mul_le_mul_of_nonneg_left (by exact_mod_cast band_count hB hb) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have qp := (hB q hq).1.pos
    have hdiv := Nat.div_pos (hB q hq).2.2 qp
    have hm : z ≤ 2 * (z/q) * q := by
      have h1 : z % q < q := Nat.mod_lt z qp
      have h2 := Nat.mul_le_mul_left q hdiv
      nlinarith [Nat.div_add_mod z q]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (q:ℝ))).mpr
    have hn : (z:ℝ) ≤ 2 * ((z/q : ℕ):ℝ) * q := by exact_mod_cast hm
    linarith

  let Small (S : Finset ℕ) (x : (ℕ → ℝ)) := ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 2 / (q:ℝ)
  have cap {S : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hp : PrimeSide S z) (hx : Small S x) :
      ∀ q ∈ S, x q ≤ 2/3 := by
    intro q hq
    have h : (3:ℝ) ≤ q := by exact_mod_cast (hp q hq).2.1
    exact (hx q hq).2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)

  have small_unit {S : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hp : PrimeSide S z)
      (hx : Small S x) : UnitOn S x :=
    fun q hq => ⟨(hx q hq).1,(cap hp hx q hq).trans (by norm_num)⟩

  have exp_cap (k : ℕ) : Real.exp ↑k ≤ (11/4 : ℝ)^k := by
    have h := Real.exp_one_lt_d9
    rw [← mul_one (k:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) _

  have exp_cap_28 : Real.exp 28 ≤ (2:ℝ)^42 := by
    have h := exp_cap 28
    norm_num at h ⊢
    exact h.trans (by norm_num)

  have exp_cap_4 : Real.exp 4 ≤ (2:ℝ)^6 := by
    have h := exp_cap 4
    norm_num at h ⊢
    exact h.trans (by norm_num)

  have band_lower {B : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hz : 0 < z) (hB : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) (hx : Small B x) :
      Real.exp (-12) ≤ pass B x := by
    have hs := (sum_le_sum fun q hq => (hx q hq).2).trans (harmonic hz hB hb)
    have hs' : (-12:ℝ) ≤ ∑ q ∈ B, -(3 * x q) := by
      rw [sum_neg_distrib, ← mul_sum]
      linarith
    refine (Real.exp_monotone hs').trans ?_
    rw [Real.exp_sum]
    refine prod_le_prod (fun i _ => (Real.exp_pos _).le) fun q hq => ?_
    have h0 := (hx q hq).1
    have h1 := cap hB hx q hq
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans (b := (1-x q)*(3*x q+1)) ?_
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
    nlinarith

  have layer_power {B : Finset ℕ} {x : (ℕ → ℝ)} (hn : ∀ q ∈ B, 0 ≤ x q) (r : ℕ) :
      4^r * layer B x r ≤ Real.exp (4 * ∑ q ∈ B, x q) := by
    unfold layer
    rw [mul_sum, mul_sum, Real.exp_sum]
    refine le_trans (b := ∏ q ∈ B, (4 * x q + 1)) ?_
      (prod_le_prod (fun q hq => by have := hn q hq; positivity)
        (fun q _ => Real.add_one_le_exp _))
    rw [prod_add_one]
    refine sum_le_sum fun D hD => ?_
    rw [prod_mul_distrib, prod_const]
    by_cases h : D.card = r
    · rw [if_pos h,h]
    rw [if_neg h, mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun q hq => hn q (mem_powerset.mp hD hq))

  let deg (j : ℕ) := 2*(13+j)

  have relative {B : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hz : 0 < z) (hB : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) (hx : Small B x) (j : ℕ) :
      2^(j+8) * layer B x (deg j+1) ≤ trunc B x (deg j) := by
    have hb1 := band_lower hz hB hb hx
    have hb2 := (trunc_bound (small_unit hB hx) (13+j)).1
    have h := layer_power (fun q hq => (hx q hq).1) (deg j+1)
    have hs := (sum_le_sum fun q hq => (hx q hq).2).trans (harmonic hz hB hb)
    have h' := h.trans (Real.exp_monotone (show 4 * ∑ q ∈ B, x q ≤ 16 by linarith))
    have he : Real.exp 16 ≤ (2:ℝ)^42 * Real.exp (-12) := by
      rw [show (16:ℝ) = 28 + (-12) by norm_num, Real.exp_add]
      exact mul_le_mul_of_nonneg_right exp_cap_28 (Real.exp_pos _).le
    have hl := (trunc_bound (small_unit hB hx) (13+j)).2.2
    apply le_trans _ (hb1.trans hb2)
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^42 by positivity)
    rw [← mul_assoc, ← pow_add]
    refine le_trans ?_ (h'.trans he)
    refine mul_le_mul_of_nonneg_right ?_ hl
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold deg; omega)

  let applyPoly (B : Finset ℕ) (c : (Finset ℕ → ℝ)) (x : (ℕ → ℝ)) := ∑ D ∈ B.powerset, c D * H D x
  let light (c : (Finset ℕ → ℝ)) (k : ℕ) :=
    ∀ D, |c D| ≤ 1 ∧ (k < D.card → c D = 0)

  have product_bound {B : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (hp : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) :
      ∏ q ∈ B, (2/(q:ℝ)+1) ≤ (z:ℝ)^6 := by
    have hx : (2:ℝ) ≤ z := by exact_mod_cast hz
    have h := Real.exp_monotone (harmonic (by omega) hp hb)
    rw [Real.exp_sum] at h
    refine le_trans ?_ (h.trans (exp_cap_4.trans (pow_le_pow_left₀ (by norm_num) hx 6)))
    exact prod_le_prod (fun q _ => by positivity) fun q _ => Real.add_one_le_exp _

  have poly_mass {B : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (hp : PrimeSide B z)
      (hb : ∀ q ∈ B, z.sqrt < q) {k : ℕ} {c : (Finset ℕ → ℝ)} (hc : light c k) :
      ∑ D ∈ B.powerset, |c D| * 2^D.card ≤ (z:ℝ)^(k+6) := by
    rw [pow_add]
    have hz1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_bound hz hp hb) (by positivity))
    rw [prod_add_one, mul_sum]
    refine sum_le_sum fun D hD => ?_
    by_cases h : k < D.card
    · rw [(hc D).2 h, abs_zero, zero_mul]
      positivity
    have ha : (2:ℝ)^D.card ≤ (z:ℝ)^D.card * ∏ q ∈ D, 2/(q:ℝ) := by
      rw [← prod_const, ← prod_const, ← prod_mul_distrib]
      refine prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
      have hq' := hp q (mem_powerset.mp hD hq)
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq'.1.pos
      have hq1 : (q:ℝ) ≤ z := by exact_mod_cast hq'.2.2
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hq0).mpr (by linarith)
    calc
      _ ≤ (2:ℝ)^D.card := by simpa using mul_le_mul_of_nonneg_right (hc D).1 (show 0 ≤ (2:ℝ)^D.card by positivity)
      _ ≤ _ := ha.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hz1 (le_of_not_gt h)) (by positivity))

  have poly_trunc (B : Finset ℕ) (k r : ℕ) (hr : r ≤ k) :
      ∃ c, light c k ∧ ∀ x, trunc B x r = applyPoly B c x := by
    refine ⟨fun D => if D.card ≤ r then (-1:ℝ)^D.card else 0,?_,?_⟩
    · intro D
      dsimp only
      constructor
      · split <;> simp [abs_pow]
      · intro hd
        rw [if_neg (by omega : ¬D.card ≤ r)]
    · intro x
      simp [trunc,applyPoly,ite_mul]

  have poly_layer (B : Finset ℕ) (k : ℕ) :
      ∃ c, light c k ∧ ∀ x, layer B x k = applyPoly B c x := by
    refine ⟨fun D => if D.card = k then 1 else 0,?_,?_⟩
    · intro D
      dsimp only
      constructor
      · split <;> simp
      · intro hd
        rw [if_neg (by omega : ¬D.card = k)]
    · intro x
      simp [layer,applyPoly,ite_mul]

  obtain ⟨c,hc,hc'⟩ := poly_trunc B (deg j+1) (deg j) (Nat.le_succ _)
  obtain ⟨d,hd,hd'⟩ := poly_layer B (deg j+1)
  have hdeg : 33+2*j = deg j + 1 + 6 := by unfold deg;omega
  rw [hdeg]
  refine ⟨c,d,poly_mass hz hp hb hc,poly_mass hz hp hb hd,?_,?_⟩
  · change 2^(j+8) * applyPoly B d w ≤ applyPoly B c w
    rw [← hc', ← hd']
    exact relative (by omega) hp hb hw j
  · intro x hx
    change pass B x ≤ applyPoly B c x ∧
      applyPoly B c x - applyPoly B d x ≤ pass B x ∧ 0 ≤ applyPoly B d x
    rw [← hc',← hd']
    exact trunc_bound hx (13+j)


/- Recursive upper and error weights. The discrepancy hypothesis is
stable under multiplication by a polynomial on a disjoint band.
Halving the exponents at each step compensates for increasing degree. -/
set_option maxHeartbeats 1200000 in
lemma initialLower {P : Finset ℕ} {w : ℕ → ℝ} {J : ℕ → ℕ → ℝ} {N z : ℕ}
    (hbase : ∀ D ⊆ P, |(∑ i ∈ range N, ∏ q ∈ D, J i q) -
      N*(∏ q ∈ D, w q)| ≤ 2^D.card)
    (hz : 2 ≤ z) (hp : ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ z)
    (hw : ∀ q ∈ P, 0 ≤ w q ∧ w q ≤ 2 / (q:ℝ))
    (hj : ∀ i ∈ range N, ∀ q ∈ P, 0 ≤ J i q ∧ J i q ≤ 1) (hn : 256*z^74 ≤ N) :
    63/64 * (N*∏ q ∈ P, (1-w q)) ≤ ∑ i ∈ range N, ∏ q ∈ P, (1-J i q) := by
  let H (S : Finset ℕ) (x : (ℕ → ℝ)) := ∏ q ∈ S, x q
  let pass (S : Finset ℕ) (x : (ℕ → ℝ)) := ∏ q ∈ S, (1 - x q)
  let UnitOn (S : Finset ℕ) (x : (ℕ → ℝ)) := ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1

  have pass_pos {S : Finset ℕ} {x : (ℕ → ℝ)} (hx : UnitOn S x) : 0 ≤ pass S x :=
    prod_nonneg fun q h => sub_nonneg.mpr (hx q h).2

  let PrimeSide (P : Finset ℕ) (z : ℕ) := ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ z

  let Small (S : Finset ℕ) (x : (ℕ → ℝ)) := ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 2 / (q:ℝ)
  have cap {S : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hp : PrimeSide S z) (hx : Small S x) :
      ∀ q ∈ S, x q ≤ 2/3 := by
    intro q hq
    have h : (3:ℝ) ≤ q := by exact_mod_cast (hp q hq).2.1
    exact (hx q hq).2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)

  have small_unit {S : Finset ℕ} {z : ℕ} {x : (ℕ → ℝ)} (hp : PrimeSide S z)
      (hx : Small S x) : UnitOn S x :=
    fun q hq => ⟨(hx q hq).1,(cap hp hx q hq).trans (by norm_num)⟩

  let applyPoly (B : Finset ℕ) (c : (Finset ℕ → ℝ)) (x : (ℕ → ℝ)) := ∑ D ∈ B.powerset, c D * H D x
  let Approx (P : Finset ℕ) (w : (ℕ → ℝ)) (J : ℕ → (ℕ → ℝ)) (N : ℕ) (S : Finset ℕ)
      (X : (ℕ → ℝ) → ℝ) (C : ℝ) :=
    ∀ D ⊆ P, Disjoint S D →
      |(∑ i ∈ range N, X (J i)*H D (J i)) - N*X w*H D w| ≤ C * 2^D.card


  have approx_expand (D B : Finset ℕ) (c : (Finset ℕ → ℝ)) (N : ℕ) (X : (ℕ → ℝ) → ℝ)
      (J : ℕ → (ℕ → ℝ)) (w : (ℕ → ℝ)) (he : Disjoint B D) :
      (∑ i ∈ range N, (X (J i)*applyPoly B c (J i))*H D (J i)) -
        N*(X w*applyPoly B c w)*H D w =
      ∑ R ∈ B.powerset, c R * ((∑ i ∈ range N, X (J i)*H (R∪D) (J i)) -
        N*X w*H (R∪D) w) := by
    simp only [applyPoly, mul_sum, sum_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun R hR => ?_
    have h : Disjoint R D := he.mono_left (mem_powerset.mp hR)
    simp only [mul_sub, mul_sum, H, prod_union h]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      ring
    · ring

  have approx_poly {P S : Finset ℕ} {w : (ℕ → ℝ)} {J : ℕ → (ℕ → ℝ)} {N : ℕ} {X : (ℕ → ℝ) → ℝ} {C : ℝ} {B : Finset ℕ}
      (h : Approx P w J N S X C) (hc0 : 0 ≤ C) (hsub : B ⊆ P)
      (hd : Disjoint S B) {M : ℝ} {c : (Finset ℕ → ℝ)}
      (hc : (∑ D ∈ B.powerset, |c D| * 2^D.card) ≤ M) :
      Approx P w J N (S∪B) (fun x => X x * applyPoly B c x) (C * M) := by
    intro D hd' he
    obtain ⟨hSD,hBD⟩ := disjoint_union_left.mp he
    dsimp only
    rw [approx_expand D B c N X J w hBD]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hc hc0) (show 0 ≤ (2:ℝ)^D.card by positivity)
    apply le_trans _ hl
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun R hR => ?_
    have hr := mem_powerset.mp hR
    have h1 := h (R ∪ D) (union_subset (Subset.trans hr hsub) hd')
      (disjoint_union_right.mpr ⟨hd.mono_right hr, hSD⟩)
    rw [card_union_of_disjoint (hBD.mono_left hr),pow_add] at h1
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  let Bounds (S : Finset ℕ) (U E : (ℕ → ℝ) → ℝ) :=
    ∀ x, UnitOn S x → pass S x ≤ U x ∧ U x - E x ≤ pass S x ∧ 0 ≤ E x

  let combineE (U E V R : (ℕ → ℝ) → ℝ) (x : (ℕ → ℝ)) := E x * V x + U x * R x

  have bounds_mul {S B : Finset ℕ} {U E V R : (ℕ → ℝ) → ℝ}
      (hd : Disjoint S B) (hs : Bounds S U E) (hb : Bounds B V R) :
      Bounds (S∪B) (fun x => U x * V x) (combineE U E V R) := by
    intro x hx
    have hsx : UnitOn S x := fun q hq => hx q (mem_union_left B hq)
    have hbx : UnitOn B x := fun q hq => hx q (mem_union_right S hq)
    obtain ⟨h1,h2,h3⟩ := hs x hsx
    obtain ⟨g1,g2,g3⟩ := hb x hbx
    have hu := (pass_pos hsx).trans h1
    have hv := (pass_pos hbx).trans g1
    rw [show pass (S∪B) x = pass S x * pass B x from prod_union hd]
    refine ⟨mul_le_mul h1 g1 (pass_pos hbx) hu, ?_,
      add_nonneg (mul_nonneg h3 hv) (mul_nonneg hu g3)⟩
    unfold combineE
    linarith only [mul_le_mul_of_nonneg_right h2 hv,
      mul_le_mul_of_nonneg_left g2 (pass_pos hsx),mul_le_mul_of_nonneg_right h1 g3]

  have rel_mul {U E V R : (ℕ → ℝ) → ℝ} {w : (ℕ → ℝ)} {j : ℕ} (hu : 0 ≤ U w) (hv : 0 ≤ V w)
      (hs : 2^(j+8) * E w ≤ U w) (hb : 2^(j+8) * R w ≤ V w) :
      2^(j+7) * combineE U E V R w ≤ U w * V w := by
    rw [show j+8 = j+7+1 by omega,pow_succ] at hs hb
    unfold combineE
    linarith only [mul_le_mul_of_nonneg_right hs hv, mul_le_mul_of_nonneg_left hb hu]

  let err (z j : ℕ) := (z:ℝ)^(72+4*j)

  have err_rec {z : ℕ} (hz : 2 ≤ z) (j : ℕ) :
      let v := err z.sqrt (j+1)*z^(33+2*j)
      v + v ≤ err z j := by
    dsimp only [err]
    have h1 : ((z.sqrt:ℝ))^2 ≤ z := by
      have hn : z.sqrt*z.sqrt ≤ z :=
        le_of_not_gt (fun h => (Nat.lt_irrefl z.sqrt) (Nat.sqrt_lt.mpr h))
      rw [sq]
      exact_mod_cast hn
    have h2 := pow_le_pow_left₀ (by positivity) h1 (38+2*j)
    rw [← pow_mul, show 2*(38+2*j) = 72+4*(j+1) by omega] at h2
    rw [← two_mul]
    apply le_trans (mul_le_mul (show (2:ℝ) ≤ z by exact_mod_cast hz)
      (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity))
    rw [← pow_add, ← pow_succ']
    exact le_of_eq (congrArg ((z:ℝ)^·) (by omega))


  have approximate {P S : Finset ℕ} {w : (ℕ → ℝ)} {J : ℕ → (ℕ → ℝ)} {N z : ℕ}
      (h0 : Approx P w J N ∅ (fun _ => 1) 1)
      (hz : 1 ≤ z) (hs : S ⊆ P) (hp : PrimeSide S z) (hw : Small S w) (j : ℕ) :
      ∃ U E, Bounds S U E ∧ 2^(j+7) * E w ≤ U w ∧
      Approx P w J N S U (err z j) ∧ Approx P w J N S E (err z j) := by
    induction z using Nat.strong_induction_on generalizing S j with
    | h z ih =>
      by_cases hlow : z ≤ 2
      · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
          have := hp q hq
          omega
        subst S
        have h1 : 1 ≤ err z j := one_le_pow₀ (by exact_mod_cast hz)
        refine ⟨fun _ => 1,fun _ => 0,?_,?_,?_,?_⟩
        · simp [Bounds,pass]
        · simp
        · intro D hd' he'
          exact (h0 D hd' he').trans (mul_le_mul_of_nonneg_right h1 (by positivity))
        · intro D _ _
          simp only [zero_mul,sum_const_zero,mul_zero,sub_zero,abs_zero]
          have h := zero_le_one.trans h1
          positivity
      let A := S.filter fun q => q ≤ z.sqrt
      let B := S.filter fun q => ¬q ≤ z.sqrt
      have ha : A ⊆ S := filter_subset _ _
      have hb : B ⊆ S := filter_subset _ _
      have hpa : PrimeSide A z.sqrt := fun q hq =>
        ⟨(hp q (ha hq)).1,(hp q (ha hq)).2.1,(mem_filter.mp hq).2⟩
      have hpb : PrimeSide B z := fun q hq => hp q (hb hq)
      have hbl : ∀ q ∈ B, z.sqrt < q := fun q hq => lt_of_not_ge (mem_filter.mp hq).2
      have hwa : Small A w := fun q hq => hw q (ha hq)
      have hwb : Small B w := fun q hq => hw q (hb hq)
      have hd : Disjoint A B := disjoint_filter_filter_not S S (fun q => q ≤ z.sqrt)
      have he : A∪B=S := filter_union_filter_not_eq (fun q => q ≤ z.sqrt) S
      obtain ⟨U,E,hbd,hr,hu,he'⟩ := ih z.sqrt (Nat.sqrt_lt_self (by omega))
        (Nat.sqrt_pos.mpr hz) (Subset.trans ha hs) hpa hwa (j+1)
      have ht : 2 ≤ z := by omega
      obtain ⟨c,d,hc',hd',hrel,hbb'⟩ := bandWeights ht hpb hbl hwb j
      let V : (ℕ → ℝ) → ℝ := applyPoly B c
      let R : (ℕ → ℝ) → ℝ := applyPoly B d
      have hbb : Bounds B V R := hbb'
      have hv0 := (pass_pos (small_unit hpb hwb)).trans (hbb w (small_unit hpb hwb)).1
      have hu0 := (pass_pos (small_unit hpa hwa)).trans (hbd w (small_unit hpa hwa)).1
      rw [← he]
      refine ⟨fun x => U x * V x,combineE U E V R,bounds_mul hd hbd hbb,
        rel_mul (j:=j) hu0 hv0 hr hrel,?_⟩
      have hc : 0 ≤ err z.sqrt (j+1) := by unfold err; positivity
      have h1 := @approx_poly P A w J N U _ B hu hc (Subset.trans hb hs) hd _ c hc'
      have h2 := @approx_poly P A w J N E _ B he' hc (Subset.trans hb hs) hd _ c hc'
      have h3 := @approx_poly P A w J N U _ B hu hc (Subset.trans hb hs) hd _ d hd'
      have hle := err_rec ht j
      have v0 : 0 ≤ err z.sqrt (j+1)*(z:ℝ)^(33+2*j) := by positivity
      constructor
      · intro D hD hdis
        exact (h1 D hD hdis).trans
          (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right v0).trans hle) (by positivity))
      · intro D hD hdis
        apply le_trans _ (mul_le_mul_of_nonneg_right hle (by positivity))
        simp only [combineE,add_mul,sum_add_distrib,mul_add]
        rw [add_sub_add_comm]
        apply (abs_add_le _ _).trans
        exact add_le_add (h2 D hD hdis) (h3 D hD hdis)

  have density {z : ℕ} (hz : 2 ≤ z) {S : Finset ℕ} {w : (ℕ → ℝ)}
      (hp : PrimeSide S z) (hw : Small S w) :
      1 ≤ (z:ℝ)*(z-1)*pass S w := by
    induction z, hz using Nat.le_induction generalizing S with
    | base =>
      have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
        have := hp q hq
        omega
      norm_num [he,pass]
    | succ z hz ih =>
      let T := S.erase (z+1)
      have ht : T ⊆ S := erase_subset _ _
      have htp : PrimeSide T z := by
        intro q hq
        obtain ⟨h1,h2,h3⟩ := hp q (ht hq)
        have hn := (mem_erase.mp hq).1
        exact ⟨h1,h2,by omega⟩
      have htw : Small T w := fun q hq => hw q (ht hq)
      have hs := pass_pos (small_unit htp htw)
      have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
      refine (ih htp htw).trans ?_
      push_cast
      by_cases h : z+1 ∈ S
      · have hid : pass S w = (1-w (z+1))*pass T w := by
          unfold pass T
          exact (mul_prod_erase _ (fun q => 1-w q) h).symm
        have hcap := (hw (z+1) h).2
        push_cast at hcap
        have h' := (le_div_iff₀ (by positivity : (0:ℝ)<z+1)).mp hcap
        rw [hid, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hs
        linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) z)]
      · have ht' : S = T := (erase_eq_of_notMem h).symm
        rw [ht']
        exact mul_le_mul_of_nonneg_right (by linarith only [hz']) hs

  have h0 : Approx P w J N ∅ (fun _ => 1) 1 := by
    intro D hD _
    simp only [mul_one,one_mul]
    exact hbase D hD
  obtain ⟨U,E,hb,he,hu,hr⟩ := @approximate P P w J N z h0 (by omega : 1 ≤ z) (Subset.refl P) hp hw 0
  have h1 := (hb w (small_unit hp hw)).1
  have h2 := (pass_pos (small_unit hp hw)).trans h1
  have h3 : 1 ≤ (z:ℝ)^2 * U w :=
    (density hz hp hw).trans (mul_le_mul (by linarith only [Nat.cast_nonneg (α:=ℝ) z]) h1
       (pass_pos (small_unit hp hw)) (by positivity))
  have h4 : 256 * (z:ℝ)^72 ≤ N * U w := by
    have hnx : (256:ℝ)*z^74 ≤ N := by exact_mod_cast hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hnx h2)
    have ht := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 256*z^72 by positivity)
    rw [mul_one, ← mul_assoc, mul_assoc (256:ℝ), ← pow_add] at ht
    exact ht
  have ha := hu ∅ (empty_subset _) (disjoint_empty_right _)
  have hd := hr ∅ (empty_subset _) (disjoint_empty_right _)
  simp only [H,prod_empty,mul_one,card_empty,pow_zero,err,Nat.mul_zero,add_zero] at ha hd
  norm_num at he
  have hle : (∑ i ∈ range N, U (J i)) - (∑ i ∈ range N, E (J i)) ≤
      ∑ i ∈ range N, pass P (J i) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i hi => (hb (J i) (hj i hi)).2.1
  have hpos : 0 < (z:ℝ)^72 := by positivity
  change 63/64 * (N*pass P w) ≤ ∑ i ∈ range N, pass P (J i)
  linarith only [hle,(abs_le.mp ha).1,(abs_le.mp hd).2, h4, hpos,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) N)]



/- The simultaneous residues form a product over one full period.
Only one incomplete period remains, with at most two choices per prime. -/
set_option maxHeartbeats 1500000 in
lemma uniformResidues {P : Finset ℕ} {A : ℕ → Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (hs : ∀ q ∈ P, A q ⊆ range q) (hn : ∀ q ∈ P, (A q).card ≤ 2) (N : ℕ) :
    ∀ D ⊆ P, |(∑ i ∈ range N, ∏ q ∈ D, if i%q ∈ A q then (1:ℝ) else 0) -
      N*(∏ q ∈ D, ((A q).card:ℝ) / q)| ≤ 2^D.card := by
  let H (S : Finset ℕ) (x : (ℕ → ℝ)) := ∏ q ∈ S, x q
  let inside (A : (ℕ → Finset ℕ)) (D : Finset ℕ) := ∀ q ∈ D, A q ⊆ range q

  have congruent {D : Finset ℕ} {i j : ℕ} (hp : ∀ q ∈ D, Nat.Prime q)
      (h : ∀ q ∈ D, i ≡ j [MOD q]) : i ≡ j [MOD ∏ q ∈ D, q] := by
    induction D using Finset.induction_on with
    | empty => simp [Nat.ModEq]; omega
    | @insert q D hq ih =>
      have hp' := fun r hr => hp r (mem_insert_of_mem hr)
      have hc : q.Coprime (∏ r ∈ D, r) := by
        rw [Nat.coprime_prod_right_iff]
        exact fun r hr => (Nat.coprime_primes (hp q (mem_insert_self _ _)) (hp' r hr)).mpr
          (fun he => hq (he ▸ hr))
      rw [prod_insert hq, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
      exact ⟨h q (mem_insert_self _ _),ih hp' (fun r hr => h r (mem_insert_of_mem hr))⟩

  have simultaneous {D : Finset ℕ} {A : (ℕ → Finset ℕ)} (hp : ∀ q ∈ D, Nat.Prime q)
      (hs : inside A D) :
      ((range (∏ q ∈ D, q)).filter fun i => ∀ q ∈ D, i % q ∈ A q).card =
        ∏ q ∈ D, (A q).card := by
    classical
    let I := (range (∏ q ∈ D, q)).filter fun i => ∀ q ∈ D, i % q ∈ A q
    let f : ↥I → ((q:↥D) → ↥(A q.val)) :=
      fun i q => ⟨i.val % q.val,(mem_filter.mp i.property).2 q.val q.property⟩
    have he : Function.Bijective f := by
      constructor
      · intro i j h
        have hm : ∀ q ∈ D, i.val ≡ j.val [MOD q] := fun q hq =>
          congrArg Subtype.val (congrFun h (⟨q,hq⟩ : ↥D))
        exact Subtype.ext ((congruent hp hm).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp i.property).1)
          (mem_range.mp (mem_filter.mp j.property).1))
      · intro y
        let a : ℕ → ℕ := fun q => if hq : q ∈ D then (y ⟨q,hq⟩).val else 0
        have h0 : ∀ q ∈ D, id q ≠ 0 := fun q hq => (hp q hq).ne_zero
        have hc : (↑D : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
          fun p hp' q hq hne => (Nat.coprime_primes (hp p hp') (hp q hq)).mpr hne
        let i := Nat.chineseRemainderOfFinset a id D h0 hc
        have hi : ∀ q : ↥D, i.val % q.val = (y q).val := by
          intro q
          have h : i.val % q.val = (a q.val) % q.val := i.property q.val q.property
          rw [h]
          have ht : (y q).val < q.val := mem_range.mp (hs q.val q.property (y q).property)
          simp [a,q.property,Nat.mod_eq_of_lt ht]
        have him : i.val ∈ I := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod a id h0 hc),?_⟩
          intro q hq
          exact (hi ⟨q,hq⟩).symm ▸ (y ⟨q,hq⟩).property
        exact ⟨⟨i.val,him⟩,funext fun q => Subtype.ext (hi q)⟩
    have hf := Fintype.card_congr (Equiv.ofBijective f he)
    rw [Fintype.card_coe,Fintype.card_pi] at hf
    simp only [Fintype.card_coe] at hf
    exact hf.trans (prod_subtype D (fun _ => Iff.rfl) (fun q => (A q).card)).symm


  let event (A : (ℕ → Finset ℕ)) (i : ℕ) : (ℕ → ℝ) := fun q => if i % q ∈ A q then 1 else 0
  let freq (A : (ℕ → Finset ℕ)) : (ℕ → ℝ) := fun q => ((A q).card:ℝ)/q

  have periodic_error {M : ℕ} {f : ℕ → ℝ} {v : ℝ} (hm : 0 < M) (hv : 0 ≤ v)
      (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, f (M+i) = f i)
      (hc : ∑ i ∈ range M, f i = M*v) (N : ℕ) :
      |∑ i ∈ range N, f i - N*v| ≤ M*v := by
    induction N using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < M
      · have h1 := sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (f:=f)
          (fun i _ _ => hf i)
        have h2 := sum_nonneg (s:=range n) (fun i _ => hf i)
        have h3 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ M by exact_mod_cast hn.le) hv
        apply abs_le.mpr
        constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hv]
      · have h := ih (n-M) (by omega)
        have h' : ∑ i ∈ range n, f i = M*v + ∑ i ∈ range (n-M), f i := by
          conv_lhs => rw [show n = M+(n-M) by omega,sum_range_add]
          simp only [hp,hc]
        rw [h',show M*v + ∑ i ∈ range (n-M), f i - n*v =
          ∑ i ∈ range (n-M), f i - ((n-M:ℕ):ℝ)*v by rw [Nat.cast_sub (by omega)];ring]
        exact h

  have period_count {D : Finset ℕ} {A : (ℕ → Finset ℕ)} (hp : ∀ q ∈ D, Nat.Prime q)
      (hs : inside A D) :
      ∑ i ∈ range (∏ q ∈ D, q), H D (event A i) = ∏ q ∈ D, ((A q).card:ℝ) := by
    rw [← Nat.cast_prod,← simultaneous hp hs,← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : ∀ q ∈ D, i % q ∈ A q
    · rw [if_pos h]
      exact prod_eq_one fun q hq => if_pos (h q hq)
    · rw [if_neg h]
      push Not at h
      obtain ⟨q,hq,hh⟩ := h
      exact prod_eq_zero hq (if_neg hh)

  intro D hd
  change |(∑ i ∈ range N, H D (event A i)) - N*H D (freq A)| ≤ 2^D.card
  have hd' := fun q hq => hp q (hd hq)
  let M := ∏ q ∈ D, q
  have hm : 0 < M := prod_pos fun q hq => (hd' q hq).pos
  have he : (M:ℝ)*H D (freq A) = ∏ q ∈ D, ((A q).card:ℝ) := by
    have hne : (M:ℝ) ≠ 0 := by positivity
    unfold H freq
    rw [prod_div_distrib,← Nat.cast_prod (fun q : ℕ => q)]
    exact mul_div_cancel₀ _ hne
  have h1 : 0 ≤ H D (freq A) := prod_nonneg fun q _ => by unfold freq; positivity
  have h2 : ∀ i, 0 ≤ H D (event A i) := fun i => prod_nonneg fun q _ => by
    unfold event; split <;> simp
  have h3 : ∀ i, H D (event A (M+i)) = H D (event A i) := by
    intro i
    refine prod_congr rfl fun q hq => ?_
    have hm' : M ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem id hq)
    have hq' : (M+i)%q = i%q := by simpa only [Nat.ModEq,zero_add] using hm'.add_right i
    simp only [event,hq']
  have h4 := (period_count hd' (A:=A) (fun q hq => hs q (hd hq))).trans he.symm
  refine (periodic_error hm h1 h2 h3 h4 N).trans ?_
  rw [he,← prod_const]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => by
    exact_mod_cast hn q (hd hq)




/- Apply the lower bound to event indicators on the interval.
The product of the complementary indicators counts the survivors. -/
lemma firstSieve {P : Finset ℕ} {A : ℕ → Finset ℕ} {N z : ℕ} (hz : 2 ≤ z)
    (hp : ∀ q ∈ P, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ z)
    (hs : ∀ q ∈ P, A q ⊆ range q) (ha : ∀ q ∈ P, (A q).card ≤ 2)
    (hn : 256*z^74 ≤ N) :
    63/64 * ((N:ℝ) * ∏ q ∈ P, (1-((A q).card:ℝ)/q)) ≤
      (((range N).filter fun i => ∀ q ∈ P, i%q ∉ A q).card:ℝ) := by
  let w : ℕ → ℝ := fun q => ((A q).card:ℝ) / q
  let J : ℕ → ℕ → ℝ := fun i q => if i%q ∈ A q then 1 else 0
  have hw : ∀ q ∈ P, 0 ≤ w q ∧ w q ≤ 2/(q:ℝ) := by
    intro q hq
    unfold w
    exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast ha q hq) (by positivity)⟩
  have hj : ∀ i ∈ range N, ∀ q ∈ P, 0 ≤ J i q ∧ J i q ≤ 1 := by
    intro i _ q _
    unfold J
    split <;> norm_num
  have hl := initialLower (P:=P) (w:=w) (J:=J)
    (uniformResidues (fun q hq => (hp q hq).1) hs ha N) hz hp hw hj hn
  apply hl.trans_eq
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ∀ q ∈ P, i%q ∉ A q
  · rw [if_pos h]
    exact prod_eq_one fun q hq => by simp [J,h q hq]
  rw [if_neg h]
  push Not at h
  obtain ⟨q,hq,hd⟩ := h
  exact prod_eq_zero hq (by simp [J,hd])


/- First two missing primes. The primorial through b-1 divides a*n,
so the modulus of the line is small. Choose the first odd x above b. -/
set_option maxHeartbeats 2000000 in
lemma chooseLine (n : ℕ) (hn : 1000000 < n) :
    ∃ a b u v : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧
      b^4 < n ∧
      b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n := by
  let TwoMissing (n a b : ℕ) : Prop :=
    a.Prime ∧ b.Prime ∧ a < b ∧ ¬ a ∣ n ∧ ¬ b ∣ n ∧
      ∀ q : ℕ, q.Prime → q < b → q=a ∨ q ∣ n

  have exists_two (n : ℕ) (hn : 0 < n) : ∃ a b : ℕ, TwoMissing n a b := by
    classical
    have h₁ : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n := by
      obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (n+1)
      exact ⟨p,hp',fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hp⟩
    let a := Nat.find h₁
    have ha : a.Prime ∧ ¬a ∣ n := Nat.find_spec h₁
    have h₂ : ∃ p : ℕ, (p.Prime ∧ ¬ p ∣ n) ∧ p ≠ a := by
      obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (n+a+1)
      exact ⟨p,⟨hp',fun hd => (Nat.le_of_dvd (by omega) hd).not_gt (by omega)⟩,by omega⟩
    let b := Nat.find h₂
    have hb : (b.Prime ∧ ¬ b ∣ n) ∧ b ≠ a := Nat.find_spec h₂
    have hab : a ≤ b := Nat.find_min' h₁ hb.1
    refine ⟨a,b,ha.1,hb.1.1,lt_of_le_of_ne hab (Ne.symm hb.2),ha.2,hb.1.2,?_⟩
    intro q hq hlt
    by_contra! h
    exact Nat.find_min h₂ hlt ⟨⟨hq,h.2⟩,h.1⟩

  have prim_le_dvd {n k : ℕ} (hn : n ≠ 0) (h : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ n) :
      primorial k ∣ n := by
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial k)]
    apply (Nat.prod_primeFactors_dvd_iff hn).mpr
    intro q hq
    have he := Nat.prime_of_mem_primeFactors hq
    exact (Nat.mem_primeFactors_of_ne_zero hn).mpr
      ⟨he,h q he (he.dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hq))⟩

  have prim_mono {a b : ℕ} (hab : a ≤ b) : primorial a ∣ primorial b :=
    prim_le_dvd (primorial_ne_zero _) fun _ hq hh => hq.dvd_primorial_iff.mpr (hh.trans hab)

  have quintic (b : ℕ) (hb : 40 ≤ b) : b^5 < primorial (b-1) := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases ht : b ≤ 80
      · have hl := Nat.le_of_dvd (primorial_pos _) (prim_mono (by omega : 33 ≤ b-1))
        have hx : 80^5 < primorial 33 := by decide +kernel
        exact (Nat.pow_le_pow_left ht 5).trans_lt (hx.trans_le hl)
      let m := b/2
      have hm : 40 ≤ m := by unfold m; omega
      have hmb : m < b := by unfold m; omega
      have hlt := ih m hmb hm
      obtain ⟨q,hq,hmq,hqb⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hu : q ≤ b-1 := by
        have hodd := hq.odd_of_ne_two (by omega)
        rw [Nat.odd_iff] at hodd
        unfold m at *
        omega
      have hc := hq.coprime_iff_not_dvd.mpr
        (fun hd => (show ¬q ≤ m-1 by omega) (hq.dvd_primorial_iff.mp hd))
      have hd := hc.mul_dvd_of_dvd_of_dvd (hq.dvd_primorial_iff.mpr hu)
        (prim_mono (by omega : m-1 ≤ b-1))
      have hmul := Nat.le_of_dvd (primorial_pos _) hd
      have hl : b^5 ≤ q*m^5 := by
        have hle : 40*b ≤ 81*m := by unfold m; omega
        have h1 := Nat.pow_le_pow_left hle 5
        rw [mul_pow,mul_pow] at h1
        apply le_trans _ (Nat.mul_le_mul_right (m^5) (show 40 ≤ q by omega))
        apply Nat.le_of_mul_le_mul_left _ (show 0 < (40:ℕ)^5 by decide)
        rw [← mul_assoc]
        exact h1.trans (Nat.mul_le_mul_right _ (by decide))
      exact hl.trans_lt ((Nat.mul_lt_mul_of_pos_left hlt hq.pos).trans_le hmul)

  have quartic {n a b : ℕ} (hn : 1000000 < n) (h : TwoMissing n a b) : b^4<n := by
    by_cases h40 : b ≤ 30
    · exact (Nat.pow_le_pow_left h40 4).trans_lt (by omega)
    obtain ⟨ha,hb,hab,han,hbn,hq⟩ := h
    have ha0 := ha.pos
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun e => han (e.symm ▸ dvd_zero a))
    have hd := prim_le_dvd (show a*n ≠ 0 by positivity) (k:=b-1)
      (fun q hqp hle => by
        rcases hq q hqp (by omega) with rfl|h
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right h _)
    have h5 : b^5 < primorial (b-1) := by
      by_cases hb' : 40 ≤ b
      · exact quintic b hb'
      have hle := Nat.le_of_dvd (primorial_pos _) (prim_mono (show 23 ≤ b-1 by omega))
      exact (Nat.pow_le_pow_left (show b ≤ 40 by omega) 5).trans_lt
        ((show 40^5 < primorial 23 by decide +kernel).trans_le hle)
    have h1 := h5.trans_le (Nat.le_of_dvd (by positivity : 0<a*n) hd)
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [← pow_succ']
    exact h1.trans_le (Nat.mul_le_mul_right _ hab.le)


  have coeff_size {n a b : ℕ} (hn : 1000000 < n) (h : TwoMissing n a b) : 5*b^2 < n := by
    by_cases hb : b ≤ 40
    · have hl := Nat.pow_le_pow_left hb 2
      omega
    have hq := quartic hn h
    have h2 : 5 ≤ b^2 := by nlinarith
    exact lt_of_le_of_lt (by rw [show b^4 = b^2*b^2 by ring];exact Nat.mul_le_mul_right _ h2) hq
  have parity_coeff {n a b : ℕ} (h : TwoMissing n a b) : a % 2 = (n+1)%2 ∧ b%2=1 := by
    obtain ⟨ha,hb,hab,han,_,hh⟩ := h
    have ha2 := ha.two_le
    have hb2 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
    have he := hh 2 Nat.prime_two (by omega)
    by_cases h2 : a=2
    · subst a; omega
    have := Nat.odd_iff.mp (ha.odd_of_ne_two h2)
    omega

  have first_u {n a b : ℕ} (h : TwoMissing n a b) :
      ∃ u : ℕ, b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ a*u ≡ n [MOD b] := by
    have hb₂ := (parity_coeff h).2
    obtain ⟨ha,hb,hab,_,hbn,_⟩ := h
    have hc := (Nat.coprime_primes ha hb).mpr hab.ne
    obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hb.one_lt
    have hm : a*x ≡ 1 [MOD b] := by
      unfold Nat.ModEq
      rw [hx,Nat.mod_eq_of_lt hb.one_lt]
    let v := (x*n)%b
    have hl : v<b := Nat.mod_lt _ hb.pos
    have hv : a*v ≡ n [MOD b] := by
      have hh := (Nat.mod_modEq (x*n) b).mul_left a
      have h1 := hm.mul_right n
      rw [mul_assoc,one_mul] at h1
      exact hh.trans h1
    have hv0 : 0<v := by
      by_contra! he
      exact hbn ((hv.dvd_iff (dvd_refl _)).mp (by rw [show v=0 by omega,mul_zero]; exact dvd_zero _))
    have hx' : v+b ≡ v [MOD b] := by simp
    by_cases ho : (v+b)%2=1
    · exact ⟨v+b,by omega,by omega,ho,(hx'.mul_left _).trans hv⟩
    exact ⟨v+b+b,by omega,by omega,by omega,
      (((hx'.add_right b).trans hx').mul_left _).trans hv⟩

  have line_start {n a b : ℕ} (hn : 1000000<n) (h : TwoMissing n a b) :
      ∃ u v : ℕ, b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n := by
    obtain ⟨u,hu,h3,ho,hmod⟩ := first_u h
    have hl := coeff_size hn h
    obtain ⟨h₂,hb₂⟩ := parity_coeff h
    have ha := h.2.2.1
    have hx := Nat.mul_le_mul ha.le h3
    have hle : a*u ≤ n := by nlinarith
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have he : a*u+b*v = n := by omega
    refine ⟨u,v,hu,h3,ho,?_,?_,he⟩
    · by_contra! ha'
      nlinarith [Nat.mul_le_mul_left b ha']
    have hmo := congrArg (· % 2) he
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod b,h₂,hb₂,ho,mul_one,one_mul] at hmo
    omega

  obtain ⟨a,b,h⟩ := exists_two n (by omega)
  obtain ⟨u,v,hu,h3,h₂,hv,h₂',he⟩ := line_start hn h
  exact ⟨a,b,u,v,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,quartic hn h,
    hu,h3,h₂,hv,h₂',he⟩

lemma adequateLength {n a b u v t : ℕ} (ha : a.Prime) (hab : a < b)
    (hb : b^4 < n) (hu : u ≤ 3*b) (hv : b < v) (he : a*u+b*v=n)
    (ht : 2 ≤ t) (htn : t^168 ≤ n) :
    256*t^74 ≤ (v-b-1)/(2*a)+1 := by
  let len (a b v : ℕ) := (v-b-1)/(2*a)+1

  have index_iff {a b v i : ℕ} (ha : 0<a) (hv : b<v) :
      i < len a b v ↔ b + 2*a*i < v := by
    unfold len
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by omega),mul_comm]
    omega

  have line_length {n a b u v : ℕ} (ha : a.Prime) (hab : a<b)
      (hu : u ≤ 3*b) (hv : b<v) (he : a*u+b*v=n) :
      n ≤ 4*b^2 + 2*a*b*(len a b v) := by
    have ht := mt (index_iff (i:=len a b v) ha.pos hv).mpr (Nat.lt_irrefl _)
    have hh := Nat.mul_le_mul_left b (Nat.le_of_not_gt ht)
    have hx := Nat.mul_le_mul hab.le hu
    nlinarith

  have plenty {n a b u v T : ℕ} (ha : a.Prime) (hab : a<b) (hu : u ≤ 3*b)
      (hv : b<v) (he : a*u+b*v=n) (hq : b^4 < n) (ht : (4+2*T)^2 ≤ n) :
      T < len a b v := by
    have hh : (4+2*T)*b^2 < n := by
      have hw := Nat.mul_lt_mul_of_pos_left (show (b^2)^2<n by rw [← pow_mul]; exact hq) (show 0 < (4+2*T)^2 by positivity)
      have hw' := Nat.mul_le_mul_right n ht
      by_contra! h1
      have hl := Nat.pow_le_pow_left h1 2
      rw [mul_pow] at hl
      nlinarith
    have hx := line_length ha hab hu hv he
    by_contra! ham
    have hle : 2*a*b*len a b v ≤ 2*b*b*T :=
      Nat.mul_le_mul (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hab.le)) ham
    linarith


  have ht2 : 4+2*(256*t^74) ≤ t^84 := by
    have h₁ : 1 ≤ t^74 := Nat.one_le_pow 74 t (by omega)
    have h₂ : 1024 ≤ t^10 := Nat.pow_le_pow_left ht 10
    rw [show 84=74+10 by decide, pow_add]
    linarith only [h₁,Nat.mul_le_mul_left (t^74) h₂]
  have ht3 := Nat.pow_le_pow_left ht2 2
  rw [← pow_mul] at ht3
  exact (plenty ha hab hu hv he hb (ht3.trans htn)).le



/- Each odd prime forbids at most one class for each coordinate. Even
if the slope vanishes modulo q, the matching intercept is nonzero. -/
set_option maxHeartbeats 1500000 in
lemma lineFacts {n a b u v : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (han : ¬a ∣ n) (hbn : ¬b ∣ n)
    (hu : b<u) (h₂ : u%2=1) (hv : b<v) (h₂' : v%2=1) (he : a*u+b*v=n) :
    let N := (v-b-1)/(2*a)+1
    let A := fun q : ℕ =>
      ((range q).filter fun i => q ∣ u+2*b*i) ∪
      ((range q).filter fun i => v ≡ 2*a*i [MOD q])
    let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
    let S := fun r : ℕ => (range N).filter fun i => ∀ q ∈ P r, i%q ∉ A q
    (∀ q : ℕ, A q ⊆ range q) ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q → (A q).card ≤ 2) ∧
    ∀ z : ℕ, ∀ i ∈ S z,
      let x := u+2*b*i
      let y := v-2*a*i
      b < x ∧ b < y ∧ a*x+b*y=n ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ x) ∧ (∀ q : ℕ, q.Prime → q ≤ z → ¬q ∣ y) := by
  intro N A P S
  let Eligible (n a b : ℕ) : Prop :=
    a.Prime ∧ b.Prime ∧ a < b ∧ ¬ a ∣ n ∧ ¬ b ∣ n

  let len (a b v : ℕ) := (v-b-1)/(2*a)+1
  let left (b u i : ℕ) := u+2*b*i
  let right (a v i : ℕ) := v-2*a*i

  have index_iff {a b v i : ℕ} (ha : 0<a) (hv : b<v) :
      i < len a b v ↔ b + 2*a*i < v := by
    unfold len
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by omega),mul_comm]
    omega

  have line_step {n a b u v i : ℕ} (h : Eligible n a b)
      (hu : b<u) (h₂ : u%2=1) (hv : b<v) (h₂' : v%2=1) (he : a*u+b*v=n)
      (hi : i < len a b v) :
      b < left b u i ∧ b < right a v i ∧ left b u i % 2 = 1 ∧ right a v i % 2 = 1 ∧
      a*left b u i + b*right a v i = n ∧ ¬ b ∣ left b u i ∧ ¬a ∣ right a v i := by
    have hj := (index_iff h.1.pos hv).mp hi
    have ht : right a v i + 2*a*i = v := by unfold right; omega
    have hx : a*left b u i+b*right a v i=n := by
      unfold left
      linear_combination he + b*ht
    refine ⟨by unfold left; omega,by omega,?_,?_,hx,?_,?_⟩
    · unfold left
      rw [mul_assoc]
      omega
    · rw [mul_assoc] at ht
      omega
    · intro hd
      apply h.2.2.2.2
      rw [← hx]
      exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
    · intro hd
      apply h.2.2.2.1
      rw [← hx]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)

  let mask (a b u v : ℕ) : ℕ → Finset ℕ := fun q =>
    ((range q).filter fun i => q ∣ left b u i) ∪
    ((range q).filter fun i => v ≡ 2*a*i [MOD q])

  have mask_sub (a b u v q : ℕ) : mask a b u v q ⊆ range q :=
    union_subset (filter_subset _ _) (filter_subset _ _)

  have mask_card {n a b u v : ℕ} (h : Eligible n a b)
      (hu : b<u) (h₂ : u%2=1) (hv : b<v) (h₂' : v%2=1) (he : a*u+b*v=n)
      (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) : (mask a b u v q).card ≤ 2 := by
    have h₀ := line_step (i:=0) h hu h₂ hv h₂' he (by simp [len])
    simp [left,right] at h₀
    have hq2 : q ≠ 2 := by omega
    have L : ∀ i j : ℕ, i < j → j < q → q ∣ left b u i → ¬q ∣ left b u j := by
      intro i j hij hj hi hj'
      have hm := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hj').symm
      have hn : q ≠ b := by
        rintro rfl
        have hdiv : q ∣ 2*q*i := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact h₀.2.2.2.2.2.1 ((Nat.dvd_add_iff_left hdiv).mpr hi)
      have hc := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
        ((Nat.coprime_primes hq h.2.1).mpr hn)
      exact hij.ne (((Nat.ModEq.add_left_cancel' u hm).cancel_left_of_coprime hc).eq_of_lt_of_lt
        (hij.trans hj) hj)
    have R : ∀ i j : ℕ, i < j → j < q → v ≡ 2*a*i [MOD q] → ¬v ≡ 2*a*j [MOD q] := by
      intro i j hij hj hi hj'
      have hn : q ≠ a := by
        rintro rfl
        have hdiv : q ∣ 2*q*i := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact h₀.2.2.2.2.2.2 ((hi.dvd_iff (dvd_refl q)).mpr hdiv)
      have hc := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
        ((Nat.coprime_primes hq h.1).mpr hn)
      exact hij.ne (((hi.symm.trans hj').cancel_left_of_coprime hc).eq_of_lt_of_lt (hij.trans hj) hj)

    have single (p : ℕ → Prop) [DecidablePred p]
        (H : ∀ i j : ℕ, i < j → j < q → p i → ¬p j) :
        ((range q).filter p).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with h'|h'|h'
      · exact (H i j h' (mem_range.mp hj1) hi2 hj2).elim
      · exact h'
      · exact (H j i h' (mem_range.mp hi1) hj2 hi2).elim
    exact (card_union_le _ _).trans (Nat.add_le_add (single _ L) (single _ R))

  have h : Eligible n a b := ⟨ha,hb,hab,han,hbn⟩
  refine ⟨mask_sub a b u v,mask_card h hu h₂ hv h₂' he,?_⟩
  intro z i his
  obtain ⟨hi,havoid⟩ := mem_filter.mp his
  have hlt : i < len a b v := mem_range.mp hi
  have hin : ∀ q : ℕ, q.Prime → q ≤ z → q ≠ 2 → q ∈ P z := by
    intro q hq hqz hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hq.two_le; omega,hqz⟩,hq⟩
  have h1 := line_step h hu h₂ hv h₂' he hlt
  intro x y
  refine ⟨h1.1,h1.2.1,h1.2.2.2.2.1,?_,?_⟩
  · intro q hq hqz hq'
    by_cases hq2 : q=2
    · subst q
      exact (by decide : (1:ℕ) ≠ 0) (h1.2.2.1.symm.trans (Nat.mod_eq_zero_of_dvd hq'))
    have hm : left b u (i%q) ≡ left b u i [MOD q] :=
      ((Nat.mod_modEq i q).mul_left (2*b)).add_left u
    exact havoid q (hin q hq hqz hq2) (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt i hq.pos),(hm.dvd_iff (dvd_refl _)).mpr hq'⟩))
  · intro q hq hqz hq'
    by_cases hq2 : q=2
    · subst q
      exact (by decide : (1:ℕ) ≠ 0) (h1.2.2.2.1.symm.trans (Nat.mod_eq_zero_of_dvd hq'))
    have hv' : 2*a*i ≤ v := by have := (index_iff h.1.pos hv).mp hlt; omega
    have hx : 2*a*i ≡ v [MOD q] := (Nat.modEq_iff_dvd' hv').mpr hq'
    exact havoid q (hin q hq hqz hq2) (mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt i hq.pos),hx.symm.trans ((Nat.mod_modEq i q).symm.mul_left _)⟩))



lemma integerCut (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∃ t : ℕ, 1 ≤ t ∧ t^k ≤ n ∧ n < (t+1)^k := by
  let P := fun z : ℕ => z^k ≤ n
  have h : P 1 := by simpa [P] using (show 1 ≤ n from hn)
  let z := Nat.findGreatest P n
  refine ⟨z,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
  by_contra! h'
  exact (Nat.findGreatest_is_greatest (P:=P) (n:=n) (Nat.lt_succ_self z)
    ((Nat.le_self_pow hk.ne' (z+1)).trans h')) h'

/- On a line with fewer large divisor incidences than survivors,
one index has neither obstruction. -/
lemma spareIndex {n z : ℕ} {T : Finset ℕ} {X Y : ℕ → ℕ}
    (hrough : ∀ i ∈ T, ∀ f : ℕ → ℕ, f=X ∨ f=Y →
      1 < f i ∧ f i ≤ n ∧ ∀ q : ℕ, q.Prime → q ≤ z → ¬q ∣ f i)
    (hi : (∑ p ∈ (Ioc z n.sqrt).filter Nat.Prime,
        ((T.filter fun i => p^2 ≤ X i ∧ p ∣ X i).card:ℝ)) +
      (∑ p ∈ (Ioc z n.sqrt).filter Nat.Prime,
        ((T.filter fun i => p^2 ≤ Y i ∧ p ∣ Y i).card:ℝ)) < (T.card:ℝ)) :
    ∃ i ∈ T, (X i).Prime ∧ (Y i).Prime := by
  let B := (Ioc z n.sqrt).filter Nat.Prime
  let W := fun (f : ℕ → ℕ) (p : ℕ) => T.filter fun i => p^2 ≤ f i ∧ p ∣ f i
  let U := fun (f : ℕ → ℕ) => B.biUnion (W f)
  have hc (f : ℕ → ℕ) :
      ((U f).card:ℝ) ≤ ∑ p ∈ B, ((W f p).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_biUnion_le (s:=B) (t:=W f))
  have hp : ∀ i ∈ T, ∀ f : ℕ → ℕ, f=X ∨ f=Y → ¬(f i).Prime → i ∈ U f := by
    intro i hit f hf h
    obtain ⟨hl,hu,hr⟩ := hrough i hit f hf
    have hq := Nat.minFac_prime hl.ne'
    have hd := Nat.minFac_dvd (f i)
    have hs' := Nat.minFac_sq_le_self (by omega) h
    have hz : z < (f i).minFac := lt_of_not_ge fun hh => hr _ hq hh hd
    have hq' : (f i).minFac ≤ n.sqrt :=
      Nat.le_sqrt.mpr (by rw [← sq];exact hs'.trans hu)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hq'⟩,hq⟩,
      mem_filter.mpr ⟨hit,hs',hd⟩⟩
  by_contra! he
  have hsub : T ⊆ U X ∪ U Y := by
    intro i hit
    by_cases h : (X i).Prime
    · exact mem_union_right _ (hp i hit Y (Or.inr rfl) (he i hit h))
    exact mem_union_left _ (hp i hit X (Or.inl rfl) h)
  have hl := (card_le_card hsub).trans (card_union_le (U X) (U Y))
  have hl' : (T.card:ℝ) ≤ (U X).card + ((U Y).card:ℝ) := by exact_mod_cast hl
  exact hi.not_ge (hl'.trans (add_le_add (hc X) (hc Y)))

lemma trackRatio {t z : ℕ} (ht : t ≤ z) {S : ℕ → ℝ} {D : ℕ → ℝ}
    (hD : ∀ r, 0 < D r)
    (h0 : 63/64 * D t ≤ S t)
    (h1 : let R := fun r => S r / D r
          (∑ r ∈ Ico t z, max (R r - R (r+1)) 0) ≤ 1/8) :
    17/20 * D z < S z := by
  let R := fun r => S r / D r
  have h : R t - R z ≤ 1/8 := by
    refine le_trans ?_ h1
    rw [← neg_sub, ← sum_Ico_sub R ht, ← sum_neg_distrib]
    exact sum_le_sum fun r _ => by rw [neg_sub];exact le_max_left _ _
  have hl : 63/64 ≤ R t := (le_div_iff₀ (hD t)).mpr h0
  exact (lt_div_iff₀ (hD z)).mp (show 17/20 < R z by linarith only [h,hl])


lemma pos_iff (n : ℕ) : 0 < a n ↔ ∃ x y : ℕ, x+y=n ∧ MP x ∧ MP y := by
  have h : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply (Set.finite_Iic (n,n)).subset
    intro t ht
    change P n t.1 t.2 at ht
    have he := ht.1
    exact ⟨by change t.1 ≤ n; omega, by change t.2 ≤ n; omega⟩
  rw [a,Set.ncard_pos h]
  constructor
  · rintro ⟨⟨x,y⟩,hp⟩; exact ⟨x,y,hp⟩
  · rintro ⟨x,y,hp⟩; exact ⟨(x,y),hp⟩

lemma divisor_product_sq (n : ℕ) :
    (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card := by
  rw [sq,← Nat.prod_div_divisors n (fun d => d)] 
  conv_lhs =>
    rhs
    rw [Nat.prod_div_divisors n (fun d => d)]
  rw [← prod_mul_distrib,← prod_const]
  apply prod_congr rfl
  intro d hd
  exact Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1

lemma mp_iff (n : ℕ) : MP n ↔ n=1 ∨ n.divisors.card=4 := by
  constructor
  · rintro ⟨hpos,h⟩
    by_cases h1 : n=1
    · exact Or.inl h1
    have he := divisor_product_sq n
    rw [h,← pow_mul] at he
    right
    exact Nat.pow_right_injective (by omega : 1<n) he.symm
  · rintro (rfl|h)
    · simp [MP]
    have hpos : 0<n := by
      by_contra! ht
      simp [show n=0 by omega] at h
    have he := divisor_product_sq n
    rw [h,show (4:ℕ)=2*2 by decide,pow_mul] at he
    exact ⟨hpos,Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he⟩

lemma pair_mp {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    MP (p*q) := by
  apply (mp_iff _).mpr
  right
  have hc := (Nat.coprime_primes hp hq).mpr hne
  rw [hc.divisors_mul,card_map,card_attach,card_product,hp.divisors,hq.divisors]
  simp [Ne.symm hp.ne_one,Ne.symm hq.ne_one]

/- Each bit d in a multiples mask marks a divisible integer. Excluding
all divisors from 4 through t certifies the remaining large cofactor
when the smaller factor is 2 or 3. Two covers handle the two scales. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma bit_sound {k t lo n : ℕ} {L : List (ℕ × ℕ)}
    (hk : k ≤ 2*t^2) (ht : 9 ≤ t) (hn : lo ≤ n) (hnk : n ≤ k) :
    let onesB (k : ℕ) := (1 <<< k : ℕ)-1
    let multiplesB (k d : ℕ) := onesB ((k/d + 1)*d) / onesB d
    let omitB (k : ℕ) : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ)
      0 (fun d m => m ||| multiplesB k (d+4))
    let availB (k t : ℕ) := (multiplesB k 2 ||| multiplesB k 3) &&&
      (onesB (k+1) ^^^ (15 ||| omitB k (t-3)))
  
    let coverB (y : ℕ) : List (ℕ × ℕ) → ℕ := List.rec (motive:=fun _ => ℕ)
      0 (fun t _ m => (y <<< (t.1*t.2)) ||| m)
    let verifyB (lo hi t : ℕ) (L : List (ℕ × ℕ)) : Prop :=
      L.all (fun u => decide (u.1.Prime ∧ u.2.Prime ∧ u.1 ≠ u.2)) = true ∧
        (onesB (hi+1) &&& (onesB lo ||| coverB (availB hi t) L)) = onesB (hi+1)
    verifyB lo k t L → 0 < a n := by
  intro onesB multiplesB omitB availB coverB verifyB hv

  let geomB (d : ℕ) : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ)
    0 (fun _ m => 1 + 2^d*m)
  have geom_next (d n : ℕ) : geomB d (n+1) = 1 + 2^d * geomB d n := rfl
  have omit_next (k t : ℕ) : omitB k (t+1) = omitB k t ||| multiplesB k (t+4) := rfl
  have cover_next (y : ℕ) (t : ℕ × ℕ) (ts : List (ℕ × ℕ)) :
      coverB y (t::ts) = (y <<< (t.1*t.2)) ||| coverB y ts := rfl
  have onesB_eq (k : ℕ) : onesB k = 2^k-1 := by simp [onesB,Nat.shiftLeft_eq]

  have geomB_mul (d n : ℕ) :
      geomB d n * (2^d-1) + 1 = 2^(n*d) := by
    induction n with
    | zero => simp [geomB]
    | succ n ih =>
      rw [geom_next,Nat.succ_mul,pow_add,← ih]
      have h : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
      nlinarith [Nat.sub_add_cancel h]

  have multipleB_eq (k d : ℕ) (hd : 0<d) : multiplesB k d = geomB d (k/d+1) := by
    unfold multiplesB
    rw [onesB_eq,onesB_eq]
    exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne'))
      (by rw [← geomB_mul, Nat.add_sub_cancel])

  have geomB_bit (d n i : ℕ) (hd : 0 < d) (hi : i < n*d) :
      (geomB d n).testBit i = true ↔ d ∣ i := by
    induction n generalizing i with
    | zero => simp at hi
    | succ n ih =>
      rw [geom_next]
      have h : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
      by_cases h' : i<d
      · have hm := Nat.testBit_mod_two_pow (1+2^d*geomB d n) d i
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,decide_eq_true h',Bool.true_and] at hm
        rw [← hm,show (1:ℕ)=2^0 by simp,Nat.testBit_two_pow,decide_eq_true_iff]
        rcases Nat.eq_zero_or_pos i with rfl|hi0
        · simp
        · exact iff_of_false (by omega) (Nat.not_dvd_of_pos_of_lt hi0 h')
      have h0 : i = (i-d)+d := by omega
      have h1 : i-d < n*d := by rw [Nat.succ_mul] at hi;omega
      have hx := Nat.testBit_div_two_pow (n:=d) (1+2^d*geomB d n) (i-d)
      rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add,← h0] at hx
      rw [← hx,ih _ h1]
      exact (Nat.dvd_add_iff_left (m:=i-d) (dvd_refl d)).trans (by rw [← h0])

  have multiples_bit {k d i : ℕ} (hd : 0<d) (hi : i≤k) :
      (multiplesB k d).testBit i = true ↔ d ∣ i := by
    rw [multipleB_eq _ _ hd]
    exact geomB_bit _ _ _ hd (by rw [mul_comm];exact hi.trans_lt (Nat.lt_mul_div_succ k hd))

  have omit_bit {k i : ℕ} (hi : i≤k) (t : ℕ) :
      (omitB k t).testBit i = true ↔ ∃ d : ℕ, 4 ≤ d ∧ d ≤ t+3 ∧ d ∣ i := by
    induction t with
    | zero => simp [omitB];omega
    | succ t ih =>
      rw [omit_next,Nat.testBit_or,Bool.or_eq_true,ih,multiples_bit (by omega) hi]
      constructor
      · rintro (⟨d,h1,h2,h3⟩|h)
        · exact ⟨d,h1,by omega,h3⟩
        · exact ⟨t+4,by omega,by omega,h⟩
      · rintro ⟨d,h1,h2,h3⟩
        by_cases h : d=t+4
        · right; rwa [← h]
        · left; exact ⟨d,h1,by omega,h3⟩

  have largeB {k t q i : ℕ} (hk : k ≤ 2*t^2) (ht : 9 ≤ t) (hi : i ≤ k)
      (hi4 : 4 ≤ i) (hq : Nat.Prime q) (hq3 : q ≤ 3) (hd : q ∣ i)
      (hno : ∀ d : ℕ, 4 ≤ d → d ≤ t → ¬d ∣ i) :
      MP i := by
    obtain ⟨r,rfl⟩ := hd
    have h2 := hq.two_le
    have hr : r ≠ 1 := by intro h;rw [h,mul_one] at hi4; omega
    have hr0 : 0 < r := Nat.pos_of_ne_zero <| by intro h; simp [h] at hi4
    have hne : q ≠ r := fun h => hno (q*q) (by nlinarith) (by nlinarith)
      (by rw [h])
    apply pair_mp hq _ hne
    by_contra h
    have hp := Nat.minFac_prime hr
    have hp2 := hp.two_le
    have hl : r.minFac ≤ t := by
      have hs := Nat.minFac_sq_le_self hr0 h
      have hu : r ≤ t^2 := by nlinarith
      nlinarith
    by_cases hp4 : 4 ≤ r.minFac
    · exact hno _ hp4 hl (dvd_mul_of_dvd_right (Nat.minFac_dvd r) q)
    have h3 : r.minFac ≤ 3 := by omega
    exact hno (q*r.minFac) (by nlinarith) (by nlinarith [Nat.mul_le_mul hq3 h3])
      (Nat.mul_dvd_mul_left q (Nat.minFac_dvd r))

  have avail_sound {k t i : ℕ} (hk : k ≤ 2*t^2) (ht : 9 ≤ t) (hi : i ≤ k)
      (h : (availB k t).testBit i = true) : MP i := by
    have h1 : (onesB (k+1)).testBit i = true := by
      rw [onesB_eq,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
    unfold availB at h
    rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,h1,
      Nat.testBit_or,Bool.true_xor,Bool.and_eq_true,Bool.or_eq_true,
      multiples_bit (by decide) hi,multiples_bit (by decide) hi] at h
    have hn : ¬ ((15:ℕ).testBit i = true ∨ (omitB k (t-3)).testBit i = true) := by
      simpa using h.2
    rw [show (15:ℕ) = 2^4-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_iff,
      omit_bit hi] at hn
    have hi4 : 4 ≤ i := le_of_not_gt fun h' => hn (Or.inl h')
    have hno : ∀ d : ℕ, 4 ≤ d → d ≤ t → ¬d ∣ i :=
      fun d h4 hd hdi => hn (Or.inr ⟨d,h4,by omega,hdi⟩)
    rcases h.1 with h' | h'
    · exact largeB hk ht hi hi4 Nat.prime_two (by decide) h' hno
    · exact largeB hk ht hi hi4 Nat.prime_three (by decide) h' hno

  have cover_wit {y i : ℕ} {L : List (ℕ×ℕ)} (h : (coverB y L).testBit i = true) :
      ∃ t ∈ L, t.1*t.2 ≤ i ∧ y.testBit (i-t.1*t.2) = true := by
    induction L with
    | nil => simp [coverB] at h
    | cons t ts ih =>
      rw [cover_next,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_iff] at h
      rcases h with ⟨ht,h'⟩ | h
      · exact ⟨t,by simp,ht,h'⟩
      · obtain ⟨u,hu,hu',hy⟩ := ih h
        exact ⟨u,by simp [hu],hu',hy⟩

  have verify_sound {lo k t n : ℕ} {L : List (ℕ × ℕ)} (hk : k ≤ 2*t^2) (ht : 9 ≤ t)
      (h : verifyB lo k t L) (hn : lo ≤ n) (hnk : n ≤ k) : 0 < a n := by
    have hx := congrArg (fun s : ℕ => s.testBit n) h.2
    rw [Nat.testBit_and,Nat.testBit_or,onesB_eq,onesB_eq,Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : n < k+1),
      decide_eq_false (by omega : ¬n < lo),Bool.false_or,Bool.true_and] at hx
    obtain ⟨⟨p,q⟩,hpq,hle,hw⟩ := cover_wit hx
    obtain ⟨hp,hq,he⟩ := of_decide_eq_true (List.all_eq_true.mp h.1 _ hpq)
    exact (pos_iff n).mpr ⟨p*q,n-p*q,Nat.add_sub_of_le hle,pair_mp hp hq he,
      avail_sound hk ht (Nat.sub_le _ _ |>.trans hnk) hw⟩
  exact @verify_sound lo k t n L hk ht hv hn hnk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
lemma finiteCertificate :
    let onesB (k : ℕ) := (1 <<< k : ℕ)-1
    let multiplesB (k d : ℕ) := onesB ((k/d + 1)*d) / onesB d
    let omitB (k : ℕ) : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ)
      0 (fun d m => m ||| multiplesB k (d+4))
    let availB (k t : ℕ) := (multiplesB k 2 ||| multiplesB k 3) &&&
      (onesB (k+1) ^^^ (15 ||| omitB k (t-3)))
  
    let coverB (y : ℕ) : List (ℕ × ℕ) → ℕ := List.rec (motive:=fun _ => ℕ)
      0 (fun t _ m => (y <<< (t.1*t.2)) ||| m)
    let verifyB (lo hi t : ℕ) (L : List (ℕ × ℕ)) : Prop :=
      L.all (fun u => decide (u.1.Prime ∧ u.2.Prime ∧ u.1 ≠ u.2)) = true ∧
        (onesB (hi+1) &&& (onesB lo ||| coverB (availB hi t) L)) = onesB (hi+1)
    (∃ L, verifyB 1001 8192 64 L) ∧ (∃ L, verifyB 8193 1000000 708 L) := by
  intro onesB multiplesB omitB availB coverB verifyB
  let firstB : List (ℕ × ℕ) := [(2,3),(2,5),(2,7),(3,5),(3,7),(2,11),(2,13),(3,11),(2,17),(5,7),(2,19),(3,13),(2,23),(3,17),(5,11),(3,19),(2,29),(2,31),(5,13),(3,23),(2,37),(7,11),(2,41),(5,17),(2,43),(3,29),(7,13),(3,31),(2,47),(5,19),(2,53),(3,37),(5,23),(7,17),(2,61),(3,41),(3,43),(7,19),(3,47),(11,13),(5,29),(5,31),(2,79),(3,53),(7,23),(3,61),(5,37),(11,17),(7,29),(5,41),(11,19),(5,43),(7,31),(3,73),(13,17),(5,47),(13,19),(11,23),(7,37),(5,53),(7,41),(5,59),(13,23),(7,43),(3,103),(11,29),(11,31),(17,23),(13,41)]
  let lastB : List (ℕ × ℕ) := [(2,3),(2,5),(2,7),(3,5),(3,7),(2,11),(2,13),(3,11),(2,17),(5,7),(2,19),(3,13),(2,23),(3,17),(5,11),(3,19),(2,29),(2,31),(5,13),(3,23),(2,37),(7,11),(2,41),(5,17),(2,43),(3,29),(7,13),(3,31),(2,47),(5,19),(2,53),(3,37),(5,23),(2,59),(7,17),(2,61),(3,41),(3,43),(7,19),(2,67),(3,47),(2,71),(11,13),(5,29),(2,73),(5,31),(2,79),(3,53),(7,23),(2,83),(3,59),(2,89),(3,61),(5,37),(11,17),(2,97),(3,67),(2,101),(7,29),(5,41),(2,103),(11,19),(3,71),(2,107),(5,43),(7,31),(2,109),(3,73),(13,17),(2,113),(5,47),(3,79),(13,19),(3,83),(11,23),(2,127),(7,37),(2,131),(5,53),(3,89),(2,137),(2,139),(7,41),(3,97),(5,59),(2,149),(13,23),(7,43),(2,151),(3,101),(5,61),(3,103),(2,157),(11,29),(3,107),(17,19),(2,163),(3,109),(7,47),(2,167),(5,67),(3,113),(11,31),(2,173),(5,71),(2,179),(2,181),(5,73),(7,53),(13,29),(3,127),(2,193),(17,23),(3,131),(5,79),(2,199),(13,31),(11,37),(3,137),(7,59),(5,83),(3,139),(7,61),(19,23),(5,89),(3,149),(11,41),(3,151),(7,67),(3,157),(11,43),(13,37),(5,97),(3,163),(17,29),(7,71),(3,167),(5,101),(7,73),(5,103),(11,47),(3,173),(17,31),(13,41),(5,107),(3,179),(3,181),(5,109),(19,29),(7,79),(13,43),(5,113),(3,191),(3,193),(7,83),(11,53),(19,31),(3,197),(3,199),(13,47),(7,89),(17,37),(3,211),(5,127),(11,59),(5,131),(23,29),(3,223),(11,61),(7,97),(3,227),(5,137),(3,229),(13,53),(5,139),(17,41),(3,233),(19,37),(7,101),(23,31),(3,239),(7,103),(3,241),(17,43),(11,67),(5,149),(13,59),(19,41),(11,71),(3,263),(13,61),(17,47),(3,269),(3,271),(19,43),(3,283),(23,37),(13,67),(3,293),(29,31),(17,53),(11,83),(3,307),(3,313),(29,37),(3,383),(31,41)]
  refine ⟨⟨firstB,?_⟩,⟨lastB,?_⟩⟩
  · unfold verifyB; decide +kernel
  · unfold verifyB; decide +kernel

lemma throughMillion (n : ℕ) (hn : 1000 < n) (hk : n ≤ 1000000) : 0 < a n := by
  obtain ⟨⟨L,hL⟩,⟨R,hR⟩⟩ := finiteCertificate
  by_cases h : n ≤ 8192
  · exact @bit_sound 8192 64 1001 n L (by decide) (by decide) hn h hL
  exact @bit_sound 1000000 708 8193 n R (by decide) (by decide) (by omega) hk hR

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
lemma largeInput (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1000000 < n) : 0 < a n := by
  obtain ⟨t,ht,htn,ht'⟩ := integerCut n 168 (by omega) (by decide)
  obtain ⟨z,hz,hzn,hz'⟩ := integerCut n 3 (by omega) (by decide)
  have htz : t ≤ z := by
    by_contra! hh
    exact hz'.not_ge ((Nat.pow_le_pow_left hh 3).trans
      ((Nat.pow_le_pow_right ht (show 3 ≤ 168 by decide)).trans htn))
  let I := range (n+1)
  let L := (I ×ˢ I ×ˢ I ×ˢ I).filter fun l =>
    let a := l.1
    let b := l.2.1
    let u := l.2.2.1
    let v := l.2.2.2
    a.Prime ∧ b.Prime ∧ a < b ∧ ¬a ∣ n ∧ ¬b ∣ n ∧ b^4 < n ∧
    b < u ∧ u ≤ 3*b ∧ u%2=1 ∧ b < v ∧ v%2=1 ∧ a*u+b*v=n
  let N := fun l : (ℕ × ℕ × ℕ × ℕ) => (l.2.2.2-l.2.1-1)/(2*l.1)+1
  let A := fun (l : (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) =>
    ((range q).filter fun i => q ∣ l.2.2.1+2*l.2.1*i) ∪
    ((range q).filter fun i => l.2.2.2 ≡ 2*l.1*i [MOD q])
  let P := fun r : ℕ => (Icc 3 r).filter Nat.Prime
  let S := fun r l => (range (N l)).filter fun i => ∀ q ∈ P r, i%q ∉ A l q
  let D := fun r => ∑ l ∈ L, (N l:ℝ) * ∏ q ∈ P r, (1-((A l q).card:ℝ)/q)
  let X := fun (s : Bool) (l : (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) =>
    if s then l.2.2.1+2*l.2.1*i else l.2.2.2-2*l.1*i
  let C := fun r => ∑ l ∈ L, ((S r l).card:ℝ)
  have hL : L.Nonempty := by
    obtain ⟨a,b,u,v,ha,hb,hab,han,hbn,h4,hu,h3,ho,hv,ho',he⟩ := chooseLine n hn
    have h1 := Nat.le_mul_of_pos_left u ha.pos
    have h2 := Nat.le_mul_of_pos_left v hb.pos
    refine ⟨(a,b,u,v),mem_filter.mpr ⟨?_,ha,hb,hab,han,hbn,h4,hu,h3,ho,hv,ho',he⟩⟩
    simp only [I,mem_product,mem_range]
    omega
  have hp : ∀ r, ∀ q ∈ P r, Nat.Prime q ∧ 3 ≤ q ∧ q ≤ r :=
    fun _ _ hq => ⟨(mem_filter.mp hq).2,mem_Icc.mp (mem_filter.mp hq).1⟩
  have hlocal : ∀ l ∈ L, (∀ q, A l q ⊆ range q) ∧
      (∀ r, ∀ q ∈ P r, (A l q).card ≤ 2) ∧ (2 ≤ t → 256*t^74 ≤ N l) := by
    rintro ⟨a,b,u,v⟩ hl
    obtain ⟨ha,hb,hab,han,hbn,h4,hu,h3,ho,hv,ho',he⟩ := (mem_filter.mp hl).2
    obtain ⟨hsub,hcard,_⟩ := lineFacts ha hb hab han hbn hu ho hv ho' he
    exact ⟨hsub,fun r q hq => hcard q (hp r q hq).1 (hp r q hq).2.1,
      fun ht' => adequateLength ha hab h4 h3 hv he ht' htn⟩
  have hD : ∀ r, 0 < D r := by
    intro r
    refine sum_pos ?_ hL
    intro l hl
    have h0 : 0 < N l := Nat.succ_pos _
    refine mul_pos (Nat.cast_pos.mpr h0) (prod_pos (s:=P r)
      (f:=fun q => (1:ℝ)-((A l q).card:ℝ)/q) ?_)
    intro q hq
    have hq3 := (hp r q hq).2.1
    have hk : ((A l q).card:ℝ) < q := by
      exact_mod_cast ((hlocal l hl).2.1 r q hq).trans_lt hq3
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hp r q hq).1.pos
    exact sub_pos.mpr ((div_lt_one hq0).mpr hk)
  have hfirst : 63/64 * D t ≤ C t := by
    unfold D C
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    by_cases h : 2 ≤ t
    · obtain ⟨hs,hm,hg⟩ := hlocal l hl
      exact firstSieve h (hp t) (fun q _ => hs q) (hm t) (hg h)
    have hem : P t = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      have := hp t q hq
      omega
    simp only [S,hem,prod_empty,mul_one,notMem_empty,IsEmpty.forall_iff,
      implies_true,filter_true,card_range]
    linarith only [Nat.cast_nonneg (α:=ℝ) (N l)]
  have hbig : 17/20 * D z < C z :=
    trackRatio (S:=C) htz hD hfirst (h₁ n t z hn htn ht' hzn hz')
  let B := (Ioc z n.sqrt).filter Nat.Prime
  let W := fun (s : Bool) (l : (ℕ × ℕ × ℕ × ℕ)) =>
    ∑ p ∈ B, (((S z l).filter fun i => p^2 ≤ X s l i ∧ p ∣ X s l i).card:ℝ)
  have hh : ∀ s, (∑ l ∈ L, W s l) ≤ 17/40 * D z := h₂ n z hn hzn hz'
  have hx : ∃ l ∈ L, W true l + W false l < ((S z l).card:ℝ) := by
    by_contra! h
    have hl : C z ≤ ∑ l ∈ L, (W true l + W false l) := sum_le_sum h
    rw [sum_add_distrib] at hl
    linarith only [hbig,hl,hh true,hh false]
  obtain ⟨⟨a,b,u,v⟩,hl,hw⟩ := hx
  obtain ⟨ha,hb,hab,han,hbn,h4,hu,h3,ho,hv,ho',he⟩ := (mem_filter.mp hl).2
  obtain ⟨_,_,hgood⟩ := lineFacts ha hb hab han hbn hu ho hv ho' he
  let x := fun i => u+2*b*i
  let y := fun i => v-2*a*i
  have hrough : ∀ i ∈ S z (a,b,u,v), ∀ f : ℕ → ℕ, f=x ∨ f=y →
      1 < f i ∧ f i ≤ n ∧ ∀ q : ℕ, q.Prime → q ≤ z → ¬q ∣ f i := by
    intro i hi f hf
    obtain ⟨hx,hy,hxy,hx',hy'⟩ := hgood z i hi
    change a*x i+b*y i=n at hxy
    change b < x i at hx
    change b < y i at hy
    have h1 : 1 < b := hb.one_lt
    have ha' : 0 < a := ha.pos
    have hb' : 0 < b := hb.pos
    rcases hf with rfl|rfl
    · exact ⟨h1.trans hx,(Nat.le_mul_of_pos_left _ ha').trans (by omega),hx'⟩
    exact ⟨h1.trans hy,(Nat.le_mul_of_pos_left _ hb').trans (by omega),hy'⟩
  obtain ⟨i,hi,hmx,hmy⟩ := spareIndex hrough hw
  obtain ⟨hx,hy,hxy,_,_⟩ := hgood z i hi
  exact (pos_iff _).mpr ⟨_,_,hxy,pair_mp ha hmx (hab.trans hx).ne,pair_mp hb hmy hy.ne⟩

theorem main : H1 → H2 → OMA.R_oeis_a282570_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases h : n ≤ 1000000
  · exact throughMillion n hn h
  exact largeInput h₁ h₂ n (lt_of_not_ge h)


end OMA.R_oeis_a282570_R1_H2_R1
