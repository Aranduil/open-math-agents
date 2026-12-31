import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H2
-- Credit: @a458312

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cedb05382e3246dd09a3a4b171f9264260b49d4/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H2.R1.H1.lean

/-!
Seven small prime powers and the last division.

Select Q = 23. Let A be twice the product of the scales on the
seven small primes, B the product of the moments, C that of the
geometric sums. Put h = C / (A - B) + 1 and D = h*A - (h*B + C).
A last prime at least 2^192 forces 0 < 2^192 * D ≤ h*A.
Only the seven bounded exponents occur in the four tasks below.
They ask for the opposite strict bound in consecutive ranges
of the least prime power.

The first-moment loss bounds every exponent from below and also
their shifted product. A second bound applies to each complementary
subset, accounting for the ranks of its powers with the large
prime put back. The tasks keep these inequalities, but need no
primality test on a reconstructed number and no eight-prime equation.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H2_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

lemma mean_cost {s : Finset ℕ} (x : ℕ → ℕ) {W P : ℕ} (h : ∀ i ∈ s,0 < x i)
    (b : W*((∏ i ∈ s,x i)+(∑ i ∈ s,∏ j ∈ s.erase i,x j)) ≤ P*(∏ i ∈ s,x i)) :
    (s.card*W)^s.card ≤ (P-W)^s.card*(∏ i ∈ s,x i) := by
  let z (i : ℕ) := ∏ j ∈ s.erase i,x j
  let U := ∏ i ∈ s,x i
  have pos : 0 < U := prod_pos h
  have sm : W*(∑ i ∈ s,z i) ≤ (P-W)*U := by
    change W*(U+(∑ i ∈ s,z i)) ≤ P*U at b
    have d := Nat.mul_le_mul_right U (show P ≤ P-W+W by omega)
    linarith only [b,d]
  have pay : (∏ i ∈ s,s.card*W*z i) ≤ ((P-W)*U)^s.card := by
    apply product_at_most_mean
    rw [← mul_sum,mul_assoc]
    exact Nat.mul_le_mul_left _ sm
  have idn : U*(∏ i ∈ s,z i)=U^s.card := by
    calc
      _ = ∏ i ∈ s,x i*z i := (prod_mul_distrib).symm
      _ = ∏ _i ∈ s,U := prod_congr rfl fun _ hi => mul_prod_erase s x hi
      _ = _ := prod_const _
  rw [prod_mul_distrib,prod_const,mul_pow (P-W) U] at pay
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos s.card)
  calc
    _ = U*((s.card*W)^s.card*(∏ i ∈ s,z i)) := by rw [← idn];ring
    _ ≤ U*((P-W)^s.card*U^s.card) := Nat.mul_le_mul_left _ pay
    _ = _ := by change _ = (P-W)^s.card*U*U^s.card;ring

/-
The product inequality and every one of its individual charges.
Here u_i = (e_i+1)(i-1). The contribution of i to the reciprocal
sum is 1/u_i, written throughout with the denominators cleared.
-/
lemma expense {s : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i)
    (tax : a*(∏ i ∈ s, (e i+1)*i^e i) ≤ b*(∏ i ∈ s, ∑ j ∈ range (e i+1), i^j*(j+1))) :
    let w := a*(∏ i ∈ s,(i-1))
    let k := b*(∏ i ∈ s, i)
    let u (i : ℕ) := (e i+1)*(i-1)
    (s.card*w)^s.card ≤ (k-w)^s.card*(∏ i ∈ s, u i) ∧
    ∀ i ∈ s, w ≤ u i*(k-w) := by
  intro w k u
  let Z (i : ℕ) := (e i+1)*i^e i
  let M (i : ℕ) := ∑ j ∈ range (e i+1), i^j*(j+1)
  let G (i : ℕ) := ∑ j ∈ range (e i+1), i^j
  let L := ∏ i ∈ s,u i
  let y (i : ℕ) := ∏ j ∈ s.erase i,u j
  have avg (i : ℕ) : M i ≤ (e i+1)*G i := by
    unfold M G
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_comm (i^j)]
      exact Nat.mul_le_mul_right _ (mem_range.mp hj)
  have cut (i : ℕ) (hi : i ∈ s) : (i-1)*M i + G i = i*Z i :=
    (local_facts.1 (p:=i) (by have := lo i hi; omega) (e i)).2
  have part (i : ℕ) (hi : i ∈ s) :
      (L+y i)*((i-1)*M i) ≤ L*(i*Z i) := by
    have idn : (e i+1)*(i-1)*y i=L := mul_prod_erase s u hi
    rw [← cut i hi]
    linarith only [Nat.mul_le_mul_left (y i*(i-1)) (avg i),
      congrArg (fun w : ℕ => w*G i) idn]
  have p (i : ℕ) (hi : i ∈ s) : (i-1)*M i ≤ i*Z i := le_of_add_le_left (cut i hi).le
  have pay := additive_loss s (fun i => (i-1)*M i) (fun i => i*Z i) y L p part
  rw [prod_mul_distrib,prod_mul_distrib] at pay
  have pos : 0 < ∏ i ∈ s, Z i := prod_pos fun i hi =>
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (by have := lo i hi;omega) _)
  have fee : w*(L+(∑ i ∈ s,y i)) ≤ k*L := by
    apply Nat.le_of_mul_le_mul_right _ pos
    change a*(∏ i ∈ s,Z i) ≤ b*(∏ i ∈ s,M i) at tax
    unfold w k
    linarith only [Nat.mul_le_mul_left ((∏ i ∈ s,(i-1))*(L+∑ i ∈ s,y i)) tax,
      Nat.mul_le_mul_left b pay]
  have up (i : ℕ) (hi : i ∈ s) : 0 < u i :=
    Nat.mul_pos (Nat.succ_pos _) (by have := lo i hi;omega)
  refine ⟨mean_cost u up fee,?_⟩
  intro i hi
  have py : 0 < y i := prod_pos fun j hj => up j (mem_erase.mp hj).2
  have z : L=u i*y i := (mul_prod_erase _ _ hi).symm
  have g : w*(L+y i) ≤ k*L :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (single_le_sum (f:=y) (fun _ _ => Nat.zero_le _) hi) L)).trans fee
  rw [z] at g
  apply Nat.le_of_mul_le_mul_right _ py
  linarith only [g,Nat.mul_le_mul_right (u i*y i) (show k ≤ k-w+w by omega)]

lemma seven_costs {s : Finset ℕ} {e : ℕ → ℕ} (form : s={5,7,11,13,17,19,23})
    (tax : 1999999999*(∏ i ∈ s,(e i+1)*i^e i) ≤
      1000000000*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    54000340343 ≤ (∏ i ∈ s,(e i+1)) ∧
    ∀ i ∈ s, 2 ≤ e i ∧ 54 ≤ (e i+1)*(i-1) := by
  have lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ 23 := by rw [form];decide +kernel
  obtain ⟨a,b⟩ := expense (fun i hi => (lo i hi).1) tax
  have f : (∏ i ∈ s,(i-1))=18247680 := by rw [form];decide +kernel
  have r : (∏ i ∈ s,i)=37182145 := by rw [form];decide +kernel
  rw [show s.card=7 by rw [form];decide +kernel,prod_mul_distrib,f,r] at a
  rw [f,r] at b
  constructor
  · by_contra! h
    have c := Nat.mul_le_mul_left ((1000000000*37182145-1999999999*18247680 : ℕ)^7)
      (Nat.mul_le_mul_right 18247680 (Nat.le_of_lt_succ h))
    exact (by decide +kernel : (1000000000*37182145-1999999999*18247680 : ℕ)^7*
        (54000340342*18247680) < (7*(1999999999*18247680))^7).not_ge (a.trans c)
  intro i hi
  have v := b i hi
  have low : 54 ≤ (e i+1)*(i-1) := by norm_num at v;omega
  have t := Nat.mul_le_mul_left (e i+1) (show i-1 ≤ 22 by have := lo i hi;omega)
  exact ⟨by omega,low⟩

/- For each prefix, keep track of the ranks of the remaining powers. -/
lemma ranked {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ 23) (big : 2^192 ≤ z) (posz : 0 < e z)
    (cut : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ i^e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*
        ∏ j ∈ (insert z s).filter (fun j => j^e j < t), j^e j)
    (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*(∏ i ∈ l,i^e i) ≤ 2^k) :
    ∀ i ∈ insert z r, i^e i ≤ (2^k)^(3*2^((insert z r).filter fun j => j^e j < i^e i).card) := by
  have ls : l ⊆ s := u ▸ subset_union_left
  have rs : r ⊆ s := u ▸ subset_union_right
  have zp : 0 < z := lt_of_lt_of_le (by decide) big
  have n : z ∉ l := fun h => by have := lo z (ls h);omega
  have dj : Disjoint l (insert z r) := disjoint_insert_right.mpr ⟨n,d⟩
  have zero : 0 ∉ insert z r := by
    intro m
    rcases mem_insert.mp m with h|h
    · omega
    have := (lo 0 (rs h)).1
    omega
  have pos (i : ℕ) (hi : i ∈ insert z r) : 0 < i^e i := by
    rcases mem_insert.mp hi with rfl|v
    · exact pow_pos zp _
    exact pow_pos (by have := lo i (rs v);omega) _
  have hr : ∃ i ∈ insert z r, z ≤ i^e i :=
    ⟨z,mem_insert_self _ _,by simpa only [pow_one] using (Nat.pow_le_pow_right zp (show 1 ≤ e z from posz))⟩
  apply (marked_size (fun i => i^e i) zero pos zp hr (by positivity : 0 < 2^k) ?_).2.2
  intro t ht
  have row : insert z s = l ∪ insert z r := by rw [← u,union_insert]
  have sub : insert z r ⊆ insert z s := by rw [row];exact subset_union_right
  obtain ⟨i,hi,ti⟩ := ht
  have c := cut t ⟨i,sub hi,ti⟩
  have f : (∏ j ∈ l.filter (fun j => j^e j < t), j^e j) ≤ (∏ i ∈ l,i^e i) :=
    prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      (fun j hj _ => show 0 < j^e j from pow_pos (by have := lo j (ls hj);omega) _)
  have h := dj.mono (filter_subset (fun j => j^e j < t) l)
    (filter_subset (fun j => j^e j < t) (insert z r))
  rw [row,filter_union,prod_union h] at c
  apply c.trans
  rw [← mul_assoc,mul_right_comm (2^133)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ f).trans b))

lemma rank_volume {s l r : Finset ℕ} {e : ℕ → ℕ} {k z : ℕ}
    (lo : ∀ i ∈ s,5 ≤ i ∧ i ≤ 23) (big : 2^192 ≤ z) (posz : 0 < e z)
    (cut : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ i^e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*
        ∏ j ∈ (insert z s).filter (fun j => j^e j < t), j^e j)
    (d : Disjoint l r) (u : l ∪ r=s)
    (b : 2^133*(∏ i ∈ l,i^e i) ≤ 2^k) :
    ((∏ i ∈ r,(e i+1))*(e z+1))*((∏ i ∈ r,(i^16).log2)*192) ≤ (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2) := by
  let f (i : ℕ) := ((insert z r).filter fun j => j^e j < i^e i).card
  have c := ranked lo big posz cut d u b
  have rs : r ⊆ s := u ▸ subset_union_right
  have fr : z ∉ r := fun v => by have := lo z (rs v);omega
  have point (i : ℕ) (hi : i ∈ r) : (e i+1)*(i^16).log2 ≤ 16*(3*k+6)*2^f i := by
    obtain ⟨hl,hu⟩ := lo i (rs hi)
    have y : i^e i ≤ (2^k)^(3*2^f i) := c _ (mem_insert_of_mem hi)
    rw [← pow_mul] at y
    have g := small_weighted_power (d:=e i) hl y
    have h : (i^16).log2 ≤ 96 := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right (b:=2)
        ((Nat.pow_le_pow_left hu 16).trans (by decide : 23^16 ≤ 2^96))).trans_eq
        (Nat.log_pow (by decide : 1 < 2) 96)
    have v : 0 < 2^f i := by positivity
    linarith only [g,h,v]
  have zbd : (e z+1)*192 ≤ (3*k+192)*2^f z := by
    have v : (2^192)^(e z) ≤ (2^k)^(3*2^f z) :=
      (Nat.pow_le_pow_left big (e z)).trans (c _ (mem_insert_self _ _))
    rw [← pow_mul,← pow_mul] at v
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
    have p : 0 < 2^f z := by positivity
    linarith only [h,p]
  have step : (∏ i ∈ r,(e i+1)*(i^16).log2) ≤ ∏ i ∈ r,16*(3*k+6)*2^f i :=
    prod_le_prod (fun _ _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum] at step
  have sum : 2*(∑ i ∈ insert z r,f i)+(insert z r).card ≤ (insert z r).card*(insert z r).card :=
    total_rank _ (fun i => i^e i)
  rw [sum_insert fr,card_insert_of_notMem fr] at sum
  have bd : f z+(∑ i ∈ r,f i) ≤ r.card*(r.card+1)/2 := by
    rw [Nat.add_mul r.card 1 (r.card+1), one_mul] at sum
    omega
  rw [mul_mul_mul_comm,mul_comm]
  apply (Nat.mul_le_mul zbd step).trans
  rw [mul_mul_mul_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bd)

/-
The minimum cannot be smaller than 19^2. The threshold at 2^133+1
forces at least one of the seven powers below that test point.
-/
lemma base_power {p d : ℕ} (hm : p ∈ ({5,7,11,13,17,19,23} : Finset ℕ))
    (h : 54 ≤ (d+1)*(p-1)) : 361 ≤ p^d := by
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide : 361 ≤ 5^13).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (by decide : 361 ≤ 7^8).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (by decide : 361 ≤ 11^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (by decide : 361 ≤ 13^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (by decide : 361 ≤ 17^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (by decide : 361 ≤ 19^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (by decide : 361 ≤ 23^2).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma bottom_ceiling {s : Finset ℕ} {z p : ℕ} {e : ℕ → ℕ}
    (big : 2^192 ≤ z) (posz : 0 < e z) (pm : p ∈ s)
    (least : ∀ i ∈ s,p^e p ≤ i^e i)
    (cut : ∀ t : ℕ, (∃ i ∈ insert z s, t ≤ i^e i) →
      t ≤ 2^133*(if z < t then z^2 else 1)*
        ∏ j ∈ (insert z s).filter (fun j => j^e j < t), j^e j) :
    p^e p ≤ 2^133 := by
  by_contra! h
  have above : z ≤ z^e z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < z by omega) (show 1 ≤ e z from posz)
  have none : ((insert z s).filter fun j => j^e j < 2^133+1)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨mem,lt⟩ := mem_filter.mp hi
    rcases mem_insert.mp mem with rfl|m
    · omega
    have := least i m
    omega
  have c := cut (2^133+1) ⟨p,mem_insert_of_mem pm,h⟩
  rw [none,prod_empty,if_neg (by omega : ¬z < 2^133+1)] at c
  omega

/- Divide the last numerator before comparing with the large-prime threshold. -/
lemma last_rounding {a b c f d z : ℕ} (pos : 0 < d)
    (diff : d=(f+1)*a-((f+1)*b+c)) (vz : z=(f*b+c-1)/d+1)
    (lo : 2^192 ≤ z) : 2^192*d ≤ (f+1)*a := by
  have sp : (f+1)*a=d+((f+1)*b+c) := by omega
  have near : z*d ≤ (f+1)*a := by
    rw [vz,Nat.succ_mul,sp]
    have w := Nat.div_mul_le_self (f*b+c-1) d
    rw [Nat.succ_mul f b]
    omega
  exact (Nat.mul_le_mul_right d lo).trans near

def H1 : Prop :=
  ∀ (e : ℕ → ℕ) (p : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert 23 t
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let a := 2*(∏ i ∈ t,Z i)
    let b := ∏ i ∈ t,M i
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let T (u : Finset ℕ) := ∏ i ∈ u,(e i+1)
    let h := C/(A-B)+1
    let D := h*A-(h*B+C)
    (p ∈ s ∧ (∀ i ∈ s,p^e p ≤ i^e i) ∧ 361 ≤ p^e p ∧ p^e p < 2^41) →
    (e 23 = 23*b/(22*(23*b-22*a))-1 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ 2 ≤ h ∧ h ≤ 568 ∧
      54000340343 ≤ T s ∧ T s*h ≤ 2^79) →
    (∀ (l r : Finset ℕ) (k : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^k →
      T r*h*((∏ i ∈ r,(i^16).log2)*192) ≤
        (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2)) →
    h*A < 2^192*D

def H2 : Prop :=
  ∀ (e : ℕ → ℕ) (p : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert 23 t
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let a := 2*(∏ i ∈ t,Z i)
    let b := ∏ i ∈ t,M i
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let T (u : Finset ℕ) := ∏ i ∈ u,(e i+1)
    let h := C/(A-B)+1
    let D := h*A-(h*B+C)
    (p ∈ s ∧ (∀ i ∈ s,p^e p ≤ i^e i) ∧ 2^41 ≤ p^e p ∧ p^e p < 2^54) →
    (e 23 = 23*b/(22*(23*b-22*a))-1 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ 2 ≤ h ∧ h ≤ 568 ∧
      54000340343 ≤ T s ∧ T s*h ≤ 2^79) →
    (∀ (l r : Finset ℕ) (k : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^k →
      T r*h*((∏ i ∈ r,(i^16).log2)*192) ≤
        (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2)) →
    h*A < 2^192*D

def H3 : Prop :=
  ∀ (e : ℕ → ℕ) (p : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert 23 t
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let a := 2*(∏ i ∈ t,Z i)
    let b := ∏ i ∈ t,M i
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let T (u : Finset ℕ) := ∏ i ∈ u,(e i+1)
    let h := C/(A-B)+1
    let D := h*A-(h*B+C)
    (p ∈ s ∧ (∀ i ∈ s,p^e p ≤ i^e i) ∧ 2^54 ≤ p^e p ∧ p^e p < 2^67) →
    (e 23 = 23*b/(22*(23*b-22*a))-1 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ 2 ≤ h ∧ h ≤ 568 ∧
      54000340343 ≤ T s ∧ T s*h ≤ 2^79) →
    (∀ (l r : Finset ℕ) (k : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^k →
      T r*h*((∏ i ∈ r,(i^16).log2)*192) ≤
        (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2)) →
    h*A < 2^192*D

def H4 : Prop :=
  ∀ (e : ℕ → ℕ) (p : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert 23 t
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let a := 2*(∏ i ∈ t,Z i)
    let b := ∏ i ∈ t,M i
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let T (u : Finset ℕ) := ∏ i ∈ u,(e i+1)
    let h := C/(A-B)+1
    let D := h*A-(h*B+C)
    (p ∈ s ∧ (∀ i ∈ s,p^e p ≤ i^e i) ∧ 2^67 ≤ p^e p ∧ p^e p ≤ 2^133) →
    (e 23 = 23*b/(22*(23*b-22*a))-1 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ 2 ≤ h ∧ h ≤ 568 ∧
      54000340343 ≤ T s ∧ T s*h ≤ 2^79) →
    (∀ (l r : Finset ℕ) (k : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^k →
      T r*h*((∏ i ∈ r,(i^16).log2)*192) ≤
        (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2)) →
    h*A < 2^192*D

lemma dispatch (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
  ∀ (e : ℕ → ℕ) (p : ℕ),
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let s := insert 23 t
    let Z (i : ℕ) := (e i+1)*i^e i
    let M (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
    let G (i : ℕ) := ∑ j ∈ range (e i+1),i^j
    let a := 2*(∏ i ∈ t,Z i)
    let b := ∏ i ∈ t,M i
    let A := 2*(∏ i ∈ s,Z i)
    let B := ∏ i ∈ s,M i
    let C := ∏ i ∈ s,G i
    let T (u : Finset ℕ) := ∏ i ∈ u,(e i+1)
    let h := C/(A-B)+1
    let D := h*A-(h*B+C)
    (p ∈ s ∧ (∀ i ∈ s,p^e p ≤ i^e i) ∧ 361 ≤ p^e p ∧ p^e p ≤ 2^133) →
    (e 23 = 23*b/(22*(23*b-22*a))-1 ∧
      ∀ i ∈ s,2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1)) →
    (B < A ∧ 39999999999*A ≤ 40000000000*B ∧ 0 < D ∧ 2 ≤ h ∧ h ≤ 568 ∧
      54000340343 ≤ T s ∧ T s*h ≤ 2^79) →
    (∀ (l r : Finset ℕ) (k : ℕ), Disjoint l r → l ∪ r=s → 2^133*(∏ i ∈ l,i^e i) ≤ 2^k →
      T r*h*((∏ i ∈ r,(i^16).log2)*192) ≤
        (3*k+192)*(16*(3*k+6))^r.card*2^(r.card*(r.card+1)/2)) →
    h*A < 2^192*D := by
  intro e p t s Z M G a b A B C T h D small exps size price
  obtain ⟨m,u,v,w⟩ := small
  rcases lt_or_ge (p^e p) (2^41) with h₁'|h₁'
  · exact h₁ e p ⟨m,u,v,h₁'⟩ exps size price
  rcases lt_or_ge (p^e p) (2^54) with h₂'|h₂'
  · exact h₂ e p ⟨m,u,h₁',h₂'⟩ exps size price
  rcases lt_or_ge (p^e p) (2^67) with h₃'|h₃'
  · exact h₃ e p ⟨m,u,h₂',h₃'⟩ exps size price
  exact h₄ e p ⟨m,u,h₃',w⟩ exps size price

set_option maxHeartbeats 4200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1.H2
  intro M G Z e t a b c j fit Q v A B C F D P z s far row data _ cut caps _
  let u := insert 23 t
  have form : u={5,7,11,13,17,19,23} := by
    ext i
    simp only [u,t,mem_insert,mem_singleton,or_assoc,or_comm]
  have low : ∀ i ∈ u,5 ≤ i ∧ i ≤ 23 := by rw [form];decide +kernel
  have qe : Q = 23 := far.1
  have whole : s=insert z u := by unfold s u;rw [qe]
  have hz : z ∈ s := whole ▸ mem_insert_self _ _
  have sub : u ⊆ s := by rw [whole];exact subset_insert _ _
  have fresh : z ∉ u := fun h => far.2.not_gt ((low z h).2.trans_lt (by decide))
  have posz := (data.2.1 z hz).2.2
  have price (y : ℕ) (g : ∃ i ∈ insert z u,y ≤ i^e i) :
      y ≤ 2^133*(if z < y then z^2 else 1)*
        ∏ i ∈ (insert z u).filter (fun i => i^e i < y),i^e i := by
    rw [← whole] at g ⊢
    exact (cut y g).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ caps.1))
  have ve : e 23=v := qe ▸ row.1
  have last : e z=F := row.2.1
  have first : e 23 = 23*b/(22*(23*b-22*a))-1 := by rw [ve];unfold v;rw [qe]
  have na : 23 ∉ t := by unfold t;decide
  have aa : 2*(∏ i ∈ u,Z i (e i))=A := by
    unfold u A a
    rw [prod_insert na,qe,ve]
    ring
  have bb : (∏ i ∈ u,M i (e i))=B := by
    unfold u B b
    rw [prod_insert na,qe,ve,mul_comm]
  have cc : (∏ i ∈ u,G i (e i))=C := by
    unfold u C c
    rw [prod_insert na,qe,ve,mul_comm]
  have sharp : 39999999999*A ≤ 40000000000*B := row.2.2.2.2.2.2
  have tax : 1999999999*(∏ i ∈ u,(e i+1)*i^e i) ≤
      1000000000*(∏ i ∈ u,∑ j ∈ range (e i+1),i^j*(j+1)) := by
    change 1999999999*(∏ i ∈ u,Z i (e i)) ≤ 1000000000*(∏ i ∈ u,M i (e i))
    rw [bb]
    omega
  obtain ⟨many,indiv⟩ := seven_costs form tax
  have ub : (∏ i ∈ u,(e i+1))*(F+1) ≤ 2^79 := by
    have cap := caps.2.1
    rw [whole,prod_insert fresh,last,mul_comm] at cap
    exact cap
  have expz : 2 ≤ F+1 ∧ F+1 ≤ 568 := by
    have := caps.2.2.1
    omega
  have exps (i : ℕ) (hi : i ∈ u) : 2 ≤ e i ∧ e i ≤ 22085 ∧ 54 ≤ (e i+1)*(i-1) :=
    ⟨(indiv i hi).1,caps.2.2.2.2.1 i (sub hi),(indiv i hi).2⟩
  have nonempty : u.Nonempty := ⟨23,mem_insert_self _ _⟩
  obtain ⟨p,hp,le⟩ := exists_min_image u (fun i => i^e i) nonempty
  have bot := base_power (form ▸ hp) (indiv p hp).2
  have up := bottom_ceiling far.2 posz hp le price
  have large := last_rounding (a:=A) (b:=B) (c:=C) (f:=F) (d:=D)
    row.2.2.2.1 rfl rfl far.2
  have ans := dispatch h₁ h₂ h₃ h₄ e p ⟨hp,le,bot,up⟩ ⟨first,exps⟩
  dsimp only at ans
  rw [show (2*(∏ i ∈ insert 23 t,Z i (e i)))=A from aa,
    show (∏ i ∈ insert 23 t,M i (e i))=B from bb,show (∏ i ∈ insert 23 t,G i (e i))=C from cc] at ans
  refine large.not_gt (ans ⟨row.2.2.1,sharp,row.2.2.2.1,expz.1,expz.2,many,ub⟩ ?_)
  intro l r k d w x
  have cost := rank_volume low far.2 posz price d w x
  rw [last] at cost
  exact cost

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H2_R1_H2_R1
