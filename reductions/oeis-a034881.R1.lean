import OMAStatements.S_oeis_a034881
import Mathlib

/-!
# A sieve with centered local factors for A034881

Source: https://oeis.org/A034881. The desk asks for unconditional
continuation. The residue involution was also noted by @izislesar.
Here the local estimate keeps even the exceptional pairs with xy+1=p.
-/

namespace OMA.R_oeis_a034881_R1

open Finset OMA.S_oeis_a034881
open scoped Classical
noncomputable section

private def clique (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 0 < x) ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.Prime (x*y+1)

private def used (A : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  (A.image fun x : ℕ => (x : ZMod p)).erase 0

private def banned (A : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  (used A p).image fun r => -r⁻¹

private def density (A : Finset ℕ) (p : ℕ) : ℝ :=
  1 - ((banned A p).card : ℝ) / p

private def ok (A : Finset ℕ) (p m : ℕ) : ℝ :=
  if (m : ZMod p) ∈ banned A p then 0 else 1

private def fluct (A : Finset ℕ) (p m : ℕ) := ok A p m - density A p

private def mainTerm (A P : Finset ℕ) (X : ℕ) : ℝ := X * ∏ p ∈ P, density A p

private def term (A P : Finset ℕ) (X : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ p ∈ P \ S, density A p) *
    ∑ i ∈ range X, ∏ p ∈ S, fluct A p (X+1+i)

private def large (P : Finset ℕ) (D : ℕ) :=
  (P.powerset.erase ∅).filter fun S => D < ∏ p ∈ S, p

private def lower (k p : ℕ) : ℝ :=
  if p ≤ 2*k then 1/8 else 1 - (k : ℝ) / p

private def bench (k : ℕ) (P : Finset ℕ) (X : ℕ) : ℝ :=
  X * ∏ p ∈ P, lower k p

private def primes (A : Finset ℕ) (X : ℕ) :=
  (Icc 2 (Nat.sqrt (2*X*A.sup id + 1))).filter Nat.Prime

private def cost (k : ℕ) (P : Finset ℕ) (D : ℕ) : ℝ :=
  D * ∏ p ∈ P, (1 + (2:ℝ)*k / p)

/-- Local allowance independent of the number of previous terms. -/
def H1 : Prop := ∀ A : Finset ℕ, clique A → ∀ p : ℕ, Nat.Prime p →
  p ≤ 8 * (p - (banned A p).card)

/-- Total error from periods at most D, via a complete absolute moment. -/
def H2 : Prop := ∀ A P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ X D : ℕ,
  |(∑ i ∈ range X, ∏ p ∈ P, ok A p (X+1+i)) - mainTerm A P X -
    (∑ S ∈ large P D, term A P X S)| ≤ cost A.card P D

/-- A one-sided correlation estimate on long periods only. -/
def H3 : Prop := ∀ n : ℕ, let A := (range (n+1)).image a
  clique A → ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ X D : ℕ, B < X ∧ D^4 ≤ X^3 ∧ X^3 < (D+1)^4 ∧
    let P := primes A X
    (2 * δ - 1) * mainTerm A P X < ∑ S ∈ large P D, term A P X S

section Local

private lemma forbidden {A : Finset ℕ} {p : ℕ} (hp : p.Prime) (r : ZMod p) :
    r ∈ banned A p ↔ ∃ x ∈ A, r * (x : ZMod p) + 1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨nz,himg⟩ := mem_erase.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp himg
    exact ⟨x,hx,by rw [neg_mul, inv_mul_cancel₀ nz,neg_add_cancel]⟩
  · rintro ⟨x,hx,h⟩
    have nz : (x : ZMod p) ≠ 0 := by
      intro e
      simp [e] at h
    refine mem_image.mpr ⟨(x : ZMod p),mem_erase.mpr
      ⟨nz,mem_image_of_mem (fun x : ℕ => (x : ZMod p)) hx⟩,?_⟩
    apply mul_right_cancel₀ nz
    rw [neg_mul,inv_mul_cancel₀ nz]
    exact (eq_neg_of_add_eq_zero_left h).symm

private lemma few_roots (p : ℕ) [Fact p.Prime] :
    ∃ F : Finset (ZMod p), F.card ≤ 2 ∧ ∀ r : ZMod p, r*r+1 = 0 → r ∈ F := by
  by_cases ex : ∃ r : ZMod p, r*r+1 = 0
  · obtain ⟨r,h⟩ := ex
    refine ⟨{r,-r},by simpa using (card_insert_le r ({-r} : Finset (ZMod p))),?_⟩
    intro s hs
    have e : (s-r)*(s+r) = 0 := by
      linear_combination hs - h
    rcases mul_eq_zero.mp e with e|e
    · simp [sub_eq_zero.mp e]
    · simp [eq_neg_of_add_eq_zero_left e]
  · exact ⟨∅,by simp,fun r h => (ex ⟨r,h⟩).elim⟩

theorem H1_holds : H1 := by
  intro A ha p hp
  let : Fact p.Prime := ⟨hp⟩
  let U := used A p
  let B := banned A p
  have bu : B.card ≤ U.card := card_image_le
  have ub : (U ∪ B).card ≤ p-1 := by
    have sub : U ∪ B ⊆ univ.erase 0 := by
      intro r hr
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rcases mem_union.mp hr with h|h
      · exact (mem_erase.mp h).1
      · obtain ⟨x,_,hx⟩ := (forbidden hp r).mp h
        rintro rfl
        simp at hx
    simpa [card_erase_of_mem, ZMod.card] using card_le_card sub
  obtain ⟨F,hF,root⟩ := few_roots p
  let T := (Icc 1 (p/2)).image (fun x : ℕ => (x : ZMod p))
  have sub : U ∩ B ⊆ insert ((p-1 : ℕ) : ZMod p) (T ∪ F) := by
    intro r hr
    obtain ⟨hu,hb⟩ := mem_inter.mp hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
    obtain ⟨y,hy,h⟩ := (forbidden hp _).mp hb
    by_cases same : x = y
    · subst y
      exact mem_insert_of_mem (mem_union_right _ (root _ h))
    have d : p ∣ x*y+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
    have e := ((Nat.dvd_prime (ha.2 x hx y hy same)).mp d).resolve_left hp.ne_one
    have py := ha.1 y hy
    by_cases one : y = 1
    · have : x = p-1 := by rw [one,mul_one] at e; omega
      rw [this]; exact mem_insert_self _ _
    have le := Nat.mul_le_mul_left x (show 2 ≤ y by omega)
    exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
      ⟨x,mem_Icc.mpr ⟨ha.1 x hx,by omega⟩,rfl⟩))
  have t : T.card ≤ p/2 := card_image_le.trans (by rw [Nat.card_Icc];omega)
  have i := (card_le_card sub).trans (card_insert_le _ _)
  have u := card_union_le T F
  have v := card_union_add_card_inter U B
  have w : B.card ≤ (U ∪ B).card := card_le_card subset_union_right
  change p ≤ 8 * (p-B.card)
  have := hp.two_le
  omega

end Local

section Periods

private lemma limits (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ density A p ∧ density A p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have b : (banned A p).card ≤ p := by
    simpa [ZMod.card] using card_le_univ (banned A p)
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  exact ⟨sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast b)),sub_le_self _ (by positivity)⟩

private lemma fiber (A : Finset ℕ) {p Q : ℕ} (hp : p.Prime)
    (co : p.Coprime Q) (c : ℕ) :
    (∑ i ∈ range p, fluct A p (c+Q*i)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := fun i : ℕ => ((c+Q*i : ℕ) : ZMod p)
  have inj : Set.InjOn F (↑(range p) : Set ℕ) := by
    intro i hi j hj h
    have e := (ZMod.natCast_eq_natCast_iff _ _ p).mp h
    have r := (e.add_left_cancel' c).cancel_left_of_coprime co
    unfold Nat.ModEq at r
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at r
  have all : (range p).image F = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj,card_range,ZMod.card]
  have hits : (∑ i ∈ range p, if F i ∈ banned A p then (1:ℝ) else 0) =
      (banned A p).card := by
    rw [← sum_image (f := fun x => if x ∈ banned A p then (1:ℝ) else 0) inj,all]
    simp
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have e (i : ℕ) : fluct A p (c+Q*i) = (banned A p).card / (p:ℝ) -
      (if F i ∈ banned A p then 1 else 0) := by
    unfold fluct density ok F
    split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,hits,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne',sub_self]

private lemma weight_fiber (A : Finset ℕ) {p Q : ℕ} (hp : p.Prime)
    (co : p.Coprime Q) (c : ℕ) :
    (∑ i ∈ range p, |fluct A p (c+Q*i)|) ≤ 2 * (A.card : ℝ) := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have le : (banned A p).card ≤ A.card :=
    card_image_le.trans (card_erase_le.trans card_image_le)
  have h (i : ℕ) : |fluct A p (c+Q*i)| ≤
      2 * ((banned A p).card : ℝ) / p - fluct A p (c+Q*i) := by
    have b : (0:ℝ) ≤ (banned A p).card / p := by positivity
    rw [mul_div_assoc]
    unfold fluct ok density
    split <;> rw [abs_le] <;> constructor <;> linarith
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_sub_distrib, fiber A hp co, sub_zero, sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ pos.ne']
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)

private lemma blocks (p Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*Q), f i) = ∑ j ∈ range Q, ∑ i ∈ range p, f (j+Q*i) := by
  rw [← sum_product']
  refine sum_bij' (fun n _ => (n%Q,n/Q)) (fun z _ => z.1+Q*z.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).mpr (mem_range.mp hn))⟩
  · rintro ⟨j,i⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    have h1 := mem_range.mp a
    have h2 := Nat.mul_le_mul_right Q (mem_range.mp b)
    dsimp at *
    rw [Nat.succ_mul] at h2
    rw [mem_range,mul_comm Q i]
    omega
  · intro n _; exact Nat.mod_add_div _ _
  · rintro ⟨j,i⟩ h
    have a : j < Q := mem_range.mp (mem_product.mp h).1
    simp [Nat.add_mul_div_left _ _ hQ,Nat.mod_eq_of_lt a,Nat.div_eq_of_lt a]
  · intro n _; simp only [Nat.mod_add_div]

/-- A complete period of any nonempty centered interaction contributes zero. -/
theorem full_period (A S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (c : ℕ) :
    (∑ i ∈ range (∏ p ∈ S, p), ∏ p ∈ S, fluct A p (c+i)) = 0 := by
  obtain ⟨p,hpS⟩ := hs
  let T := S.erase p
  let Q := ∏ q ∈ T, q
  have pt : ∀ q ∈ T, Nat.Prime q := fun q h => hp q (mem_erase.mp h).2
  have hQ : 0 < Q := prod_pos (fun q h => (pt q h).pos)
  have cp : p.Coprime Q := Nat.Coprime.prod_right fun q h =>
    (Nat.coprime_primes (hp p hpS) (pt q h)).mpr (mem_erase.mp h).1.symm
  have d : (∏ q ∈ S, q) = p*Q := (mul_prod_erase S (fun q => q) hpS).symm
  rw [d,blocks _ _ hQ]
  apply sum_eq_zero
  intro j _
  have fact (i : ℕ) : (∏ q ∈ S, fluct A q (c+(j+Q*i))) =
      fluct A p (c+j+Q*i) * ∏ q ∈ T, fluct A q (c+j) := by
    rw [← mul_prod_erase S (fun q => fluct A q (c+(j+Q*i))) hpS,← add_assoc]
    congr 1
    apply prod_congr rfl
    intro q h
    have e : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_prod_of_mem (fun q => q) h)
    simp [fluct,ok,e]
  simp_rw [fact]
  rw [← sum_mul,fiber A (hp p hpS) cp,zero_mul]

theorem absolute_period (A S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (c : ℕ) :
    (∑ i ∈ range (∏ p ∈ S, p), |∏ p ∈ S, fluct A p (c+i)|) ≤
      ∏ _p ∈ S, (2:ℝ) * A.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hn ih =>
    let Q := ∏ q ∈ T, q
    have pt : ∀ q ∈ T, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    have pp := hp p (mem_insert_self _ _)
    have hQ : 0 < Q := prod_pos (fun q h => (pt q h).pos)
    have cp : p.Coprime Q := Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes pp (pt q h)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hn,blocks _ _ hQ,prod_insert hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih pt) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have fact (i : ℕ) : (∏ q ∈ insert p T, fluct A q (c+(j+Q*i))) =
        fluct A p (c+j+Q*i) * ∏ q ∈ T, fluct A q (c+j) := by
      rw [prod_insert hn,← add_assoc]
      congr 1
      apply prod_congr rfl
      intro q h
      have e : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        (dvd_prod_of_mem (fun q => q) h)
      simp [fluct,ok,e]
    simp_rw [fact,abs_mul]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_fiber A pp cp _) (abs_nonneg _)

private lemma remainder (A S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (X c : ℕ) :
    |∑ i ∈ range X, ∏ p ∈ S, fluct A p (c+i)| ≤ ∏ _p ∈ S, (2:ℝ) * A.card := by
  let Q := ∏ p ∈ S, p
  have hQ : 0 < Q := prod_pos fun p h => (hp p h).pos
  induction X using Nat.strong_induction_on generalizing c with
  | h X ih =>
    by_cases lt : X < Q
    · refine le_trans (abs_sum_le_sum_abs _ _) ?_
      exact (sum_le_sum_of_subset_of_nonneg (range_mono lt.le)
        (fun _ _ _ => abs_nonneg _)).trans (absolute_period A S hp c)
    · have eq : X = Q + (X-Q) := by omega
      conv => lhs; arg 1; arg 1; arg 1; rw [eq]
      rw [sum_range_add,full_period A S hp hs,zero_add]
      simp_rw [← add_assoc]
      exact ih (X-Q) (by omega) (c+Q)

private lemma term_bound (A P S : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : S.Nonempty) (sub : S ⊆ P) (X : ℕ) :
    |term A P X S| ≤ ∏ _p ∈ S, (2:ℝ) * A.card := by
  have h (p : ℕ) (h : p ∈ P \ S) := limits A (hp p (mem_sdiff.mp h).1)
  unfold term
  rw [abs_mul,abs_of_nonneg (prod_nonneg fun p m => (h p m).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one (fun p m => (h p m).1)
    (fun p m => (h p m).2))).trans (remainder A S (fun p m => hp p (sub m)) hs _ _)

theorem expansion (A P : Finset ℕ) (X : ℕ) :
    (∑ i ∈ range X, ∏ p ∈ P, ok A p (X+1+i)) =
      mainTerm A P X + ∑ S ∈ P.powerset.erase ∅, term A P X S := by
  have e (i : ℕ) : (∏ p ∈ P, ok A p (X+1+i)) =
      ∑ S ∈ P.powerset, (∏ p ∈ P \ S, density A p) *
        ∏ p ∈ S, fluct A p (X+1+i) := by
    have h (p : ℕ) : ok A p (X+1+i) = fluct A p (X+1+i) + density A p :=
      (sub_add_cancel _ _).symm
    simp_rw [h]
    rw [prod_add]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ S ∈ P.powerset, term A P X S) = _
  rw [← add_sum_erase _ _ (show ∅ ∈ P.powerset by simp)]
  congr 1
  simp [term,mainTerm,mul_comm]

theorem H2_holds : H2 := by
  intro A P hp X D
  let V := P.powerset.erase ∅
  let B := V.filter fun S => ¬ D < ∏ p ∈ S, p
  have props {S : Finset ℕ} (h : S ∈ B) :
      S.Nonempty ∧ S ⊆ P ∧ (∏ p ∈ S, p) ≤ D := by
    obtain ⟨m,d⟩ := mem_filter.mp h
    obtain ⟨n,t⟩ := mem_erase.mp m
    exact ⟨nonempty_iff_ne_empty.mpr n,mem_powerset.mp t,le_of_not_gt d⟩
  have bound : |∑ S ∈ B, term A P X S| ≤ cost A.card P D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold cost
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show B ⊆ P.powerset from fun S h => mem_powerset.mpr (props h).2.1)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun S h => ?_
    obtain ⟨ne,sub,le⟩ := props h
    refine (term_bound A P S hp ne sub X).trans ?_
    rw [prod_const_one,mul_one,prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, (p : ℝ) :=
      prod_pos fun p m => by exact_mod_cast (hp p (sub m)).pos
    have l : (∏ p ∈ S, (p : ℝ)) ≤ D := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr le
    rw [← mul_div_assoc, le_div_iff₀ pos,mul_comm]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  have e : (∑ S ∈ large P D, term A P X S) + (∑ S ∈ B, term A P X S) =
      ∑ S ∈ V, term A P X S := sum_filter_add_sum_filter_not _ _ _
  rw [expansion,← e,add_sub_cancel_left,add_sub_cancel_left]
  exact bound

end Periods

section Growth

private def fac (k p : ℕ) : ℝ := 1 + 64*(k:ℝ)/p

private lemma compare (k p : ℕ) (hp : 0 < p) :
    1 + (2:ℝ)*k/p ≤ fac k p * lower k p := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  unfold lower fac
  split
  · next h =>
    have h' : (p:ℝ) ≤ 2*k := by exact_mod_cast h
    field_simp
    linarith
  · next h =>
    have h' : 2*(k:ℝ) < p := by exact_mod_cast lt_of_not_ge h
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h'.le (Nat.cast_nonneg (α := ℝ) k)]

private lemma fac_bound {N k p : ℕ} (hp : p.Prime) (le : p ≤ N)
    (high : Real.exp (1024*(k:ℝ)) ≤ p) :
    (fac k p ^ 8)^N ≤ (p:ℝ) ^ N.factorial.factorization p := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have half : N ≤ 2*(N/p)*p := by
    have h := Nat.lt_mul_div_succ N hp.pos
    have t := Nat.mul_le_mul_left p (Nat.div_pos le hp.pos)
    nlinarith
  have low : N/p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
    simpa using (single_le_sum (f := fun i => N / p^i) (s := Ico 1 (Nat.log p N + 2))
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
  have e : (N : ℝ) ≤ 2*((N/p : ℕ) : ℝ)*p := by exact_mod_cast half
  have f : fac k p ≤ Real.exp (64*(k:ℝ)/p) := by
    rw [fac, add_comm]
    exact Real.add_one_le_exp _
  have f0 : 0 ≤ fac k p := by unfold fac; positivity
  calc
    _ ≤ (Real.exp (64*(k:ℝ)/p) ^ 8)^N :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ f0 f 8) N
    _ ≤ Real.exp (1024*(k:ℝ)) ^ (N/p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ (p:ℝ) ^ (N/p) := pow_le_pow_left₀ (by positivity) high _
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) low

private lemma tail (N k : ℕ) (hn : 0 < N) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ N ∧ Real.exp (1024*(k:ℝ)) ≤ p) :
    (∏ p ∈ P, fac k p)^8 ≤ N := by
  have sub : P ⊆ N.factorial.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨(hp p h).1,Nat.dvd_factorial (hp p h).1.pos
      (hp p h).2.1, N.factorial_ne_zero⟩
  have nonneg (p : ℕ) : 0 ≤ fac k p := by unfold fac; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [← prod_pow,← prod_pow]
  calc
    _ ≤ ∏ p ∈ P, (p:ℝ)^N.factorial.factorization p :=
      prod_le_prod (by intros; positivity) fun p h =>
        fac_bound (hp p h).1 (hp p h).2.1 (hp p h).2.2
    _ ≤ ∏ p ∈ N.factorial.primeFactors, (p:ℝ)^N.factorial.factorization p := by
      refine prod_le_prod_of_subset_of_one_le sub (by intros; positivity) ?_
      intro p h _
      exact one_le_pow₀ (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt.le)
    _ = (N.factorial : ℝ) := by
      have eq := congrArg (fun n : ℕ => (n:ℝ))
        (Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero)
      simpa only [Nat.cast_prod,Nat.cast_pow] using eq.symm
    _ ≤ _ := by exact_mod_cast Nat.factorial_le_pow N


private lemma eventual_cost (k : ℕ) (δ : ℝ) (s : 0 < δ) : ∃ B : ℕ, ∀ X ≥ B, ∀ D : ℕ, D^4 ≤ X^3 →
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ≤ 2*X) →
    cost k P D ≤ δ * bench k P X := by
  obtain ⟨R,hR⟩ := exists_nat_gt (Real.exp (1024*(k:ℝ)))
  let C := ∏ p ∈ range R, fac k p
  have f (p : ℕ) : 1 ≤ fac k p := by unfold fac; exact le_add_of_nonneg_right (by positivity)
  have c : 0 ≤ C := prod_nonneg fun p _ => zero_le_one.trans (f p)
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C^8 / (δ)^8)
  refine ⟨B+1,?_⟩
  intro X hx D hd P hp
  have xpos : 0 < X := by omega
  let T := P.filter fun p => R ≤ p
  have sub : T ⊆ P := filter_subset _ _
  have ht : (∏ p ∈ T, fac k p)^8 ≤ (2*X : ℝ) := by
    have u : ∀ p ∈ T, Nat.Prime p ∧ p ≤ 2*X ∧ Real.exp (1024*(k:ℝ)) ≤ p := by
      intro p h
      obtain ⟨h,r⟩ := mem_filter.mp h
      exact ⟨(hp p h).1,(hp p h).2,hR.le.trans (Nat.cast_le.mpr r)⟩
    simpa using tail (2*X) k (by omega) T u
  have hs : (∏ p ∈ P \ T, fac k p) ≤ C := by
    apply prod_le_prod_of_subset_of_one_le _ (fun p _ => zero_le_one.trans (f p))
      (fun p _ _ => f p)
    intro p h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact mem_range.mpr (lt_of_not_ge fun h => n (mem_filter.mpr ⟨m,h⟩))
  have bound : (D:ℝ) * (∏ p ∈ P, fac k p) ≤ δ * X := by
    have hD : (D:ℝ)^8 ≤ (X:ℝ)^6 := by
      have d : (D:ℝ)^4 ≤ (X:ℝ)^3 := by exact_mod_cast hd
      simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) d 2
    have big : 2*C^8 ≤ (X:ℝ)*(δ)^8 := by
      apply (div_le_iff₀ (by positivity)).mp
      exact hB.le.trans (Nat.cast_le.mpr (by omega))
    have pos (V : Finset ℕ) : 0 ≤ ∏ p ∈ V, fac k p :=
      prod_nonneg fun p _ => zero_le_one.trans (f p)
    rw [← prod_sdiff sub]
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (mul_nonneg (pos _) (pos _)))
      (by positivity) (by decide : 8 ≠ 0)).mp
    rw [mul_pow,mul_pow]
    calc
      _ ≤ (X:ℝ)^6 * (C^8 * (2*X)) :=
        mul_le_mul hD (mul_le_mul (pow_le_pow_left₀ (pos _) hs _) ht
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2*C^8) * (X:ℝ)^7 := by ring
      _ ≤ ((X:ℝ)*(δ)^8) * X^7 := mul_le_mul_of_nonneg_right big (by positivity)
      _ = _ := by ring
  have nn (p : ℕ) (m : p ∈ P) : 0 ≤ lower k p := by
    unfold lower
    split
    · norm_num
    · next h =>
      have pp : (0:ℝ) < p := by exact_mod_cast (hp p m).1.pos
      exact sub_nonneg.mpr ((div_le_one pp).mpr (by exact_mod_cast (show k ≤ p by omega)))
  unfold cost bench
  calc
    _ ≤ (D:ℝ) * ∏ p ∈ P, fac k p * lower k p := by
      exact mul_le_mul_of_nonneg_left (prod_le_prod (by intros; positivity)
        (fun p h => compare k p (hp p h).1.pos)) (by positivity)
    _ = (D * (∏ p ∈ P, fac k p)) * ∏ p ∈ P, lower k p := by
      rw [prod_mul_distrib,mul_assoc]
    _ ≤ (δ * X) * ∏ p ∈ P, lower k p :=
      mul_le_mul_of_nonneg_right bound (prod_nonneg nn)
    _ = _ := by rw [mul_assoc]

end Growth
section Finish

private lemma allowance (h1 : H1) (A : Finset ℕ) (ha : clique A)
    {p : ℕ} (hp : p.Prime) : 0 < lower A.card p ∧ lower A.card p ≤ density A p := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := h1 A ha p hp
  have le : (banned A p).card ≤ A.card :=
    card_image_le.trans ((card_erase_le).trans card_image_le)
  unfold lower density
  split
  · have pp := hp.pos
    have bound : 8*(banned A p).card ≤ 7*p := by omega
    have real : 8*((banned A p).card : ℝ) ≤ 7*p := by exact_mod_cast bound
    refine ⟨by norm_num,?_⟩
    field_simp
    linarith
  · next gt =>
    have s : (A.card : ℝ) < p := by exact_mod_cast (show A.card < p by omega)
    exact ⟨sub_pos.mpr ((div_lt_one pos).mpr s),
      sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) pos.le) _⟩

theorem benchmark (h1 : H1) (A P : Finset ℕ) (ha : clique A)
    (hp : ∀ p ∈ P, Nat.Prime p) (X : ℕ) : bench A.card P X ≤ mainTerm A P X := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact prod_le_prod (fun p m => (allowance h1 A ha (hp p m)).1.le)
    (fun p m => (allowance h1 A ha (hp p m)).2)

/-- Arbitrarily small relative error for the short periods of a fixed clique. The bound holds uniformly
over all choices of the sieve set inside the indicated prime range. -/
theorem negligible (h1 : H1) (A : Finset ℕ) (ha : clique A) (δ : ℝ) (s : 0 < δ) :
    ∃ B : ℕ, ∀ X ≥ B, ∀ D : ℕ, D^4 ≤ X^3 →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ≤ 2*X) →
      cost A.card P D ≤ δ * mainTerm A P X := by
  obtain ⟨B,h⟩ := eventual_cost A.card δ s
  refine ⟨B,?_⟩
  intro X hx D hd P hp
  exact (h X hx D hd P hp).trans (mul_le_mul_of_nonneg_left
    (benchmark h1 A P ha (fun p m => (hp p m).1) X) s.le)

private lemma extract (A : Finset ℕ) (ha : clique A) (X : ℕ)
    (hit : 0 < ∑ i ∈ range X, ∏ p ∈ primes A X, ok A p (X+1+i)) :
    ∃ m : ℕ, X < m ∧ ∀ x ∈ A, Nat.Prime (m*x+1) := by
  have ex : ∃ i ∈ range X, 0 < ∏ p ∈ primes A X, ok A p (X+1+i) := by
    by_contra! h
    exact hit.not_ge (sum_nonpos h)
  obtain ⟨i,hi,good⟩ := ex
  have low := mem_range.mp hi
  let m := X+1+i
  have bounds : X < m ∧ m ≤ 2*X := by unfold m; omega
  refine ⟨m,bounds.1,?_⟩
  intro x hx
  by_contra notpr
  let p := (m*x+1).minFac
  have big : 1 < m*x+1 := Nat.succ_lt_succ (Nat.mul_pos (by omega) (ha.1 x hx))
  have hp : p.Prime := Nat.minFac_prime big.ne'
  have hX : x ≤ A.sup id := le_sup (f := id) hx
  have mem : p ∈ primes A X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_sqrt'.mpr ?_⟩,hp⟩
    exact (Nat.minFac_sq_le_self (by omega) notpr).trans
      (Nat.add_le_add_right (Nat.mul_le_mul bounds.2 hX) _)
  have z : (m : ZMod p) ∈ banned A p := by
    refine (forbidden hp _).mpr ⟨x,hx,?_⟩
    have he := (ZMod.natCast_eq_zero_iff (m*x+1) p).mpr (Nat.minFac_dvd _)
    push_cast at he
    exact he
  exact good.ne' (prod_eq_zero mem (show ok A p m = 0 from if_pos z))

private def step (n : ℕ) : Prop := ∃ m : ℕ, a n < m ∧
    ∀ i : ℕ, i < n+1 → Nat.Prime (m*a i+1)

private lemma cost_nonneg (k : ℕ) (P : Finset ℕ) (D : ℕ) : 0 ≤ cost k P D := by
  unfold cost
  exact mul_nonneg (by positivity) (prod_nonneg (by intros; positivity))

set_option maxHeartbeats 800000 in
private lemma continuation (h1 : H1) (h2 : H2) (h3 : H3)
    (n : ℕ) (ha : clique ((range (n+1)).image a)) : step n := by
  let A := (range (n+1)).image a
  obtain ⟨δ,s,hδ⟩ := h3 n ha
  obtain ⟨B,hB⟩ := negligible h1 A ha δ s
  obtain ⟨X,D,gt,hd,_,long⟩ := hδ (B + A.sup id)
  have hx : A.sup id ≤ X := by omega
  let P := primes A X
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p := (mem_filter.mp h).2
  have bound (p : ℕ) (h : p ∈ P) : p ≤ 2*X := by
    have inc : p ≤ Nat.sqrt (2*X*A.sup id+1) := (mem_Icc.mp (mem_filter.mp h).1).2
    have upper := Nat.le_sqrt'.mp inc
    by_contra! bad
    have := Nat.pow_le_pow_left (show 2*X+1 ≤ p by omega) 2
    nlinarith [Nat.mul_le_mul_left (2*X) hx]
  have small := hB X (by omega) D hd P (fun p h => ⟨hp p h,bound p h⟩)
  have hit : 0 < ∑ i ∈ range X, ∏ p ∈ P, ok A p (X+1+i) := by
    change (2 * δ - 1) * mainTerm A P X < ∑ S ∈ large P D, term A P X S at long
    linarith only [small,long,cost_nonneg A.card P D,(abs_le.mp (h2 A P hp X D)).1]
  obtain ⟨m,hm,hs⟩ := extract A ha X hit
  have inc (i : ℕ) (h : i < n+1) : a i ∈ A := mem_image_of_mem a (mem_range.mpr h)
  have le : a n ≤ A.sup id := le_sup (f := id) (inc n (by omega))
  exact ⟨m,(le.trans hx).trans_lt hm, fun i h => hs _ (inc i h)⟩

/-- Unconditional simultaneous sieve estimate. Once X is large for
the given clique, the centered terms of period at most X^(3/4) have
arbitrarily small total contribution relative to the local model. -/
theorem short_periods (A : Finset ℕ) (ha : clique A) (δ : ℝ) (s : 0 < δ) :
    ∃ B : ℕ, ∀ X ≥ B, ∀ D : ℕ, D^4 ≤ X^3 →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ≤ 2*X) →
      let sift := (Ioc X (2*X)).filter fun m => ∀ p ∈ P, ∀ x ∈ A, ¬ p ∣ m*x+1
      |(sift.card : ℝ) - mainTerm A P X - (∑ S ∈ large P D, term A P X S)| ≤
         δ * mainTerm A P X := by
  obtain ⟨B,h⟩ := negligible H1_holds A ha δ s
  refine ⟨B,?_⟩
  intro X hx D hd P hp
  let valid := fun m : ℕ => ∀ p ∈ P, ∀ x ∈ A, ¬ p ∣ m*x+1
  have eq (m : ℕ) : (∏ p ∈ P, ok A p m) = if valid m then 1 else 0 := by
    split
    · next pass =>
      refine prod_eq_one fun p h => ?_
      apply if_neg
      intro hb
      obtain ⟨x,u,z⟩ := (forbidden (hp p h).1 _).mp hb
      exact pass p h x u ((ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact z))
    · next fail =>
      unfold valid at fail
      push Not at fail
      obtain ⟨p,t,x,u,d⟩ := fail
      apply prod_eq_zero t
      apply if_pos
      refine (forbidden (hp p t).1 _).mpr ⟨x,u,?_⟩
      simpa using (ZMod.natCast_eq_zero_iff _ p).mpr d
  have count : (∑ i ∈ range X, ∏ p ∈ P, ok A p (X+1+i)) =
      (((Ioc X (2*X)).filter valid).card : ℝ) := by
    simp_rw [eq]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    refine card_bij' (fun i _ => X+1+i) (fun m _ => m-(X+1)) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      have := mem_range.mp u
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),v⟩
    · intro m hm
      obtain ⟨u,v⟩ := mem_filter.mp hm
      obtain ⟨l,r⟩ := mem_Ioc.mp u
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le l]⟩
    · intro i _; omega
    · intro m hm; exact Nat.add_sub_of_le (mem_Ioc.mp (mem_filter.mp hm).1).1
  have v := H2_holds A P (fun p t => (hp p t).1) X D
  rw [count] at v
  exact v.trans (h X hx D hd P hp)

private lemma next_mem {n : ℕ} (h : step n) :
    a n < a (n+1) ∧ ∀ i : ℕ, i < n+1 → Nat.Prime (a (n+1)*a i+1) := by
  have eq : a (n+1) = sInf {m : ℕ | a n < m ∧
      ∀ i : ℕ, i < n+1 → Nat.Prime (m*a i+1)} := by
    unfold a
    rw [Nat.strongRec_eq]
  rw [eq]
  exact Nat.sInf_mem (s := {m : ℕ | a n < m ∧
    ∀ i : ℕ, i < n+1 → Nat.Prime (m*a i+1)}) h

theorem prefix_clique (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) :
    clique ((range (n+1)).image a) := by
  induction n with
  | zero =>
    have start : a 0 = 1 := by unfold a; rw [Nat.strongRec_eq]
    simp [clique,range_one,start]
  | succ n ih =>
    obtain ⟨lt,pr⟩ := next_mem (continuation h1 h2 h3 n ih)
    rw [range_add_one,image_insert]
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact Nat.zero_lt_of_lt lt
      · exact ih.1 x hx
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact (ne rfl).elim
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact pr j (mem_range.mp hj)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        rw [mul_comm]
        exact pr i (mem_range.mp hi)
      · exact ih.2 x hx y hy ne

end Finish
end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a034881.main := by
  intro h1 h2 h3 n
  exact continuation h1 h2 h3 n (prefix_clique h1 h2 h3 n)

end OMA.R_oeis_a034881_R1
