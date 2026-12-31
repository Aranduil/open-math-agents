import OMAReductions.R_oeis_a375262_R1
import Mathlib

/-!
# Two density tests on dyadic grids for the squarefree product conjecture
Reduction of oeis-a375262.R1.H2 by @kumagi.
Sources: https://oeis.org/A375262 and Max Alekseyev's squarefree suggestion
at https://mathoverflow.net/questions/476578.

Use the hub N = 2^t. Above N we need products for almost all a/N in
[1,3) along a subsequence. Below N we need products for almost all N/b
in [1,2] on sufficiently large grids after deleting any finite prime prefix.
The prime cutoff may depend on the entire upper grid. The lower exceptional
set may depend on that cutoff. Neither test singles out any fixed rational.
Both density assertions are open. The converse is proved as well.

For r = a/b in (1,3), a missing ratio would force a large exceptional set
on one side. In fact N ≥ ab (|E|+|F|+1) suffices. Among |E|+|F|+1
consecutive j ending at floor(N/b), at least one has both aj and bj
outside the two exceptional sets. Then (aj/N)(N/bj) is the target,
and the two prime supports are disjoint. The argument in the converse
uses Mathlib's explicit finite lower bound on sums of prime reciprocals and the product idea of the sibling proof oeis-a375262.R1.H1.
-/

namespace OMA.R_oeis_a375262_R1_H2_R2
open Finset
open OMA.R_oeis_a375262_R1

def H1 : Prop := ∀ k : ℕ, ∃ t B : ℕ, k ≤ t ∧
    ∃ E : Finset ℕ, k * E.card < 2^t ∧
      ∀ a : ℕ, 2^t ≤ a → a < 3*2^t → a ∉ E →
        ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q < B) ∧
          (a : ℚ) / (2^t) = ∏ q ∈ s, (((q : ℚ)+1) / ((q : ℚ)-1))

def H2 : Prop := ∀ k : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ B : ℕ,
    ∃ F : Finset ℕ, k * F.card < 2^t ∧
      ∀ b : ℕ, 2^t ≤ 2*b → b ≤ 2^t → b ∉ F →
        ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ B ≤ q) ∧
          (2 : ℚ)^t / b = ∏ q ∈ s, (((q : ℚ)+1) / ((q : ℚ)-1))

lemma avoid (E F : Finset ℕ) {a b u : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : E.card + F.card < u) :
    ∃ j ∈ Icc (u-(E.card+F.card)) u, a*j ∉ E ∧ b*j ∉ F := by
  let J := Icc (u-(E.card+F.card)) u
  have bound (A : Finset ℕ) {c : ℕ} (hc : 0 < c) :
      (J.filter fun j => c*j ∈ A).card ≤ A.card := by
    refine card_le_card_of_injOn (fun j => c*j) (fun j hj => (mem_filter.mp hj).2) ?_
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h
  by_contra! h
  have sub : J ⊆ (J.filter fun j => a*j ∈ E) ∪ (J.filter fun j => b*j ∈ F) := by
    intro j hj
    by_cases he : a*j ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h j hj he⟩)
  have : J.card ≤ E.card + F.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (bound E ha) (bound F hb)))
  simp only [J, Nat.card_Icc] at this
  omega

/-- An exact hit despite arbitrary exceptions on the two sides. -/
theorem grid {a b N : ℕ} (hb : 0 < b) (h : b < a) (hu : a < 3*b)
    (E F : Finset ℕ) (hn : a*b*(E.card + F.card + 1) ≤ N) :
    ∃ j : ℕ, 0 < j ∧ N ≤ a*j ∧ a*j < 3*N ∧ N ≤ 2*(b*j) ∧ b*j ≤ N ∧
      a*j ∉ E ∧ b*j ∉ F := by
  let u := N / b
  let c := E.card + F.card
  have hu' : a*(c+1) ≤ u := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_right_comm]
    exact hn
  have hc : 2*(c+1) ≤ u := (Nat.mul_le_mul_right (c+1) (show 2 ≤ a by omega)).trans hu'
  have h₀ : b*u ≤ N := Nat.mul_div_le N b
  have h₁ : N < b*(u+1) := by
    have he := Nat.mod_add_div N b
    have hm := Nat.mod_lt N hb
    unfold u
    rw [Nat.mul_add, mul_one]
    omega
  obtain ⟨j,hj,he,hf⟩ := avoid E F (a := a) (b := b) (u := u) (by omega) hb (by omega)
  rw [mem_Icc] at hj
  have hpos : 0 < j := by omega
  have hb' := (Nat.mul_le_mul_left b hj.2).trans h₀
  refine ⟨j,hpos,?_,?_,?_,hb',he,hf⟩
  · have hi : u ≤ j+c := by omega
    have h₂ := Nat.mul_le_mul_left a hi
    have h₃ := Nat.mul_le_mul_right u (show b+1 ≤ a from h)
    change a*(c+1) ≤ u at hu'
    nlinarith only [h₁, h₂, h₃, hu', h]
  · nlinarith only [Nat.mul_lt_mul_of_pos_right hu hpos, hb']
  · have hi : u+1 ≤ 2*j := by omega
    nlinarith only [h₁, Nat.mul_le_mul_left b hi]


theorem join_grid (above : H1) (below : H2) {a b : ℕ} (hb : 0 < b)
    (ha : b < a) (hu : a < 3*b) :
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime) ∧
      (a : ℚ) / b = ∏ q ∈ s, (((q : ℚ)+1) / ((q : ℚ)-1)) := by
  let k := 3*(a*b)
  obtain ⟨T,hT⟩ := below k
  obtain ⟨t,B,ht,E,he,top⟩ := above (max k T)
  obtain ⟨F,hf,bot⟩ := hT t (by omega) B
  have he' := (Nat.mul_le_mul_right E.card (le_max_left k T)).trans_lt he
  have ht' : k < 2^t := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hn : a*b*(E.card+F.card+1) ≤ 2^t := by
    unfold k at he' hf ht'
    nlinarith only [he', hf, ht']
  obtain ⟨j,hj,ha₁,ha₂,hb₁,hb₂,hE,hF⟩ := grid hb ha hu E F hn
  obtain ⟨s,hs,es⟩ := top _ ha₁ ha₂ hE
  obtain ⟨w,hw,ew⟩ := bot _ hb₁ hb₂ hF
  have hd : Disjoint s w := disjoint_left.mpr fun q h₁ h₂ =>
    (hs q h₁).2.not_ge (hw q h₂).2
  refine ⟨s ∪ w, fun q h => (mem_union.mp h).elim (fun h => (hs q h).1)
    (fun h => (hw q h).1), ?_⟩
  rw [prod_union hd, ← es, ← ew]
  push_cast
  field_simp

lemma automatic {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {P : ℕ} (hp : P.Prime)
    (h : (∏ q ∈ s, (((q : ℚ)+1) / ((q : ℚ)-1))) < ((P : ℚ)+1) / ((P : ℚ)-1)) :
    ∀ q ∈ s, P ≤ q := by
  intro q hq
  have h₁ : 1 < (q : ℚ) := by exact_mod_cast (hs q hq).one_lt
  have h₂ : 1 < (P : ℚ) := by exact_mod_cast hp.one_lt
  have he : 1 ≤ ∏ r ∈ s.erase q, (((r : ℚ)+1) / ((r : ℚ)-1)) :=
    one_le_prod (fun r hr => (one_lt_prime_ratio (hs r (mem_erase.mp hr).2)).le)
  rw [← mul_prod_erase s _ hq] at h
  have hu := (le_mul_of_one_le_right (le_trans zero_le_one (one_lt_prime_ratio (hs q hq)).le) he).trans_lt h
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hu
  exact_mod_cast (show (P : ℚ) ≤ q by nlinarith)

theorem main : H1 → H2 → OMA.R_oeis_a375262_R1.H2 := by
  intro above below P hp r hr u
  have h₂ : (2 : ℚ) ≤ P := by exact_mod_cast hp.two_le
  have h₃ : r < 3 := u.trans_le (by rw [div_le_iff₀ (by linarith)]; linarith)
  let a := r.num.toNat
  have hb : 0 < r.den := r.den_pos
  have eq : (a : ℚ) / r.den = r := by
    have hpos : 0 ≤ r.num := Rat.num_nonneg.mpr (by linarith)
    unfold a
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, Rat.num_div_den]
  rw [← eq, lt_div_iff₀ (by positivity), one_mul] at hr
  rw [← eq, div_lt_iff₀ (by positivity)] at h₃
  obtain ⟨s,hs,he⟩ := join_grid above below (a := a) hb (by exact_mod_cast hr)
    (by exact_mod_cast h₃)
  rw [eq] at he
  rw [he] at u
  exact ⟨s,fun q h => ⟨hs q h,automatic hs hp u q h⟩,he⟩


/-- Euler's product argument is needed only up to 2, even for a very
large prime cutoff. Use the explicit finite reciprocal sum in Mathlib. -/
lemma block (B : ℕ) : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B ≤ p) ∧
    2 ≤ ∏ p ∈ s, (((p : ℚ)+1) / ((p : ℚ)-1)) := by
  let S := (4 ^ (B.primesBelow.card + 1)).succ.primesBelow \ B.primesBelow
  have hs : ∀ p ∈ S, p.Prime ∧ B ≤ p := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    have pp := (Nat.mem_primesBelow.mp h₁).2
    exact ⟨pp,le_of_not_gt fun h => h₂ (Nat.mem_primesBelow.mpr ⟨h,pp⟩)⟩
  have bound (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
      1 + 2 * (∑ p ∈ s, (1:ℚ)/p) ≤ ∏ p ∈ s, (((p : ℚ)+1) / ((p : ℚ)-1)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have h₂ : 1 < (p : ℚ) := by exact_mod_cast (h p (mem_insert_self _ _)).one_lt
      have hr : 1 + 2 * ((1:ℚ)/p) ≤ ((p : ℚ)+1) / ((p : ℚ)-1) := by
        rw [le_div_iff₀ (by linarith)]
        field_simp
        linarith
      have hn : 0 ≤ ∑ q ∈ s, (1:ℚ)/q := sum_nonneg fun q _ => by positivity
      rw [prod_insert hp, sum_insert hp]
      refine le_trans ?_ (mul_le_mul hr (ih fun q hq => h q (mem_insert_of_mem hq))
        (by positivity) (by linarith [show (0:ℚ) ≤ 1 / p by positivity]))
      nlinarith [mul_nonneg (show (0:ℚ) ≤ 1 / p by positivity) hn]
  have hl : (1:ℚ)/2 ≤ ∑ p ∈ S, (1:ℚ)/p := by
    have h : (1:ℝ)/2 ≤ ∑ p ∈ S, (1:ℝ)/p := one_half_le_sum_primes_ge_one_div B
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h
  exact ⟨S,hs,by linarith [bound S (fun p hp => (hs p hp).1)]⟩

/-- A finite last-prime argument: if the whole product is large enough,
either remove its largest factor or use the parent below that factor. -/
lemma trim (h : OMA.R_oeis_a375262_R1.H2) (B : ℕ) (r : ℚ) (hr : 1 ≤ r)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ B ≤ p)
    (hu : r ≤ ∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-1))) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B ≤ p) ∧
      r = ∏ p ∈ s, (((p : ℚ)+1)/((p : ℚ)-1)) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,hs,le_antisymm hu (by simpa using hr)⟩
  | insert p s hlt ih =>
    have hp : p ∉ s := fun h => (hlt p h).false
    have hs' : ∀ q ∈ s, q.Prime ∧ B ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨pp,bp⟩ := hs p (mem_insert_self _ _)
    rcases hu.eq_or_lt with he | hu
    · exact ⟨_,hs,he⟩
    rw [prod_insert hp] at hu
    let z := ∏ q ∈ s, (((q : ℚ)+1)/((q : ℚ)-1))
    by_cases hz : r ≤ z
    · exact ih hs' hz
    have hz' : 0 < z := prod_pos fun q hq => zero_lt_one.trans (one_lt_prime_ratio (hs' q hq).1)
    obtain ⟨w,hw,he⟩ := h p pp (r/z)
      (by rw [lt_div_iff₀ hz',one_mul]; exact lt_of_not_ge hz)
      ((div_lt_iff₀ hz').mpr hu)
    have hd : Disjoint s w := disjoint_left.mpr fun q hq hq' => (hlt q hq).not_ge (hw q hq').2
    refine ⟨s ∪ w,fun q hq => (mem_union.mp hq).elim (hs' q)
      (fun hw' => ⟨(hw q hw').1,bp.trans (hw q hw').2⟩),?_⟩
    rw [prod_union hd, ← he]
    exact (mul_div_cancel₀ r hz'.ne').symm


/-- Necessity is stronger than density: all lower entries admit representations
above an arbitrary cutoff, even on the first grid. -/
theorem necessary_below (h : OMA.R_oeis_a375262_R1.H2) : H2 := by
  intro k
  refine ⟨0, fun t _ B => ⟨∅,by simp,?_⟩⟩
  intro b hb₁ hb₂ _
  have hb : 0 < b := by
    have : 0 < (2:ℕ)^t := by positivity
    omega
  have hl : (1:ℚ) ≤ 2^t / b := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hb₂
  have hu : (2:ℚ)^t / b ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hb₁
  obtain ⟨S,hS,hs⟩ := block B
  exact trim h B _ hl S hS (hu.trans hs)

/-- The upper grid needs only P = 2. Finiteness gives a single cutoff. -/
theorem necessary_above (h : OMA.R_oeis_a375262_R1.H2) : H1 := by
  intro k
  let A := Ico (2^k) (3*2^k : ℕ)
  have aux (a : ℕ) (ha : a ∈ A) :
      ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime) ∧
        (a : ℚ) / (2^k) = ∏ q ∈ s, (((q : ℚ)+1)/((q : ℚ)-1)) := by
    obtain ⟨al,au⟩ := mem_Ico.mp ha
    rcases al.eq_or_lt with rfl | al
    · exact ⟨∅,by simp, by simp⟩
    have hl : (1:ℚ) < a / (2:ℚ)^k := by
      rw [lt_div_iff₀ (by positivity),one_mul]
      exact_mod_cast al
    have hu : (a : ℚ) / (2^k) < 3 := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast au
    obtain ⟨s,hs,he⟩ := h 2 Nat.prime_two _ hl (by norm_num; exact hu)
    exact ⟨s,fun q hq => (hs q hq).1,he⟩
  choose! s hs he using aux
  obtain ⟨B,hB⟩ := (A.biUnion s).exists_nat_subset_range
  refine ⟨k,B,le_rfl,∅,by simp,?_⟩
  intro a al au _
  have ha : a ∈ A := mem_Ico.mpr ⟨al,au⟩
  exact ⟨s a,fun q hq => ⟨hs a ha q hq,mem_range.mp
    (hB (mem_biUnion.mpr ⟨a,ha,hq⟩))⟩,he a ha⟩

end OMA.R_oeis_a375262_R1_H2_R2
