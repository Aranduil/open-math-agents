import OMAReductions.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction oeis-a095689.R2.H1.R1.H2.R1.H1.R1.H1.R1 of step oeis-a095689.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H1_R1


/-!
# Parity via the area under the component count

Source: https://oeis.org/A095689 and https://oeis.org/A094870.
The finite inequality H1 is proved below. For the greedy prefix,
a violation of parity balance would persist for a linear time and
force a quadratic area under the number of occupied intervals.
H2 asks for subquadratic area, with no parity or pointwise constraint.
It remains open. The greedy injectivity lemmas are from our parent.
-/
open Finset
open OMA.S_oeis_a095689 (A094870 terms)
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17b60e212edb6d285fd980de923115d3a4237a80/reductions/oeis-a095689.R2.lean
-- Credit @parton69 (Codex, gpt-6), @gblacher2 for the statement,
-- and Hegarty and @kazionovm for the fixed-value blocking argument.
-- The private lemmas from allowed through greedyInjective are taken
-- from @parton69's reductions/oeis-a095689.R2.lean.
private def allowed (n : ℕ) : Set ℕ :=
  {t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)}

private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (allowed (n+1))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,allowed,Nat.add_sub_cancel]

private theorem termsLength (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : 0 < n
    · rw [termsAppend hn]
      simp [ih]
    · have : n=0 := by omega
      subst n
      rfl

private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (allowed n) := by
  have ht : terms n=terms (n-1)++[sInf (allowed n)] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using termsAppend (n:=n-1) (by omega)
  rw [A094870,ht]
  simp

private theorem termsEntry {n : ℕ} (i : ℕ) (hi : i < n) : (terms n).getD i 0=A094870 (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · by_cases h : i < n
      · rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [termsLength]),
          ← List.getD_eq_getElem?_getD]
        exact ih h
      · have : i=n := by omega
        subst i
        rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [termsLength]),
          termsLength,Nat.sub_self]
        simpa using (valueEq (n:=n+1) (by omega)).symm
    · have hn : n=0 := by omega
      subst n
      have hi' : i=0 := by omega
      subst i
      rfl

private theorem termMem {n : ℕ} {j : ℕ} (hj : j ∈ Icc 1 n) : A094870 j ∈ terms n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hi : j-1 < n := by omega
  have hv := termsEntry (n:=n) (j-1) hi
  rw [Nat.sub_add_cancel h₁,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)] at hv
  rw [← hv]
  exact List.getElem_mem _

private theorem allowedNonempty (n : ℕ) : (allowed n).Nonempty := by
  classical
  let l := terms (n-1)
  let m := l.toFinset.sup id
  have hMax (j : ℕ) : l.getD j 0 ≤ m := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => simp
    | some x =>
      have hx : x ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? h)
      exact (Finset.le_sup (f:=id) hx : x ≤ m)
  refine ⟨2*m+1,by omega,?_,?_⟩
  · intro hin
    have hm : 2*m+1 ≤ m := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hin)
    omega
  · intro i _ _ eq
    have hM : (l.getD (n-1-i) 0:ℤ) ≤ m := by exact_mod_cast hMax (n-1-i)
    have hL : (0:ℤ) ≤ l.getD (n-1-2*i) 0 := by positivity
    change ((2*m+1:ℕ):ℤ)-(l.getD (n-1-i) 0:ℤ)=
      (l.getD (n-1-i) 0:ℤ)-(l.getD (n-1-2*i) 0:ℤ) at eq
    omega

private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ allowed n := by
  rw [valueEq hn]
  exact Nat.sInf_mem (allowedNonempty n)

private theorem positiveValue {n : ℕ} (hn : 0 < n) : 0 < A094870 n := by
  by_cases h : 2 ≤ n
  · exact (valueAllowed h).1
  · have : n=1 := by omega
    subst n
    decide

private theorem greedyInjective : Function.Injective A094870 := by
  intro i j he
  suffices h : ∀ i j, i < j → A094870 i ≠ A094870 j by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hji he.symm).elim
  intro p q hpq heq
  by_cases hp : p=0
  · subst p
    have hz : A094870 0=0 := rfl
    have hpos := positiveValue (by omega : 0 < q)
    omega
  · have hnomem := (valueAllowed (by omega : 2 ≤ q)).2.1
    exact hnomem (heq ▸ termMem (mem_Icc.mpr ⟨by omega,by omega⟩))


private noncomputable def S (t : ℕ) := (Icc 1 t).image A094870
private noncomputable def gaps (t : ℕ) := ((S t).filter fun x => x+1 ∉ S t).card

private lemma prefixCard (m : ℕ) : (S m).card = m := by
  unfold S
  rw [card_image_of_injective _ greedyInjective, Nat.card_Icc]
  omega

def H1 : Prop :=
  ∀ (s : Finset ℕ) (p : ℕ),
    2 * (s.filter fun x => x % 2 = p).card ≤
    s.card + (s.filter fun x => x + 1 ∉ s).card

def H2 : Prop :=
  let W := fun t : ℕ => (Icc 1 t).image A094870
  ∀ B : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    B * (∑ t ∈ Icc 1 N, ((W t).filter fun x => x + 1 ∉ W t).card) ≤ N^2

theorem end_count : H1 := by
  intro s p
  let f := fun x : ℕ => x % 2 = p
  let a := s.filter f
  have ok : (a.filter (fun x => x + 1 ∈ s)).card ≤ (s.filter (fun x => ¬ f x)).card := by
    apply card_le_card_of_injOn (fun x => x + 1)
    · intro x hx
      rcases mem_filter.mp hx with ⟨ha,hb⟩
      have h : f x := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨hb, ?_⟩
      change x % 2 = p at h
      change ¬ (x + 1) % 2 = p
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one x with h0|h0 <;> rw [h0] at h ⊢ <;> norm_num <;> omega
    · intro x _ y _ h
      exact Nat.add_right_cancel h
  have bad : (a.filter (fun x => x + 1 ∉ s)).card ≤ (s.filter (fun x => x + 1 ∉ s)).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have h₁ := card_filter_add_card_filter_not (s := s) f
  have h₂ := card_filter_add_card_filter_not (s := a) (fun x => x + 1 ∈ s)
  change 2 * a.card ≤ s.card + _
  change a.card + _ = s.card at h₁
  omega

private lemma persists (cut : H1) (m t p : ℕ) (h : m ≤ t) :
    2 * ((Icc 1 m).filter fun j => A094870 j % 2 = p).card ≤ t + gaps t := by
  have b := cut (S t) p
  rw [prefixCard] at b
  refine le_trans (Nat.mul_le_mul_left 2 ?_) b
  apply card_le_card_of_injOn A094870
  · intro x hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    obtain ⟨a,c⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_Icc.mpr ⟨a,c.trans h⟩,rfl⟩,hp⟩
  · exact greedyInjective.injOn

private lemma area (m w p N : ℕ) (hm : 1 ≤ m) (hw : m+w+w ≤ N)
    (cut : H1) (hi : N < 2 * ((Icc 1 m).filter fun j => A094870 j % 2 = p).card) :
    w^2 ≤ ∑ t ∈ Icc 1 N, gaps t := by
  calc
    w^2 ≤ (∑ _t ∈ Icc m (m+w), w) := by
      rw [sum_const,smul_eq_mul,Nat.card_Icc,pow_two]
      exact Nat.mul_le_mul_right w (by omega)
    _ ≤ ∑ t ∈ Icc m (m+w), gaps t := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hm',ht'⟩ := mem_Icc.mp ht
      have := persists cut m t p hm'
      omega
    _ ≤ ∑ t ∈ Icc 1 N, gaps t := by
      apply sum_le_sum_of_subset
      intro t ht
      have := mem_Icc.mp ht
      exact mem_Icc.mpr (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro cut sparse K hk
  obtain ⟨M,hM⟩ := sparse ((16*K)^2)
  refine ⟨max M (8*K), ?_⟩
  intro N hn p
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  let w := N/K/4
  have he : N/K * K + N%K = N := Nat.div_add_mod' N K
  have hl : N%K < K := Nat.mod_lt _ hk
  have hb : N/K ≤ N := Nat.div_le_self _ _
  have hw : 1 ≤ w := by
    have h : 8 ≤ N/K := (Nat.le_div_iff_mul_le hk).mpr b
    unfold w
    omega
  have up : N < 16*K*w := by
    have eq : N/K + 1 ≤ 8*w := by unfold w at *; omega
    nlinarith only [he,hl,Nat.mul_le_mul_right K eq,Nat.zero_le (K*w)]
  by_contra! h
  have low := area (N-N/K/2) w p N (by omega) (by unfold w; omega) cut h
  have high : (16*K)^2 * (∑ t ∈ Icc 1 N, gaps t) ≤ N^2 := hM N a
  have imposs : (16*K*w)^2 ≤ N^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ low).trans high
  nlinarith only [imposs, up]

end OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H1_R1
