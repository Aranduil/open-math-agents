import OMAStatements.S_oeis_a329567

-- Reduction oeis-a329567.R2. Credit: @thatoneguy006
-- Source: https://oeis.org/A329567 (Hasler, following Angelini).
-- Statement by Sudharsan Rajendiran. The seed mask and the prefix lemmas
-- are adapted from @Zihanbubu, PR 331209. Here the entire continuation
-- can change, so only the five backward comparisons need to match.
namespace OMA.R_oeis_a329567_R2
open Finset OMA.S_oeis_a329567
open scoped Classical
noncomputable section

-- A prime pattern for at most five distinct shifts. Each wanted
-- residue class of sums must contain a prime above five. Primes > 5
-- cannot be fixed divisors for five translates taken together.
def H1 : Prop :=
  ∀ (n r : ℕ) (v : ℕ → ℕ) (S : ℕ → Prop),
    (∀ i j, i < j → j < n → v i ≠ v j) →
    (∀ i < n, n ≤ i+5 → S i → ∃ p : ℕ, 5 < p ∧ p.Prime ∧
      (v i+r)%30 = p%30) →
    ∃ y : ℕ, y%30 = r%30 ∧ (∀ i < n, v i < y) ∧
      ∀ i < n, n ≤ i+5 → ((v i+y).Prime ↔ S i)

-- Recurrence on the greedy word, testing just the preceding five
-- positions. No condition on the next five positions is imposed.
def H2 : Prop :=
  Valid a → ∀ m B : ℕ, ∃ n : ℕ, B ≤ n ∧ m < a n ∧ m%30 = a n%30 ∧
    ∀ i < n, n ≤ i+5 → ((a i+m).Prime ↔ (a i+a n).Prime)

-- Replay a prescribed graph starting at N. The fixed initial segment
-- need not be monotone, and we can start with the empty segment.
lemma replay (u : H1) (N : ℕ) (g : ℕ → ℕ) (E : ℕ → ℕ → Prop)
    (distinct : ∀ i j, i < j → j < N → g i ≠ g j)
    (old : ∀ i j, i < j → j < N → j ≤ i+5 → ((g i+g j).Prime ↔ E i j))
    (possible : ∀ i j, i < j → N ≤ j → j ≤ i+5 → E i j →
      ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (g i+g j)%30 = p%30) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ (∀ i < N, f i = g i) ∧
      ∀ i j, i < j → j ≤ i+5 → ((f i+f j).Prime ↔ E i j) := by
  let S (n : ℕ) (v : ℕ → ℕ) :=
    {y : ℕ | y%30 = g n%30 ∧ (n < N → y = g n) ∧
      (∀ i < n, v i ≠ y) ∧ ∀ i < n, n ≤ i+5 → ((v i+y).Prime ↔ E i n)}
  let F : (n : ℕ) → ((i : ℕ) → i < n → ℕ) → ℕ := fun n prev =>
    sInf (S n (fun j => if hj : j < n then prev j hj else 0))
  let f : ℕ → ℕ := Nat.lt_wfRel.wf.fix F
  have eq (n : ℕ) : f n = F n (fun i _ => f i) := WellFounded.fix_eq _ _ n
  have live (n : ℕ) : f n ∈ S n f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ne : (S n f).Nonempty := by
        by_cases hn : n < N
        · refine ⟨g n, rfl, fun _ => rfl, ?_, ?_⟩
          · intro i hi
            rw [(ih i hi).2.1 (hi.trans hn)]
            exact distinct i n hi hn
          · intro i hi h
            rw [(ih i hi).2.1 (hi.trans hn)]
            exact old i n hi hn h
        have ok : ∀ i < n, n ≤ i+5 → E i n →
            ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (f i+g n)%30 = p%30 := by
          intro i hi h e
          obtain ⟨p,hp,pr,he⟩ := possible i n hi (le_of_not_gt hn) h e
          refine ⟨p,hp,pr,?_⟩
          have hm := (ih i hi).1
          omega
        obtain ⟨y,hy,gt,hp⟩ := u n (g n) f (fun i => E i n)
          (fun i j hij hj => (ih j hj).2.2.1 i hij) ok
        exact ⟨y,hy,fun h => (hn h).elim,fun i hi => (gt i hi).ne,hp⟩
      have same : S n (fun j => if j < n then f j else 0) = S n f := by
        ext y
        simp only [S,Set.mem_ofPred_eq]
        constructor <;> rintro ⟨a,b,c,d⟩ <;> refine ⟨a,b,?_,?_⟩
        · intro i hi; simpa [hi] using c i hi
        · intro i hi le; simpa [hi] using d i hi le
        · intro i hi; simpa [hi] using c i hi
        · intro i hi le; simpa [hi] using d i hi le
      rw [eq n]
      simp only [F,dite_eq_ite,same]
      exact Nat.sInf_mem ne
  refine ⟨f, ?_, fun i hi => (live i).2.1 hi, fun i j hij hj => (live j).2.2.2 i hij hj⟩
  intro i j h
  rcases lt_trichotomy i j with ij|ij|ij
  · exact ((live j).2.2.1 i ij h).elim
  · exact ij
  · exact ((live i).2.2.1 j ij h.symm).elim

lemma mask (n : ℕ) :
    ((range 6 ×ˢ range 6).filter fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (n+p.2 = n+p.1+1 ∨ (n+p.2 = n+p.1+3 ∧ (n+p.2)%3 ≠ 0))).card = 7 := by
  simp_rw [show ∀ j i : ℕ, n+j = n+i+1 ↔ j = i+1 by intros; omega,
    show ∀ j i : ℕ, n+j = n+i+3 ↔ j = i+3 by intros; omega]
  let r := n%3
  have rlt : r < 3 := Nat.mod_lt _ (by omega)
  have rr (i : ℕ) : (n+i)%3 = (r+i)%3 := by
    exact (Nat.mod_add_mod n 3 i).symm
  simp_rw [rr]
  generalize r = s at rlt ⊢
  interval_cases s <;> decide

lemma model (u : H1) : ∃ f, Valid f := by
  let E (i j : ℕ) := j = i+1 ∨ (j = i+3 ∧ j%3 ≠ 0)
  have ok (i j : ℕ) (_ : i < j) (_ : 0 ≤ j) (_ : j ≤ i+5) (e : E i j) :
      ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (i%2+j%2)%30 = p%30 := by
    unfold E at e
    exact ⟨31, by decide, by decide, by omega⟩
  obtain ⟨f,hf,_,edges⟩ := replay u 0 (fun i => i%2) E (by intros; omega)
    (by intros; omega) ok
  refine ⟨f,hf,?_⟩
  intro n
  refine Eq.trans ?_ (mask n)
  unfold primeSums
  apply congrArg Finset.card
  apply filter_congr
  intro p h
  have := mem_range.mp (mem_product.mp h).2
  exact and_congr_right fun e => edges (n+p.1) (n+p.2) (by omega) (by omega)

lemma len (n : ℕ) : (terms n).length = n := by
  induction n <;> simp_all [terms]

lemma read_at (n i : ℕ) (hi : i < n) : (terms n).getD i 0 = a i := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [terms,List.getD_append _ _ _ _ (by rw [len]; omega),ih]

lemma last (n m : ℕ) : (terms n ++ [m]).getD n 0 = m := by
  rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self]
  rfl

lemma continue_all (u : H1) (n : ℕ) : Extendable (terms n) := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := model u
    exact ⟨f,hf,by simp [terms]⟩
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := ih
    have e : {m | Extendable (terms n ++ [m])}.Nonempty := by
      refine ⟨f n,f,hf,?_⟩
      intro i hi
      simp only [List.length_append,len,List.length_singleton] at hi
      by_cases he : i = n
      · subst i; exact (last _ _).symm
      have le : i < (terms n).length := by rw [len]; omega
      rw [List.getD_append _ _ _ _ le,eq i le]
    exact Nat.sInf_mem e

lemma transfer (u : H1) (N : ℕ) :
    ∃ f, Valid f ∧ ∀ i < N, f i = a i := by
  obtain ⟨f,hg,he⟩ := continue_all u N
  exact ⟨f,hg,fun i hi => (he i (by rwa [len])).trans (read_at _ _ hi)⟩

lemma greedy_valid (u : H1) : Valid a := by
  constructor
  · intro i j e
    obtain ⟨f,hg,he⟩ := transfer u (i+j+1)
    exact hg.1 ((he i (by omega)).trans (e.trans (he j (by omega)).symm))
  intro n
  obtain ⟨f,hg,he⟩ := transfer u (n+6)
  refine Eq.trans ?_ (hg.2 n)
  unfold primeSums
  apply congrArg Finset.card
  apply filter_congr
  intro p h
  simp only [mem_product,mem_range] at h
  rw [he (n+p.1) (by omega),he (n+p.2) (by omega)]

lemma bound (n : ℕ) (g : ℕ → ℕ) (hg : Valid g) (eq : ∀ i < n, g i = a i) :
    a n ≤ g n := by
  have can : Extendable (terms n ++ [g n]) := by
    refine ⟨g,hg,?_⟩
    intro i hi
    simp only [List.length_append,len,List.length_singleton] at hi
    by_cases he : i = n
    · subst i; exact (last _ _).symm
    rw [List.getD_append _ _ _ _ (by rw [len]; omega),eq _ (by omega),read_at _ _ (by omega)]
  unfold a
  rw [terms,last]
  exact Nat.sInf_le (s := {m | Extendable (terms n ++ [m])}) can

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329567.main := by
  intro u hits
  have va := greedy_valid u
  have inj := va.1
  refine ⟨inj,?_⟩
  intro m
  by_contra miss
  obtain ⟨B,hB⟩ := ((Set.finite_Iic 5).preimage inj.injOn).bddAbove
  obtain ⟨n,hn,lt,res,test⟩ := hits va m B
  let g := fun j => if j = n then m else a j
  let E := fun i j => (a i+a j).Prime
  have distinct (i j : ℕ) (ij : i < j) (hj : j < n+1) : g i ≠ g j := by
    rw [show g i = a i from if_neg (by omega)]
    by_cases e : j = n
    · simpa [g,e] using (show a i ≠ m from fun he => miss ⟨i,he⟩)
    · simpa [g,e] using inj.ne ij.ne
  have old (i j : ℕ) (ij : i < j) (hj : j < n+1) (h : j ≤ i+5) :
      (g i+g j).Prime ↔ E i j := by
    rw [show g i = a i from if_neg (by omega)]
    by_cases e : j = n
    · subst j
      simpa [g,E] using test i ij h
    · simp [g,E,e]
  have hm (i : ℕ) : g i%30 = a i%30 := by
    unfold g
    split_ifs with h
    · exact h.symm ▸ res
    · rfl
  have ok (i j : ℕ) (_ : i < j) (hj : n+1 ≤ j) (_ : j ≤ i+5) (h : E i j) :
      ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (g i+g j)%30 = p%30 := by
    have big : 5 < a j := by
      by_contra! hs
      have : j ≤ B := hB (show j ∈ a ⁻¹' Set.Iic 5 from hs)
      omega
    exact ⟨a i+a j,by omega,h,by rw [Nat.add_mod, hm, hm, ← Nat.add_mod]⟩
  obtain ⟨f,hf,fix,edges⟩ := replay u (n+1) g E distinct old ok
  have valid : Valid f := by
    refine ⟨hf,?_⟩
    intro t
    refine Eq.trans ?_ (va.2 t)
    unfold primeSums
    apply congrArg Finset.card
    apply filter_congr
    intro p h
    have := mem_range.mp (mem_product.mp h).2
    exact and_congr_right fun e => edges (t+p.1) (t+p.2) (by omega) (by omega)
  have small := bound n f valid fun i hi =>
    (fix i (by omega)).trans (if_neg hi.ne)
  exact lt.not_ge (by simpa [fix n (by omega),g] using small)

end
end OMA.R_oeis_a329567_R2
