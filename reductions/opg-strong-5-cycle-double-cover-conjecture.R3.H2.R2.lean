import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3

-- Reduction opg-strong-5-cycle-double-cover-conjecture.R3.H2.R2 of step opg-strong-5-cycle-double-cover-conjecture.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2

open OMA.S_opg_strong_5_cycle_double_cover_conjecture
open Finset

/-!
From odd cuts and an exchange on one auxiliary circuit to a strong cover

H1 asks for an edge colouring that avoids monochromatic odd cuts.
It gives an even enlargement U of the prescribed circuit together with
two binary circulations f,g covering the complement of U.

In H2, free U consists of binary vertex labels constant off U. The set
P U f g records which unions of exterior components can be split off:
each of the two circulations restricted to that union outside U extends
through U. A crossing of two splits can obstruct their intersection.
H2 asks for a strict improvement only when the obstruction is visible on
an auxiliary circuit D on which every covering pair uses all four labels.

Minimise the number of free labels, then maximise the number of splits.
The witness and full_labels lemmas isolate the obstruction above, so H2
makes the optimal splits closed under intersection. They are exactly the
unions of blocks of a partition. The argument of R3.H1 for a single
circuit supplies a balancing method for independent blocks. For a union
of circuits the block equations alone need not suffice. We correct the
remaining equations by translating both coordinates inside U. A linear
functional witnessing failure would give an additional split, contrary
to optimality. This produces the required lift of the product on U.

The forest cancellation and rotation arguments below are adapted from
the credited R3.H1 proof. See also N. Ulyanov, Graph Puzzles III.2,
hexagon:2612.04261v1, for the prescribed single-circuit result.
-/

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V), (∀ e, ends e = s(l e, r e)) →
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ C ∧ e ∉ A ∧ e ∉ B) →
    ∃ col : E → Fin 3, (∀ e ∈ C, col e = 0) ∧
      ∀ i (p : V → ZMod 2), (∀ e, col e ≠ i → p (l e) = p (r e)) →
        ∑ e, (p (l e) + p (r e)) = 0

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (l r : E → V), (∀ e, ends e = s(l e, r e)) →
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ C ∧ e ∉ A ∧ e ∉ B) →
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    let good := fun (U : Finset E) (f g : E → ZMod 2) =>
      C ⊆ U ∧ IsEven ends U ∧ flow f ∧ flow g ∧ ∀ e ∉ U, f e ≠ 0 ∨ g e ≠ 0
    let free := fun U : Finset E => {p : V → ZMod 2 | ∀ e ∉ U, p (l e) = p (r e)}
    let P := fun (U : Finset E) (f g : E → ZMod 2) =>
      {p ∈ free U | ∀ h, h = f ∨ h = g → ∃ z, flow z ∧ ∀ e ∉ U, z e = p (l e) * h e}
    ∀ U f g, good U f g →
      (∃ p ∈ P U f g, ∃ q ∈ P U f g, ∃ D ⊆ U, IsCircuit ends D ∧ Disjoint D C ∧
        (∀ a b, good U a b → ∀ i j : ZMod 2, ∃ e ∈ D, a e = i ∧ b e = j) ∧
        ∃ h, (h = f ∨ h = g) ∧ ∑ e ∈ D, ((p*q) (l e) + (p*q) (r e)) * h e ≠ 0) →
      ∃ T a b, good T a b ∧
        ((free T).ncard < (free U).ncard ∨
          ((free T).ncard = (free U).ncard ∧ (P U f g).ncard < (P T a b).ncard))

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]


-- Adapted from @zxcipo753, parent R3, even_symmDiff.
omit [Fintype E] in
private lemma add_even (ends : E → Sym2 V) {X Y : Finset E}
    (hX : IsEven ends X) (hY : IsEven ends Y) : IsEven ends (symmDiff X Y) := by
  intro v
  have hf : (symmDiff X Y).filter (fun e => v ∈ ends e) =
      symmDiff (X.filter fun e => v ∈ ends e) (Y.filter fun e => v ∈ ends e) := by
    ext e
    simp only [mem_filter, mem_symmDiff]
    tauto
  rw [hf]
  set P := X.filter fun e => v ∈ ends e
  set Q := Y.filter fun e => v ∈ ends e
  have h1 : symmDiff P Q = (P ∪ Q) \ (P ∩ Q) := by
    ext e
    simp only [mem_symmDiff, mem_sdiff, mem_union, mem_inter]
    tauto
  rw [h1, card_sdiff_of_subset inter_subset_union]
  have h3 := card_union_add_card_inter P Q
  have h4 : (P ∩ Q).card ≤ (P ∪ Q).card := card_le_card inter_subset_union
  obtain ⟨a, ha⟩ := hX v
  obtain ⟨b, hb⟩ := hY v
  change P.card = a + a at ha
  change Q.card = b + b at hb
  exact ⟨a + b - (P ∩ Q).card, by omega⟩

private lemma bits : ∀ f x a b : Bool, (f || a || b) = true →
    (f = true → x = (a && b)) →
    (univ.filter fun i : Fin 5 =>
      ![f, x, xor x a, xor x b, xor (xor (xor x a) b) f] i = true).card = 2 := by
  decide

omit [Fintype E] in
set_option maxHeartbeats 800000 in
private lemma assemble (ends : E → Sym2 V) (C F A B X : Finset E)
    (hCF : C ⊆ F) (hF : IsEven ends F) (hA : IsEven ends A) (hB : IsEven ends B)
    (hX : IsEven ends X) (hc : ∀ e, e ∈ F ∨ e ∈ A ∨ e ∈ B)
    (hx : ∀ e ∈ F, (e ∈ X ↔ e ∈ A ∧ e ∈ B)) :
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  let D : Fin 5 → Finset E :=
    ![F, X, symmDiff X A, symmDiff X B, symmDiff (symmDiff (symmDiff X A) B) F]
  refine ⟨D, ?_, ?_, 0, hCF⟩
  · intro i
    fin_cases i
    · exact hF
    · exact hX
    · exact add_even ends hX hA
    · exact add_even ends hX hB
    · exact add_even ends (add_even ends (add_even ends hX hA) hB) hF
  · intro e
    have he : ∀ i : Fin 5, e ∈ D i ↔
        ![decide (e ∈ F), decide (e ∈ X), xor (decide (e ∈ X)) (decide (e ∈ A)),
          xor (decide (e ∈ X)) (decide (e ∈ B)),
          xor (xor (xor (decide (e ∈ X)) (decide (e ∈ A))) (decide (e ∈ B))) (decide (e ∈ F))] i = true := by
      intro i
      fin_cases i <;>
        by_cases h₁ : e ∈ X <;> by_cases h₂ : e ∈ A <;>
        by_cases h₃ : e ∈ B <;> by_cases h₄ : e ∈ F <;>
        simp [D, mem_symmDiff, h₁, h₂, h₃, h₄]
    rw [filter_congr (fun i _ => he i)]
    apply bits
    · simpa [or_assoc] using hc e
    · intro hf
      simp only [decide_eq_true_eq] at hf
      apply Bool.eq_iff_iff.mpr
      simpa using hx e hf

-- Adapted from the forest cancellation argument in the merged R3.H1 proof.
set_option maxHeartbeats 2200000 in
private lemma balance {I : Type} [Fintype I] [DecidableEq I]
    (b : I × I → Fin 3 → Fin 3 → ZMod 2)
    (hb : ∀ e, (∀ a, ∑ c, b e a c = 0) ∧ (∀ c, ∑ a, b e a c = 0)) :
    ∃ x : I → Fin 3, ∑ e : I × I, (if b e (x e.1) (x e.2) = 0 then (0 : I → ZMod 2)
      else (fun i => if i = e.1 then (1 : ZMod 2) else 0) +
        (fun i => if i = e.2 then (1 : ZMod 2) else 0)) = 0 := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L22-L24 (via LTS Wiki)
  have bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
    revert x
    decide
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L26-L28 (via LTS Wiki)
  have twice {M : Type} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
    have h : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
    simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : ZMod 2 => a • x) h
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L34-L34 (via LTS Wiki)
  let pin (i : I) : I → ZMod 2 := fun j => if j = i then 1 else 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L35-L35 (via LTS Wiki)
  let dir (e : I × I) := pin e.1 + pin e.2
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L36-L36 (via LTS Wiki)
  let touches (e : I × I) (i : I) := e.1 = i ∨ e.2 = i
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L39-L40 (via LTS Wiki)
  let Forest (t : Finset (I × I)) : Prop :=
    ∀ e ∈ t, ∃ p : I → ZMod 2, p e.1 ≠ p e.2 ∧ ∀ f ∈ t, f ≠ e → p f.1 = p f.2
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L42-L84 (via LTS Wiki)
  have leaf (t : Finset (I × I)) (ht : Forest t) (hne : t.Nonempty) (r : I) :
      ∃ i, i ≠ r ∧ ∃ e ∈ t, touches e i ∧ ∀ f ∈ t, touches f i → f = e := by
    induction t using Finset.strongInductionOn generalizing r with
    | _ t ih =>
      obtain ⟨e, he⟩ := hne
      obtain ⟨p, hp, hcut⟩ := ht e he
      obtain ⟨a, ha, hap, only⟩ :
          ∃ a, touches e a ∧ p a ≠ p r ∧ ∀ i, touches e i → p i ≠ p r → i = a := by
        have two : ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z := by decide
        by_cases h : p e.1 = p r
        · refine ⟨e.2, Or.inr rfl, by rw [← h]; exact hp.symm, ?_⟩
          rintro i (h'|h') hi
          · exact (hi (h' ▸ h)).elim
          · exact h'.symm
        · refine ⟨e.1, Or.inl rfl, h, ?_⟩
          rintro i (h'|h') hi
          · exact h'.symm
          · exact (hi (h' ▸ two _ _ _ hp h)).elim
      let s := t.filter fun f => f ≠ e ∧ p f.1 ≠ p r
      have sub : s ⊆ t := filter_subset _ _
      have face (f) (hf : f ∈ t) (hne : f ≠ e) (i) (hi : touches f i) :
          f ∈ s ↔ p i ≠ p r := by
        have h : p f.1 = p i := hi.elim (fun h => congrArg p h)
          (fun h => (hcut f hf hne).trans (congrArg p h))
        simp [s, hf, hne, h]
      by_cases hs : s.Nonempty
      · have lt : s ⊂ t := ⟨sub, fun h => by simpa [s] using h he⟩
        have fs : Forest s := by
          intro f hf
          obtain ⟨q,hq,h⟩ := ht f (sub hf)
          exact ⟨q,hq,fun g hg => h g (sub hg)⟩
        obtain ⟨i,hia,f,hf,hfi,uniq⟩ := ih s lt fs hs a
        have hi := (face f (sub hf) (mem_filter.mp hf).2.1 i hfi).mp hf
        refine ⟨i, fun h => hi (congrArg p h), f, sub hf, hfi, ?_⟩
        intro g hg hgi
        by_cases h : g = e
        · subst g
          exact (hia (only i hgi hi)).elim
        exact uniq g ((face g hg h i hgi).mpr hi) hgi
      · refine ⟨a, fun h => hap (congrArg p h), e, he, ha, ?_⟩
        intro f hf hfa
        by_contra h
        exact hs ⟨f, (face f hf h a hfa).mpr hap⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L86-L87 (via LTS Wiki)
  let Flat (t : Finset (I × I)) (g : (I → ZMod 2) → ZMod 2) :=
    ∀ e ∈ t, ∀ x, g (x + dir e) = g x
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L89-L116 (via LTS Wiki)
  have grow {t : Finset (I × I)} {g : (I → ZMod 2) → ZMod 2} (ht : Forest t)
      (hg : Flat t g) {e : I × I} (h : ∃ x, g (x + dir e) ≠ g x) :
      Forest (insert e t) := by
    obtain ⟨x,hx⟩ := h
    let p (i : I) := g (x + pin e.1 + pin i)
    have hp : p e.1 ≠ p e.2 := by
      simpa only [p, add_assoc, twice, add_zero, dir] using hx.symm
    have ht' (f) (hf : f ∈ t) : p f.1 = p f.2 := by
      have eq := hg f hf (x + pin e.1 + pin f.1)
      unfold dir at eq
      rw [← add_assoc, add_assoc _ (pin f.1) (pin f.1), twice, add_zero] at eq
      exact eq.symm
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact ⟨p,hp,fun u hu hne => ht' u ((mem_insert.mp hu).resolve_left hne)⟩
    obtain ⟨q,hq,hq'⟩ := ht f hf
    let a := q e.1 + q e.2
    have h1 : a + p e.1 * a = p e.2 * a := by
      have aux : ∀ x y a : ZMod 2, x ≠ y → a + x*a = y*a := by decide
      exact aux _ _ _ hp
    refine ⟨fun i => q i + p i * a, by simp [ht' f hf, hq], ?_⟩
    intro u hu hne
    rcases mem_insert.mp hu with rfl|hu
    · dsimp only
      rw [← h1, ← add_assoc, show q u.2 + a = q u.1 from by
        unfold a
        rw [add_left_comm, twice, add_zero]]
    · dsimp only
      rw [hq' u hu hne, ht' u hu]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L120-L120 (via LTS Wiki)
  let Table (J : Type) := J × J → Fin 3 → Fin 3 → ZMod 2
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L122-L123 (via LTS Wiki)
  let Centered (b : Table I) :=
    ∀ e, (∀ a, ∑ c, b e a c = 0) ∧ (∀ c, ∑ a, b e a c = 0)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L125-L125 (via LTS Wiki)
  let term (b : Table I) (x : I → Fin 3) (e : I × I) := b e (x e.1) (x e.2)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L127-L158 (via LTS Wiki)
  have cancel_leaf (b : Table I) (hb : Centered b)
      (t : Finset (I × I)) (ht : Forest t) (hne : t.Nonempty) :
      (∑ x : I → Fin 3, ∏ e ∈ t, term b x e) = 0 := by
    let d := hne.choose
    obtain ⟨i,_,e,he,hi,hu⟩ := leaf t ht hne d.1
    obtain ⟨p,hp,_⟩ := ht e he
    have ne : e.1 ≠ e.2 := fun h => hp (congrArg p h)
    let split := Equiv.piSplitAt i (fun _ => Fin 3)
    rw [← split.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    apply sum_eq_zero
    intro y _
    let x (a : Fin 3) := split.symm (a,y)
    have same (a : Fin 3) (j : I) (h : j ≠ i) : x a j = x 0 j := by
      simp [x,split,Equiv.piSplitAt_symm_apply,h]
    have at_i (a : Fin 3) : x a i = a := by simp [x,split,Equiv.piSplitAt_symm_apply]
    have rest (a : Fin 3) : (∏ f ∈ t.erase e, term b (x a) f) =
        ∏ f ∈ t.erase e, term b (x 0) f := by
      apply prod_congr rfl
      intro f hf
      obtain ⟨hfe,hft⟩ := mem_erase.mp hf
      have h : ¬ touches f i := fun u => hfe (hu f hft u)
      unfold term
      rw [same a f.1 (fun k => h (.inl k)), same a f.2 (fun k => h (.inr k))]
    change (∑ a, ∏ f ∈ t, term b (x a) f) = 0
    simp_rw [← prod_erase_mul _ _ he, rest]
    rw [← mul_sum]
    suffices (∑ a, term b (x a) e) = 0 by rw [this, mul_zero]
    rcases hi with h|h
    · have h' : e.2 ≠ i := h ▸ ne.symm
      simpa only [term, h, at_i, same _ e.2 h'] using (hb e).2 (x 0 e.2)
    · have h' : e.1 ≠ i := h ▸ ne
      simpa only [term, h, at_i, same _ e.1 h'] using (hb e).1 (x 0 e.1)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L160-L161 (via LTS Wiki)
  let inc (b : Table I) (x : I → Fin 3) (e : I × I) : I → ZMod 2 :=
    if term b x e = 0 then 0 else dir e
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L166-L202 (via LTS Wiki)
  have average (b : Table I) (hb : Centered b) (s t : Finset (I × I))
      (g : (I → ZMod 2) → ZMod 2) (ht : Forest t) (hg : Flat t g) :
      (∑ x : I → Fin 3, (∏ e ∈ t, term b x e) * g (∑ e ∈ s, inc b x e)) =
        (∑ x : I → Fin 3, ∏ e ∈ t, term b x e) * g 0 := by
    induction s using Finset.induction_on generalizing t g with
    | empty => simp only [sum_empty, sum_mul]
    | @insert e s he ih =>
      let dg (z : I → ZMod 2) := g (z + dir e) + g z
      have hd : Flat (insert e t) dg := by
        intro f hf z
        unfold dg
        rcases mem_insert.mp hf with rfl|hf
        · rw [add_assoc, twice, add_zero, add_comm (g z)]
        · rw [add_right_comm z, hg f hf, hg f hf]
      by_cases h : ∃ z, g (z + dir e) ≠ g z
      · have he' : e ∉ t := by
          obtain ⟨z,hz⟩ := h
          exact fun ht' => hz (hg _ ht' _)
        have ht' := grow ht hg h
        have hz := ih (insert e t) dg ht' hd
        rw [cancel_leaf b hb _ ht' (insert_nonempty _ _), zero_mul] at hz
        rw [← ih t g ht hg, ← add_zero (∑ x : I → Fin 3,
          (∏ u ∈ t, term b x u) * g (∑ u ∈ s, inc b x u)), ← hz, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [sum_insert he, prod_insert he']
        rcases bit (term b x e) with h0|h1
        · simp [inc, h0]
        · simp only [inc, h1, one_ne_zero, ↓reduceIte, one_mul, dg]
          rw [add_comm (dir e), ← mul_add, add_left_comm (g _) (g _) (g _), twice, add_zero]
      · push Not at h
        rw [← ih t g ht hg]
        apply sum_congr rfl
        intro x _
        rw [sum_insert he, add_comm]
        unfold inc
        split <;> simp only [add_zero, h]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L204-L210 (via LTS Wiki)
  change ∃ x : I → Fin 3, ∑ e, inc b x e = 0
  let g (y : I → ZMod 2) : ZMod 2 := if y = 0 then 1 else 0
  have eq := average b hb univ ∅ g (by simp [Forest]) (by simp [Flat])
  by_contra! h
  have odd : (3 : ZMod 2) = 1 := by decide
  simp [g, h, odd] at eq

private lemma parity_eval (g : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : E → ZMod 2) :
    g x = ∑ e, x e * g (Pi.single e 1) := by
  have hh : x = ∑ e, x e • (Pi.single e (1 : ZMod 2) : E → ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hh]
  simp [map_sum]


variable [Fintype V]

private lemma flow_tools (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e) :
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    (∀ T : Finset E, flow (fun e => if e ∈ T then 1 else 0) ↔ IsEven ends T) ∧
    (∀ S : Finset E, ∀ f : E → ZMod 2,
      (∀ p : V → ZMod 2, (∀ e ∈ S, p (l e) = p (r e)) →
        ∑ e, (p (l e) + p (r e)) * f e = 0) →
       ∃ z, flow z ∧ ∀ e ∉ S, z e = f e) ∧
    (∀ p : V → ZMod 2, ∀ f : E → ZMod 2,
      (∑ e, (p (l e) + p (r e)) * f e) =
        ∑ v, p v * ∑ e ∈ univ.filter (fun e => v ∈ ends e), f e) ∧
    (∀ f : E → ZMod 2, flow f ↔ ∀ v, ∑ e ∈ univ.filter (fun e => v ∈ ends e), f e = 0) := by
  intro flow
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L22-L24 (via LTS Wiki)
  have bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
    revert x
    decide
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L26-L28 (via LTS Wiki)
  have twice {M : Type} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
    have h : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
    simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : ZMod 2 => a • x) h
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L34-L34 (via LTS Wiki)
  let pin {J : Type} [DecidableEq J] (i : J) : J → ZMod 2 := fun j => if j = i then 1 else 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L219-L220 (via LTS Wiki)
  let bd (f : E → ZMod 2) (v : V) : ZMod 2 :=
    ∑ e ∈ univ.filter (fun e => v ∈ ends e), f e
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L222-L223 (via LTS Wiki)
  let cut (p : V → ZMod 2) (f : E → ZMod 2) : ZMod 2 :=
    ∑ e, (p (l e) + p (r e)) * f e
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L225-L225 (via LTS Wiki)
  let Flow (f : E → ZMod 2) : Prop := ∀ p, cut p f = 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L227-L227 (via LTS Wiki)
  let flag (C : Finset E) : E → ZMod 2 := fun e => if e ∈ C then 1 else 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L239-L242 (via LTS Wiki)
  have cut_add (p : V → ZMod 2) (x y : E → ZMod 2) :
      cut p (x + y) = cut p x + cut p y := by
    simp only [cut, Pi.add_apply, mul_add, sum_add_distrib]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L265-L280 (via LTS Wiki)
  have cut_eq (p : V → ZMod 2) (f : E → ZMod 2) :
      cut p f = ∑ v, p v * bd f v := by
    simp only [bd, sum_filter, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have split (v : V) :
        p v * (if v ∈ ends e then f e else 0) =
        (if v = l e then p v * f e else 0) + (if v = r e then p v * f e else 0) := by
      simp only [hend, Sym2.mem_iff]
      by_cases h : v = l e
      · simp [h, hl e]
      · by_cases h' : v = r e <;> simp [h, h', (hl e).symm]
    simp only [split, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, add_mul]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L282-L293 (via LTS Wiki)
  have flow_iff (f : E → ZMod 2) :
      Flow f ↔ ∀ v, bd f v = 0 := by
    constructor
    · intro h v
      have hv := h (pin v)
      rw [cut_eq ] at hv
      simpa [pin] using hv
    · intro h p
      rw [cut_eq ]
      simp [h]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L295-L303 (via LTS Wiki)
  have flow_flag (C : Finset E) : Flow (flag C) ↔ IsEven ends C := by
    rw [flow_iff ]
    apply forall_congr'
    intro v
    have h : (univ.filter fun e => v ∈ ends e).filter (fun e => e ∈ C) =
        C.filter fun e => v ∈ ends e := by ext; simp [and_comm]
    unfold bd flag
    rw [sum_boole, h, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L305-L349 (via LTS Wiki)
  have extend (S : Finset E) (f : E → ZMod 2)
      (good : ∀ p : V → ZMod 2, (∀ e ∈ S, p (l e) = p (r e)) → cut p f = 0) :
      ∃ z : E → ZMod 2, Flow z ∧ ∀ e ∉ S, z e = f e := by
    induction S using Finset.induction_on generalizing f with
    | empty => exact ⟨f, fun p => good p (by simp), fun _ _ => rfl⟩
    | @insert e S he ih =>
      by_cases h : ∀ p : V → ZMod 2, (∀ u ∈ S, p (l u) = p (r u)) → cut p f = 0
      · obtain ⟨z,hz,heq⟩ := ih f h
        exact ⟨z,hz,fun u hu => heq u (fun a => hu (mem_insert_of_mem a))⟩
      push Not at h
      obtain ⟨p,hp,hpf⟩ := h
      have diff : p (l e) ≠ p (r e) := by
        intro eq
        exact hpf (good p (by simpa only [forall_mem_insert] using And.intro eq hp))
      have one := (bit _).resolve_left hpf
      have cross {x y : ZMod 2} (h : x ≠ y) : x + y = 1 :=
        (bit _).resolve_left (mt CharTwo.add_eq_zero.mp h)
      have test (q : V → ZMod 2) (hq : ∀ u ∈ S, q (l u) = q (r u)) :
          cut q (f + pin e) = 0 := by
        rw [cut_add]
        have pa : cut q (pin e) = q (l e) + q (r e) := by simp [cut, pin]
        rw [pa]
        by_cases eq : q (l e) = q (r e)
        · rw [good q (by simpa only [forall_mem_insert] using And.intro eq hq), eq, twice, add_zero]
        have hpq : cut (q + p) f = 0 := by
          apply good
          intro u hu
          rcases mem_insert.mp hu with h|h
          · subst u
            exact CharTwo.add_eq_zero.mp (by
              simp only [Pi.add_apply]
              rw [add_add_add_comm, cross eq, cross diff, twice])
          · simp only [Pi.add_apply, hq u h, hp u h]
        have add : cut (q + p) f = cut q f + cut p f := by
          simp only [cut, Pi.add_apply, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
        rwa [add, one, ← cross eq] at hpq
      obtain ⟨z,hz,heq⟩ := ih _ test
      refine ⟨z,hz,fun u hu => ?_⟩
      simp only [mem_insert, not_or] at hu
      simp [heq u hu.2, pin, hu.1]
  exact ⟨flow_flag,extend,cut_eq,flow_iff⟩


-- Here C denotes the whole enlarged cycle. The blocks need only be
-- unions of components outside C. The second assumption is maximality
-- of their family of splits among covers with this same C.
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8000 in
private lemma lift_blocks (ends : E → Sym2 V) (l r : E → V) (hend : ∀ e, ends e = s(l e, r e))
    (hl : ∀ e, l e ≠ r e) (cub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (C : Finset E) (hc : IsEven ends C)
    {I : Type} [Fintype I] [DecidableEq I] (k : V → I) (hk : ∀ e ∉ C, k (l e) = k (r e)) :
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    let good := fun (f g : E → ZMod 2) => flow f ∧ flow g ∧ ∀ e ∉ C, f e ≠ 0 ∨ g e ≠ 0
    let splits := fun (f g : E → ZMod 2) (p : V → ZMod 2) =>
      (∀ e ∉ C, p (l e) = p (r e)) ∧
      (∀ h, h = f ∨ h = g → ∃ z, flow z ∧ ∀ e ∉ C, z e = p (l e) * h e)
    (∃ f g, good f g ∧ ∀ q : I → ZMod 2, splits f g (q ∘ k)) →
    (∀ f g, good f g → (∀ q : I → ZMod 2, splits f g (q ∘ k)) →
       ∀ p, splits f g p → ∃ q, p = q ∘ k) →
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  intro flow good splits hinit hmax

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L22-L24 (via LTS Wiki)
  have bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
    revert x
    decide
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L26-L28 (via LTS Wiki)
  have twice {M : Type} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
    have h : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
    simpa only [add_smul, one_smul, zero_smul] using congrArg (fun a : ZMod 2 => a • x) h
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L34-L34 (via LTS Wiki)
  let pin {J : Type} [DecidableEq J] (i : J) : J → ZMod 2 := fun j => if j = i then 1 else 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L35-L35 (via LTS Wiki)
  let dir (e : I × I) := pin e.1 + pin e.2
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L120-L120 (via LTS Wiki)
  let Table (I : Type) := I × I → Fin 3 → Fin 3 → ZMod 2
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L122-L123 (via LTS Wiki)
  let Centered (b : Table I) :=
    ∀ e, (∀ a, ∑ c, b e a c = 0) ∧ (∀ c, ∑ a, b e a c = 0)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L219-L220 (via LTS Wiki)
  let bd (f : E → ZMod 2) (v : V) : ZMod 2 :=
    ∑ e ∈ univ.filter (fun e => v ∈ ends e), f e
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L222-L223 (via LTS Wiki)
  let cut (p : V → ZMod 2) (f : E → ZMod 2) : ZMod 2 :=
    ∑ e, (p (l e) + p (r e)) * f e
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L225-L225 (via LTS Wiki)
  let Flow (f : E → ZMod 2) : Prop := ∀ p, cut p f = 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L227-L227 (via LTS Wiki)
  let flag (C : Finset E) : E → ZMod 2 := fun e => if e ∈ C then 1 else 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L229-L229 (via LTS Wiki)
  let edges (f : E → ZMod 2) : Finset E := univ.filter fun e => f e = 1
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L231-L233 (via LTS Wiki)
  have flag_edges (f : E → ZMod 2) : flag (edges f) = f := by
    funext e
    rcases bit (f e) with h|h <;> simp [flag, edges, h]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L239-L242 (via LTS Wiki)
  have cut_add (p : V → ZMod 2) (x y : E → ZMod 2) :
      cut p (x + y) = cut p x + cut p y := by
    simp only [cut, Pi.add_apply, mul_add, sum_add_distrib]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L244-L248 (via LTS Wiki)
  have cut_sum {I : Type} [Fintype I] (p : V → ZMod 2) (x : I → E → ZMod 2) :
      cut p (∑ i, x i) = ∑ i, cut p (x i) := by
    simp only [cut, Fintype.sum_apply, mul_sum]
    rw [sum_comm]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L250-L254 (via LTS Wiki)
  have flow_add {x y : E → ZMod 2} (hx : Flow x) (hy : Flow y) :
      Flow (x + y) := by
    intro p
    rw [cut_add, hx p, hy p, add_zero]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L256-L261 (via LTS Wiki)
  have flow_sum {I : Type} [Fintype I] {x : I → E → ZMod 2}
      (hx : ∀ i, Flow (x i)) : Flow (∑ i, x i) := by
    intro p
    rw [cut_sum]
    exact sum_eq_zero fun i _ => hx i p
  obtain ⟨ff,extn,ce,fi⟩ := flow_tools ends l r hend hl
  have cut_eq (p : V → ZMod 2) (f : E → ZMod 2) :
      cut p f = ∑ v, p v * bd f v := ce p f
  have flow_iff (f : E → ZMod 2) : Flow f ↔ ∀ v, bd f v = 0 := fi f
  have flow_flag (C : Finset E) : Flow (flag C) ↔ IsEven ends C := ff C
  have extend (S : Finset E) (f : E → ZMod 2)
      (good : ∀ p : V → ZMod 2, (∀ e ∈ S, p (l e) = p (r e)) → cut p f = 0) :
      ∃ z : E → ZMod 2, Flow z ∧ ∀ e ∉ S, z e = f e := extn S f good
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L394-L395 (via LTS Wiki)
  let obstruction (f : E → ZMod 2) : I → ZMod 2 :=
    fun i => cut (fun v => pin i (k v)) f
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L399-L406 (via LTS Wiki)
  have total_zero (f : E → ZMod 2) : (∑ i, obstruction f i) = 0 := by
    simp only [obstruction, cut_eq ]
    rw [sum_comm]
    simp only [← sum_mul, pin, sum_ite_eq, mem_univ, ↓reduceIte, one_mul]
    have h := cut_eq (fun _ => 1) f
    simpa [cut, twice] using h.symm
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L408-L413 (via LTS Wiki)
  have obstruction_sum {J : Type} [Fintype J] (x : J → E → ZMod 2) :
      obstruction (∑ j, x j) = ∑ j, obstruction (x j) := by
    funext i
    rw [Fintype.sum_apply]
    exact cut_sum (fun v => pin i (k v)) x
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L415-L420 (via LTS Wiki)
  have rotate_sum {J : Type} [Fintype J] (x : J → E → ZMod 2)
      (hx : ∑ j, x j = 0) (i : I) :
      (∑ j, obstruction (x j) i) = 0 := by
    rw [← Fintype.sum_apply, ← obstruction_sum, hx]
    simp [obstruction, cut]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L422-L423 (via LTS Wiki)
  let LocalAt (i : I) (f : E → ZMod 2) (C : Finset E) :=
    Flow f ∧ ∀ e ∉ C, k (l e) ≠ i → f e = 0
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L427-L465 (via LTS Wiki)
  have prod_at {a b : E → ZMod 2} (ha : Flow a) (hb : Flow b) (v : V)
      (za : ∀ e ∈ univ.filter (fun e => v ∈ ends e), e ∉ C → a e = 0)
      (zb : ∀ e ∈ univ.filter (fun e => v ∈ ends e), e ∉ C → b e = 0) :
      bd (a * b) v = 0 := by
    let S := univ.filter fun e => v ∈ ends e
    have trim (f : E → ZMod 2) (hf : ∀ e ∈ S, e ∉ C → f e = 0) :
        bd f v = ∑ e ∈ S.filter (fun e => e ∈ C), f e := by
      rw [sum_filter]
      exact sum_congr rfl fun e he => by
        by_cases h : e ∈ C
        · rw [if_pos h]
        · rw [if_neg h, hf e he h]
    have ea := (flow_iff a).mp ha v
    have eb := (flow_iff b).mp hb v
    rw [trim a za] at ea
    rw [trim b zb] at eb
    rw [trim (a * b) (fun e he h => by simp [za e he h])]
    have eq : S.filter (fun e => e ∈ C) = C.filter (fun e => v ∈ ends e) := by
      ext
      simp [S, and_comm]
    have ev : Even (S.filter (fun e => e ∈ C)).card := eq.symm ▸ hc v
    have le : (S.filter (fun e => e ∈ C)).card ≤ 3 := (card_filter_le _ _).trans_eq (cub v)
    obtain ⟨n,hn⟩ := ev
    rcases show (S.filter (fun e => e ∈ C)).card = 0 ∨
        (S.filter (fun e => e ∈ C)).card = 2 by omega with h|h
    · rw [card_eq_zero.mp h, sum_empty]
    obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp h
    simp only [h, sum_pair hxy, CharTwo.add_eq_zero, Pi.mul_apply] at ea eb ⊢
    rw [ea, eb]
  have local_product (hc : IsEven ends C) {i j : I} {a b : E → ZMod 2}
      (ha : LocalAt i a C) (hb : LocalAt j b C)
      (v : V) (hi : k v ≠ i) (hj : k v ≠ j) :
      bd (a * b) v = 0 := by
    let S := univ.filter fun e => v ∈ ends e
    have off (e) (he : e ∈ S) (h : e ∉ C) : k (l e) = k v := by
      have hmem := (mem_filter.mp he).2
      rw [hend, Sym2.mem_iff] at hmem
      rcases hmem with h'|h'
      · rw [h']
      · rw [h', hk e h]
    exact prod_at ha.1 hb.1 v (fun e he h => ha.2 e h (by rwa [off e he h]))
      (fun e he h => hb.2 e h (by rwa [off e he h]))
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L467-L492 (via LTS Wiki)
  have pair_only (i j : I) (g : I → ZMod 2) (hs : ∑ u, g u = 0)
      (ho : ∀ u, u ≠ i → u ≠ j → g u = 0) :
      g = if g i = 0 then 0 else dir (i,j) := by
    by_cases h : i = j
    · subst j
      have h0 : g i = 0 := (sum_eq_single i
        (fun u _ hu => ho u hu hu) (by simp) : (∑ u, g u) = g i).symm.trans hs
      rw [if_pos h0]
      funext u
      by_cases hu : u = i
      · exact hu.symm ▸ h0
      exact ho u hu hu
    have rep (u : I) : g u = (if u = i then g i else 0) + (if u = j then g j else 0) := by
      by_cases hi : u = i
      · simp [hi,h]
      by_cases hj : u = j
      · simp [hj,Ne.symm h]
      simp [hi,hj,ho u hi hj]
    have eq := sum_congr (s₁ := (univ : Finset I)) rfl (fun u _ => rep u)
    simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at eq
    have heq := CharTwo.add_eq_zero.mp eq.symm
    funext u
    rw [rep u, ← heq]
    rcases bit (g i) with h0|h1
    · simp [h0]
    · simp [h1, dir, pin]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L494-L506 (via LTS Wiki)
  have pair_obstruction (hc : IsEven ends C) {i j : I} {a b : E → ZMod 2}
      (ha : LocalAt i a C) (hb : LocalAt j b C) :
      obstruction (a * b) =
        if obstruction (a * b) i = 0 then 0 else dir (i,j) := by
    apply pair_only i j _ (total_zero _)
    intro u hui huj
    refine (cut_eq (fun v => pin u (k v)) (a * b)).trans ?_
    apply sum_eq_zero
    intro v _
    by_cases h : k v = u
    · rw [local_product hc ha hb v (h ▸ hui) (h ▸ huj), mul_zero]
    simp [pin,h]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L509-L509 (via LTS Wiki)
  let rot (f g : E → ZMod 2) : Fin 3 → E → ZMod 2 := ![f, g, f + g]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L511-L514 (via LTS Wiki)
  have rot_sum (f g : E → ZMod 2) : ∑ t, rot f g t = 0 := by
    rw [Fin.sum_univ_three]
    exact twice (f + g)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L516-L519 (via LTS Wiki)
  have rot_preserves (f g : E → ZMod 2) (t : Fin 3) (e : E)
      (h : f e ≠ 0 ∨ g e ≠ 0) : rot f g t e ≠ 0 ∨ rot g (f + g) t e ≠ 0 := by
    fin_cases t <;> simp [rot, CharTwo.add_eq_zero] at * <;> grind
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L521-L528 (via LTS Wiki)
  have local_rot {i : I} {f g : E → ZMod 2}
      (hf : LocalAt i f C) (hg : LocalAt i g C) (t : Fin 3) :
      LocalAt i (rot f g t) C := by
    fin_cases t
    · exact hf
    · exact hg
    · exact ⟨flow_add hf.1 hg.1, fun e he hi => by simp [rot, hf.2 e he hi, hg.2 e he hi]⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L530-L554 (via LTS Wiki)
  have compatible (hc : IsEven ends C)
      (a b : I → Fin 3 → E → ZMod 2)
      (ha : ∀ i t, LocalAt i (a i t) C) (hb : ∀ i t, LocalAt i (b i t) C)
      (sa : ∀ i, ∑ t, a i t = 0) (sb : ∀ i, ∑ t, b i t = 0) :
      ∃ x : I → Fin 3, obstruction ((∑ i, a i (x i)) * (∑ j, b j (x j))) = 0 := by
    let t : Table I := fun e u v => obstruction (a e.1 u * b e.2 v) e.1
    have centered : Centered t := by
      rintro ⟨i,j⟩
      constructor
      · intro u
        exact rotate_sum (fun v => a i u * b j v) (by rw [← mul_sum, sb, mul_zero]) i
      · intro v
        exact rotate_sum (fun u => a i u * b j v) (by rw [← sum_mul, sa, zero_mul]) i
    obtain ⟨x,hx⟩ := balance t centered
    refine ⟨x, ?_⟩
    rw [Fintype.sum_prod_type] at hx
    refine Eq.trans ?_ hx
    rw [sum_mul, obstruction_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, obstruction_sum]
    apply sum_congr rfl
    intro j _
    exact pair_obstruction hc (ha i (x i)) (hb j (x j))
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L556-L560 (via LTS Wiki)
  have off_sum (a : I → E → ZMod 2) (ha : ∀ i, LocalAt i (a i) C)
      (e : E) (he : e ∉ C) : (∑ i, a i) e = a (k (l e)) e := by
    rw [Fintype.sum_apply]
    exact sum_eq_single _ (fun i _ h => (ha i).2 e he h.symm) (by simp)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L587-L597 (via LTS Wiki)
  have test_components (f : E → ZMod 2) (h : obstruction f = 0) (q : I → ZMod 2) :
      cut (fun v => q (k v)) f = 0 := by
    have hz : (∑ i, q i * obstruction f i) = 0 := by simp [h]
    simp only [obstruction, cut, mul_sum] at hz
    rw [sum_comm] at hz
    refine Eq.trans ?_ hz
    apply sum_congr rfl
    intro e _
    simp only [← mul_assoc, ← sum_mul, mul_add, sum_add_distrib, pin]
    simp

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/opg-strong-5-cycle-double-cover-conjecture.R3.H1.lean#L562-L585 (via LTS Wiki)
  obtain ⟨f,g,⟨hf,hg,cov⟩,hblocks⟩ := hinit
  have piece (t : E → ZMod 2) (ht : t = f ∨ t = g) (i : I) :
      ∃ z : E → ZMod 2, Flow z ∧ ∀ e ∉ C, z e = if k (l e) = i then t e else 0 := by
    obtain ⟨z,hz,eq⟩ := (hblocks (pin i)).2 t ht
    refine ⟨z,hz,fun e he => ?_⟩
    rw [eq e he]
    simp [pin, ite_mul]
  choose u hu eu using piece f (Or.inl rfl)
  choose v hv ev using piece g (Or.inr rfl)
  have lu (i) : LocalAt i (u i) C :=
    ⟨hu i, fun e he hi => (eu i e he).trans (if_neg hi)⟩
  have lv (i) : LocalAt i (v i) C :=
    ⟨hv i, fun e he hi => (ev i e he).trans (if_neg hi)⟩
  let a (i) := rot (u i) (v i)
  let b (i) := rot (v i) (u i + v i)
  have ha (i t) : LocalAt i (a i t) C := local_rot (lu i) (lv i) t
  have hb (i t) : LocalAt i (b i t) C := local_rot (lv i) (ha i 2) t
  obtain ⟨x,hx⟩ := compatible hc a b ha hb (fun _ => rot_sum _ _) (fun _ => rot_sum _ _)
  let A := ∑ i, a i (x i)
  let B := ∑ i, b i (x i)
  have hA : Flow A := flow_sum (fun i => (ha i (x i)).1)
  have hB : Flow B := flow_sum (fun i => (hb i (x i)).1)
  have hcov (e) (he : e ∉ C) : A e ≠ 0 ∨ B e ≠ 0 := by
    unfold A B
    rw [off_sum _ (fun i => ha i (x i)) e he, off_sum _ (fun i => hb i (x i)) e he]
    apply rot_preserves
    rw [eu _ e he, ev _ e he, if_pos rfl, if_pos rfl]
    exact cov e he
  have block_part (q : I → ZMod 2) (w : I → E → ZMod 2) (hw : ∀ i, LocalAt i (w i) C) :
      ∃ z, Flow z ∧ ∀ e ∉ C, z e = q (k (l e)) * (∑ i, w i) e := by
    let z (i) := if q i = 1 then w i else 0
    have hz (i) : LocalAt i (z i) C := by
      by_cases h : q i = 1
      · simpa [z,h] using hw i
      · simp [z,h,LocalAt,Flow,cut]
    refine ⟨∑ i, z i, flow_sum (fun i => (hz i).1), fun e he => ?_⟩
    rw [off_sum z hz e he, off_sum w hw e he]
    rcases bit (q (k (l e))) with h|h <;> simp [z,h]
  have follows (q : I → ZMod 2) : splits A B (q ∘ k) := by
    refine ⟨fun e he => congrArg q (hk e he), ?_⟩
    rintro w (rfl|rfl)
    · exact block_part q (fun i => a i (x i)) (fun i => ha i (x i))
    · exact block_part q (fun i => b i (x i)) (fun i => hb i (x i))
  have annih (p : V → ZMod 2) (hp : splits A B p) : cut p (A * B) = 0 := by
    obtain ⟨q,rfl⟩ := hmax A B ⟨hA,hB,hcov⟩ follows p hp
    exact test_components (A * B) hx q


  -- Vary each coordinate by an arbitrary circulation supported inside C.
  -- The mixed product of two such variations is itself a circulation.
  let inside (d : E → ZMod 2) := Flow d ∧ ∀ e ∉ C, d e = 0
  have iz : inside 0 := by simp [inside,Flow,cut]
  have plus {d t} (hd : inside d) (ht : inside t) : inside (d+t) :=
    ⟨flow_add hd.1 ht.1, fun e he => by simp [hd.2 e he, ht.2 e he]⟩
  have prod {d t} (hd : inside d) (ht : inside t) : Flow (d*t) :=
    (flow_iff _).mpr (fun v => prod_at hd.1 ht.1 v (fun e _ he => hd.2 e he)
      (fun e _ he => ht.2 e he))
  have badd (f g : E → ZMod 2) : bd (f+g) = bd f + bd g := by
    funext v
    simp only [bd, Pi.add_apply, sum_add_distrib]
  let W : Submodule (ZMod 2) (V → ZMod 2) := {
    carrier := {y | ∃ d t w, inside d ∧ inside t ∧ (∀ e ∈ C, w e = 0) ∧
      bd (A*d + B*t + w) = y}
    zero_mem' := by
      refine ⟨0,0,0,iz,iz,fun _ _ => rfl,?_⟩
      funext v
      simp [bd]
    add_mem' := by
      rintro y z ⟨d,t,w,hd,ht,hw,rfl⟩ ⟨d',t',w',hd',ht',hw',rfl⟩
      refine ⟨d+d',t+t',w+w',plus hd hd',plus ht ht',?_,?_⟩
      · intro e he
        simp [hw e he, hw' e he]
      · rw [← badd, mul_add, mul_add]
        congr 1
        abel
    smul_mem' := by
      rintro c y ⟨d,t,w,hd,ht,hw,rfl⟩
      rcases bit c with rfl|rfl
      · refine ⟨0,0,0,iz,iz,fun _ _ => rfl,?_⟩
        funext v
        simp [bd]
      · exact ⟨d,t,w,hd,ht,hw,by rw [one_smul]⟩ }

  have member : bd (A * B) ∈ W := by
    by_contra hn
    obtain ⟨L,hL,ker⟩ := Submodule.exists_le_ker_of_notMem hn
    let p : V → ZMod 2 := fun v => L (Pi.single v 1)
    have eval (m : E → ZMod 2) : L (bd m) = cut p m := by
      rw [cut_eq, parity_eval]
      apply sum_congr rfl
      intro v _
      exact mul_comm _ _
    have vanish (d t w : E → ZMod 2) (hd : inside d) (ht : inside t)
        (hw : ∀ e ∈ C, w e = 0) : cut p (A*d + B*t + w) = 0 := by
      rw [← eval]
      exact ker ⟨d,t,w,hd,ht,hw,rfl⟩
    have pc (e) (he : e ∉ C) : p (l e) = p (r e) := by
      have h := vanish 0 0 (pin e) iz iz (fun j hj => by
        have hj' : j ≠ e := fun eq => he (eq ▸ hj)
        simp [pin,hj'])
      simpa [cut,pin,CharTwo.add_eq_zero] using h
    apply hL
    rw [eval]
    apply annih p
    refine ⟨pc, ?_⟩
    intro m hm
    have fm : Flow m := hm.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB)
    apply extend C (fun e => p (l e) * m e)
    intro q hq
    let d : E → ZMod 2 := fun e => if e ∈ C then q (l e) else 0
    have hd : inside d := by
      refine ⟨?_, fun e he => by simp [d,he]⟩
      intro u
      have hh := (flow_flag C).mpr hc (q * u)
      refine Eq.trans ?_ hh
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ C
      · simp only [d,flag,if_pos he,Pi.mul_apply,hq e he]
        ring
      · simp [d,flag,he]
    have zero : cut p (m*d) = 0 := by
      rcases hm with rfl|rfl
      · simpa using vanish d 0 0 hd iz (by simp)
      · simpa using vanish 0 d 0 iz hd (by simp)
    have eq : cut q (fun e => p (l e) * m e) + cut p (m*d) = cut (q*p) m := by
      simp only [cut, ← sum_add_distrib, Pi.mul_apply]
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ C
      · simp only [d, if_pos he,hq e he,twice,zero_mul,zero_add]
        ring
      · simp only [d,if_neg he,pc e he]
        ring
    rwa [zero, add_zero, fm] at eq

  obtain ⟨d,t,w,hd,ht,hw,eq⟩ := member
  let z := (A * B) + (A*d + B*t + w)
  have hz : Flow z := by
    apply (flow_iff _).mpr
    intro v
    unfold z
    rw [badd,eq,twice]
    rfl
  let X := z + t*d
  have hX : Flow X := flow_add hz (prod ht hd)
  have mapped (j : E → ZMod 2) (hj : Flow j) : IsEven ends (edges j) :=
    (flow_flag _).mp (by rw [flag_edges]; exact hj)
  apply assemble ends C C (edges (A+t)) (edges (B+d)) (edges X) (Subset.refl _) hc
    (mapped _ (flow_add hA ht.1)) (mapped _ (flow_add hB hd.1)) (mapped _ hX)
  · intro e
    by_cases he : e ∈ C
    · exact Or.inl he
    right
    simp only [edges, mem_filter, mem_univ, true_and, Pi.add_apply,ht.2 e he, hd.2 e he, add_zero]
    exact (hcov e he).imp (fun h => (bit _).resolve_left h) (fun h => (bit _).resolve_left h)
  · intro e he
    have hxe : X e = (A+t) e * (B+d) e := by
      simp only [X,z,Pi.mul_apply,Pi.add_apply,hw e he]
      ring
    simp only [edges,mem_filter,mem_univ,true_and,hxe]
    have test : ∀ a b : ZMod 2, a*b = 1 ↔ a = 1 ∧ b = 1 := by decide
    exact test _ _


-- A finite family of binary functions closed under the Boolean operations
-- consists of all functions constant on the classes it distinguishes.
private lemma block_form (P : Set (V → ZMod 2)) (zero : (0 : V → ZMod 2) ∈ P)
    (one : (1 : V → ZMod 2) ∈ P)
    (add : ∀ p ∈ P, ∀ q ∈ P, p + q ∈ P) (mul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : V → I),
      (∀ p, p ∈ P ↔ ∃ q : I → ZMod 2, p = q ∘ k) ∧
      ∀ v w, (∀ p ∈ P, p v = p w) → k v = k w := by
  classical
  let I := ↥P → ZMod 2
  let k (v : V) : I := fun p => p.1 v
  refine ⟨I,inferInstance,inferInstance,k,?_,?_⟩
  · intro p
    constructor
    · exact fun hp => ⟨fun i => i ⟨p,hp⟩,rfl⟩
    rintro ⟨q,rfl⟩
    have pin (i : I) : (fun v => if k v = i then (1 : ZMod 2) else 0) ∈ P := by
      let t (a : ↥P) := if i a = 1 then a.val else a.val + 1
      have prod (s : Finset (↥P)) : ∏ a ∈ s, t a ∈ P := by
        induction s using Finset.induction_on with
        | empty => simpa using one
        | @insert a s ha ih =>
          rw [prod_insert ha]
          apply mul _ _ _ ih
          unfold t
          split
          · exact a.property
          · exact add _ a.property _ one
      have ht (a : ↥P) (v : V) : t a v = if k v a = i a then 1 else 0 := by
        have aux : ∀ x y : ZMod 2, (if y = 1 then x else x + 1) = if x = y then 1 else 0 := by decide
        simpa [t,k,ite_apply] using aux (a.val v) (i a)
      have eq : (fun v => if k v = i then (1 : ZMod 2) else 0) = ∏ a, t a := by
        funext v
        rw [Fintype.prod_apply]
        by_cases hv : k v = i
        · simp [ht,hv]
        · rw [if_neg hv]
          obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
          exact (prod_eq_zero (mem_univ a) (by rw [ht,if_neg ha])).symm
      rw [eq]
      exact prod univ
    let b (i : I) := fun v => if k v = i then q i else 0
    have hs (s : Finset I) : ∑ i ∈ s, b i ∈ P := by
      induction s using Finset.induction_on with
      | empty => simpa using zero
      | @insert i s hi ih =>
        rw [sum_insert hi]
        apply add _ _ _ ih
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (q i) with h|h
        · simpa [b,h,Pi.zero_def] using zero
        · simpa [b,h] using pin i
    have eq : q ∘ k = ∑ i, b i := by
      funext v
      rw [Fintype.sum_apply, sum_eq_single (k v)]
      · simp [b]
      · intro i _ hi
        simp [b,hi.symm]
      · simp
    rw [eq]
    exact hs univ
  · intro v w h
    funext a
    exact h a.val a.property


private lemma start_cover (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e) (C : Finset E)
    (col : E → Fin 3) (hcol : ∀ e ∈ C, col e = 0)
    (hpar : ∀ i (p : V → ZMod 2), (∀ e, col e ≠ i → p (l e) = p (r e)) →
        ∑ e, (p (l e) + p (r e)) = 0) :
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    ∃ (U : Finset E) (f g : E → ZMod 2), C ⊆ U ∧ IsEven ends U ∧
      flow f ∧ flow g ∧ ∀ e ∉ U, f e ≠ 0 ∨ g e ≠ 0 := by
  intro flow
  obtain ⟨flow_flag,extend,_⟩ := flow_tools ends l r hend hl
  let edges (f : E → ZMod 2) := univ.filter fun e => f e = 1
  have piece (i : Fin 3) : ∃ f : E → ZMod 2, flow f ∧ ∀ e, col e = i → f e = 1 := by
    let S := univ.filter fun e => col e ≠ i
    have test (p : V → ZMod 2) (hp : ∀ e ∈ S, p (l e) = p (r e)) : (∑ e, (p (l e) + p (r e)) * (1 : E → ZMod 2) e) = 0 := by
      simpa using hpar i p (fun e he => hp e (by simp [S,he]))
    obtain ⟨f,hf,eq⟩ := extend S 1 test
    exact ⟨f,hf,fun e he => eq e (by simp [S,he])⟩
  choose f hf eq using piece
  refine ⟨edges (f 0), f 1, f 2, ?_, (flow_flag _).mp ?_, hf 1, hf 2, ?_⟩
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,eq 0 e (hcol e he)⟩
  · have eqf : (fun e => if e ∈ edges (f 0) then (1 : ZMod 2) else 0) = f 0 := by
      funext e
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (f 0 e) with h|h <;> simp [edges,h]
    rw [eqf]
    exact hf 0
  · intro e he
    have ne : col e ≠ 0 := fun h => he (mem_filter.mpr ⟨mem_univ _,eq 0 e h⟩)
    rcases (show col e = 1 ∨ col e = 2 by omega) with h|h
    · exact Or.inl (by rw [eq 1 e h]; decide)
    · exact Or.inr (by rw [eq 2 e h]; decide)


omit [Fintype E] [Fintype V] in
private lemma extract_circuit (ends : E → Sym2 V) (T : Finset E) (w : E → ZMod 2)
    (ht : IsEven ends T) (hn : ∑ e ∈ T, w e ≠ 0) :
    ∃ D ⊆ T, IsCircuit ends D ∧ ∑ e ∈ D, w e ≠ 0 := by
  classical
  let K := T.powerset.filter fun d => IsEven ends d ∧ ∑ e ∈ d, w e ≠ 0
  obtain ⟨D,hd,hmin⟩ := exists_min_image K Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht,hn⟩⟩
  obtain ⟨hs,hD,n⟩ := mem_filter.mp hd
  have sub := mem_powerset.mp hs
  refine ⟨D,sub,⟨?_,hD,?_⟩,n⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at n
    exact n rfl
  intro B hB ne ev
  by_cases nz : ∑ e ∈ B, w e ≠ 0
  · exact eq_of_subset_of_card_le hB
      (hmin B (mem_filter.mpr ⟨mem_powerset.mpr (hB.trans sub),ev,nz⟩))
  have hs' : IsEven ends (D \ B) := by
    have eq : D \ B = symmDiff D B := by
      ext e
      simp only [mem_sdiff,mem_symmDiff]
      exact ⟨Or.inl,fun h => h.resolve_right fun k => k.2 (hB k.1)⟩
    rw [eq]
    exact add_even ends hD ev
  have hsum := sum_sdiff hB (f := w)
  rw [not_not.mp nz, add_zero] at hsum
  have hh := hmin (D \ B) (mem_filter.mpr
    ⟨mem_powerset.mpr (sdiff_subset.trans sub),hs',by rwa [hsum]⟩)
  rw [card_sdiff_of_subset hB] at hh
  have := card_pos.mpr ne
  have := card_le_card hB
  omega


-- A nonsplittable restriction has a witness on one auxiliary circuit.
set_option maxHeartbeats 600000 in
private lemma witness (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e)
    (C U : Finset E) (hc : IsCircuit ends C) (hu : IsEven ends U) (sub : C ⊆ U)
    (p : V → ZMod 2) (hp : ∀ e ∉ U, p (l e) = p (r e)) (h : E → ZMod 2) :
    let flow := fun f : E → ZMod 2 => ∀ t : V → ZMod 2, ∑ e, (t (l e) + t (r e)) * f e = 0
    flow h → (¬ ∃ z, flow z ∧ ∀ e ∉ U, z e = p (l e) * h e) →
    ∃ D ⊆ U, IsCircuit ends D ∧ Disjoint D C ∧
      ∑ e ∈ D, (p (l e) + p (r e)) * h e ≠ 0 := by
  intro flow fh bad
  obtain ⟨flag,extend,_⟩ := flow_tools ends l r hend hl
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have part (T : Finset E) (ht : IsEven ends T) (q : V → ZMod 2)
      (hq : ∀ e ∈ T, q (l e) = q (r e)) : IsEven ends (T.filter fun e => q (l e) = 1) := by
    apply (flag _).mp
    intro t
    refine Eq.trans ?_ ((flag T).mpr ht (t*q))
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T
    · rcases bit (q (r e)) with a|a <;> simp [he,hq e he,a]
    · simp [he]
  by_contra hn
  apply bad
  apply extend U (fun e => p (l e) * h e)
  intro t ht
  have const : ∃ i : ZMod 2, ∀ e ∈ C, t (l e) = i := by
    let L := C.filter fun e => t (l e) = 1
    by_cases ne : L.Nonempty
    · have eq := hc.2.2 L (filter_subset _ _) ne
        (part C hc.2.1 t (fun e he => ht e (sub he)))
      exact ⟨1,fun e he => (mem_filter.mp (show e ∈ L from eq.symm ▸ he)).2⟩
    · exact ⟨0,fun e he => (bit _).resolve_right (fun h' => ne ⟨e,mem_filter.mpr ⟨he,h'⟩⟩)⟩
  obtain ⟨i,hi⟩ := const
  let q (v : V) := t v + i
  have hq (e) (he : e ∈ U) : q (l e) = q (r e) := by simp [q, ht e he]
  let T := U.filter fun e => q (l e) = 1
  have td : Disjoint T C := by
    apply disjoint_left.mpr
    intro e he hc'
    have hh := (mem_filter.mp he).2
    simp [q,hi e hc',CharTwo.add_self_eq_zero] at hh
  have hT := part U hu q hq
  have zero : ∑ e ∈ T, (p (l e) + p (r e)) * h e = 0 := by
    by_contra nz
    obtain ⟨D,hs,hd,hw⟩ := extract_circuit ends T _ hT nz
    exact hn ⟨D,hs.trans (filter_subset _ _),hd,td.mono_left hs,hw⟩
  refine Eq.trans ?_ (show (∑ e ∈ T, (p (l e) + p (r e)) * h e) +
    ∑ e, ((q*p) (l e) + (q*p) (r e)) * h e = 0 by rw [zero,fh,add_zero])
  unfold T
  rw [sum_filter]
  simp only [Pi.mul_apply]
  have expand : (∑ e ∈ U, if q (l e) = 1 then (p (l e) + p (r e)) * h e else 0) =
      ∑ e, if e ∈ U then (if q (l e) = 1 then (p (l e) + p (r e)) * h e else 0) else 0 := by
    conv_rhs => rw [← sum_filter]
    simp
  rw [expand, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have diff : t (l e) + t (r e) = q (l e) + q (r e) := by
    unfold q
    rw [add_add_add_comm (t (l e)) i,CharTwo.add_self_eq_zero,add_zero]
  rw [diff]
  by_cases he : e ∈ U
  · rcases bit (q (r e)) with a|a <;>
      simp [he,hq e he,a,CharTwo.add_self_eq_zero]
  · simp only [if_neg he,zero_add,hp e he]
    ring


-- At a minimum every auxiliary circuit crossed by an exterior cut uses
-- all four labels. A missing label lets us remove that circuit.
private lemma full_labels (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e)
    (C U D : Finset E) (f g : E → ZMod 2)
    (sub : D ⊆ U) (hd : IsEven ends D) (sep : Disjoint D C) :
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    let good := fun (U : Finset E) (f g : E → ZMod 2) =>
      C ⊆ U ∧ IsEven ends U ∧ flow f ∧ flow g ∧ ∀ e ∉ U, f e ≠ 0 ∨ g e ≠ 0
    let free := fun U : Finset E => {p : V → ZMod 2 | ∀ e ∉ U, p (l e) = p (r e)}
    good U f g →
    (∀ T a b, good T a b → (free U).ncard ≤ (free T).ncard) →
    (∃ p ∈ free U, ∃ e ∈ D, p (l e) ≠ p (r e)) →
    ∀ i j : ZMod 2, ∃ e ∈ D, f e = i ∧ g e = j := by
  classical
  intro flow good free hu low test i j
  by_contra miss
  obtain ⟨p,hp,e,he,ne⟩ := test
  have lt : free (U \ D) ⊂ free U := by
    constructor
    · exact fun q h a ha => h a (fun hx => ha (mem_sdiff.mp hx).1)
    · exact fun h => ne (h hp e (fun hx => (mem_sdiff.mp hx).2 he))
  obtain ⟨hc,ev,hf,hg,cov⟩ := hu
  let flag := fun k : ZMod 2 => fun a => if a ∈ D then k else 0
  have shift (m : E → ZMod 2) (hm : flow m) (k : ZMod 2) : flow (m + flag k) := by
    have hk : flow (flag k) := by
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) k with rfl|rfl
      · simp [flow,flag]
      · exact ((flow_tools ends l r hend hl).1 D).mpr hd
    intro q
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hm q, hk q, add_zero]
  apply (Set.ncard_lt_ncard lt).not_ge
  refine low (U \ D) (f + flag i) (g + flag j) ⟨?_,?_,shift f hf i,shift g hg j,?_⟩
  · exact fun a ha => mem_sdiff.mpr ⟨hc ha,fun h => disjoint_left.mp sep h ha⟩
  · have eq : U \ D = symmDiff U D := by
      ext a
      simp only [mem_sdiff,mem_symmDiff]
      exact ⟨Or.inl,fun h => h.resolve_right fun k => k.2 (sub k.1)⟩
    rw [eq]
    exact add_even ends ev hd
  · intro a ha
    by_cases h : a ∈ D
    · by_contra! hzero
      simp [flag,h,CharTwo.add_eq_zero] at hzero
      exact miss ⟨a,h,hzero⟩
    · simpa [flag,h] using cov a (fun h' => ha (mem_sdiff.mpr ⟨h',h⟩))


set_option maxHeartbeats 1000000 in
private lemma optimize (ends : E → Sym2 V) (l r : E → V)
    (hend : ∀ e, ends e = s(l e, r e)) (hl : ∀ e, l e ≠ r e)
    (cub : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3) (C : Finset E) (hc : IsCircuit ends C) :
    let flow := fun f : E → ZMod 2 => ∀ p : V → ZMod 2, ∑ e, (p (l e) + p (r e)) * f e = 0
    let good := fun (U : Finset E) (f g : E → ZMod 2) =>
      C ⊆ U ∧ IsEven ends U ∧ flow f ∧ flow g ∧ ∀ e ∉ U, f e ≠ 0 ∨ g e ≠ 0
    let free := fun U : Finset E => {p : V → ZMod 2 | ∀ e ∉ U, p (l e) = p (r e)}
    let P := fun (U : Finset E) (f g : E → ZMod 2) =>
      {p ∈ free U | ∀ h, h = f ∨ h = g → ∃ z, flow z ∧ ∀ e ∉ U, z e = p (l e) * h e}
    (∃ U f g, good U f g) →
    (∀ U f g, good U f g →
      (∃ p ∈ P U f g, ∃ q ∈ P U f g, ∃ D ⊆ U, IsCircuit ends D ∧ Disjoint D C ∧
        (∀ a b, good U a b → ∀ i j : ZMod 2, ∃ e ∈ D, a e = i ∧ b e = j) ∧
        ∃ h, (h = f ∨ h = g) ∧ ∑ e ∈ D, ((p*q) (l e) + (p*q) (r e)) * h e ≠ 0) →
      ∃ T a b, good T a b ∧
        ((free T).ncard < (free U).ncard ∨
          ((free T).ncard = (free U).ncard ∧ (P U f g).ncard < (P T a b).ncard))) →
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  classical
  intro flow good free P start improve
  let Z := Finset E × (E → ZMod 2) × (E → ZMod 2)
  let choices := (univ : Finset Z).filter fun t => good t.1 t.2.1 t.2.2
  have ne : choices.Nonempty := by
    obtain ⟨U,f,g,h⟩ := start
    exact ⟨(U,f,g), mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨y,hy,lo⟩ := exists_min_image choices (fun t => (free t.1).ncard) ne
  let best := choices.filter fun t => (free t.1).ncard = (free y.1).ncard
  obtain ⟨⟨U,f,g⟩,hu,hi⟩ := exists_max_image best
    (fun t => (P t.1 t.2.1 t.2.2).ncard) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have hu' : good U f g := (mem_filter.mp (mem_filter.mp hu).1).2
  have hmin : (free U).ncard = (free y.1).ncard := (mem_filter.mp hu).2
  have hbest (T a b) (h : good T a b) (eq : (free T).ncard = (free U).ncard) :
      (P T a b).ncard ≤ (P U f g).ncard :=
    hi (T,a,b) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,eq.trans hmin⟩)
  have prod (p) (hp : p ∈ P U f g) (q) (hq : q ∈ P U f g) : p*q ∈ P U f g := by
    by_contra hn
    have hfree : p*q ∈ free U := by
      intro e he
      simp only [Pi.mul_apply,hp.1 e he,hq.1 e he]
    have no : ¬ (∀ h, h = f ∨ h = g → ∃ z, flow z ∧ ∀ e ∉ U, z e = (p*q) (l e) * h e) :=
      fun h => hn ⟨hfree,h⟩
    obtain ⟨m,hm,hbad⟩ := not_forall.mp no |>.imp fun _ hn' => Classical.not_imp.mp hn'
    have fm : flow m := hm.elim (fun h => h.symm ▸ hu'.2.2.1) (fun h => h.symm ▸ hu'.2.2.2.1)
    obtain ⟨D,ds,dc,dsep,dn⟩ := witness ends l r hend hl C U hc hu'.2.1 hu'.1
      (p*q) hfree m fm hbad
    have low (T a b) (h : good T a b) : (free U).ncard ≤ (free T).ncard := by
      rw [hmin]
      exact lo (T,a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have crossed : ∃ e ∈ D, (p*q) (l e) ≠ (p*q) (r e) := by
      by_contra! he
      apply dn
      exact sum_eq_zero fun e hx => by rw [he e hx,CharTwo.add_self_eq_zero,zero_mul]
    have labels (a b) (hab : good U a b) :=
      full_labels ends l r hend hl C U D a b ds dc.2.1 dsep hab low ⟨p*q,hfree,crossed⟩
    obtain ⟨T,a,b,h,hlt|⟨he,hgt⟩⟩ := improve U f g hu' ⟨p,hp,q,hq,D,ds,dc,dsep,labels,m,hm,dn⟩
    · rw [hmin] at hlt
      exact hlt.not_ge (lo (T,a,b) (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact hgt.not_ge (hbest T a b h he)
  obtain ⟨sub,hU,hf,hg,cov⟩ := hu'
  have zero : (0 : V → ZMod 2) ∈ P U f g := by
    refine ⟨fun e _ => rfl,fun h _ => ⟨0,?_,?_⟩⟩ <;> simp [flow]
  have one : (1 : V → ZMod 2) ∈ P U f g := by
    refine ⟨fun e _ => rfl,?_⟩
    rintro h (rfl|rfl)
    · exact ⟨_,hf,by simp⟩
    · exact ⟨_,hg,by simp⟩
  have add (p) (hp : p ∈ P U f g) (q) (hq : q ∈ P U f g) : p+q ∈ P U f g := by
    refine ⟨fun e he => by simp only [Pi.add_apply,hp.1 e he,hq.1 e he],?_⟩
    intro h hh
    obtain ⟨a,ha,ea⟩ := hp.2 h hh
    obtain ⟨b,hb,eb⟩ := hq.2 h hh
    refine ⟨a+b,?_,fun e he => by simp [ea e he, eb e he,add_mul]⟩
    intro t
    simp only [Pi.add_apply,mul_add,sum_add_distrib,ha t,hb t,add_zero]
  obtain ⟨I,fi,di,k,hk,eqk⟩ := block_form (P U f g) zero one add prod
  let : Fintype I := fi
  let : DecidableEq I := di
  have ks (e) (he : e ∉ U) : k (l e) = k (r e) := eqk _ _ (fun _ hp => hp.1 e he)
  have h0 : ∀ q : I → ZMod 2, q ∘ k ∈ P U f g := fun q => (hk _).mpr ⟨q,rfl⟩
  have maxk (a b : E → ZMod 2) (h : good U a b) (ha : ∀ q : I → ZMod 2, q ∘ k ∈ P U a b)
      (p : V → ZMod 2) (hp : p ∈ P U a b) : ∃ q, p = q ∘ k := by
    have hsub : P U f g ⊆ P U a b := by
      intro m hm
      obtain ⟨q,rfl⟩ := (hk m).mp hm
      exact ha q
    apply (hk p).mp
    rw [Set.eq_of_subset_of_ncard_le hsub (hbest U a b h rfl)]
    exact hp
  obtain ⟨D,hD,w,i,hs⟩ := lift_blocks ends l r hend hl cub U hU k ks
    ⟨f,g,⟨hf,hg,cov⟩,h0⟩ (fun a b h => maxk a b ⟨sub,hU,h⟩)
  exact ⟨D,hD,w,i,sub.trans hs⟩

theorem main : H1 → H2 → OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3.H2 := by
  intro h1 h2 V E _ _ _ _ ends loop cub br C hC hard
  have repr (e : E) : ∃ u v, ends e = s(u,v) :=
    Sym2.inductionOn (ends e) fun u v => ⟨u,v,rfl⟩
  choose l r he using repr
  have hl (e) : l e ≠ r e := by
    intro eq
    apply loop e
    rw [he,eq]
    exact Sym2.mk_isDiag_iff.mpr rfl
  obtain ⟨col,hc,hp⟩ := h1 V E ends l r he loop cub br C hC hard
  exact optimize ends l r he hl cub C hC (start_cover ends l r he hl C col hc hp)
    (h2 V E ends l r he loop cub br C hC hard)

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R2
