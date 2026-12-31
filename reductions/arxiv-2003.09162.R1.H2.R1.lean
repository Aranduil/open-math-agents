import OMAReductions.R_arxiv_2003_09162_R1

/-!
Credit: @iKzN
Source: Li–Ma–Shi–Wang–Wu, arXiv:2003.09162, Conjecture 1.3.

A signed three-colouring test for the upper density bound. Use the classical
flow/Potts Fourier transform at q = 3. Each edge has weight 2 on equal colours
and -1 otherwise. We prove the exact normalization over the integers, even
with loops, parallel edges and isolated vertices. The same transform is used
on every contraction, without changing the vertex set.

H1 is Tutte's modular-to-integral flow lifting lemma at 3. H2 asks only
about signed counts of vertex colourings, with no flow variables. No bound
on the size of the graph is used in the Fourier or lifting steps.
-/

namespace OMA.R_arxiv_2003_09162_R1_H2_R1

open Finset OMA.S_arxiv_2003_09162

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V)
    (x : E → ZMod 3), (∀ e, x e ≠ 0) →
    (∀ v, (∑ e with h e = v, x e) = ∑ e with t e = v, x e) →
    ∃ f, IsNowhereZeroFlow t h 3 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let Z := fun {I : Type} [Fintype I] (a b : I → V) =>
      ∑ c : V → ZMod 3, ∏ i, if c (a i) = c (b i) then (2 : ℤ) else -1
    (∀ e, t e ≠ h e) → 7 ≤ Fintype.card V →
    (∀ i j : E, i ≠ j →
      ¬ ((t i = t j ∧ h i = h j) ∨ (t i = h j ∧ h i = t j))) →
    (∀ S : Finset V,
      let k := (univ.filter (fun e : E =>
        (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S))).card
      k = 0 ∨ 3 ≤ k) →
    (∃ v : V, Odd ((univ.filter (fun e : E => t e = v ∨ h e = v)).card)) →
    (∃ u v : V, u ≠ v ∧ ¬ ∃ e : E, (t e = u ∧ h e = v) ∨ (t e = v ∧ h e = u)) →
    Z t h = 0 →
    (∀ e, 0 < Z (fun i : {i : E // i ≠ e} => merge t h e (t i.1))
                 (fun i => merge t h e (h i.1))) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

private theorem charProd {I : Type} (s : Finset I) (f : I → ZMod 3) :
    (∏ i ∈ s, ZMod.stdAddChar (f i)) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]

private theorem orth (b : ZMod 3) :
    (∑ x : ZMod 3, ZMod.stdAddChar (x * b)) = if b = 0 then (3 : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 3)]
  simp [ZMod.card, apply_ite]

private theorem edge (a b : ZMod 3) :
    (if a = b then (2 : ℂ) else -1) =
      ∑ x : {x : ZMod 3 // x ≠ 0}, ZMod.stdAddChar (x.val * (a - b)) := by
  have H := Fintype.sum_subtype_add_sum_subtype (fun x : ZMod 3 => x = 0)
    (fun x => ZMod.stdAddChar (x * (a - b)))
  rw [orth] at H
  have he : (∑ x : {x : ZMod 3 // x = 0}, ZMod.stdAddChar (x.val * (a - b))) = 1 := by
    rw [Fintype.sum_eq_single (⟨0, rfl⟩ : {x : ZMod 3 // x = 0})]
    · simp [AddChar.map_zero_eq_one]
    · intro x hx
      exact (hx (Subtype.ext x.property)).elim
  erw [he] at H
  simp only [sub_eq_zero] at H
  apply add_left_cancel (a := (1 : ℂ))
  refine Eq.trans ?_ H.symm
  split <;> norm_num

private theorem pair (t h : E → V) (x : E → ZMod 3) (c : V → ZMod 3) :
    (∑ e, x e * (c (t e) - c (h e))) =
      ∑ v, c v * ((∑ e with t e = v, x e) - ∑ e with h e = v, x e) := by
  have aux (a : E → V) : (∑ v, c v * ∑ e with a e = v, x e) = ∑ e, x e * c (a e) := by
    rw [← sum_fiberwise univ a (fun e => x e * c (a e))]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2, mul_comm]
  simp only [mul_sub, sum_sub_distrib, aux]

theorem colouringIdentity [DecidableEq E] (t h : E → V) :
    (∑ c : V → ZMod 3, ∏ e, if c (t e) = c (h e) then (2 : ℤ) else -1) =
      3 ^ Fintype.card V *
        ((univ.filter fun x : E → {z : ZMod 3 // z ≠ 0} =>
          ∀ v, (∑ e with t e = v, (x e).val) =
               ∑ e with h e = v, (x e).val).card : ℤ) := by
  classical
  have comp (c : V → ZMod 3) :
      (∏ e, if c (t e) = c (h e) then (2 : ℂ) else -1) =
      ∑ x : E → {z : ZMod 3 // z ≠ 0},
        ∏ v, ZMod.stdAddChar (c v * ((∑ e with t e = v, (x e).val) -
          ∑ e with h e = v, (x e).val)) := by
    simp only [edge, Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [charProd, charProd, pair t h (fun e => (x e).val) c]
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_prod, Int.cast_ite, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_mul, Int.cast_pow, Int.cast_natCast, comp]
  rw [sum_comm]
  let ok := fun x : E → {z : ZMod 3 // z ≠ 0} =>
    ∀ v, (∑ e with t e = v, (x e).val) = ∑ e with h e = v, (x e).val
  rw [← sum_boole ok, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let D := fun v => (∑ e with t e = v, (x e).val) - ∑ e with h e = v, (x e).val
  rw [← Fintype.prod_sum (fun v (z : ZMod 3) => ZMod.stdAddChar (z * D v))]
  simp only [orth, prod_ite_zero, mem_univ, forall_const, prod_const, card_univ,
    D, sub_eq_zero, ok]
  split <;> simp

end

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R1.H2 := by
  intro lift bound V E _ _ _ _ t h hloop crit hn hs hc ho hi
  refine bound V E t h hloop hn hs hc ho hi ?_ ?_
  · simp only [colouringIdentity]
    suffices he : (univ.filter fun x : E → {z : ZMod 3 // z ≠ 0} =>
        ∀ v, (∑ e with t e = v, (x e).val) = ∑ e with h e = v, (x e).val) = ∅ by
      rw [he]; simp
    apply eq_empty_of_forall_notMem
    intro x hx
    exact crit.2.1 (lift V E t h (fun e => (x e).val) (fun e => (x e).property)
      fun v => ((mem_filter.mp hx).2 v).symm)
  · intro e
    obtain ⟨f, hf, hb⟩ := crit.2.2 e
    simp only [colouringIdentity]
    refine mul_pos (by positivity) (Nat.cast_pos.mpr (card_pos.mpr ?_))
    have nz (i) : (f i : ZMod 3) ≠ 0 := by
      have := hf i
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      change ¬ (3 : ℤ) ∣ f i
      simp only [abs_eq_max_neg] at this
      omega
    refine ⟨fun i => ⟨(f i : ZMod 3), nz i⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro v
    simpa only [Int.cast_sum] using congrArg (fun z : ℤ => (z : ZMod 3)) (hb v).symm

end OMA.R_arxiv_2003_09162_R1_H2_R1
