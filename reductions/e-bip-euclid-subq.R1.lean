import OMAStatements.S_e_bip_euclid_subq
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Unit forward differences on the optimal face. Related background:
-- Klivans and Spielman, Randomness Efficient Identity Testing of Multivariate Polynomials.

namespace OMA.R_e_bip_euclid_subq_R1

open OMA.S_e_bip_euclid_subq Finset
open scoped Classical

-- Exchange the sampled coordinate with a fresh one. Double-counting
-- avoids division and does not require independent success events.
private theorem sliceBound {n m : ℕ} (i : Fin n)
    (P : (Fin n → Fin m) → Prop)
    (bound : ∀ w, (univ.filter fun k => P (Function.update w i k)).card ≤ n - 1) :
    m * (univ.filter P).card ≤ Fintype.card (Fin n → Fin m) * n := by
  let swap (p : (Fin n → Fin m) × Fin m) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨w,k⟩
    simp [swap]
  have eq := Equiv.sum_comp (Function.Involutive.toPerm swap inv)
    (fun p : (Fin n → Fin m) × Fin m => if P p.1 then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  have count : (∑ w, (univ.filter fun k => P (Function.update w i k)).card) =
      m * (univ.filter P).card := by
    simp only [card_filter, mul_sum]
    refine eq.trans ?_
    apply sum_congr rfl
    intro w _
    change (∑ _ : Fin m, if P w then (1 : ℕ) else 0) = m * _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← count]
  simpa only [card_univ, smul_eq_mul] using
    sum_le_card_nsmul univ (fun w => (univ.filter fun k => P (Function.update w i k)).card)
      n (fun w _ => (bound w).trans (Nat.sub_le n 1))

private theorem rare {n m : ℕ} (hn : 1 ≤ n) (hm : 6 * (n * n) ≤ m)
    (bad : Fin n → (Fin n → Fin m) → Prop)
    (bound : ∀ i w, (univ.filter fun k => bad i (Function.update w i k)).card ≤ n - 1) :
    6 * (univ.biUnion fun i => univ.filter (bad i)).card ≤ Fintype.card (Fin n → Fin m) := by
  let U := univ.biUnion fun i => univ.filter (bad i)
  let N := Fintype.card (Fin n → Fin m)
  have each (i) := sliceBound i (bad i) (bound i)
  have all : m * U.card ≤ n * (N * n) := by
    refine le_trans (Nat.mul_le_mul_left m card_biUnion_le) ?_
    rw [mul_sum]
    exact (sum_le_sum (fun i _ => each i)).trans_eq (by simp [N])
  have pos : 0 < n * n := Nat.mul_pos hn hn
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    n * n * (6 * U.card) = 6 * (n * n) * U.card := by ring
    _ ≤ m * U.card := Nat.mul_le_mul_right _ hm
    _ ≤ n * (N * n) := all
    _ = n * n * N := by ring

private theorem combine {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    (e : W × A ≃ B) (U : Finset W) (rareU : 6 * U.card ≤ Fintype.card W)
    (ok : W × A → Prop) (win : B → Prop) [DecidablePred ok] [DecidablePred win]
    (enough : 5 * Fintype.card B ≤ 6 * (univ.filter ok).card)
    (h : ∀ p, ok p → p.1 ∉ U → win (e p)) :
    2 * Fintype.card B ≤ 3 * (univ.filter win).card := by
  let D := (univ.filter ok).map e.toEmbedding
  let E := (U ×ˢ (univ : Finset A)).map e.toEmbedding
  have H : D ⊆ (univ.filter win) ∪ E := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hb
    by_cases q : p.1 ∈ U
    · exact mem_union_right _ (mem_map.mpr ⟨p, mem_product.mpr ⟨q,mem_univ _⟩, rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h p (mem_filter.mp hp).2 q⟩)
  have sum := (card_le_card H).trans (card_union_le _ _)
  have he : 6 * E.card ≤ Fintype.card B := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
    simpa only [E, card_map, card_product, card_univ, mul_assoc] using
      Nat.mul_le_mul_right (Fintype.card A) rareU
  have d : D.card = (univ.filter ok).card := card_map _
  omega

private theorem recover {n m : ℕ} (red blue : Fin n → Point) :
  let s := univ.filter fun a => ∀ b, cost red blue a ≤ cost red blue b
  let L (w : Fin n → Fin m) (a : Equiv.Perm (Fin n)) := ∑ j, (w j).val * (a j).val
  let V (w : Fin n → Fin m) (fee : Equiv.Perm (Fin n) → ℕ) :=
    sInf {y : ℕ | ∃ a ∈ s, y = L w a + fee a}
  let ans (w : Fin n → Fin m) := List.ofFn fun i : Fin n =>
    ((V w (fun a => (a i).val) - V w (fun _ => 0) : ℕ) : ℝ)
  let bad (i : Fin n) (w : Fin n → Fin m) :=
    ∃ a ∈ s, (∀ b ∈ s, L w a ≤ L w b) ∧
      ∃ b ∈ s, L w b + (b i).val < L w a + (a i).val
  ∀ w, (∀ i, ¬bad i w) → Optimal red blue (some (ans w)) := by
  intro s L V ans bad w safe
  obtain ⟨p,_,hp⟩ := exists_min_image univ (cost red blue) univ_nonempty
  have ne : s.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, fun b => hp b (mem_univ _)⟩⟩
  obtain ⟨a,ha,minA⟩ := exists_min_image s (L w) ne
  have value (f : Equiv.Perm (Fin n) → ℕ)
      (hf : ∀ b ∈ s, L w a + f a ≤ L w b + f b) :
      V w f = L w a + f a := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨a, ha, rfl⟩
    · have h : {y : ℕ | ∃ b ∈ s, y = L w b + f b}.Nonempty :=
        ⟨_, a, ha, rfl⟩
      obtain ⟨b,hb,eq⟩ := Nat.sInf_mem h
      exact (hf b hb).trans_eq eq.symm
  have base := value (fun _ => 0) (by simpa using minA)
  refine ⟨a, ?_, (mem_filter.mp ha).2⟩
  unfold ans
  congr 2
  funext i
  have shift : ∀ b ∈ s, L w a + (a i).val ≤ L w b + (b i).val := by
    intro b hb
    exact le_of_not_gt (fun h => safe i ⟨a,ha,minA,b,hb,h⟩)
  rw [value (fun b => (b i).val) shift, base]
  simp

-- Along a grid line count steps which dislodge a minimizer, even if the
-- minimizer at the left endpoint was tied with another one.
def H1 : Prop :=
  ∀ (n m : ℕ) (s : Finset (Equiv.Perm (Fin n))),
  let L (w : Fin n → Fin m) (a : Equiv.Perm (Fin n)) := ∑ j, (w j).val * (a j).val
  let bad (i : Fin n) (w : Fin n → Fin m) :=
    ∃ a ∈ s, (∀ b ∈ s, L w a ≤ L w b) ∧
      ∃ b ∈ s, L w b + (b i).val < L w a + (a i).val
  ∀ (i : Fin n) (w : Fin n → Fin m),
    (univ.filter fun k => bad i (Function.update w i k)).card ≤ n - 1

-- One batched sensitivity computation. The tape split is independent of
-- the input coordinates. The differences need not themselves be a permutation.
def H2 : Prop :=
  ∃ (code : List Instruction) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
  ∀ n : ℕ, 1 ≤ n →
  let t := ⌊C * (n : ℝ) ^ (2 - δ)⌋₊
  ∃ (m r : ℕ) (e : ((Fin n → Fin m) × Fin r) ≃ (Fin t → Bool)), 6 * (n * n) ≤ m ∧
  ∀ red blue : Fin n → Point,
  let s := univ.filter fun a => ∀ b, cost red blue a ≤ cost red blue b
  let L (w : Fin n → Fin m) (a : Equiv.Perm (Fin n)) := ∑ j, (w j).val * (a j).val
  let V (w : Fin n → Fin m) (fee : Equiv.Perm (Fin n) → ℕ) :=
    sInf {y : ℕ | ∃ a ∈ s, y = L w a + fee a}
  let ans (w : Fin n → Fin m) := List.ofFn fun i : Fin n =>
    ((V w (fun a => (a i).val) - V w (fun _ => 0) : ℕ) : ℝ)
  let initial : State := { z := fun i => if i = 0 then (n : ℤ) else 0 }
  let input := (n : ℝ) :: (coords red ++ coords blue)
  let result := fun bits : Fin t → Bool => run code input (List.ofFn bits) initial
  (∀ bits, (result bits).isSome = true) ∧
    5 * 2 ^ t ≤ 6 * (univ.filter fun p => result (e p) = some (ans p.1)).card

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_e_bip_euclid_subq.main := by
  rintro h1 ⟨code,δ,C,hd,hc,halg⟩
  refine ⟨code,δ,C,hd,hc,?_⟩
  intro n hn red blue
  let t := ⌊C * (n : ℝ) ^ (2 - δ)⌋₊
  obtain ⟨m,r,e,hm,works⟩ := halg n hn
  obtain ⟨halts,hits⟩ := works red blue
  let s := univ.filter fun a => ∀ b, cost red blue a ≤ cost red blue b
  let L (w : Fin n → Fin m) (a : Equiv.Perm (Fin n)) := ∑ j, (w j).val * (a j).val
  let V (w : Fin n → Fin m) (fee : Equiv.Perm (Fin n) → ℕ) :=
    sInf {y : ℕ | ∃ a ∈ s, y = L w a + fee a}
  let ans (w : Fin n → Fin m) := List.ofFn fun i : Fin n =>
    ((V w (fun a => (a i).val) - V w (fun _ => 0) : ℕ) : ℝ)
  let bad (i : Fin n) (w : Fin n → Fin m) :=
    ∃ a ∈ s, (∀ b ∈ s, L w a ≤ L w b) ∧
      ∃ b ∈ s, L w b + (b i).val < L w a + (a i).val
  let initial : State := { z := fun i => if i = 0 then (n : ℤ) else 0 }
  let input := (n : ℝ) :: (coords red ++ coords blue)
  let result := fun bits : Fin t → Bool => run code input (List.ofFn bits) initial
  let U := univ.biUnion fun i => @Finset.filter _ (bad i) (fun _ => Classical.propDecidable _) univ
  have small : 6 * U.card ≤ Fintype.card (Fin n → Fin m) :=
    rare hn hm bad (by
      intro i w
      refine le_trans (le_of_eq ?_) (h1 n m s i w)
      congr 2)
  have size : Fintype.card (Fin t → Bool) = 2 ^ t := by simp
  refine ⟨halts, ?_⟩
  change 2 * 2 ^ t ≤ 3 * (univ.filter fun bits => Optimal red blue (result bits)).card
  rw [← size]
  apply combine e U small (fun p => result (e p) = some (ans p.1))
    (fun bits => Optimal red blue (result bits))
  · rw [size]
    exact hits
  · intro p out good
    rw [out]
    apply recover (m := m) red blue p.1
    intro i hi
    let _ : DecidablePred (bad i) := fun _ => Classical.propDecidable _
    exact good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

end OMA.R_e_bip_euclid_subq_R1
