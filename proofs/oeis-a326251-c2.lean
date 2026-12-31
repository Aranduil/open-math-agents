import OMAStatements.S_oeis_a326251_c2
import Mathlib

/-!
The vertices are added from the largest to the smallest. When the vertex `v` is added, an end point `b > v` is blocked if an
arc to `b` would conflict with an arc that is already there, and it stays blocked for all smaller vertices. If `p` end points
are free, then each choice of a nonempty set of them leaves `i` free, with `2 ^ (p - i)` choices for each `i` from `1` to `p`,
and the end point `v` is free for the next vertex. For crossings the free end points that stay are those from the largest
chosen one on, for nestings those up to the smallest chosen one. So both counts obey the recursion `W`.
-/

namespace OMA.S_oeis_a326251_c2

open Finset

/-! ### Choosing a set and keeping the elements on one side of it -/

/-- `h p F` is the sum of `F` over the choices of a subset of `p` elements in a row, where `F` gets the number of elements
that are kept. -/
private def h : ℕ → (ℕ → ℕ) → ℕ
  | 0, F => F 0
  | p + 1, F => h p (fun i => F (i + 1)) + 2 ^ p * F 1

/-- With the reversed order this keeps the elements up to the smallest chosen one. -/
private lemma sum_above {α} [LinearOrder α] (A : Finset α) : ∀ F : ℕ → ℕ,
    ∑ S ∈ A.powerset, F (A.filter fun b => ∀ s ∈ S, s ≤ b).card = h A.card F := by
  induction A using Finset.induction_on_max with
  | empty => simp [h]
  | insert m A hm ih =>
    intro F
    have hmA : m ∉ A := fun hh => (hm m hh).false
    have hle : ∀ S ∈ A.powerset, ∀ s ∈ S, s ≤ m := fun S hS s hs => (hm s (mem_powerset.1 hS hs)).le
    rw [sum_powerset_insert hmA, card_insert_of_notMem hmA, h, ← ih]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      rw [filter_insert, if_pos (hle S hS), card_insert_of_notMem (mt (mem_of_mem_filter _) hmA)]
    · rw [← card_powerset, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun S hS => congrArg F (card_eq_one.2 ⟨m, ?_⟩)
      ext b
      have := hm b
      have := hle S hS
      grind

/-- The number of ways to add the arcs that start at the vertices `v - 1, ..., 0` when `p` larger end points are free. -/
private def W : ℕ → ℕ → ℕ
  | 0, _ => 1
  | v + 1, p => 2 ^ (v + 1) * h p (fun i => W v (i + 1))

/-- A subset of a union of a free part `B` and a part `A`. -/
private lemma sum_split (B A : Finset ℕ) (hd : Disjoint B A) (F : Finset ℕ → ℕ) :
    ∑ S ∈ (B ∪ A).powerset, F (S ∩ A) = 2 ^ B.card * ∑ S ∈ A.powerset, F S := by
  induction B using Finset.induction with
  | empty => simpa using sum_congr rfl fun S (hS : S ∈ A.powerset) => congrArg F (inter_eq_left.2 (mem_powerset.1 hS))
  | insert a B ha ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union, sum_powerset_insert (by simp [ha, hd.1]), card_insert_of_notMem ha]
    simp only [insert_inter_of_notMem hd.1, ih hd.2]
    ring

/-! ### Adding the smallest vertex -/

section

variable (K : ℕ → ℕ × ℕ → Prop)

open Classical in
private noncomputable def goods (N v : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Ico v N ×ˢ range N).powerset.filter fun E => ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → ¬ K e.2 f

open Classical in
private noncomputable def free (N v : ℕ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Ico v N).filter fun b => ∀ f ∈ E, ¬ K b f

variable {K}
variable (h1 : ∀ b f, K b f → f.1 < b ∧ f.1 < f.2)

include h1 in
private lemma mem_choice {N v : ℕ} (hv : v < N) {E : Finset (ℕ × ℕ)} (hE : E ⊆ Ico (v + 1) N ×ˢ range N) {b : ℕ} :
    b ∈ range (v + 1) ∪ free K N (v + 1) E ↔ b < N ∧ ∀ f ∈ E, ¬ K b f := by
  have := fun f (hf : f ∈ E) => hE hf
  simp only [free, mem_union, mem_range, mem_filter, mem_Ico]
  grind

include h1 in
open Classical in
private lemma count (hs : ∀ v (A : Finset ℕ), (∀ b ∈ A, v < b) → ∀ F : ℕ → ℕ,
      ∑ T ∈ A.powerset, F (A.filter fun b => ∀ s ∈ T, ¬ K b (v, s)).card = h A.card F) (N : ℕ) :
    (goods K N 0).card = W N 0 := by
  have key : ∀ v ≤ N, ∑ E ∈ goods K N v, W v (free K N v E).card = W N 0 := by
    intro v hv
    induction hv using Nat.decreasingInduction with
    | self => simp [goods, free, filter_singleton]
    | of_succ v hv ih =>
      have key : ∀ E ∈ goods K N (v + 1), W (v + 1) (free K N (v + 1) E).card =
          ∑ S ∈ (range (v + 1) ∪ free K N (v + 1) E).powerset, W v (free K N v (E ∪ {v} ×ˢ S)).card := by
        intro E hE
        have hE' := mem_powerset.1 (mem_filter.1 hE).1
        have hA : ∀ b ∈ free K N (v + 1) E, v < b := fun b hb => (mem_Ico.1 (mem_filter.1 hb).1).1
        have h3 := sum_split (range (v + 1)) (free K N (v + 1) E)
          (disjoint_left.2 fun b hb hb' => (mem_range.1 hb).not_ge (hA b hb'))
          fun S => W v (((free K N (v + 1) E).filter fun b => ∀ s ∈ S, ¬ K b (v, s)).card + 1)
        rw [hs v _ hA fun i => W v (i + 1), card_range] at h3
        rw [W, ← h3]
        refine sum_congr rfl fun S hS => congrArg (W v)
          ((card_insert_of_notMem (a := v) fun h => (hA v (mem_filter.1 h).1).false).symm.trans (congrArg card ?_))
        ext b
        have := fun e (he : e ∈ E) => hE' he
        have := fun s (hs : s ∈ S) => (mem_choice h1 hv hE').1 (mem_powerset.1 hS hs)
        simp only [free, mem_insert, mem_filter, mem_Ico, mem_inter]
        grind
      rw [← ih, sum_congr rfl key, sum_sigma']
      symm
      refine sum_nbij' (fun p => p.1 ∪ {v} ×ˢ p.2)
        (fun E => ⟨E.filter fun e => v < e.1, (range N).filter fun b => (v, b) ∈ E⟩) ?_ ?_ ?_ ?_ fun _ _ => by rfl
      · rintro ⟨E, S⟩ hp
        simp only [mem_sigma, goods, mem_filter, mem_powerset] at hp ⊢
        have := fun e (he : e ∈ E) => hp.1.1 he
        have := fun s (hs : s ∈ S) => (mem_choice h1 hv hp.1.1).1 (hp.2 hs)
        refine ⟨fun e he => ?_, ?_⟩ <;> grind
      · intro E hE
        simp only [goods, mem_filter, mem_powerset] at hE
        have := fun e (he : e ∈ E) => hE.1 he
        have h0 : (E.filter fun e => v < e.1) ⊆ Ico (v + 1) N ×ˢ range N := fun e he => by grind
        refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 h0, by grind⟩,
          mem_powerset.2 fun b hb => (mem_choice h1 hv h0).2 (by grind)⟩
      · rintro ⟨E, S⟩ hp
        rw [mem_sigma, mem_powerset] at hp
        have hE := mem_powerset.1 (mem_filter.1 hp.1).1
        have hlt : ∀ e ∈ E, v < e.1 := fun e he => (mem_Ico.1 (mem_product.1 (hE he)).1).1
        have hS := fun s (hs : s ∈ S) => ((mem_choice h1 hv hE).1 (hp.2 hs)).1
        refine Sigma.ext ?_ (heq_of_eq ?_) <;> ext x <;> grind
      · intro E hE
        have hE := mem_powerset.1 (mem_filter.1 hE).1
        ext ⟨a, b⟩
        have := @hE (a, b)
        grind
  simpa [W] using key 0 N.zero_le

end

/-! ### Digraphs -/

private lemma transfer {n : ℕ} (K : ℕ → ℕ × ℕ → Prop) (R : Arc n → Arc n → Prop)
    (hR : ∀ e f, R e f ↔ ((e.1 < f.1 ∧ K e.2 (f.1, f.2)) ∨ (f.1 < e.1 ∧ K f.2 (e.1, e.2)))) :
    Nat.card {g : Digraph n // ∀ e ∈ g, ∀ f ∈ g, ¬ R e f} = (goods K n 0).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let ι : Arc n ↪ ℕ × ℕ := Fin.valEmbedding.prodMap Fin.valEmbedding
  have h3 : range n ×ˢ range n = univ.map ι := by
    rw [← univ_product_univ, prodMap_map_product, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  refine (card_image_of_injective _ (map_injective ι)).symm.trans (congrArg card ?_)
  ext E
  rw [goods, mem_image, mem_filter, mem_powerset, ← range_eq_Ico, h3, subset_map_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hg := (mem_filter.1 hg).2
    refine ⟨⟨g, subset_univ _, rfl⟩, forall_mem_map.2 fun e he => forall_mem_map.2 fun f hf hlt hK => ?_⟩
    exact hg e he f hf ((hR e f).2 (.inl ⟨hlt, hK⟩))
  · rintro ⟨⟨g, -, rfl⟩, hg⟩
    refine ⟨g, mem_filter.2 ⟨mem_univ _, fun e he f hf h => ?_⟩, rfl⟩
    have he := mem_map_of_mem ι he
    have hf := mem_map_of_mem ι hf
    rcases (hR e f).1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [hg _ he _ hf h3 h4, hg _ hf _ he h3 h4]

private lemma noncrossing_eq (n : ℕ) : noncrossing n = W n 0 := by
  rw [noncrossing, transfer (fun b f => f.1 < b ∧ b < f.2)]
  · refine count (fun b f hK => ⟨hK.1, hK.1.trans hK.2⟩) (fun v A hA F => ?_) n
    refine (sum_congr rfl fun T _ => congrArg (fun B => F (card B)) ?_).trans (sum_above A F)
    ext b
    have := hA b
    grind
  · exact fun e f => by simp only [Crosses, Fin.lt_def]

private lemma nonnesting_eq (n : ℕ) : nonnesting n = W n 0 := by
  rw [nonnesting, transfer (fun b f => f.1 < f.2 ∧ f.2 < b)]
  · refine count (fun b f hK => ⟨hK.1.trans hK.2, hK.1⟩) (fun v A hA F => ?_) n
    refine (sum_congr rfl fun T hT => congrArg (fun B => F (card B)) ?_).trans (sum_above (α := ℕᵒᵈ) A F)
    ext b
    show _ ↔ b ∈ A.filter fun b : ℕ => ∀ s ∈ T, b ≤ s
    have := fun s hs => hA s (mem_powerset.1 hT hs)
    grind
  · exact fun e f => by simp only [Nests, Fin.lt_def]

end OMA.S_oeis_a326251_c2

open OMA.S_oeis_a326251_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326251_c2.main := by
  refine ⟨fun n => (noncrossing_eq n).trans (nonnesting_eq n).symm, ?_⟩
  rw [show noncrossing = fun n => W n 0 from funext noncrossing_eq]
  decide +kernel
