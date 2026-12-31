import OMAReductions.R_arxiv_2003_09162_R1_H2_R1

/-!
# Paired tight sets in the integer load formulation of three-flow criticality

Credit: @iKzN with OpenAI Codex
Source: https://github.com/lefttosolve2/open-math-agents/pull/403431
Source: https://arxiv.org/abs/2003.09162
Source: https://www.sciencedirect.com/science/article/pii/S0012365X22000838

H1 combines the parent's colouring identity with Hakimi's orientation
criterion. Every edge is assigned to one end. The load at a vertex
is the number assigned to it, and twice its load is its degree mod 3.

For a contracted edge uv, keep the loads off u and v fixed. The subset
inequalities give an integer interval of possible splits at the ends.
Three values would realize every residue, contradicting the zero signed
count. The only possible width for the original graph is one. On deleting
uv the width therefore falls to zero. The two sets witnessing the ends
of the interval are tight simultaneously for the deletion load, as are
their union and intersection. Both separate u and v, with original cut
sizes at least four and congruent to one mod 3.

H2 uses only vertex loads, degrees and induced edge counts. The density
bound in this remaining case is still open.
-/

open Finset OMA.S_arxiv_2003_09162
namespace OMA.R_arxiv_2003_09162_R1_H2_R1_H2_R1

private lemma complete_mod {V : Type} [Fintype V] [DecidableEq V]
    (D b : V → ℤ) (w : V) (hs : 2 * ∑ i, b i = ∑ i, D i)
    (h : ∀ i, i ≠ w → (2 * b i - D i) % 3 = 0) :
    ∀ i, (2 * b i - D i) % 3 = 0 := by
  let z (i : V) := 2 * b i - D i
  have hd : (3 : ℤ) ∣ ∑ i ∈ univ.erase w, z i :=
    dvd_sum fun i hi => Int.dvd_of_emod_eq_zero (h i (mem_erase.mp hi).1)
  have he : z w + ∑ i ∈ univ.erase w, z i = 0 := by
    rw [add_sum_erase _ _ (mem_univ w)]
    simp only [z, sum_sub_distrib, ← mul_sum, hs, sub_self]
  intro i
  by_cases e : i = w
  · subst i
    change z w % 3 = 0
    have := Int.emod_eq_zero_of_dvd hd
    omega
  · exact h i e

private lemma shift_sum {V : Type} [DecidableEq V] (b : V → ℤ) (u v : V)
    (x y : ℤ) (S : Finset V) :
    (∑ i ∈ S, (b i + (if u = i then x else 0) + (if v = i then y else 0))) =
      (∑ i ∈ S, b i) + (if u ∈ S then x else 0) + (if v ∈ S then y else 0) := by
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq]

-- Internal-edge lower bounds across two separating sets leave an integral
-- interval of possible splits. A third value would realize every residue.
private lemma split_load {V : Type} [Fintype V] [DecidableEq V]
    (D : V → ℤ) (J : Finset V → ℤ) (m : ℤ)
    (u v : V) (hne : u ≠ v) (b : V → ℤ)
    (ds : ∑ i, D i = 2 * m)
    (no : ∀ a : V → ℤ, (∑ i, a i) = m → (∀ i, (2 * a i - D i) % 3 = 0) →
      ∃ S, (∑ i ∈ S, a i) < J S)
    (bs : (∑ i, b i) + 1 = m)
    (bo : ∀ i, i ≠ u → i ≠ v → (2 * b i - D i) % 3 = 0) :
    let K (S : Finset V) := J S - (if u ∈ S ∧ v ∈ S then 1 else 0)
    (∀ S, (u ∈ S ↔ v ∈ S) → K S ≤ ∑ i ∈ S, b i) →
    (∀ A B, K A + K B ≤ K (A ∪ B) + K (A ∩ B)) →
    ∃ a : V → ℤ, (∑ i, a i) + 1 = m ∧
      (∀ i, (2 * a i - D i + (if i = u ∨ i = v then 1 else 0)) % 3 = 0) ∧
      (∀ S, K S ≤ ∑ i ∈ S, a i) ∧
      ∃ A B, u ∈ A ∧ v ∉ A ∧ v ∈ B ∧ u ∉ B ∧
        K A = ∑ i ∈ A, a i ∧ K B = ∑ i ∈ B, a i ∧
        K (A ∪ B) = ∑ i ∈ A ∪ B, a i ∧ K (A ∩ B) = ∑ i ∈ A ∩ B, a i ∧
        K A + K B = K (A ∪ B) + K (A ∩ B) := by
  intro K tied super
  let L (S : Finset V) := K S - ∑ i ∈ S, b i
  have best (p q : V) (hp : p ≠ q) :
      ∃ A : Finset V, p ∈ A ∧ q ∉ A ∧
        ∀ S : Finset V, p ∈ S → q ∉ S → L S ≤ L A := by
    let F := univ.filter (fun S : Finset V => p ∈ S ∧ q ∉ S)
    have ne : F.Nonempty := ⟨{p}, by simp [F, hp.symm]⟩
    obtain ⟨A,hA,hmax⟩ := exists_max_image F L ne
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hA).2
    exact ⟨A,h₁,h₂,fun S ha hb => hmax S (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)⟩
  obtain ⟨A,au,av,ma⟩ := best u v hne
  obtain ⟨B,bv,bu,mb⟩ := best v u hne.symm
  have uni := tied (A ∪ B) (by simp [au,bv])
  have inter := tied (A ∩ B) (by simp [bu,av])
  have uncross := super A B
  have add := sum_union_inter (s₁ := A) (s₂ := B) (f := b)
  have room : L A + L B ≤ 0 := by unfold L; omega
  let C (x y : ℤ) (i : V) := b i + (if u = i then x else 0) + (if v = i then y else 0)
  have total (x y : ℤ) : ∑ i, C x y i = (∑ i, b i) + x + y := by
    unfold C
    rw [shift_sum, if_pos (mem_univ _), if_pos (mem_univ _)]
  have feasible (x y : ℤ) (hx : L A ≤ x) (hy : L B ≤ y) (S : Finset V) :
      K S + (if u ∈ S ∧ v ∈ S then x+y else 0) ≤ ∑ i ∈ S, C x y i := by
    unfold C
    rw [shift_sum]
    by_cases h : u ∈ S
    · by_cases k : v ∈ S
      · have := tied S (iff_of_true h k)
        simp only [h, k, and_self, if_true]
        omega
      · have le := (ma S h k).trans hx
        unfold L at le
        simp only [h, k, and_false, if_false, if_true]
        omega
    · by_cases k : v ∈ S
      · have le := (mb S k h).trans hy
        unfold L at le
        simp only [h, k, false_and, if_false, if_true]
        omega
      · have := tied S (iff_of_false h k)
        simp only [h, k, false_and, if_false]
        omega
  have forbidden (x y : ℤ) (hx : L A ≤ x) (hy : L B ≤ y) (hs : x + y = 1) :
      (2 * (b u + x) - D u) % 3 ≠ 0 ∧ (2 * (b v + y) - D v) % 3 ≠ 0 := by
    have ts := total x y
    have hm : (∑ i, C x y i) = m := by omega
    have eq : 2 * ∑ i, C x y i = ∑ i, D i := by rw [hm,ds]
    have bad : ¬ ∀ i, (2 * C x y i - D i) % 3 = 0 := by
      intro ok
      obtain ⟨S, hS⟩ := no _ hm ok
      have hh := feasible x y hx hy S
      rw [hs] at hh
      unfold K at hh
      omega
    constructor
    · intro ok
      apply bad
      apply complete_mod D _ v eq
      intro i hi
      by_cases e : i = u
      · subst i
        simpa [C,hne.symm] using ok
      · simpa [C,Ne.symm e,hi.symm] using bo i e hi
    · intro ok
      apply bad
      apply complete_mod D _ u eq
      intro i hi
      by_cases e : i = v
      · subst i
        simpa [C,hne] using ok
      · simpa [C,Ne.symm e,hi.symm] using bo i hi e
  have ha := forbidden (L A) (1 - L A) le_rfl (by omega) (by omega)
  have hc := forbidden (L A + 1) (-L A) (by omega) (by omega) (by omega)
  have exact_fit : L A + L B = 0 := by
    by_contra e
    have hd := forbidden (L A + 2) (-L A - 1) (by omega) (by omega) (by omega)
    omega
  have su : (2 * (b u + L A) - D u + 1) % 3 = 0 := by omega
  have sv : (2 * (b v + L B) - D v + 1) % 3 = 0 := by omega
  refine ⟨C (L A) (L B), ?_, ?_, ?_, A, B, au, av, bv, bu, ?_, ?_, ?_, ?_, ?_⟩
  · rw [total]
    omega
  · intro i
    by_cases h : i = u
    · subst i
      simpa [C,hne.symm] using su
    by_cases k : i = v
    · subst i
      simpa [C,hne] using sv
    simpa [C,h,k,Ne.symm h,Ne.symm k] using bo i h k
  · intro S
    simpa only [exact_fit, ite_self, add_zero] using feasible (L A) (L B) le_rfl le_rfl S
  · unfold C
    rw [shift_sum, if_pos au, if_neg av]
    unfold L
    omega
  · unfold C
    rw [shift_sum, if_neg bu, if_pos bv]
    unfold L
    omega
  · unfold C
    rw [shift_sum, if_pos (mem_union_left _ au), if_pos (mem_union_right _ bv)]
    unfold L at exact_fit ⊢
    omega
  · unfold C
    rw [shift_sum, if_neg (by simp [bu]), if_neg (by simp [av])]
    unfold L at exact_fit
    omega
  · unfold L at exact_fit
    omega

private lemma del_sum {E : Type} [Fintype E] [DecidableEq E] (e : E) (f : E → ℤ) :
    (∑ i : {i : E // i ≠ e}, f i.val) = (∑ i, f i) - f e := by
  rw [← sum_subtype (univ.erase e) (fun i => by simp) f]
  exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ _))

private lemma supermod {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (e : E) (A B : Finset V) :
    let K (S : Finset V) := (∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0) -
      (if t e ∈ S ∧ h e ∈ S then 1 else 0)
    K A + K B ≤ K (A ∪ B) + K (A ∩ B) := by
  intro K
  have formula (S : Finset V) :
      K S = ∑ i : {i : E // i ≠ e}, if t i.val ∈ S ∧ h i.val ∈ S then (1 : ℤ) else 0 :=
    (del_sum e (fun i => if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0)).symm
  rw [formula, formula, formula, formula, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases a : t i.val ∈ A <;> by_cases b : t i.val ∈ B <;>
    by_cases c : h i.val ∈ A <;> by_cases d : h i.val ∈ B <;>
    simp [a,b,c,d]

-- A tight shore for the deletion load has a boundary divisible by three
-- after deletion, hence of size 1 mod 3 in the original graph.
private lemma cut_size {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (e : E) (b : V → ℤ) (S : Finset V) :
    let D (v : V) := ∑ i, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))
    let J := ∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0
    let k := (univ.filter (fun i : E =>
      (t i ∈ S ∧ h i ∉ S) ∨ (t i ∉ S ∧ h i ∈ S))).card
    (∀ v, (2 * b v - D v + (if v = t e ∨ v = h e then 1 else 0)) % 3 = 0) →
    ((t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)) →
    J - (if t e ∈ S ∧ h e ∈ S then 1 else 0) = ∑ i ∈ S, b i →
    (k = 0 ∨ 3 ≤ k) → 4 ≤ k ∧ k % 3 = 1 := by
  intro D J k hm sep ht hk
  have ds : ∑ v ∈ S, D v = 2 * J + k := by
    unfold D J k
    rw [sum_comm, mul_sum, ← sum_boole, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    by_cases h₁ : t i ∈ S <;> by_cases h₂ : h i ∈ S <;> norm_num [h₁,h₂]
  have added : (∑ i ∈ S, if i = t e ∨ i = h e then (1 : ℤ) else 0) = 1 := by
    rcases sep with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [sum_eq_single_of_mem (t e) ha]
      · simp
      · intro i hi he
        exact if_neg (not_or.mpr ⟨he, fun h' : i = h e => hb (h' ▸ hi)⟩)
    · rw [sum_eq_single_of_mem (h e) hb]
      · simp
      · intro i hi he
        exact if_neg (not_or.mpr ⟨fun h' : i = t e => ha (h' ▸ hi),he⟩)
  have dvd : (3 : ℤ) ∣ ∑ i ∈ S, (2 * b i - D i + (if i = t e ∨ i = h e then 1 else 0)) :=
    dvd_sum fun i _ => Int.dvd_of_emod_eq_zero (hm i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ds, added, ← ht] at dvd
  have ne : ¬ (t e ∈ S ∧ h e ∈ S) := by tauto
  rw [if_neg ne] at dvd
  omega

/-- Hakimi's orientation test in the signed-count normalization. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let D (v : V) := ∑ i, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))
    let J (S : Finset V) := ∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0
    0 < (∑ c : V → ZMod 3, ∏ i, if c (t i) = c (h i) then (2 : ℤ) else -1) ↔
      ∃ b : V → ℤ, (∑ v, b v) = Fintype.card E ∧
        (∀ v, (2 * b v - D v) % 3 = 0) ∧ (∀ S, J S ≤ ∑ v ∈ S, b v)

/-- Each edge has a deletion load with tight sets separating its ends both ways. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let D (v : V) := ∑ i, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))
    let J (S : Finset V) := ∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0
    let C (S : Finset V) := (univ.filter (fun e : E =>
      (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S))).card
    (∀ e, t e ≠ h e) → 7 ≤ Fintype.card V →
    (∀ i j : E, i ≠ j →
      ¬ ((t i = t j ∧ h i = h j) ∨ (t i = h j ∧ h i = t j))) →
    (∀ S : Finset V, C S = 0 ∨ 3 ≤ C S) →
    (∃ v : V, Odd ((univ.filter (fun e : E => t e = v ∨ h e = v)).card)) →
    (∃ u v : V, u ≠ v ∧ ¬ ∃ e : E, (t e = u ∧ h e = v) ∨ (t e = v ∧ h e = u)) →
    (∀ b : V → ℤ, (∑ v, b v) = Fintype.card E →
      (∀ v, (2 * b v - D v) % 3 = 0) → ∃ S, (∑ v ∈ S, b v) < J S) →
    (∀ e, ∃ b : V → ℤ,
      let K (S : Finset V) := J S - (if t e ∈ S ∧ h e ∈ S then 1 else 0)
      (∑ v, b v) + 1 = Fintype.card E ∧
      (∀ v, (2 * b v - D v + (if v = t e ∨ v = h e then 1 else 0)) % 3 = 0) ∧
      (∀ S, K S ≤ ∑ v ∈ S, b v) ∧
      ∃ A B, t e ∈ A ∧ h e ∉ A ∧ h e ∈ B ∧ t e ∉ B ∧
        K A = ∑ v ∈ A, b v ∧ K B = ∑ v ∈ B, b v ∧
        K (A ∪ B) = ∑ v ∈ A ∪ B, b v ∧ K (A ∩ B) = ∑ v ∈ A ∩ B, b v ∧
        K A + K B = K (A ∪ B) + K (A ∩ B) ∧
        (4 ≤ C A ∧ C A % 3 = 1) ∧ (4 ≤ C B ∧ C B % 3 = 1)) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R1_H2_R1.H2 := by
  intro orient bound V E _ _ _ _ t h Z simple hn parallel cuts odd miss zero cont
  let D (v : V) := ∑ i, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))
  let J (S : Finset V) := ∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0
  have no (a : V → ℤ) (ha : (∑ i, a i) = Fintype.card E)
      (hm : ∀ i, (2 * a i - D i) % 3 = 0) : ∃ S, (∑ i ∈ S, a i) < J S := by
    by_contra! hi
    have pos : 0 < Z t h := (orient V E t h).mpr ⟨a,ha,hm,hi⟩
    exact (ne_of_gt pos) zero
  have ds : ∑ i, D i = 2 * Fintype.card E := by
    unfold D
    rw [sum_comm]
    simp [sum_add_distrib, mul_comm]
  refine bound V E t h simple hn parallel cuts odd miss no ?_
  intro e
  let r := merge t h e
  obtain ⟨b,bs,bo,bi⟩ := (orient V {i : E // i ≠ e}
    (fun i => r (t i.val)) (fun i => r (h i.val))).mp (cont e)
  have size : (∑ i, b i) + 1 = Fintype.card E := by
    have eq := del_sum e (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at eq
    omega
  have rest (i : V) (hu : i ≠ t e) (hv : i ≠ h e) : (2 * b i - D i) % 3 = 0 := by
    have rel (z : V) : r z = i ↔ z = i := by
      unfold r merge
      split
      · next hz => rw [hz]; simp [hu.symm,hv.symm]
      · rfl
    have d := del_sum e (fun j => (if t j = i then (1 : ℤ) else 0) +
      (if h j = i then 1 else 0))
    have hi := bo i
    simp only [rel] at hi
    rw [d, if_neg hu.symm, if_neg hv.symm, add_zero, sub_zero] at hi
    exact hi
  have tied (S : Finset V) (equal : t e ∈ S ↔ h e ∈ S) :
      J S - (if t e ∈ S ∧ h e ∈ S then 1 else 0) ≤ ∑ i ∈ S, b i := by
    have rel (z : V) : r z ∈ S ↔ z ∈ S := by
      unfold r merge
      split
      · next hz => rw [hz]; exact equal
      · rfl
    have hh := bi S
    simp only [rel] at hh
    rw [del_sum e (fun i => if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0)] at hh
    exact hh
  obtain ⟨a,hs,hm,hi,A,B,au,av,bv,bu,ha,hb,hu,hj,he⟩ :=
    split_load D J (Fintype.card E) (t e) (h e) (simple e) b ds no size rest tied (supermod t h e)
  exact ⟨a,hs,hm,hi,A,B,au,av,bv,bu,ha,hb,hu,hj,he,
    cut_size t h e a A hm (Or.inl ⟨au,av⟩) ha (cuts A),
    cut_size t h e a B hm (Or.inr ⟨bu,bv⟩) hb (cuts B)⟩

end OMA.R_arxiv_2003_09162_R1_H2_R1_H2_R1
