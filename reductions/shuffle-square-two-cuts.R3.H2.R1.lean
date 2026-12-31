import OMAReductions.R_shuffle_square_two_cuts_R3
import Mathlib

/-!
# Splitting off a dominant run

The parent is the ordered-pair reduction by @Qwert-ly.
If one run covers at least half its colour, rotate at that run so that
it occupies both end slots. All other runs of its colour are leaves.
For the opposite colour it is now enough to solve the one-dimensional
problem H1: all intervals of its chain cross a common slot. A leaf to
the left of this slot connects to the initial endpoint and one to the
right connects to the terminal endpoint. The centre has a single loop.
H2 retains only the profiles in which neither colour has a dominant run.
-/

namespace OMA.R_shuffle_square_two_cuts_R3_H2_R1
open Finset

/-- A centred chain on a single ordered colour class. The functions outside
A are immaterial. Suggested construction: double the run lengths and pair
points a half-circumference apart. Distinct subset sums separate the projected
breakpoints. Each incidence prefix gives a prefix of the edge sequence modulo
the total edge row, which should give the binary independence assertion. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (A : Finset (Fin n)) (p : Fin n → Fin k) (y : Fin n → ℕ),
    (∀ i ∈ A, 0 < y i) →
    (∀ S T : Finset (Fin n), S ⊆ A → T ⊆ A → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) →
    ∃ (f g : Fin n → Fin n) (c : ℕ),
      (∀ j ∈ A, f j ∈ A ∧ g j ∈ A ∧ (p (f j)).val ≤ c ∧ c ≤ (p (g j)).val) ∧
      (∀ j ∈ A, ∀ l ∈ A, (p (f j) ≤ p (f l) ∧ p (g j) ≤ p (g l)) ∨
                           (p (f l) ≤ p (f j) ∧ p (g l) ≤ p (g j))) ∧
      (∀ S : Finset (Fin n), S ⊆ A → (∑ i ∈ S, y i) ≤
        ∑ i ∈ A.filter (fun i => ∃ j ∈ A, (f j ∈ S ∧ g j = i) ∨ (g j ∈ S ∧ f j = i)), y i) ∧
      (∀ z : Fin n → ZMod 2,
        (∀ i ∈ A, (∑ j ∈ A, if f j = i then z j else 0) +
          (∑ j ∈ A, if g j = i then z j else 0) = 0) →
        (∑ j ∈ A, z j) = 0 → ∀ j ∈ A, z j = 0)

variable {n : ℕ}

/-- Cut inside the dominant run, retaining two slots for it. -/
private lemma rotate (d : Fin n) :
    ∃ a b : List (Fin n), (b ++ a).Pairwise (· ≤ ·) ∧ (a ++ b).length ≤ n+2 ∧
      ∃ lo hi : Fin (a ++ b).length, ∃ p : Fin n → Fin (a ++ b).length,
       (a ++ b).get lo = d ∧ (a ++ b).get hi = d ∧
       (∀ i, (a ++ b).get (p i) = i) ∧ (∀ i, lo ≤ i) ∧ (∀ i, i ≤ hi) := by
  let a := (List.finRange n).drop d.val
  let b := (List.finRange n).take (d.val+1)
  have ha : a.length = n - d.val := by simp [a]
  have hb : b.length = d.val+1 := by simp [b]
  have hlen : (a ++ b).length = n+1 := by rw [List.length_append, ha, hb]; omega
  have hs : (b ++ a).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_le_finRange n).take,
      (List.pairwise_le_finRange n).drop, ?_⟩
    intro i hi j hj
    obtain ⟨x,rfl⟩ := List.mem_iff_get.mp hi
    obtain ⟨y,rfl⟩ := List.mem_iff_get.mp hj
    have hx := x.isLt

    simp only [a,b,List.get_eq_getElem,List.getElem_take,List.getElem_drop,
      List.getElem_finRange]
    change x.val ≤ d.val + y.val
    omega
  have hget (i : Fin n) : ∃ j, (a ++ b).get j = i := by
    by_cases h : d.val ≤ i.val
    · refine ⟨⟨i.val-d.val, by omega⟩, ?_⟩
      rw [List.get_eq_getElem, List.getElem_append_left (show i.val-d.val < a.length by omega)]
      simp only [a, List.getElem_drop, List.getElem_finRange]
      exact Fin.ext (by simp [Nat.add_sub_of_le h])
    · refine ⟨⟨a.length+i.val, by omega⟩, ?_⟩
      rw [List.get_eq_getElem, List.getElem_append_right (show a.length ≤ a.length+i.val by omega)]
      simp only [b, List.getElem_take, List.getElem_finRange]
      exact Fin.ext (by simp)
  choose p hp using hget
  refine ⟨a,b,hs,by omega,⟨0,by omega⟩,⟨n,by omega⟩,p,?_,?_,hp,?_,?_⟩
  · rw [List.get_eq_getElem, List.getElem_append_left (show 0 < a.length by omega)]
    simp [a]
  · rw [List.get_eq_getElem, List.getElem_append_right (show a.length ≤ n by omega)]
    simp only [b, List.getElem_take, List.getElem_finRange]
    exact Fin.ext (by simp; omega)
  · intro i; exact Nat.zero_le _
  · intro i; change i.val ≤ n; omega

private lemma reindex (y : Fin n → ℕ) (C : Fin n → Fin 2) (u v : Fin n → Fin n)
    (e : Equiv.Perm (Fin n)) (h : (
    (∀ j, C (u j) = C (v j)) ∧
      (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
        ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
      (∀ z : Fin n → ZMod 2,
        (∀ i, (∑ j, if u j = i then z j else 0) +
          (∑ j, if v j = i then z j else 0) = 0) →
        (∀ e, (∑ j, if C (u j) = e then z j else 0) = 0) → ∀ j, z j = 0))) :
    (
    (∀ j, C ((u ∘ e) j) = C ((v ∘ e) j)) ∧
      (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
        ∑ i ∈ univ.filter (fun i => ∃ j, ((u ∘ e) j ∈ S ∧ (v ∘ e) j = i) ∨ ((v ∘ e) j ∈ S ∧ (u ∘ e) j = i)), y i) ∧
      (∀ z : Fin n → ZMod 2,
        (∀ i, (∑ j, if (u ∘ e) j = i then z j else 0) +
          (∑ j, if (v ∘ e) j = i then z j else 0) = 0) →
        (∀ t, (∑ j, if C ((u ∘ e) j) = t then z j else 0) = 0) → ∀ j, z j = 0)) := by
  refine ⟨fun j => h.1 (e j), fun S => (h.2.1 S).trans (sum_le_sum_of_subset ?_), ?_⟩
  · intro i hi
    obtain ⟨_, j, hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, e.symm j, by simpa using hj⟩
  · intro z hz hc j
    have swap {α : Type} [DecidableEq α] (f : Fin n → α) (i : α) :
        (∑ k, if f k = i then z (e.symm k) else 0) =
        ∑ k, if f (e k) = i then z k else 0 := by
      rw [← Equiv.sum_comp e (fun k => if f k = i then z (e.symm k) else 0)]
      simp
    have h0 := h.2.2 (z ∘ e.symm) (fun i => by
      simp only [Function.comp_apply,swap]
      exact hz i) (fun d => by
      rw [show (∑ j, if C (u j) = d then (z ∘ e.symm) j else 0) = _ from swap (C ∘ u) d]
      exact hc d) (e j)
    simpa using h0

section Join
variable (y : Fin n → ℕ) (C : Fin n → Fin 2) (d : Fin n)
    (A : Finset (Fin n)) (hA : ∀ j, j ∈ A ↔ C j ≠ C d)
    (u v f g : Fin n → Fin n)
    (blue : ∀ j ∈ A, u j = f j ∧ v j = g j ∧ f j ∈ A ∧ g j ∈ A)
    (red : ∀ j, j ∉ A → (u j = d ∧ v j = j) ∨ (u j = j ∧ v j = d))
include hA blue red

private lemma paint (j : Fin n) : C (u j) = C j ∧ C (v j) = C j := by
  by_cases h : j ∈ A
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := blue j h
    rw [h₁,h₂]
    have := (hA j).mp h
    have := (hA _).mp h₃
    have := (hA _).mp h₄
    omega
  · have hd := not_not.mp (mt (hA j).mpr h)
    rcases red j h with h|h <;> simp [h.1,h.2,hd]

private lemma joinHall
    (dom : (∑ i ∈ univ.filter (fun i => C i = C d ∧ i ≠ d), y i) ≤ y d)
    (h : ∀ S : Finset (Fin n), S ⊆ A → (∑ i ∈ S, y i) ≤
        ∑ i ∈ A.filter (fun i => ∃ j ∈ A, (f j ∈ S ∧ g j = i) ∨
          (g j ∈ S ∧ f j = i)), y i)
    (S : Finset (Fin n)) :
    (∑ i ∈ S, y i) ≤ ∑ i ∈ univ.filter
       (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i := by
  let N := univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i))
  change (∑ i ∈ S, y i) ≤ ∑ i ∈ N, y i
  rw [← sum_filter_add_sum_filter_not S (· ∈ A), ← sum_filter_add_sum_filter_not N (· ∈ A)]
  have hsub : S.filter (· ∈ A) ⊆ A := fun _ h => (mem_filter.mp h).2
  refine Nat.add_le_add ((h _ hsub).trans ?_) ?_
  · apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi,j,hj,hj'⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂,_⟩ := blue j hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j, ?_⟩, hi⟩
    rw [h₁,h₂]
    exact hj'.imp (fun p => ⟨(mem_filter.mp p.1).1,p.2⟩)
      (fun p => ⟨(mem_filter.mp p.1).1,p.2⟩)
  · by_cases hd : d ∈ S
    · apply sum_le_sum_of_subset
      intro i hi
      obtain ⟨_,hi⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, i, ?_⟩,hi⟩
      rcases red i hi with h|h <;> simp [h.1,h.2,hd]
    · by_cases he : (S.filter (· ∉ A)).Nonempty
      · obtain ⟨j,hj⟩ := he
        obtain ⟨hs,hj⟩ := mem_filter.mp hj
        refine le_trans (sum_le_sum_of_subset ?_) (dom.trans (single_le_sum
          (f := y) (fun _ _ => Nat.zero_le _) ?_))
        · intro i hi
          obtain ⟨hs',hi⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_univ _, not_not.mp (mt (hA i).mpr hi),
            by rintro rfl; exact hd hs'⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j, ?_⟩, (hA d).not.mpr (by simp)⟩
          rcases red j hj with h|h <;> simp [h.1,h.2,hs]
      · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
        exact Nat.zero_le _


private lemma joinInd
    (h : ∀ z : Fin n → ZMod 2,
        (∀ i ∈ A, (∑ j ∈ A, if f j = i then z j else 0) +
          (∑ j ∈ A, if g j = i then z j else 0) = 0) →
        (∑ j ∈ A, z j) = 0 → ∀ j ∈ A, z j = 0)
    (z : Fin n → ZMod 2)
    (hz : ∀ i, (∑ j, if u j = i then z j else 0) +
      (∑ j, if v j = i then z j else 0) = 0)
    (hc : ∀ e, (∑ j, if C (u j) = e then z j else 0) = 0) :
    ∀ j, z j = 0 := by
  have color := paint C d A hA u v f g blue red
  have hb : ∀ i ∈ A, z i = 0 := by
    apply h z
    · intro i hi
      have hid : i ≠ d := fun h => (hA i).mp hi (congrArg C h)
      refine Eq.trans ?_ (hz i)
      rw [← sum_add_distrib, ← sum_add_distrib]
      have hfilter : A = univ.filter (· ∈ A) := by ext; simp
      conv_lhs => lhs; rw [hfilter]
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ A
      · obtain ⟨h₁,h₂,_⟩ := blue j hj
        simp [hj,h₁,h₂]
      · have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
        rcases red j hj with h|h <;> simp [h.1,h.2,hj,hji,hid.symm]
    · let e : Fin 2 := ⟨1-(C d).val,by omega⟩
      have he : A = univ.filter (fun j => C (u j) = e) := by
        ext j
        rw [hA,mem_filter,(color j).1]
        simp only [mem_univ,true_and,e,Fin.ext_iff]
        omega
      rw [he,sum_filter]
      exact hc e
  have leaf (i : Fin n) (hi : i ≠ d) : z i = 0 := by
    by_cases hia : i ∈ A
    · exact hb i hia
    have hs : (∑ j, if u j = i then z j else 0) +
        (∑ j, if v j = i then z j else 0) = ∑ j, if j = i then z j else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ A
      · simp [hb _ hj]
      · rcases red j hj with h|h <;> simp [h.1,h.2,hi.symm]
    have he := hz i
    rw [hs] at he
    simpa using he
  intro j
  by_cases hj : j = d
  · subst j
    have hs : (∑ j, if C (u j) = C d then z j else 0) = ∑ j, if j = d then z j else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = d
      · subst i; simp [(color d).1]
      · simp [leaf i hi]
    have he := hc (C d)
    rw [hs] at he
    simpa using he
  · exact leaf j hj

end Join

private lemma centered (h : H1) (y : Fin n → ℕ) (C : Fin n → Fin 2) (d : Fin n)
    (pos : ∀ i, 0 < y i)
    (uniq : ∀ e, let V := univ.filter fun i => C i = e
                 ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T)
    (dom : (∑ i ∈ univ.filter (fun i => C i = C d ∧ i ≠ d), y i) ≤ y d) :
    ∃ a b : List (Fin n), (b ++ a).Pairwise (· ≤ ·) ∧ (a ++ b).length ≤ n+2 ∧
      ∃ l r : Fin n → Fin (a ++ b).length, Monotone l ∧ Monotone r ∧
        (
    (∀ j, C (((a ++ b).get ∘ l) j) = C (((a ++ b).get ∘ r) j)) ∧
      (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
        ∑ i ∈ univ.filter (fun i => ∃ j, (((a ++ b).get ∘ l) j ∈ S ∧ ((a ++ b).get ∘ r) j = i) ∨ (((a ++ b).get ∘ r) j ∈ S ∧ ((a ++ b).get ∘ l) j = i)), y i) ∧
      (∀ z : Fin n → ZMod 2,
        (∀ i, (∑ j, if ((a ++ b).get ∘ l) j = i then z j else 0) +
          (∑ j, if ((a ++ b).get ∘ r) j = i then z j else 0) = 0) →
        (∀ e, (∑ j, if C (((a ++ b).get ∘ l) j) = e then z j else 0) = 0) → ∀ j, z j = 0)) := by
  obtain ⟨a,b,hs,hn,lo,hi,p,hlo,hhi,hp,left,right⟩ := rotate d
  let A := univ.filter (fun i => C i ≠ C d)
  have hA (j : Fin n) : j ∈ A ↔ C j ≠ C d := by simp [A]
  let e : Fin 2 := ⟨1-(C d).val,by omega⟩
  have he : A = univ.filter (fun j => C j = e) := by
    ext j
    simp only [hA,mem_filter,mem_univ,true_and,e,Fin.ext_iff]
    omega
  obtain ⟨f,g,k,blue,cmp,hall,ind⟩ := h n _ A p y (fun i _ => pos i)
    (by rw [he]; exact uniq e)
  let l := fun j => if j ∈ A then p (f j) else if (p j).val ≤ k then lo else p j
  let r := fun j => if j ∈ A then p (g j) else if (p j).val ≤ k then p j else hi
  let u := (a ++ b).get ∘ l
  let v := (a ++ b).get ∘ r
  have hu (j : Fin n) (hj : j ∈ A) : u j = f j ∧ v j = g j ∧ f j ∈ A ∧ g j ∈ A := by
    simp only [u,v,l,r,hj,if_true,Function.comp_apply,hp]
    exact ⟨trivial,trivial,(blue j hj).1,(blue j hj).2.1⟩
  have hv (j : Fin n) (hj : j ∉ A) : (u j = d ∧ v j = j) ∨ (u j = j ∧ v j = d) := by
    by_cases hj' : (p j).val ≤ k <;> simp only [u,v,l,r,hj,hj',hp,hlo,hhi,Function.comp_apply,if_false,if_true] <;> tauto
  have color := paint C d A hA u v f g hu hv
  have good : (
    (∀ j, C (u j) = C (v j)) ∧
      (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
        ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
      (∀ z : Fin n → ZMod 2,
        (∀ i, (∑ j, if u j = i then z j else 0) +
          (∑ j, if v j = i then z j else 0) = 0) →
        (∀ e, (∑ j, if C (u j) = e then z j else 0) = 0) → ∀ j, z j = 0)) := ⟨fun j => (color j).1.trans (color j).2.symm,
    joinHall y C d A hA u v f g hu hv dom hall,
    joinInd C d A hA u v f g hu hv ind⟩
  have chain (i j : Fin n) : (l i ≤ l j ∧ r i ≤ r j) ∨ (l j ≤ l i ∧ r j ≤ r i) := by
    by_cases h₁ : i ∈ A
    · by_cases h₂ : j ∈ A
      · simpa [l,r,h₁,h₂] using cmp i h₁ j h₂
      · have h₃ := (blue i h₁).2.2
        by_cases hj : (p j).val ≤ k
        · right
          simp only [l,r,h₁,h₂,hj,if_true,if_false]
          exact ⟨left _,show (p j).val ≤ (p (g i)).val from hj.trans h₃.2⟩
        · left
          simp only [l,r,h₁,h₂,hj,if_true,if_false]
          exact ⟨show (p (f i)).val ≤ (p j).val by omega,right _⟩
    · by_cases h₂ : j ∈ A
      · have h₃ := (blue j h₂).2.2
        by_cases hi' : (p i).val ≤ k
        · left
          simp only [l,r,h₁,h₂,hi',if_true,if_false]
          exact ⟨left _,show (p i).val ≤ (p (g j)).val from hi'.trans h₃.2⟩
        · right
          simp only [l,r,h₁,h₂,hi',if_true,if_false]
          exact ⟨show (p (f j)).val ≤ (p i).val by omega,right _⟩
      · have := left (p i)
        have := left (p j)
        have := right (p i)
        have := right (p j)
        simp only [l,r,h₁,h₂,if_false]
        split_ifs <;> omega
  let key := fun j => (l j).val + (r j).val
  let σ := Tuple.sort key
  have sorted (i j : Fin n) (hij : i ≤ j) :
      l (σ i) ≤ l (σ j) ∧ r (σ i) ≤ r (σ j) := by
    have hk : (l (σ i)).val + (r (σ i)).val ≤ (l (σ j)).val + (r (σ j)).val :=
      Tuple.monotone_sort key hij
    have := chain (σ i) (σ j)
    omega
  exact ⟨a,b,hs,hn,l ∘ σ,r ∘ σ,fun i j h => (sorted i j h).1,
    fun i j h => (sorted i j h).2,reindex y C u v σ good⟩

/-- Neither colour has a run covering half its total weight. -/
def H2 : Prop :=
  ∀ (m : ℕ) (y : Fin (2*m) → ℕ),
    let n := 2*m
    let c := fun i : Fin n => (⟨i.val % 2, by omega⟩ : Fin 2)
    0 < m →
    (∀ i, 1 ≤ y i ∧ y i ≤ m.factorial) →
    (∀ e, let V := univ.filter fun i => c i = e
          ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) →
    (∀ p q : Fin n, (p.val+1 = q.val ∨ (p.val = 0 ∧ q.val+1 = n)) →
      ∃ S : Finset (Fin n),
      (∑ i ∈ univ.filter (fun i : Fin n => ∃ j ∈ S, i.val+2 = j.val ∨ j.val+2 = i.val ∨
        (i = j ∧ (i = p ∨ i = q))), y i) < ∑ i ∈ S, y i) →
    (∀ d : Fin n, y d < ∑ i ∈ univ.filter (fun i => c i = c d ∧ i ≠ d), y i) →
    ∃ a b d : List (Fin n),
      let t := a ++ b ++ d
      t.length ≤ n+2 ∧
      ((b ++ a ++ d).Pairwise (· ≤ ·) ∨ (a ++ d ++ b).Pairwise (· ≤ ·) ∨
        (d ++ b ++ a).Pairwise (· ≤ ·)) ∧
      ∃ l r : Fin n → Fin t.length, Monotone l ∧ Monotone r ∧
        let u := fun j => t.get (l j)
        let v := fun j => t.get (r j)
        (∀ j, c (u j) = c (v j)) ∧
        (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
          ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
        (∀ z : Fin n → ZMod 2,
          (∀ i, (∑ j, if u j = i then z j else 0) +
            (∑ j, if v j = i then z j else 0) = 0) →
          (∀ e, (∑ j, if c (u j) = e then z j else 0) = 0) → ∀ j, z j = 0)

theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R3.H2 := by
  intro h hd m y
  dsimp only
  intro hm hy hu hc
  let C := fun i : Fin (2*m) => (⟨i.val % 2, by omega⟩ : Fin 2)
  by_cases hsmall : ∀ d, y d < ∑ i ∈ univ.filter (fun i => C i = C d ∧ i ≠ d), y i
  · exact hd m y hm hy hu hc hsmall
  push Not at hsmall
  obtain ⟨d,dom⟩ := hsmall
  obtain ⟨a,b,hs,hn,l,r,hl,hr,good⟩ := centered h y C d (fun i => (hy i).1) hu dom
  refine ⟨a,b,[],by simpa using hn,Or.inl (by simpa using hs),?_⟩
  rw [List.append_nil]
  exact ⟨l,r,hl,hr,good⟩

end OMA.R_shuffle_square_two_cuts_R3_H2_R1

