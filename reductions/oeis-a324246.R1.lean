import OMAStatements.S_oeis_a324246
import Mathlib

-- Reduction oeis-a324246.R1 of A324246: Irregular triangle T read by rows: T(n, k) = (A324038(n, k) - 1)/2.
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a324246_R1


/-!
# Unique positions, finite words, and a weighted stopping test

Source: https://oeis.org/A324246 and https://oeis.org/A324038.
See also @isaiahadams7, board 2987329, on parent iteration
and uniqueness. The known disjointness observation is proved for the statement's
list representation. No assumption about termination is needed for H1.

The parent acts by (3x+1)/2, 3x/4, or (x-2)/4. A composition is
represented by (A,B,D) for (Ax+B)/D. H2 is a Diophantine obstruction
on words alone. H3 asks for just one prefix with a positive balance
of branch weights on each injective path. The weights come from
comparing the cube of x+1 with the cube of its parent's successor.
H2 and H3 remain open.
-/

open OMA.S_oeis_a324246 Finset

private def P (x : ℕ) :=
  if x % 2 = 1 then (3*x+1)/2 else if x % 4 = 0 then 3*(x/4) else x/4

private lemma inChild (x y : ℕ) (h : 0 < x) :
    y ∈ children x ↔ 0 < y ∧ P y = x := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hx with hx|hx|hx <;> simp [children,hx,P] <;> split_ifs <;> omega

private lemma previous (y n : ℕ) :
    y ∈ row (n+1) ↔ 0 < y ∧ P y ∈ row n := by
  induction n generalizing y with
  | zero =>
    simp only [row, P, List.mem_singleton]
    split_ifs <;> omega
  | succ n ih =>
    rw [row, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨a,b⟩ := (inChild x y ((ih x).mp hx).1).mp he
      exact ⟨a,b.symm ▸ hx⟩
    · rintro ⟨hy,hp⟩
      exact ⟨P y,hp,(inChild _ _ ((ih _).mp hp).1).mpr ⟨hy,rfl⟩⟩

private lemma uniqueDepth {y n m : ℕ} (h : y ∈ row n) (e : y ∈ row m) : n = m := by
  induction n generalizing y m with
  | zero =>
    have hy : y = 0 := by simpa [row] using h
    cases m with
    | zero => rfl
    | succ m => have := ((previous y m).mp e).1; omega
  | succ n ih =>
    cases m with
    | zero =>
      have hy : y = 0 := by simpa [row] using e
      have := ((previous y n).mp h).1
      omega
    | succ m =>
      exact congrArg Nat.succ (ih ((previous y n).mp h).2 ((previous y m).mp e).2)

private lemma rowNodup (n : ℕ) : (row n).Nodup := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    cases n with
    | zero => simp [row]
    | succ n =>
      rw [row]
      refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
      · unfold children
        split <;> simp <;> omega
      · exact List.Pairwise.imp_of_mem (fun {x y} hx hy h t h₁ h₂ =>
          h (((inChild _ _ ((previous _ _).mp hx).1).mp h₁).2.symm.trans
            ((inChild _ _ ((previous _ _).mp hy).1).mp h₂).2)) ih

private lemma coverBack {x : ℕ} (h : ∀ j, x ∉ row j) :
    ∀ t j : ℕ, P^[t] x ∉ row j := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j he
    rw [Function.iterate_succ_apply'] at he
    have pos : 0 < P^[t] x := Nat.pos_of_ne_zero (by simpa [row] using ih 0)
    exact ih (j+1) ((previous _ _).mpr ⟨pos,he⟩)


private abbrev triple := ℤ × ℤ × ℤ
private def op (a : triple) (s : Fin 3) : triple :=
  if s = 0 then (3*a.1,3*a.2.1+a.2.2,2*a.2.2)
  else if s = 1 then (3*a.1,3*a.2.1,4*a.2.2)
  else (a.1,a.2.1-2*a.2.2,4*a.2.2)
private def digit (x : ℕ) : Fin 3 :=
  if x%2 = 1 then 0 else if x%4 = 0 then 1 else 2

private lemma traceStep (a : triple) (x y : ℕ)
    (e : a.2.2 * (y:ℤ) = a.1 * x + a.2.1) :
    let b := op a (digit y)
    b.2.2 * (P y:ℤ) = b.1 * x + b.2.1 := by
  by_cases ho : y%2 = 1
  · have z : (2:ℤ)*P y = 3*(y:ℤ)+1 := by unfold P;rw [if_pos ho];omega
    simp [op,digit,ho]
    linarith only [e,congrArg (fun q : ℤ => a.2.2*q) z]
  by_cases he : y%4 = 0
  · have z : (4:ℤ)*P y = 3*(y:ℤ) := by unfold P;rw [if_neg ho,if_pos he];omega
    simp [op,digit,ho,he]
    linarith only [e,congrArg (fun q : ℤ => a.2.2*q) z]
  · have z : (4:ℤ)*P y = (y:ℤ)-2 := by unfold P;rw [if_neg ho,if_neg he];omega
    simp [op,digit,ho,he]
    linarith only [e,congrArg (fun q : ℤ => a.2.2*q) z]

private lemma tracePath (x t : ℕ) :
    ∃ w : List (Fin 3), w.length = t ∧
      let a := w.foldl op (1,0,1)
      a.2.2 * (P^[t] x:ℤ) = a.1 * x + a.2.1 := by
  induction t with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ t ih =>
    obtain ⟨w,hw,e⟩ := ih
    refine ⟨w ++ [digit (P^[t] x)],by simp [hw],?_⟩
    rw [List.foldl_append,Function.iterate_succ_apply']
    exact traceStep _ _ _ e


private def cost (x : ℕ) := if x % 2 = 1 then 3 else 0
private def gain (x : ℕ) := if x % 2 = 1 then 0 else if x % 4 = 0 then 1 else 7

private lemma step (x : ℕ) (hx : 0 < x) :
    (P x+1)^3 * (3^gain x * 2^cost x) ≤ (x+1)^3 * (3^cost x * 2^gain x) := by
  by_cases ho : x%2 = 1
  · have eq : 2*(P x+1) = 3*(x+1) := by unfold P; rw [if_pos ho]; omega
    have e := congrArg (fun a : ℕ => a^3) eq
    simp only [gain,cost,if_pos ho,pow_zero]
    change (2*(P x+1))^3 = (3*(x+1))^3 at e
    rw [mul_pow,mul_pow] at e
    linarith only [e]
  by_cases he : x%4 = 0
  · have h : 6*(P x+1) ≤ 5*(x+1) := by unfold P;rw [if_neg ho,if_pos he]; omega
    have e := Nat.pow_le_pow_left h 3
    rw [mul_pow,mul_pow] at e
    simp only [gain,cost,if_neg ho,if_pos he]
    linarith only [e,Nat.zero_le ((x+1)^3)]
  · have h : 3*(P x+1) ≤ x+1 := by unfold P;rw [if_neg ho,if_neg he]; omega
    have e := Nat.pow_le_pow_left h 3
    rw [mul_pow] at e
    simp only [gain,cost,if_neg ho,if_neg he]
    linarith only [e,Nat.zero_le ((x+1)^3)]

private lemma budget (x : ℕ) (h : ∀ j, x ∉ row j) (t : ℕ) :
    let c := ∑ i ∈ Finset.range t, cost (P^[i] x)
    let g := ∑ i ∈ Finset.range t, gain (P^[i] x)
    (P^[t] x+1)^3 * (3^g * 2^c) ≤ (x+1)^3 * (3^c * 2^g) := by
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Function.iterate_succ_apply',
      pow_add,pow_add,pow_add,pow_add]
    have e := step (P^[t] x) (Nat.pos_of_ne_zero (by simpa [row] using coverBack h t 0))
    let c := ∑ i ∈ Finset.range t, cost (P^[i] x)
    let g := ∑ i ∈ Finset.range t, gain (P^[i] x)
    have a := Nat.mul_le_mul_right (3^g*2^c) e
    have b := Nat.mul_le_mul_right (3^cost (P^[t] x)*2^gain (P^[t] x)) ih
    unfold c g at a
    linarith only [a,b]

private lemma strict (c g : ℕ) (e : c < g) : (3:ℕ)^c * 2^g < 3^g * 2^c := by
  have h : (2:ℕ)^(g-c) < 3^(g-c) := Nat.pow_lt_pow_left (by decide) (by omega)
  calc
    3^c * 2^g = (3^c*2^c)*2^(g-c) := by
      rw [mul_assoc, ← pow_add,Nat.add_sub_of_le e.le]
    _ < (3^c*2^c)*3^(g-c) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = 3^g * 2^c := by
      rw [mul_right_comm,← pow_add,Nat.add_sub_of_le e.le]


def H1 : Prop :=
  Function.Injective (fun p : (Σ n : ℕ, Fin (row n).length) => (row p.1).get p.2)

def H2 : Prop :=
  let unfoldWord := fun (a : ℤ × ℤ × ℤ) (s : Fin 3) =>
    if s = 0 then (3*a.1,3*a.2.1+a.2.2,2*a.2.2)
    else if s = 1 then (3*a.1,3*a.2.1,4*a.2.2)
    else (a.1,a.2.1-2*a.2.2,4*a.2.2)
  ∀ w : List (Fin 3), 0 < w.length → ∀ x : ℕ, 0 < x →
    let a := w.foldl unfoldWord (1,0,1)
    (a.2.2-a.1) * (x:ℤ) ≠ a.2.1

def H3 : Prop :=
  let p := fun x : ℕ =>
    if x % 2 = 1 then (3*x+1)/2 else if x % 4 = 0 then 3*(x/4) else x/4
  ∀ x : ℕ, Function.Injective (fun i : ℕ => p^[i] x) → ∃ t : ℕ,
    (∑ i ∈ range t, if (p^[i] x) % 2 = 1 then 3 else 0) <
    ∑ i ∈ range t, if (p^[i] x) % 2 = 1 then 0 else if (p^[i] x) % 4 = 0 then 1 else 7

theorem uniquePosition : H1 := by
  intro a b eq
  rcases a with ⟨n,i⟩
  rcases b with ⟨m,j⟩
  change (row n).get i = (row m).get j at eq
  have e : n = m := uniqueDepth (List.get_mem _ i) (eq.symm ▸ List.get_mem _ j)
  subst m
  have h := List.nodup_iff_injective_get.mp (rowNodup n) eq
  subst j
  rfl

private lemma simple (obs : H2) {x : ℕ} (h : ∀ j, x ∉ row j) :
    Function.Injective fun i : ℕ => P^[i] x := by
  suffices hs : ∀ i j : ℕ, i < j → P^[i] x ≠ P^[j] x by
    intro i j e
    rcases lt_trichotomy i j with hi|hi|hi
    · exact (hs i j hi e).elim
    · exact hi
    · exact (hs j i hi e.symm).elim
  intro i j hi e
  let y := P^[i] x
  have hy : 0 < y := Nat.pos_of_ne_zero (by simpa [row,y] using coverBack h i 0)
  have loop : P^[j-i] y = y := by
    unfold y
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le,e]
  obtain ⟨w,hw,he⟩ := tracePath y (j-i)
  let a := w.foldl op (1,0,1)
  change a.2.2 * (P^[j-i] y:ℤ) = a.1 * y + a.2.1 at he
  rw [loop] at he
  apply obs w (by omega) y hy
  change (a.2.2-a.1) * (y:ℤ) = a.2.1
  rw [sub_mul,he]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a324246.main := by
  intro inj obs drift
  refine ⟨inj,?_⟩
  intro n
  suffices h : ∃ t, n ∈ row t by
    obtain ⟨t,ht⟩ := h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
    exact ⟨⟨t,i⟩,hi⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! h
    obtain ⟨t,ht⟩ := drift n (simple obs h)
    let c := ∑ j ∈ range t, cost (P^[j] n)
    let g := ∑ j ∈ range t, gain (P^[j] n)
    change c < g at ht
    have lo : n ≤ P^[t] n := by
      by_contra! a
      obtain ⟨j,hj⟩ := ih _ a
      exact coverBack h t j hj
    have bad : (n+1)^3 * (3^c*2^g) < (P^[t] n+1)^3 * (3^g*2^c) := by
      exact (Nat.mul_lt_mul_of_pos_left (strict c g ht) (by positivity : 0 < (n+1)^3)).trans_le
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ lo) _))
    exact bad.not_ge (budget n h t)

end OMA.R_oeis_a324246_R1
