import OMAStatements.S_oeis_a060521
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Classical

namespace R060521
open OMA.S_oeis_a060521

abbrev B3 := Bool × Bool × Bool
abbrev St := B3 × B3

def nt (a b c : Bool) : Bool := !((a == b) && (b == c))

theorem nt_iff (a b c : Bool) : nt a b c = true ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

def CO (c : B3) : Bool := nt c.1 c.2.1 c.2.2

def TO (x y z : B3) : Bool := nt x.1 y.1 z.1 && nt x.2.1 y.2.1 z.2.1 && nt x.2.2 y.2.2 z.2.2

def VW {m : ℕ} (w : Fin m → B3) : Prop :=
  (∀ j, CO (w j) = true) ∧ ∀ j : ℕ, (hj : j+2 < m) →
    TO (w ⟨j, by omega⟩) (w ⟨j+1, by omega⟩) (w ⟨j+2,hj⟩) = true

def gridEquiv (n : ℕ) : (Fin 3 → Fin n → Bool) ≃ (Fin n → B3) where
  toFun g j := (g 0 j, g 1 j, g 2 j)
  invFun w i j := ![(w j).1, (w j).2.1, (w j).2.2] i
  left_inv g := by
    funext i j
    fin_cases i <;> rfl
  right_inv w := by
    funext j
    rfl

theorem gridEquiv_apply (n : ℕ) (g : Fin 3 → Fin n → Bool) (j : Fin n) :
    gridEquiv n g j = (g 0 j, g 1 j, g 2 j) := rfl

theorem valid_iff (n : ℕ) (g : Fin 3 → Fin n → Bool) : ValidGrid n g ↔ VW (gridEquiv n g) := by
  simp only [ValidGrid,VW,CO,TO,gridEquiv_apply,Bool.and_eq_true,nt_iff]
  refine and_congr Iff.rfl ⟨fun h j hj => ⟨⟨h 0 j hj,h 1 j hj⟩,h 2 j hj⟩,?_⟩
  intro h i j hj
  obtain ⟨⟨a,b⟩,c⟩ := h j hj
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem a_eq (n : ℕ) : a060521 n = ∑ w : Fin n → B3, if VW w then 1 else 0 := by
  rw [show a060521 n = Nat.card {w : Fin n → B3 // VW w} from
    Nat.card_congr (Equiv.subtypeEquiv (gridEquiv n) (valid_iff n))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

-- The first two columns, with the nearest one second. For a singleton,
-- the artificial complement imposes no restriction on the next column.
def neg (c : B3) : B3 := (!c.1,!c.2.1,!c.2.2)

theorem vacuous : ∀ x c, TO x c (neg c) = true := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  revert a b c d e f
  decide +kernel

def info {L : ℕ} (w : Fin (L+1) → B3) : St :=
  (if h : 1 < L+1 then w ⟨1,h⟩ else neg (w 0), w 0)

def ok (s : St) (x : B3) : Bool := CO x && TO x s.2 s.1

def step (s : St) (x : B3) : St := (s.2,x)

def sum8 (h : B3 → ℕ) : ℕ :=
  ((h (true,true,true) + h (true,true,false)) + (h (true,false,true) + h (true,false,false))) +
  ((h (false,true,true) + h (false,true,false)) + (h (false,false,true) + h (false,false,false)))

theorem sum8_eq (h : B3 → ℕ) : sum8 h = ∑ x : B3, h x := by
  simp only [sum8, Fintype.sum_prod_type, Fintype.sum_bool]

def T (f : St → ℕ) (s : St) : ℕ := sum8 (fun x => if ok s x = true then f (step s x) else 0)

def E : ℕ → St → ℕ
  | 0 => fun _ => 1
  | k + 1 => T (E k)

def S (L : ℕ) (f : St → ℕ) : ℕ := ∑ w : Fin (L + 1) → B3, if VW w then f (info w) else 0

theorem info_cons {L : ℕ} (w : Fin (L+1) → B3) (x : B3) :
    info (Fin.cons x w : Fin (L+2) → B3) = step (info w) x := by
  simp only [info,step,dif_pos (show 1 < L+2 by omega)]
  rfl

theorem valid_cons {L : ℕ} (w : Fin (L+1) → B3) (x : B3) :
    VW (Fin.cons x w : Fin (L+2) → B3) ↔ VW w ∧ ok (info w) x = true := by
  simp only [ok,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨fun j => a j.succ, fun j hj => b (j+1) (by omega)⟩,a 0,?_⟩
    simp only [info]
    split
    · exact b 0 (by omega)
    · exact vacuous _ _
  · rintro ⟨⟨a,b⟩,c,d⟩
    constructor
    · intro j
      cases j using Fin.cases
      · exact c
      · exact a _
    · rintro (_|j) hj
      · simp only [info,dif_pos (show 1 < L+1 by omega)] at d
        exact d
      · exact b j (by omega)

theorem pull (L : ℕ) (f : St → ℕ) : S (L + 1) f = S L (T f) := by
  have he : S (L + 1) f = ∑ p : B3 × (Fin (L + 1) → B3),
      if VW (Fin.cons p.1 p.2 : Fin (L + 2) → B3) then
        f (info (Fin.cons p.1 p.2 : Fin (L + 2) → B3)) else 0 :=
    (Equiv.sum_comp (Fin.consEquiv fun _ => B3) _).symm
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  show _ = ∑ w : Fin (L + 1) → B3, if VW w then T f (info w) else 0
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [valid_cons, info_cons, T, sum8_eq]
  by_cases hw : VW w
  · simp only [hw, true_and, ↓reduceIte]
  · simp only [hw, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem iter (k : ℕ) : ∀ L, S (L + k) (fun _ => 1) = S L (E k) := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    rw [show L + (k + 1) = L + 1 + k by omega, ih (L + 1)]
    exact pull L (E k)

theorem a_S (L k : ℕ) : a060521 (L + k + 1) = S L (E k) :=
  (a_eq _).trans (iter k L)

theorem ident : ∀ s : St, CO s.2 = true → E 4 s + E 0 s = 2 * E 3 s + 5 * E 2 s := by
  rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  revert a0 a1 a2 b0 b1 b2
  decide +kernel

theorem rec_S (L : ℕ) : S L (E 4) + S L (E 0) = 2 * S L (E 3) + 5 * S L (E 2) := by
  simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hw : VW w
  · simp only [hw, ↓reduceIte]
    exact ident (info w) (hw.1 0)
  · simp only [hw, ↓reduceIte, mul_zero, add_zero]

theorem final_rec : ∀ n : ℕ, 1 ≤ n →
    a060521 (n + 4) + a060521 n = 2 * a060521 (n + 3) + 5 * a060521 (n + 2) := by
  intro n hn
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show a060521 (L.succ+4) = S L (E 4) from a_S L 4,
      show a060521 L.succ = S L (E 0) from a_S L 0,
      show a060521 (L.succ+3) = S L (E 3) from a_S L 3,
      show a060521 (L.succ+2) = S L (E 2) from a_S L 2]
  exact rec_S L

end R060521

theorem OMA.solution : type_of% @OMA.S_oeis_a060521.main := R060521.final_rec
