import OMAReductions.R_nonchalant_words_three_letters_R2
import Mathlib

-- Credit: @bigdegenenergy
/-!
The word is built in reversed form. Each insertion checks only the squares that
end at or after the new letter, because the previous word is already square-free.
The program `run` is proved equal to `word`, and the kernel evaluates it in blocks
of 64 insertions. The square test `test_iff` is adapted from the parent reduction.
-/

namespace OMA.P_nonchalant_words_three_letters_R2_H1
open OMA.S_nonchalant_words_three_letters

private def cmp : ℕ → List (Fin 3) → List (Fin 3) → Bool
  | 0, _, _ => true
  | _+1, [], _ => false
  | _+1, _::_, [] => false
  | p+1, a::x, b::y => a == b && cmp p x y

/-- No square is a prefix of `r`, for periods `p, p+1, ...`; here `d = r.drop p`. -/
private def scan (r : List (Fin 3)) : ℕ → List (Fin 3) → Bool
  | _, [] => true
  | p, c::d => !cmp p r (c::d) && scan r (p+1) d

private def ok : List (Fin 3) → List (Fin 3) → Bool
  | _, [] => true
  | L, b::R => scan (b::L) 1 L && ok (b::L) R

private def go : List (Fin 3) → List (Fin 3) → Option (List (Fin 3))
  | [], R => if ok [] (0::R) then some (R.reverseAux [0]) else
      if ok [] (1::R) then some (R.reverseAux [1]) else
      if ok [] (2::R) then some (R.reverseAux [2]) else none
  | b::L, R => if ok (b::L) (0::R) then some (R.reverseAux (0::b::L)) else
      if ok (b::L) (1::R) then some (R.reverseAux (1::b::L)) else
      if ok (b::L) (2::R) then some (R.reverseAux (2::b::L)) else go L (b::R)

private def run : ℕ → List (Fin 3) → Option (List (Fin 3))
  | 0, r => some r
  | n+1, r => match go r [] with
    | none => none
    | some r' => run n r'

private def SF (w : List (Fin 3)) : Prop :=
  ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → ¬ ∀ t < p, w[a+t]? = w[a+p+t]?

private lemma eq_blocks {w : List (Fin 3)} {a p : ℕ} :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

private lemma test_iff {w : List (Fin 3)} : squareFree w = true ↔ SF w := by
  simp only [SF, squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · intro h a p hp he e
    apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
    rw [show p-1+1=p by omega, List.drop_drop]
    exact eq_blocks.2 e
  · intro h s hs i hi e
    have := hs.length_le
    rw [List.suffix_iff_eq_drop.1 hs, List.drop_drop] at e
    exact h _ (i+1) (by omega) (by omega) (eq_blocks.1 e)

private lemma cmp_iff (p : ℕ) (x y : List (Fin 3)) : cmp p x y = true ↔
    p ≤ x.length ∧ p ≤ y.length ∧ ∀ t < p, x[t]? = y[t]? := by
  induction p generalizing x y with
  | zero => simp [cmp]
  | succ p ih =>
    cases x with
    | nil => simp [cmp]
    | cons a x =>
      cases y with
      | nil => simp [cmp]
      | cons b y =>
        simp only [cmp, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons]
        constructor
        · rintro ⟨rfl, h1, h2, h3⟩
          refine ⟨by omega, by omega, ?_⟩
          intro t ht
          cases t with
          | zero => simp
          | succ t => simpa using h3 t (by omega)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by simpa using h3 0 (by omega), by omega, by omega, ?_⟩
          intro t ht
          simpa using h3 (t+1) (by omega)

private lemma scan_iff (r d : List (Fin 3)) (p : ℕ) (hd : d = r.drop p) (hp : 0 < p) :
    scan r p d = true ↔ ∀ q, p ≤ q → 2*q ≤ r.length → ¬ ∀ t < q, r[t]? = r[q+t]? := by
  induction d generalizing p with
  | nil =>
    have : r.length ≤ p := List.drop_eq_nil_iff.mp hd.symm
    simp only [scan, true_iff]
    intro q hq h2
    omega
  | cons c d ih =>
    have hd' : d = r.drop (p+1) := by
      rw [← List.drop_drop, ← hd]; rfl
    have hl : (c::d).length = r.length - p := by rw [hd, List.length_drop]
    have key : cmp p r (c::d) = true ↔ 2*p ≤ r.length ∧ ∀ t < p, r[t]? = r[p+t]? := by
      rw [cmp_iff, hl, hd]
      simp only [List.getElem?_drop]
      constructor
      · rintro ⟨h1,h2,h3⟩; exact ⟨by omega, h3⟩
      · rintro ⟨h1,h3⟩; exact ⟨by omega, by omega, h3⟩
    simp only [scan, Bool.and_eq_true, Bool.not_eq_true', ih (p+1) hd' (by omega)]
    rw [← Bool.not_eq_true, key]
    constructor
    · rintro ⟨h1,h2⟩ q hq hl2 e
      rcases Nat.eq_or_lt_of_le hq with rfl | h
      · exact h1 ⟨hl2, e⟩
      · exact h2 q h hl2 e
    · intro h
      exact ⟨fun ⟨h1,h2⟩ => h p le_rfl h1 h2, fun q hq => h q (by omega)⟩

private lemma sf_cons (b : Fin 3) (L : List (Fin 3)) :
    SF (b::L) ↔ SF L ∧ scan (b::L) 1 L = true := by
  rw [scan_iff (b::L) L 1 rfl (by omega)]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a p hp he e
      apply h (a+1) p hp (by simp only [List.length_cons]; omega)
      intro t ht
      rw [show a+1+t = (a+t)+1 by omega, show a+1+p+t = (a+p+t)+1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact e t ht
    · intro q hq hl e
      apply h 0 q hq (by omega)
      simpa only [Nat.zero_add] using e
  · rintro ⟨h1,h2⟩ a p hp he e
    cases a with
    | zero => exact h2 p hp (by omega) (by simpa only [Nat.zero_add] using e)
    | succ a =>
      apply h1 a p hp (by simp only [List.length_cons] at he; omega)
      intro t ht
      have := e t ht
      rwa [show a+1+t = (a+t)+1 by omega, show a+1+p+t = (a+p+t)+1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ] at this

private lemma sf_right (x y : List (Fin 3)) (h : SF (x ++ y)) : SF y := by
  induction x with
  | nil => exact h
  | cons a x ih => exact ih ((sf_cons _ _).1 h).1

private lemma ok_iff (L R : List (Fin 3)) (h : SF L) :
    ok L R = true ↔ SF (R.reverse ++ L) := by
  induction R generalizing L with
  | nil => simpa [ok] using h
  | cons b R ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [ok, Bool.and_eq_true]
    constructor
    · rintro ⟨h1,h2⟩
      exact (ih _ ((sf_cons _ _).2 ⟨h,h1⟩)).1 h2
    · intro h2
      have h3 := sf_right _ _ h2
      exact ⟨((sf_cons _ _).1 h3).2, (ih _ h3).2 h2⟩

private lemma sf_rev_imp (r : List (Fin 3)) (h : SF r) : SF r.reverse := by
  intro a p hp he e
  rw [List.length_reverse] at he
  apply h (r.length-2*p-a) p hp (by omega)
  intro t ht
  have := e (p-1-t) (by omega)
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)] at this
  rw [show r.length-2*p-a+t = r.length-1-(a+p+(p-1-t)) by omega,
    show r.length-2*p-a+p+t = r.length-1-(a+(p-1-t)) by omega]
  exact this.symm

private lemma sf_rev (r : List (Fin 3)) : SF r.reverse ↔ SF r :=
  ⟨fun h => by simpa using sf_rev_imp _ h, sf_rev_imp r⟩

private lemma test_eq (L R : List (Fin 3)) (a : Fin 3) (h : SF L) :
    squareFree (L.reverse ++ a :: R) = ok L (a::R) := by
  rw [Bool.eq_iff_iff, test_iff, ok_iff _ _ h, ← sf_rev]
  simp

private def F (w : List (Fin 3)) (k : ℕ) : Option (List (Fin 3)) :=
  ((List.finRange 3).map fun a => w.take (w.length-k) ++ (a :: w.drop (w.length-k))).find? squareFree

private lemma F_eq (L R : List (Fin 3)) (h : SF L) : F (L.reverse ++ R) R.length =
    if ok L (0::R) then some (L.reverse ++ 0 :: R) else
      if ok L (1::R) then some (L.reverse ++ 1 :: R) else
      if ok L (2::R) then some (L.reverse ++ 2 :: R) else none := by
  have e : (L.reverse ++ R).length - R.length = L.reverse.length := by simp
  have f : List.finRange 3 = [0,1,2] := by decide
  unfold F
  rw [e, List.take_left, List.drop_left, f]
  simp only [List.map_cons, List.map_nil, List.find?_cons, List.find?_nil, test_eq _ _ _ h]
  cases ok L (0::R) <;> cases ok L (1::R) <;> cases ok L (2::R) <;> rfl

private lemma go_eq (L R : List (Fin 3)) (h : SF L) :
    (List.range' R.length (L.length+1)).findSome? (F (L.reverse ++ R)) =
      (go L R).map List.reverse := by
  induction L generalizing R with
  | nil =>
    rw [List.range'_succ, List.findSome?_cons, F_eq _ _ h]
    simp only [go, List.length_nil, List.range'_zero, List.findSome?_nil]
    split_ifs <;> simp [List.reverseAux_eq]
  | cons b L ih =>
    have hL := ((sf_cons _ _).1 h).1
    have := ih (b::R) hL
    rw [List.range'_succ, List.findSome?_cons, F_eq _ _ h]
    have e : (b::L).reverse ++ R = L.reverse ++ b::R := by simp
    rw [e]
    simp only [List.length_cons] at this ⊢
    simp only [go]
    split_ifs
    · simp [List.reverseAux_eq]
    · simp [List.reverseAux_eq]
    · simp [List.reverseAux_eq]
    · exact this

private lemma step_eq (r : List (Fin 3)) (h : SF r) :
    step r.reverse = (go r []).map List.reverse := by
  have := go_eq r [] h
  rw [List.append_nil, List.length_nil, ← List.range_eq_range'] at this
  rw [← this, ← List.length_reverse (as := r)]
  rfl

private def Good (n : ℕ) (r : List (Fin 3)) : Prop := word n = some r.reverse ∧ SF r

private lemma step_sf {w v : List (Fin 3)} (h : step w = some v) : SF v := by
  obtain ⟨l₁,x,l₂,_,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  exact test_iff.1 (List.find?_some hx)

private lemma run_good (k : ℕ) : ∀ (n : ℕ) {r r' : List (Fin 3)}, Good n r →
    run k r = some r' → Good (n+k) r' := by
  induction k with
  | zero =>
    intro n r r' h e
    simp only [run, Option.some.injEq] at e
    subst e
    exact h
  | succ k ih =>
    intro n r r' h e
    cases g : go r [] with
    | none => simp [run, g] at e
    | some z =>
      simp only [run, g] at e
      have s : step r.reverse = some z.reverse := by rw [step_eq _ h.2, g]; rfl
      have gz : Good (n+1) z := by
        refine ⟨?_, (sf_rev _).1 (step_sf s)⟩
        rw [word, h.1]
        exact s
      have := ih (n+1) gz e
      rwa [show n+(k+1) = n+1+k by omega]

private def W0 : List (Fin 3) := []
private def W1 : List (Fin 3) := [0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W2 : List (Fin 3) := [0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W3 : List (Fin 3) := [0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W4 : List (Fin 3) := [2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W5 : List (Fin 3) := [0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W6 : List (Fin 3) := [2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W7 : List (Fin 3) := [0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W8 : List (Fin 3) := [2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W9 : List (Fin 3) := [0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W10 : List (Fin 3) := [0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W11 : List (Fin 3) := [0,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private def W12 : List (Fin 3) := [0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,2,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,1,0,2,0,1,0,2,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,2,1,0,2,0,1,0]
private theorem c0 : run 64 W0 = some W1 := by decide +kernel
private theorem c1 : run 64 W1 = some W2 := by decide +kernel
private theorem c2 : run 64 W2 = some W3 := by decide +kernel
private theorem c3 : run 64 W3 = some W4 := by decide +kernel
private theorem c4 : run 64 W4 = some W5 := by decide +kernel
private theorem c5 : run 64 W5 = some W6 := by decide +kernel
private theorem c6 : run 64 W6 = some W7 := by decide +kernel
private theorem c7 : run 64 W7 = some W8 := by decide +kernel
private theorem c8 : run 64 W8 = some W9 := by decide +kernel
private theorem c9 : run 64 W9 = some W10 := by decide +kernel
private theorem c10 : run 64 W10 = some W11 := by decide +kernel
private theorem c11 : run 64 W11 = some W12 := by decide +kernel
private theorem good0 : Good 0 W0 := ⟨rfl, by intro a p hp he; simp [W0] at he; omega⟩
private theorem good1 : Good 64 W1 := run_good 64 0 good0 c0
private theorem good2 : Good 128 W2 := run_good 64 64 good1 c1
private theorem good3 : Good 192 W3 := run_good 64 128 good2 c2
private theorem good4 : Good 256 W4 := run_good 64 192 good3 c3
private theorem good5 : Good 320 W5 := run_good 64 256 good4 c4
private theorem good6 : Good 384 W6 := run_good 64 320 good5 c5
private theorem good7 : Good 448 W7 := run_good 64 384 good6 c6
private theorem good8 : Good 512 W8 := run_good 64 448 good7 c7
private theorem good9 : Good 576 W9 := run_good 64 512 good8 c8
private theorem good10 : Good 640 W10 := run_good 64 576 good9 c9
private theorem good11 : Good 704 W11 := run_good 64 640 good10 c10
private theorem good12 : Good 768 W12 := run_good 64 704 good11 c11
private theorem mark : ∀ t < 44, W12.reverse[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]? := by
  decide +kernel
theorem final : OMA.R_nonchalant_words_three_letters_R2.H1 := ⟨_, good12.1, mark⟩

end OMA.P_nonchalant_words_three_letters_R2_H1

theorem OMA.solution : OMA.R_nonchalant_words_three_letters_R2.H1 :=
  OMA.P_nonchalant_words_three_letters_R2_H1.final
