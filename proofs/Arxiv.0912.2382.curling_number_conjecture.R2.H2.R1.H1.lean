import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Read the word backwards. Tokens below 10 are indeterminates, and a token
10 + r denotes the integer r. For a possible curling number r ≥ 2, use the
shortest block length p witnessing r. Unify the prefix with r copies of
its first p entries. Reject forced longer repetitions and forced shorter
witnesses for r. Otherwise prepend the new token and repeat.

The tree has depth at most 61, including the terminal word. No bound on
the values in the original list is needed.
-/

open Arxiv.«0912.2382»

namespace ShortCurl

def sub (x y a : ℕ) := if a = x then y else a

def unify : ℕ → List ℕ → List ℕ → List ℕ → Option (List ℕ)
  | _, [], _, w => some w
  | 0, _::_, _, _ => none
  | _+1, _::_, [], _ => none
  | fuel+1, x::xs, y::ys, w =>
    if x = y then unify fuel xs ys w
    else if x < 10 then
      unify fuel (xs.map (sub x y)) (ys.map (sub x y)) (w.map (sub x y))
    else if y < 10 then
      unify fuel (xs.map (sub y x)) (ys.map (sub y x)) (w.map (sub y x))
    else none

def copies (w : List ℕ) (r p : ℕ) :=
  (List.replicate r (w.take p)).flatten

def block (w : List ℕ) (r p : ℕ) := (w.drop p).take (r*p-p)

def forced (w : List ℕ) (r n : ℕ) :=
  (List.range' 1 n).any fun p => block w r p == copies w (r-1) p

def safe : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel+1, w =>
    (List.range' 1 (w.length / 2)).all fun p =>
      (List.range' 2 (w.length / p - 1)).all fun r =>
        match unify (r*p) (block w r p) (copies w (r-1) p) w with
        | none => true
        | some u => forced u (r+1) (u.length / (r+1)) ||
            forced u r (p-1) || safe fuel ((10+r) :: u)



def Valid (f : ℕ → ℤ) : Prop := ∀ i, 10 ≤ i → f i = ((i-10 : ℕ) : ℤ)

lemma map_sub (f : ℕ → ℤ) {x y : ℕ} (h : f x = f y) (w : List ℕ) :
    (w.map (sub x y)).map f = w.map f := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases hi : i = x <;> simp [sub, hi, h]

lemma unify_ok {f : ℕ → ℤ} (hf : Valid f) (m : ℕ) (a b w : List ℕ)
    (hm : a.length ≤ m) (h : a.map f = b.map f) :
    ∃ u, unify m a b w = some u ∧ u.map f = w.map f := by
  induction m generalizing a b w with
  | zero =>
    have : a = [] := by simpa using hm
    exact ⟨w, by simp [this, unify], rfl⟩
  | succ m ih =>
    cases a with
    | nil => exact ⟨w, rfl, rfl⟩
    | cons x xs =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hm
        rw [unify]
        split
        · exact ih xs ys w hm h.2
        next hxy =>
          split
          · simpa only [map_sub f h.1] using
              ih (xs.map (sub x y)) (ys.map (sub x y)) (w.map (sub x y))
                (by simpa) (by simpa only [map_sub f h.1] using h.2)
          next hx =>
            split
            · simpa only [map_sub f h.1.symm] using
                ih (xs.map (sub y x)) (ys.map (sub y x)) (w.map (sub y x))
                  (by simpa) (by simpa only [map_sub f h.1.symm] using h.2)
            next hy =>
              have e := h.1
              rw [hf x (by omega), hf y (by omega)] at e
              omega


def Witness (L : List ℤ) (r p : ℕ) : Prop :=
  0 < p ∧ ∃ Y X : List ℤ, Y.length = p ∧
    L.reverse = (List.replicate r Y).flatten ++ X

lemma attained {L : List ℤ} (hl : L ≠ []) : ∃ p, Witness L (k L) p := by
  obtain ⟨X,Y,hy,e⟩ := k_attained hl
  refine ⟨Y.length, List.length_pos_iff.mpr hy, Y.reverse, X.reverse, by simp, ?_⟩
  simpa only [List.reverse_append, List.reverse_flatten, List.map_replicate,
    List.reverse_replicate] using congrArg List.reverse e

lemma lower {L : List ℤ} {r p : ℕ} (h : Witness L r p) : r ≤ k L := by
  obtain ⟨hp,Y,X,hy,e⟩ := h
  refine le_csSup (bddAbove_exponents L) ⟨X.reverse,Y.reverse,?_,?_⟩
  · apply List.length_pos_iff.mp
    simpa [hy]
  · simpa only [List.reverse_reverse, List.reverse_append, List.reverse_flatten,
      List.map_replicate, List.reverse_replicate] using congrArg List.reverse e

lemma align {L : List ℤ} {r p : ℕ} {w : List ℕ} {f : ℕ → ℤ}
    (hw : w.map f = L.reverse) (h : Witness L r p) (hr : 0 < r) :
    r*p ≤ w.length ∧ (w.take (r*p)).map f = (copies w r p).map f := by
  obtain ⟨_,Y,X,hy,e⟩ := h
  have hlen : (List.replicate r Y).flatten.length = r*p := by simp [hy]
  have init : L.reverse.take p = Y := by
    rw [e, ← hy]
    cases r with
    | zero => omega
    | succ n => rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.take_left]
  constructor
  · have t := congrArg List.length (hw.trans e)
    simp only [List.length_map, List.length_append, hlen] at t
    omega
  · rw [List.map_take, copies, List.map_flatten, List.map_replicate, List.map_take,
        hw, init, e, ← hlen, List.take_left]

lemma rest {w : List ℕ} {r p : ℕ} (hr : 0 < r) (hp : p ≤ w.length) :
    (copies w r p).drop p = copies w (r-1) p := by
  cases r with
  | zero => omega
  | succ n =>
    have e : (w.take p).length = p := by simp [hp]
    simp only [copies, Nat.succ_sub_one, List.replicate_succ, List.flatten_cons]
    simpa only [e] using (List.drop_left (l₁ := w.take p) (l₂ := (List.replicate n (w.take p)).flatten))

lemma witness_of_forced {L : List ℤ} {r n : ℕ} {w : List ℕ} {f : ℕ → ℤ}
    (hw : w.map f = L.reverse) (hn : r*n ≤ w.length) (hr : 0 < r)
    (h : forced w r n = true) : ∃ q ≤ n, Witness L r q := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
  obtain ⟨i,hi,hpi⟩ := List.mem_range'.mp hp
  have hpn : p ≤ n := by omega
  have hwl : p ≤ w.length := by
    have := Nat.mul_le_mul_right n hr
    omega
  refine ⟨p,hpn,by omega,(w.take p).map f,(w.drop (r*p)).map f,by simp [hwl],?_⟩
  have hblock : (w.take (r*p)).drop p = copies w (r-1) p := by
    rw [List.drop_take]
    exact eq_of_beq e
  have eq : w.take (r*p) = copies w r p := by
    rw [← List.take_append_drop p (w.take (r*p)), hblock, List.take_take,
        min_eq_left (show p ≤ r*p by simpa using Nat.mul_le_mul_right p hr)]
    cases r with
    | zero => omega
    | succ r => simp [copies, List.replicate_succ]
  have t := congrArg (List.map f) (List.take_append_drop (r*p) w)
  rw [eq, copies, List.map_append, List.map_flatten, List.map_replicate, hw] at t
  exact t.symm


lemma sound (fuel : ℕ) (L : List ℤ) (hl : L ≠ [])
    (bad : ∀ m, k (S L m) ≠ 1) (f : ℕ → ℤ) (hf : Valid f)
    (m : ℕ) (w : List ℕ) (hw : w.map f = (S L m).reverse)
    (ok : safe fuel w = true) : False := by
  classical
  induction fuel generalizing m w with
  | zero => simp [safe] at ok
  | succ fuel ih =>
    have ne : S L m ≠ [] := by
      apply List.length_pos_iff.mp
      rw [S_length]
      have := List.length_pos_iff.mpr hl
      omega
    let r := k (S L m)
    have hr : 2 ≤ r := by
      have : 1 ≤ r := one_le_k ne
      have : r ≠ 1 := bad m
      omega
    let p := Nat.find (attained ne)
    have wit : Witness (S L m) r p := Nat.find_spec (attained ne)
    have hp : 0 < p := wit.1
    obtain ⟨fit,agree⟩ := align hw wit (by omega)
    have matchBlock : (block w r p).map f = (copies w (r-1) p).map f := by
      have b : p ≤ w.length := le_trans (by simpa using Nat.mul_le_mul_right p (show 1 ≤ r by omega)) fit
      rw [block, ← List.drop_take, List.map_drop, agree, ← List.map_drop, rest (by omega) b]
    obtain ⟨u,heq,hu⟩ := unify_ok hf (r*p) _ _ w
      (by simp only [block, List.length_take, List.length_drop]; omega) matchBlock
    have huw : u.length = w.length := by simpa using congrArg List.length hu
    have hpw : p ≤ w.length / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_comm]
      exact (Nat.mul_le_mul_right p hr).trans fit
    have hrw : r ≤ w.length / p := (Nat.le_div_iff_mul_le hp).mpr fit
    have pmem : p ∈ List.range' 1 (w.length / 2) :=
      List.mem_range'.mpr ⟨p-1,by omega,by omega⟩
    have rmem : r ∈ List.range' 2 (w.length / p - 1) :=
      List.mem_range'.mpr ⟨r-2,by omega,by omega⟩
    rw [safe] at ok
    have check := List.all_eq_true.mp (List.all_eq_true.mp ok p pmem) r rmem
    simp only [heq, Bool.or_eq_true] at check
    rcases check with (high | short) | step
    · obtain ⟨q,_,hq⟩ := witness_of_forced (hu.trans hw) (Nat.mul_div_le _ _)
        (by omega) high
      exact (Nat.not_succ_le_self r) (lower hq)
    · have b : r * (p-1) ≤ u.length := by
        rw [huw]
        exact (Nat.mul_le_mul_left r (Nat.sub_le p 1)).trans fit
      obtain ⟨q,hq,t⟩ := witness_of_forced (hu.trans hw) b (by omega) short
      have : p ≤ q := Nat.find_min' (attained ne) t
      omega
    · refine ih (m+1) ((10+r)::u) ?_ step
      rw [List.map_cons, hf _ (by omega), hu, hw, S, List.reverse_append]
      simp [r]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root1 : safe 61 (List.range 1) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root2 : safe 61 (List.range 2) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root3 : safe 61 (List.range 3) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root4 : safe 61 (List.range 4) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root5 : safe 61 (List.range 5) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root6 : safe 61 (List.range 6) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root7 : safe 61 (List.range 7) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root8 : safe 61 (List.range 8) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root9 : safe 61 (List.range 9) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma root10 : safe 61 (List.range 10) = true := by decide +kernel

end ShortCurl

open ShortCurl

theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2_H2_R1.H1 := by
  have check (n : ℕ) (hn : 0 < n) (h : n ≤ 10) : safe 61 (List.range n) = true := by
    interval_cases n
    · exact root1
    · exact root2
    · exact root3
    · exact root4
    · exact root5
    · exact root6
    · exact root7
    · exact root8
    · exact root9
    · exact root10
  intro L small ne bad
  let f (i : ℕ) : ℤ := if i < 10 then L.reverse[i]?.getD 0 else ((i-10 : ℕ) : ℤ)
  have hf : Valid f := fun i hi => by simp [f, Nat.not_lt.mpr hi]
  have h : (List.range L.length).map f = L.reverse := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hlt : i < 10 := by simp at hi; omega
    simp [f, hlt, List.getElem?_eq_getElem hi']
  exact (sound 61 L ne bad f hf 0 _ h (check _ (List.length_pos_iff.mpr ne) small)).elim
