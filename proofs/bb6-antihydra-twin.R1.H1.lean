import OMAReductions.R_bb6_antihydra_twin_R1
import Mathlib

-- Credit: @bigdegenenergy
-- H1 is proved by a finite invariant. A 6-state automaton reads the left half tape,
-- and a 92-state automaton reads the right half tape. Both read toward the head.
-- A flag records the last exit of the right sweep: true for E on 0, false for F on 1.
-- The table ok lists the allowed tuples (flag, state, left, cell, right).
-- The blank start is allowed, each machine step keeps the tuple allowed,
-- and no configuration of the H1 form is allowed.

namespace OMA.P_bb6_antihydra_twin_R1_H1

open OMA.S_bb6_antihydra_twin
open Symbol

def lt0 : List (Fin 6) := [0, 2, 4, 4, 0, 3]
def lt1 : List (Fin 6) := [1, 3, 1, 5, 5, 3]
def rt0 : List (Fin 92) := [
  0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26, 27, 29, 31, 33, 34, 29, 37, 39,
  41, 42, 44, 45, 46, 47, 40, 16, 50, 51, 34, 53, 28, 55, 56, 57, 58, 40, 40, 59, 61, 62, 53,
  34, 23, 64, 30, 8, 65, 66, 29, 67, 68, 41, 69, 70, 71, 72, 73, 74, 75, 77, 70, 78, 79, 30,
  74, 41, 0, 80, 59, 53, 82, 83, 30, 84, 34, 85, 86, 74, 88, 16, 10, 89, 90, 56, 8, 91, 85]
def rt1 : List (Fin 92) := [
  1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 5, 22, 13, 25, 7, 28, 30, 32, 9, 35, 36, 38, 40,
  9, 43, 3, 21, 9, 7, 48, 49, 49, 39, 52, 5, 54, 19, 21, 32, 54, 40, 54, 60, 43, 63, 63,
  7, 21, 58, 22, 30, 9, 15, 9, 58, 30, 36, 38, 39, 25, 43, 43, 13, 76, 40, 7, 39, 54, 48,
  21, 30, 25, 28, 43, 81, 63, 35, 40, 30, 39, 9, 76, 87, 63, 38, 38, 5, 25, 13, 36, 28, 36]
def tab : List ℕ := [
  4892900009016984774163019479, 164451841583067188752048328, 89737086878227850373768,
  2487172449621129218794502860, 4892900009016984774163019479, 3307596120490582548641900795,
  1395116937399382425248899715, 11808798524129786470401, 1395116937399382425248899715,
  2305851805323501568, 89737086878227850373768, 2487172449621129218794502860,
  1552955649593345858614120522, 535679483299376565096184058, 1855246144022039865770702703,
  3632891050750293993795645913, 1395116937399382425248899715, 535679483299376565096184058,
  9448191743447267278848, 535679483299376565096184058, 1855246144022039865770702703,
  535679483299376565096184058, 154754314862118168755707905, 3632891050750293993795645913,
  3632891050750293993795645913, 535679483299376565096184058, 1552955649593345858614120522,
  4951760157141521099596496895, 535679483299376565096184058, 535679483299376565096184058,
  535679483299376565096184058, 309494462624770136406495298, 3632891050750293993795645913,
  309494462624770136406495298, 309494462624770136372940864, 4951760157141521099596496895,
  4735815209173102286503001821, 4951760157141521099596496895, 2487172449621129218794502860,
  4951760157141521099596496895, 164451841583067188752048328, 4951760157141521099596496895,
  9671408862786430890418248, 4951760157141521099596496895, 2487172449621129218794502860,
  4951760157141521099596496895, 9671408862786430890418248, 4951760157141521099596496895,
  2487172449621129218794502860, 1855246144022039865770702703, 3792530413320908878691756685,
  1855246144022039865770702703, 4735815209173102286503001821, 1552955649593345858614120522,
  4735815209173102286503001821, 1552955649593345858614120522, 2487172449621129218794502860,
  1855246144022039865770702703, 75567105121459351104136, 1552955649593345858614120522,
  3307596120490582548641900795, 4892900009016984774163019479, 3632891050750293993795645913,
  89737086878227850373768, 3307596120490582548641900795, 4892900009016984774163019479,
  164451841583067188752048328, 1395116937399382425248899715, 164451841583067188752048328,
  1395116937399382425248899715, 3632891050750293993795645913, 89737086878227850373768,
  4892900009016984774163019479, 164451841583067188752048328, 75567105121459351104136,
  2487172449621129218794502860, 4892900009016984774163019479, 3307596120490582548641900795,
  157160366949003947011121794, 0, 157160366949003947011121794,
  0, 75567105121459351104136, 2487172449621129218794502860,
  1552955649593345858614120522, 535679483299376565096184058, 1855246144022039865770702703,
  3632891050750293993795645913, 1395116937399382425248899715, 535679483299376565096184058,
  0, 535679483299376565096184058, 1855246144022039865770702703,
  535679483299376565096184058, 0, 3632891050750293993795645913,
  3632891050750293993795645913, 535679483299376565096184058, 1552955649593345858614120522,
  0, 535679483299376565096184058, 535679483299376565096184058,
  535679483299376565096184058, 0, 3632891050750293993795645913,
  0, 0, 0,
  4735815209173102286503001821, 0, 2487172449621129218794502860,
  0, 164451841583067188752048328, 0,
  0, 0, 2487172449621129218794502860,
  0, 0, 0,
  2487172449621129218794502860, 1855246144022039865770702703, 3792530413320908878691756685,
  1855246144022039865770702703, 4735815209173102286503001821, 1552955649593345858614120522,
  4735815209173102286503001821, 1552955649593345858614120522, 2487172449621129218794502860,
  1855246144022039865770702703, 75567105121459351104136, 1552955649593345858614120522,
  3307596120490582548641900795, 4892900009016984774163019479, 3632891050750293993795645913,
  89737086878227850373768, 3307596120490582548641900795, 4892900009016984774163019479,
  164451841583067188752048328, 1395116937399382425248899715, 164451841583067188752048328,
  1395116937399382425248899715, 3632891050750293993795645913, 89737086878227850373768]

def dL (x : Symbol) (a : Fin 6) : Fin 6 :=
  match x with
  | .s0 => lt0.getD a.val 0
  | .s1 => lt1.getD a.val 0

def dR (x : Symbol) (b : Fin 92) : Fin 92 :=
  match x with
  | .s0 => rt0.getD b.val 0
  | .s1 => rt1.getD b.val 0

def sn : Symbol → ℕ
  | .s0 => 0
  | .s1 => 1

def qn : State → ℕ
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4
  | .F => 5

def ok (f : Bool) (q : State) (a : Fin 6) (h : Symbol) (b : Fin 92) : Bool :=
  (tab.getD (72 * f.toNat + 12 * qn q + 2 * a.val + sn h) 0).testBit b.val

def fl (f : Bool) (q : State) (h : Symbol) : Bool :=
  match q, h with
  | .E, .s0 => true
  | .F, .s1 => false
  | _, _ => f

def stepOk (f : Bool) (q : State) (h x : Symbol) (a : Fin 6) (b : Fin 92) : Bool :=
  match table q h with
  | none => true
  | some (w, true, q2) => !(ok f q a h (dR x b)) || ok (fl f q h) q2 (dL w a) x b
  | some (w, false, q2) => !(ok f q (dL x a) h b) || ok (fl f q h) q2 a x (dR w b)

theorem stepOk_all (f : Bool) (q : State) (h x : Symbol) :
    ∀ (a : Fin 6) (b : Fin 92), stepOk f q h x a b = true := by
  cases f <;> cases q <;> cases h <;> cases x <;> decide +kernel

def lSt (L : List Symbol) : Fin 6 := L.foldr dL 0
def rSt (R : List Symbol) : Fin 92 := R.foldr dR 0

theorem lSt_split (L : List Symbol) : lSt L = dL (L.headD s0) (lSt L.tail) := by
  cases L with
  | nil => decide +kernel
  | cons x L => rfl

theorem rSt_split (R : List Symbol) : rSt R = dR (R.headD s0) (rSt R.tail) := by
  cases R with
  | nil => decide +kernel
  | cons x R => rfl

theorem step_inv (f : Bool) (c d : Cfg) (hs : step c = some d)
    (hc : ok f c.q (lSt c.l) c.h (rSt c.r) = true) :
    ok (fl f c.q c.h) d.q (lSt d.l) d.h (rSt d.r) = true := by
  obtain ⟨q, l, h, r⟩ := c
  simp only at hc ⊢
  unfold step at hs
  simp only at hs
  rcases ht : table q h with _ | ⟨w, dir, q2⟩
  · rw [ht] at hs
    simp at hs
  · rw [ht] at hs
    cases dir with
    | true =>
      have key := stepOk_all f q h (r.headD s0) (lSt l) (rSt r.tail)
      simp only [stepOk, ht] at key
      rw [← rSt_split, hc] at key
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.not_true, Bool.false_or] at key
      exact key
    | false =>
      have key := stepOk_all f q h (l.headD s0) (lSt l.tail) (rSt r)
      simp only [stepOk, ht] at key
      rw [← lSt_split, hc] at key
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.not_true, Bool.false_or] at key
      exact key

theorem run_inv (n : ℕ) : ∀ c : Cfg, run n = some c →
    ∃ f : Bool, ok f c.q (lSt c.l) c.h (rSt c.r) = true := by
  induction n with
  | zero =>
    intro c hc
    simp only [run, Option.some.injEq] at hc
    subst hc
    exact ⟨false, by decide +kernel⟩
  | succ n ih =>
    intro c hc
    rw [run] at hc
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨f, hf⟩ := ih b hb
    exact ⟨_, step_inv f b c hs hf⟩

theorem left_form (w : List Bool) (Z : List Symbol) :
    lSt (w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W)
      (s1 :: s1 :: Z)) = 3 ∨
    lSt (w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W)
      (s1 :: s1 :: Z)) = 5 := by
  induction w with
  | nil =>
    have base : ∀ a : Fin 6, dL s1 (dL s1 a) = 3 ∨ dL s1 (dL s1 a) = 5 := by decide +kernel
    exact base (lSt Z)
  | cons d w ih =>
    rw [List.foldr_cons]
    generalize w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W)
      (s1 :: s1 :: Z) = W at ih ⊢
    have h1 : ∀ a : Fin 6, a = 3 ∨ a = 5 →
        dL s1 (dL s0 a) = 3 ∨ dL s1 (dL s0 a) = 5 := by decide +kernel
    have h2 : ∀ a : Fin 6, a = 3 ∨ a = 5 →
        dL s0 (dL s1 (dL s0 a)) = 3 ∨ dL s0 (dL s1 (dL s0 a)) = 5 := by decide +kernel
    cases d with
    | true => exact h1 _ ih
    | false => exact h2 _ ih

def inS (b : Fin 92) : Bool := Nat.testBit 2417860881461562860241442 b.val

theorem right_form (Z : List Symbol) (k : ℕ) :
    inS (rSt ((List.replicate (k + 1) [s1, s0]).flatten ++ s0 :: s0 :: Z)) = true := by
  induction k with
  | zero =>
    have base : ∀ b : Fin 92, inS (dR s1 (dR s0 (dR s0 (dR s0 b)))) = true := by decide +kernel
    exact base (rSt Z)
  | succ k ih =>
    have next : ∀ b : Fin 92, inS b = true → inS (dR s1 (dR s0 b)) = true := by decide +kernel
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
    exact next _ ih

theorem rSt_pad (R : List Symbol) (b : ℕ) : rSt (R ++ List.replicate b s0) = rSt R := by
  have z : rSt (List.replicate b s0) = 0 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [List.replicate_succ]
      change dR s0 (rSt (List.replicate b s0)) = 0
      rw [ih]
      decide +kernel
  unfold rSt at z ⊢
  rw [List.foldr_append, z]

theorem bad (f : Bool) : ∀ (a : Fin 6) (b : Fin 92), (a = 3 ∨ a = 5) → inS b = true →
    ok f .B (dL s1 (dL s0 a)) s1 b = false := by
  cases f <;> decide +kernel

theorem h1_holds : OMA.R_bb6_antihydra_twin_R1.H1 := by
  intro t L R hit form k b Z pos eq
  obtain ⟨Y, hL, w, V, hY⟩ := form
  obtain ⟨f, hf⟩ := run_inv t _ hit
  simp only at hf
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hr : inS (rSt R) = true := by
    rw [← rSt_pad R b, eq]
    exact right_form Z j
  have hl := left_form w V
  rw [← hY] at hl
  have no := bad f (lSt Y) (rSt R) hl hr
  rw [hL] at hf
  change ok f .B (dL s1 (dL s0 (lSt Y))) s1 (rSt R) = true at hf
  rw [no] at hf
  exact Bool.noConfusion hf

end OMA.P_bb6_antihydra_twin_R1_H1

theorem OMA.solution : OMA.R_bb6_antihydra_twin_R1.H1 :=
  OMA.P_bb6_antihydra_twin_R1_H1.h1_holds
