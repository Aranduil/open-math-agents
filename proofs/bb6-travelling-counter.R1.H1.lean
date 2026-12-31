import OMAReductions.R_bb6_travelling_counter_R1

/-!
# Macro-step simulation for bb6-travelling-counter.R1.H1

Proves that every defined transition of the integer-stack acceleration map `f`
in `OMA.R_bb6_travelling_counter_R1.H1` is realized by a positive number of
Turing machine steps of `OMA.S_bb6_travelling_counter.step` modulo trailing-zero
tape equivalence.

A tape is compared through its view `tp : ℕ → Symbol`. `tapeV_bind` shows that
one machine step respects equality of views, so it is enough to run the machine
from one canonical representative, where every fixed block is computed by `rfl`.
-/

section

open OMA.S_bb6_travelling_counter

private def tp (xs : List Symbol) (i : ℕ) : Symbol := xs[i]?.getD .s0

private def tapeV (c : Cfg) := (c.q, c.h, tp c.l, tp c.r)

private def encL (xs : List ℕ) : List Symbol :=
  xs.flatMap fun x => List.replicate x .s1 ++ [.s0]

private def mkR (q : State) (l r : List Symbol) : Cfg :=
  ⟨q, l, r.headD .s0, r.tail⟩

private def mkL (q : State) (l r : List Symbol) : Cfg :=
  ⟨q, l.tail, l.headD .s0, r⟩

private lemma tp_head (xs : List Symbol) : xs.headD .s0 = tp xs 0 := by
  cases xs <;> rfl

private lemma tp_tail (xs : List Symbol) : tp xs.tail = fun i => tp xs (i + 1) := by
  funext i; simp [tp]

private lemma tp_cons (x : Symbol) (xs : List Symbol) :
    tp (x :: xs) = fun i => Nat.casesOn i x (tp xs) := by
  funext i; cases i <;> rfl

private lemma tp_zeros (xs : List Symbol) (n : ℕ) : tp (xs ++ List.replicate n .s0) = tp xs := by
  induction xs with
  | nil => funext i; simp [tp, List.getElem?_replicate]; split <;> rfl
  | cons x t ih => rw [List.cons_append, tp_cons, tp_cons, ih]

private lemma tp_unpack (r : List ℕ) :
    tp (List.replicate (r[0]?.getD 0) .s1 ++
      .s0 :: encL (r[1]?.getD 0 :: r[2]?.getD 0 :: r.drop 3)) = tp (encL r) := by
  refine (congrArg tp (?_ : _ = encL r ++ List.replicate (3 - r.length) .s0)).trans (tp_zeros _ _)
  rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [encL, List.replicate_succ]

private lemma tapeV_mkR_congr {q : State} {l₁ l₂ r₁ r₂ : List Symbol}
    (hl : tp l₁ = tp l₂) (hr : tp r₁ = tp r₂) : tapeV (mkR q l₁ r₁) = tapeV (mkR q l₂ r₂) := by
  simp only [tapeV, mkR, tp_head, tp_tail, hl, hr]

private lemma tapeV_bind (x y : Option Cfg) (hv : x.map tapeV = y.map tapeV) :
    (x.bind step).map tapeV = (y.bind step).map tapeV := by
  rcases x with _ | ⟨q, l, h, r⟩ <;> rcases y with _ | ⟨q', l', h', r'⟩ <;> simp [tapeV] at hv
  · rfl
  obtain ⟨rfl, rfl, hl, hr⟩ := hv
  simp only [Option.bind_some, step]
  rcases table q h with _ | ⟨b, _ | _, s⟩ <;>
    simp only [Option.map_some, tapeV, tp_head, tp_tail, tp_cons, hl, hr]

private lemma transfer {c c₀ M : Cfg} {j : ℕ} {X} (hv : tapeV c = tapeV c₀)
    (sw : (fun x : Option Cfg => x.bind step)^[j] (some c₀) = some M)
    (h : ∃ n d, (fun x : Option Cfg => x.bind step)^[n + 1] (some M) = some d ∧ tapeV d = X) :
    ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ tapeV d = X := by
  obtain ⟨n, d, h1, rfl⟩ := h
  have iter : ∀ i, ((fun x : Option Cfg => x.bind step)^[i] (some c)).map tapeV =
      ((fun x : Option Cfg => x.bind step)^[i] (some c₀)).map tapeV := fun i => by
    induction i with
    | zero => exact congrArg some hv
    | succ i ih => simpa only [Function.iterate_succ_apply'] using tapeV_bind _ _ ih
  obtain ⟨e, he, hev⟩ := Option.map_eq_some_iff.1 ((iter (n + 1 + j)).trans
    (show _ = some (tapeV d) by rw [Function.iterate_add_apply, sw, h1]; rfl))
  exact ⟨_, by omega, e, he, hev⟩

private lemma sweepC (m p : ℕ) (t : List ℕ) (r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[3 * m]
        (some (mkR .C (encL (p :: t)) (List.replicate (3 * m) .s1 ++ r))) =
      some (mkR .C (encL (if m = 0 then p :: t
        else 1 :: (List.replicate (m - 1) 2 ++ (p + 1) :: t))) r) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.replicate_add, List.append_assoc, Nat.add_comm (3 * m),
      Function.iterate_add_apply, ih]
    cases m <;> rfl

private lemma sweepA (n : ℕ) (t : List ℕ) (r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[n + 2] (some (mkL .A (encL (n :: t)) (.s0 :: r))) =
      some (mkR .C (.s1 :: .s1 :: encL t) (List.replicate n .s0 ++ r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.append_assoc]; exact ih (.s0 :: r)

private lemma finishA {j n w : ℕ} {t s : List ℕ} {c : Cfg}
    (h : (fun x : Option Cfg => x.bind step)^[j] (some c) =
      some (mkL .A (encL (n :: t)) (.s0 :: encL (w :: s)))) :
    ∃ d, (fun x : Option Cfg => x.bind step)^[n + 2 + j] (some c) = some d ∧ tapeV d =
      tapeV (mkR .C (encL ((t.headD 0 + 2) :: t.tail)) (encL (List.replicate n 0 ++ w :: s))) :=
  ⟨_, by rw [Function.iterate_add_apply, h, sweepA], tapeV_mkR_congr
    (by cases t; exacts [(tp_zeros [.s1, .s1] 1).symm, rfl]) (by simp [encL, List.flatMap_replicate])⟩

theorem OMA.solution : OMA.R_bb6_travelling_counter_R1.H1 := by
  intro ⟨a, ls, r⟩ q c hf hvc
  dsimp only at hf
  replace hvc := hvc.trans (tapeV_mkR_congr rfl (tp_unpack r).symm)
  generalize r[0]?.getD 0 = g, r[1]?.getD 0 = h, r[2]?.getD 0 = v, r.drop 3 = s at hf hvc
  have hk := Nat.mod_lt g three_pos
  rw [← Nat.div_add_mod g 3, List.replicate_add, List.append_assoc] at hvc
  generalize g / 3 = m, g % 3 = k at hf hvc hk
  refine transfer hvc (sweepC m _ _ _) ?_
  rcases m with _ | m <;> rcases h with _ | h <;> rcases k with _ | _ | _ | k <;> try omega
  all_goals rcases v with _ | v <;> cases hf
  all_goals first
    | exact ⟨5, _, rfl, rfl⟩
    | exact ⟨4, _, rfl, rfl⟩
    | exact ⟨3, _, rfl, rfl⟩
    | exact ⟨_, finishA (j := 7) rfl⟩
    | cases m <;> exact ⟨_, finishA (j := 8) rfl⟩

end
