import OMAReductions.R_bb25_sideway_spikes_R2

-- Credit: @GusEllerm
/-!
Proof of `bb25-sideway-spikes.R2.H1`.
We define a bounded local simulator `simLoop` that tracks only the finite prefix `p`
left of the parametric cell `h :: l` and returns the step count and output bit-list
as soon as the machine steps left off an empty prefix into state `B` with all right-tape
cells in `{s2, s3}`. Soundness for arbitrary `(h, l)` is proved by simple induction on
the remaining fuel, and all 63 binary lists `w` of length at most 5 are certified by
`decide +kernel`.
-/

namespace OMA.P_bb25_sideway_spikes_R2_H1

open OMA.S_bb25_sideway_spikes
open OMA.S_bb25_sideway_spikes.State
open OMA.S_bb25_sideway_spikes.Symbol

private def symToBool : Symbol → Option Bool
  | s2 => some false
  | s3 => some true
  | _ => none

private def symsToBools : List Symbol → Option (List Bool)
  | [] => some []
  | x :: xs =>
    match symToBool x, symsToBools xs with
    | some b, some bs => some (b :: bs)
    | _, _ => none

private lemma symsToBools_sound : ∀ (r : List Symbol) (v : List Bool),
    symsToBools r = some v → r = v.map fun b => if b then s3 else s2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [symsToBools] at h
  | x :: xs, v, h => by
    unfold symsToBools at h
    cases x <;> simp [symToBool] at h
    · cases hxs : symsToBools xs with
      | none => simp [hxs] at h
      | some bs =>
        simp [hxs] at h
        subst h
        simp [symsToBools_sound xs bs hxs]
    · cases hxs : symsToBools xs with
      | none => simp [hxs] at h
      | some bs =>
        simp [hxs] at h
        subst h
        simp [symsToBools_sound xs bs hxs]

private def simLoop : ℕ → State → List Symbol → Symbol → List Symbol → Option (ℕ × List Bool)
  | 0, _, _, _, _ => none
  | fuel + 1, q, p, x, r =>
    match table q x with
    | none => none
    | some (b, true, q') => simLoop fuel q' (b :: p) (r.headD s0) r.tail |>.map fun (t, v) => (t + 1, v)
    | some (b, false, q') =>
      match p with
      | [] =>
        match q' with
        | B => (symsToBools (b :: r)).map fun v => (1, v)
        | A => none
      | y :: ys => simLoop fuel q' ys y (b :: r) |>.map fun (t, v) => (t + 1, v)

private lemma iterate_succ_apply {α : Type} (f : α → α) (n : ℕ) (a : α) :
    Nat.iterate f (n + 1) a = Nat.iterate f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

private lemma simLoop_sound : ∀ (fuel : ℕ) (q : State) (p : List Symbol) (x : Symbol)
    (r : List Symbol) (t : ℕ) (v : List Bool),
    simLoop fuel q p x r = some (t, v) →
    0 < t ∧ t ≤ fuel ∧ ∀ (h : Symbol) (l : List Symbol),
      Nat.iterate (fun o => o.bind step) t (some ⟨q, p ++ h :: l, x, r⟩) =
        some ⟨B, l, h, v.map fun b => if b then s3 else s2⟩
  | 0, _, _, _, _, _, _, h => by simp [simLoop] at h
  | fuel + 1, q, p, x, r, t, v, hsim => by
    unfold simLoop at hsim
    cases htab : table q x with
    | none => simp [htab] at hsim
    | some entry =>
      rcases entry with ⟨b, dir, q'⟩
      simp only [htab] at hsim
      cases dir with
      | true =>
        cases hrec : simLoop fuel q' (b :: p) (r.headD s0) r.tail with
        | none =>
          dsimp only at hsim
          rw [hrec] at hsim
          cases hsim
        | some res =>
          rcases res with ⟨t', v'⟩
          simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsim
          rcases hsim with ⟨rfl, rfl⟩
          obtain ⟨htpos, htle, hrun⟩ := simLoop_sound fuel q' (b :: p) (r.headD s0) r.tail t' v' hrec
          refine ⟨Nat.succ_pos t', Nat.succ_le_succ htle, fun h l => ?_⟩
          rw [iterate_succ_apply]
          have hstep : (some ⟨q, p ++ h :: l, x, r⟩ : Option Cfg).bind step =
              some ⟨q', (b :: p) ++ h :: l, r.headD s0, r.tail⟩ := by
            simp [step, htab]
          rw [hstep]
          exact hrun h l
      | false =>
        cases p with
        | nil =>
          cases q' with
          | A => simp at hsim
          | B =>
            cases hv : symsToBools (b :: r) with
            | none => simp [hv] at hsim
            | some v' =>
              simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsim
              rcases hsim with ⟨rfl, rfl⟩
              refine ⟨Nat.zero_lt_one, Nat.succ_le_succ (Nat.zero_le fuel), fun h l => ?_⟩
              have hbr := symsToBools_sound (b :: r) v' hv
              simp [Nat.iterate, step, htab, hbr]
        | cons y ys =>
          cases hrec : simLoop fuel q' ys y (b :: r) with
          | none => simp [hrec] at hsim
          | some res =>
            rcases res with ⟨t', v'⟩
            simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsim
            rcases hsim with ⟨rfl, rfl⟩
            obtain ⟨htpos, htle, hrun⟩ := simLoop_sound fuel q' ys y (b :: r) t' v' hrec
            refine ⟨Nat.succ_pos t', Nat.succ_le_succ htle, fun h l => ?_⟩
            rw [iterate_succ_apply]
            have hstep : (some ⟨q, (y :: ys) ++ h :: l, x, r⟩ : Option Cfg).bind step =
                some ⟨q', ys ++ h :: l, y, b :: r⟩ := by
              simp [step, htab]
            rw [hstep]
            exact hrun h l

private def checkWord (w : List Bool) : Bool :=
  let top := w.flatMap fun b => [s0, if b then s4 else s0]
  (simLoop 443 A (top ++ [s0, s2]) s0 []).isSome

private def allWordsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allWordsUpTo n
    [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

private lemma mem_allWordsUpTo : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → w ∈ allWordsUpTo n
  | 0, [], _ => by simp [allWordsUpTo]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [allWordsUpTo]
  | n + 1, b :: ws, h => by
    have hws : ws.length ≤ n := by simp at h; omega
    have hmem := mem_allWordsUpTo n ws hws
    cases b with
    | false =>
      simp only [allWordsUpTo, List.mem_cons, List.mem_append, List.mem_map]
      right; left; exact ⟨ws, hmem, rfl⟩
    | true =>
      simp only [allWordsUpTo, List.mem_cons, List.mem_append, List.mem_map]
      right; right; exact ⟨ws, hmem, rfl⟩

private lemma all_words_pass : ∀ w ∈ allWordsUpTo 5, checkWord w = true := by
  decide +kernel

private theorem h1_proof :
    ∀ w : List Bool, w.length ≤ 5 → ∀ (h : Symbol) (l : List Symbol),
      let top := w.flatMap fun b => [s0, if b then s4 else s0]
      ∃ t : ℕ, 0 < t ∧ t ≤ 443 ∧ ∃ v : List Bool,
        Nat.iterate (fun o => o.bind step) t
          (some ⟨A, top ++ s0 :: s2 :: h :: l, s0, []⟩) =
        some ⟨B, l, h, v.map fun b => if b then s3 else s2⟩ := by
  intro w hw h l top
  have hok : checkWord w = true := all_words_pass w (mem_allWordsUpTo 5 w hw)
  unfold checkWord at hok
  cases hsim : simLoop 443 A (top ++ [s0, s2]) s0 [] with
  | none => simp [top, hsim] at hok
  | some res =>
    rcases res with ⟨t, v⟩
    obtain ⟨htpos, htle, hrun⟩ := simLoop_sound 443 A (top ++ [s0, s2]) s0 [] t v hsim
    refine ⟨t, htpos, htle, v, ?_⟩
    have happ : (top ++ [s0, s2]) ++ h :: l = top ++ s0 :: s2 :: h :: l := by simp [List.append_assoc]
    simpa [happ] using hrun h l

end OMA.P_bb25_sideway_spikes_R2_H1

theorem OMA.solution : OMA.R_bb25_sideway_spikes_R2.H1 :=
  OMA.P_bb25_sideway_spikes_R2_H1.h1_proof
