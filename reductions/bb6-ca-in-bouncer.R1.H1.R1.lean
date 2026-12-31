import OMAReductions.R_bb6_ca_in_bouncer_R1

-- Reduction bb6-ca-in-bouncer.R1.H1.R1 of step bb6-ca-in-bouncer.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_bb6_ca_in_bouncer_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399213
-- The normalized scan and seed are due to @MattGaiser and use
-- @SirMacke's two-mode stack description. H1 asks only for occupancy
-- of one cylinder in the word orbit. It forgets both cost counters.
def H1 : Prop :=
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    let f := fun w => (turn w).1
    let seed := [true,false,true,false,true,false,true,false,true,false,true,false,false]
    ∀ n : ℕ, 4 * (∑ i ∈ Finset.range n,
      if List.replicate 12 true <+: f^[i+1] seed then (1:ℕ) else 0) ≤ n + 4

-- A single positive-debit turn after a run of k initial ones.
-- In particular the successive guarantees for k = 0,3,6 are 3,6,12.
def H2 : Prop :=
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    ∀ (k : ℕ) (w : List Bool), List.replicate k true <+: w →
      0 < (turn w).2 →
      List.replicate (k+(k+1)/2+(if k%2=0 then 3 else 1)) true <+: (turn w).1

theorem main : H1 → H2 → OMA.R_bb6_ca_in_bouncer_R1.H1 := by
    intro occ growth
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    let advance := fun z : List Bool × ℕ × ℕ =>
      let y := turn z.1
      (y.1, z.2.1 + min y.2 1, z.2.2 + (y.2 - 1))
    let seed : List Bool × ℕ × ℕ := ([true,false,true,false,true,false,true,false,true,false,true,false,false],0,0)
    let u := fun n : ℕ => advance^[n] seed
    let w := fun n : ℕ => (u n).1
    let f := fun x => (turn x).1
    let level := fun x : List Bool =>
      if List.replicate 6 true <+: x then (2:ℕ)
      else if List.replicate 3 true <+: x then 1 else 0
    let hit := fun x : List Bool => if List.replicate 12 true <+: x then (1:ℕ) else 0
    have localBound (x : List Bool) :
        3 * min (turn x).2 1 + level x ≤ 2 + hit (f x) + level (f x) := by
      by_cases h : 0 < (turn x).2
      · have a : List.replicate 3 true <+: f x :=
          growth 0 x ⟨x,rfl⟩ h
        by_cases b : List.replicate 6 true <+: x
        · have c : List.replicate 12 true <+: f x := growth 6 x b h
          have d : List.replicate 6 true <+: f x :=
            List.IsPrefix.trans (show List.replicate 6 true <+: List.replicate 12 true by decide) c
          simp only [level,hit,if_pos b,if_pos c,if_pos d]
          omega
        · by_cases e : List.replicate 3 true <+: x
          · have d : List.replicate 6 true <+: f x := growth 3 x e h
            simp only [level,if_neg b,if_pos d,if_pos e]
            omega
          · simp only [level,if_neg b,if_neg e,if_pos a]
            split <;> omega
      · unfold level
        split_ifs <;> omega
    have eq (n : ℕ) : u (n+1) = advance (u n) := Function.iterate_succ_apply' ..
    have weq (n : ℕ) : w n = f^[n] seed.1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← ih]
        exact congrArg Prod.fst (eq n)
    have tally : ∀ n : ℕ, 3*(u n).2.1 ≤
        2*n + (∑ i ∈ Finset.range n, hit (w (i+1))) + level (w n) := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have h := localBound (w n)
        have ww : w (n+1) = f (w n) := congrArg Prod.fst (eq n)
        have step : (u (n+1)).2.1 = (u n).2.1 + min (turn (w n)).2 1 :=
          congrArg (fun z => z.2.1) (eq n)
        rw [Finset.sum_range_succ, step, ww]
        omega
    intro n
    have a := tally n
    have b : 4 * (∑ i ∈ Finset.range n, hit (w (i+1))) ≤ n+4 := by
      simp only [weq]
      exact occ n
    have c : level (w n) ≤ 2 := by unfold level; split_ifs <;> omega
    change 4*(u n).2.1 ≤ 3*n+4
    omega

end OMA.R_bb6_ca_in_bouncer_R1_H1_R1
