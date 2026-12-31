import OMAReductions.R_bb25_sideway_spikes_R2_H2_R1
import Mathlib.Data.List.Basic

-- Credit: @bigdegenenergy
-- Four-cell proof by @mikkolaaks0.
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- The left boundary argument is inspired by the return method of
-- @Pampasgras for Peculiar Pattern. All checks below use the Sideway
-- Spikes table. The right tape at re-entry is arbitrary.
namespace SpikeLeft
open OMA.S_bb25_sideway_spikes State Symbol

-- The four oldest cells, written here in the nearest-first order.
private def words : List (List Symbol) :=
  [[s0,s0,s0,s1],
   [s1,s0,s0,s1],
   [s0,s1,s0,s1],
   [s1,s1,s0,s1],
   [s0,s0,s1,s1],
   [s1,s0,s1,s1],
   [s4,s0,s1,s1],
   [s0,s1,s1,s1],
   [s1,s1,s1,s1]]

private def code : Symbol → ℕ
  | s0 => 0
  | s1 => 1
  | s2 => 2
  | s3 => 3
  | s4 => 4

-- Until the cut is restored, the head remains strictly within four
-- cells of the left edge. A transition that halts also closes a branch.
private def visit : ℕ → Cfg → Bool
  | 0,c => words.any fun w => w.map code == c.l.map code
  | n+1,c => decide (c.l.length < 4) &&
    match step c with
    | none => true
    | some d => visit n d

private lemma member (c : Cfg) (h : visit 0 c = true) : c.l ∈ words := by
  have inj : Function.Injective code := by
    intro x y he
    cases x <;> cases y <;> simp [code] at he <;> rfl
  obtain ⟨w,hw,same⟩ := List.any_eq_true.mp h
  have eq : w = c.l := List.map_injective_iff.mpr inj (eq_of_beq same)
  exact eq ▸ hw

private lemma reenter (q : State) (w r : List Symbol) (h : w ∈ words) :
    ∃ n, visit n ⟨q,w.tail,w.headD s0,r⟩ = true := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨10,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨5,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · cases q
    · exact ⟨3,rfl⟩
    · exact ⟨1,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · cases q
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private def valid (c : Cfg) : Prop :=
  (∃ p w, c.l = p ++ w ∧ w ∈ words) ∨ ∃ n, visit (n+1) c = true

private lemma inside (c : Cfg) (n : ℕ) (h : visit n c = true) : valid c := by
  cases n with
  | zero => exact .inl ⟨[],c.l,rfl,member c h⟩
  | succ k => exact .inr ⟨k,h⟩

private lemma advance (c d : Cfg) (h : valid c) (e : step c = some d) : valid d := by
  rcases h with ⟨p,w,eq,hw⟩ | ⟨n,h⟩
  · obtain ⟨q,l,x,r⟩ := c
    change l = p ++ w at eq
    subst l
    unfold step at e
    dsimp only at e
    cases t : table q x with
    | none => rw [t] at e; contradiction
    | some y =>
      rcases y with ⟨b,di,a⟩
      rw [t] at e
      cases di with
      | true =>
        obtain rfl := Option.some.inj e
        exact .inl ⟨b::p,w,rfl,hw⟩
      | false =>
        obtain rfl := Option.some.inj e
        cases p with
        | cons z p => exact .inl ⟨p,w,rfl,hw⟩
        | nil =>
          obtain ⟨n,f⟩ := reenter a w (b::r) hw
          exact inside _ n f
  · have u := (Bool.and_eq_true_iff.mp h).2
    rw [e] at u
    exact inside d n u

private lemma all_times (t : ℕ) (c : Cfg) (e : run t = some c) : valid c := by
  induction t generalizing c with
  | zero =>
    cases e
    exact inside _ 18 rfl
  | succ t ih =>
    obtain ⟨d,f,g⟩ := Option.bind_eq_some_iff.mp e
    exact advance d c (ih d f) g

/-- In particular, no reachable left stack ends in 0401. -/
theorem left_edge (t : ℕ) (c : Cfg) (e : run t = some c)
    (xs : List Symbol) : c.l ≠ xs ++ [s0,s4,s0,s1] := by
  intro eq
  rcases all_times t c e with ⟨p,w,hw,h⟩ | ⟨n,h⟩
  · have forbidden : (c.l.reverse.take 4) = [s1,s0,s4,s0] := by
      rw [eq,List.reverse_append]
      rfl
    rw [hw,List.reverse_append] at forbidden
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases forbidden
  · have len : c.l.length < 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    simp only [eq,List.length_append,List.length_cons,List.length_nil] at len
    omega

private lemma lastPair (k : ℕ) :
    ∃ p, (List.replicate (k+1) [s0,s4]).flatten ++ [s0,s1] =
      p ++ [s0,s4,s0,s1] := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨s0::s4::p,congrArg (fun z => s0::s4::z) h⟩

end SpikeLeft

theorem OMA.solution : OMA.R_bb25_sideway_spikes_R2_H2_R1.H1 := by
  intro k hk t e
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨p,h⟩ := SpikeLeft.lastPair k
    exact SpikeLeft.left_edge t _ e p h
