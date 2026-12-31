import OMAReductions.R_wp_first_move_advantage_in_chess_R2

-- Reduction wp-first-move-advantage-in-chess.R2.H2.R2 of step wp-first-move-advantage-in-chess.R2.H2
-- Credit: @ipt01titus

/-!
One clock threshold at White turns only, no remaining-depth index.

Each arm has its own table. Label 100 excludes a White position. A
smaller label asks for a full-turn test at just that clock. After a
White move the test excludes Black checkmate even on the hundredth
half-move. At a smaller clock, when Black can move, one reply must
reach the next label. Landing on 100 suffices even for an excluded
successor, because Black can claim on that intended move.

The four opening classes separate pawn moves to the usable third rank,
pawn moves to the three usable fourth-rank squares, the other pawn
moves and the remaining legal moves. Their sizes are 7, 3, 6 and 4.
No arm depends on eventual arrival at a particular pawn structure.

The threshold idea is related to the parent R3 and the horizon-indexed
thresholds of @winsid96 in R2.H2.R1. Here the local Black obligations
are eliminated inside each White test. The proof only needs sufficiency.
-/
namespace OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2

open OMA.S_wp_first_move_advantage_in_chess

def H1 : Prop :=
  ∃ T : Position → Fin 101,
    let test := fun (p : Position) (k : ℕ) (w : Move) =>
      let g := Game.next ⟨p, k, []⟩ w
      ¬ Checkmate g.pos ∧
        (g.clock < 100 → (∃ b, Legal g.pos b) →
          ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
    (∀ w, Legal initial.pos w →
      (initialBoard w.src = some ⟨.white, .pawn⟩ ∧ w.dst.2 = 2 ∧ w.dst.1 ≠ 5) → test initial.pos 0 w) ∧
    ∀ p : Position, p.turn = .white → (T p).val < 100 →
      ∀ w, Legal p w → test p (T p).val w

def H2 : Prop :=
  ∃ T : Position → Fin 101,
    let test := fun (p : Position) (k : ℕ) (w : Move) =>
      let g := Game.next ⟨p, k, []⟩ w
      ¬ Checkmate g.pos ∧
        (g.clock < 100 → (∃ b, Legal g.pos b) →
          ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
    (∀ w, Legal initial.pos w →
      (initialBoard w.src = some ⟨.white, .pawn⟩ ∧ w.dst.2 = 3 ∧ (w.dst.1 = 1 ∨ w.dst.1 = 3 ∨ w.dst.1 = 7)) → test initial.pos 0 w) ∧
    ∀ p : Position, p.turn = .white → (T p).val < 100 →
      ∀ w, Legal p w → test p (T p).val w

def H3 : Prop :=
  ∃ T : Position → Fin 101,
    let test := fun (p : Position) (k : ℕ) (w : Move) =>
      let g := Game.next ⟨p, k, []⟩ w
      ¬ Checkmate g.pos ∧
        (g.clock < 100 → (∃ b, Legal g.pos b) →
          ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
    (∀ w, Legal initial.pos w →
      (initialBoard w.src = some ⟨.white, .pawn⟩ ∧
       ¬ (w.dst.2 = 2 ∧ w.dst.1 ≠ 5) ∧ ¬ (w.dst.2 = 3 ∧ (w.dst.1 = 1 ∨ w.dst.1 = 3 ∨ w.dst.1 = 7))) → test initial.pos 0 w) ∧
    ∀ p : Position, p.turn = .white → (T p).val < 100 →
      ∀ w, Legal p w → test p (T p).val w

def H4 : Prop :=
  ∃ T : Position → Fin 101,
    let test := fun (p : Position) (k : ℕ) (w : Move) =>
      let g := Game.next ⟨p, k, []⟩ w
      ¬ Checkmate g.pos ∧
        (g.clock < 100 → (∃ b, Legal g.pos b) →
          ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
    (∀ w, Legal initial.pos w →
      (¬ (initialBoard w.src = some ⟨.white, .pawn⟩)) → test initial.pos 0 w) ∧
    ∀ p : Position, p.turn = .white → (T p).val < 100 →
      ∀ w, Legal p w → test p (T p).val w

theorem clock_mono (p : Position) (k j : ℕ) (le : k ≤ j) (u v : List Position)
    (m : Move) :
    (Game.next ⟨p,k,u⟩ m).clock ≤ (Game.next ⟨p,j,v⟩ m).clock := by
  simp only [Game.next]
  split <;> omega

theorem lift_arm (A : Move → Prop) (T : Position → Fin 101)
    (cert :
    let test := fun (p : Position) (k : ℕ) (w : Move) =>
      let g := Game.next ⟨p, k, []⟩ w
      ¬ Checkmate g.pos ∧
        (g.clock < 100 → (∃ b, Legal g.pos b) →
          ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
    (∀ w, Legal initial.pos w →
      (A w) → test initial.pos 0 w) ∧
    ∀ p : Position, p.turn = .white → (T p).val < 100 →
      ∀ w, Legal p w → test p (T p).val w) :
    ∃ S : Game → Prop,
      (∀ w, Legal initial.pos w → A w → S (initial.next w)) ∧
      ∀ g, S g →
        (Checkmate g.pos → g.pos.turn ≠ .black) ∧
        ((∀ o, ¬ Ended g o) →
          if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S (g.next m)
          else ∀ m, Legal g.pos m → S (g.next m)) := by
  let safe := fun (g : Game) => ¬ Checkmate g.pos ∧
    (g.clock < 100 → (∃ b, Legal g.pos b) →
      ∃ b, Legal g.pos b ∧ (T (g.next b).pos).val ≤ (g.next b).clock)
  let S := fun g : Game =>
    (g.pos.turn = .white ∧ (T g.pos).val < 100 ∧ (T g.pos).val ≤ g.clock) ∨
    (g.pos.turn = .black ∧ safe g)
  obtain ⟨start,step⟩ := cert
  refine ⟨S, fun w hw ha => .inr ⟨rfl,start w hw ha⟩, ?_⟩
  intro g hg
  rcases hg with ⟨turn,small,le⟩ | ⟨turn,ok⟩
  · have ne : g.pos.turn ≠ .black := by rw [turn]; decide
    refine ⟨fun _ => ne, fun _ => ?_⟩
    rw [if_neg ne]
    intro w hw
    have tb : (g.next w).pos.turn = .black := by
      change g.pos.turn.other = .black
      rw [turn]
      rfl
    obtain ⟨nomate,reply⟩ := step g.pos turn small w hw
    refine .inr ⟨tb,nomate,?_⟩
    intro low moves
    let x := Game.next ⟨g.pos,(T g.pos).val,[]⟩ w
    have le1 : x.clock ≤ (g.next w).clock := clock_mono _ _ _ le [] g.earlier w
    obtain ⟨b,hb,hc⟩ := reply (Nat.lt_of_le_of_lt le1 low) moves
    have le2 : (x.next b).clock ≤ ((g.next w).next b).clock :=
      clock_mono x.pos _ _ le1 x.earlier (g.next w).earlier b
    exact ⟨b,hb,Nat.le_trans hc le2⟩
  · refine ⟨fun mate => (ok.1 mate).elim, fun live => ?_⟩
    rw [if_pos turn]
    by_cases small : g.clock < 100
    · have moves : ∃ b, Legal g.pos b := by
        apply Classical.byContradiction
        intro none
        have nc : ¬ InCheck g.pos.board g.pos.turn := fun h => ok.1 ⟨h,none⟩
        exact live .draw (.inr ⟨ok.1,rfl,.inl ⟨nc,none⟩⟩)
      obtain ⟨b,hb,hc⟩ := ok.2 small moves
      by_cases endClock : 100 ≤ (g.next b).clock
      · exact .inl (.inr (.inr ⟨b,hb,.inr endClock⟩))
      · have tw : (g.next b).pos.turn = .white := by
          change g.pos.turn.other = .white
          rw [turn]
          rfl
        exact .inr ⟨b,hb,.inl ⟨tw,by omega,hc⟩⟩
    · exact .inl (.inr (.inl (by omega)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  obtain ⟨Sa,oa,sa⟩ := lift_arm (fun w => initialBoard w.src = some ⟨.white, .pawn⟩ ∧ w.dst.2 = 2 ∧ w.dst.1 ≠ 5) a ha
  obtain ⟨Sb,ob,sb⟩ := lift_arm (fun w => initialBoard w.src = some ⟨.white, .pawn⟩ ∧ w.dst.2 = 3 ∧ (w.dst.1 = 1 ∨ w.dst.1 = 3 ∨ w.dst.1 = 7)) b hb
  obtain ⟨Sc,oc,sc⟩ := lift_arm (fun w => initialBoard w.src = some ⟨.white, .pawn⟩ ∧
       ¬ (w.dst.2 = 2 ∧ w.dst.1 ≠ 5) ∧ ¬ (w.dst.2 = 3 ∧ (w.dst.1 = 1 ∨ w.dst.1 = 3 ∨ w.dst.1 = 7))) c hc
  obtain ⟨Sd,od,sd⟩ := lift_arm (fun w => ¬ (initialBoard w.src = some ⟨.white, .pawn⟩)) d hd
  refine ⟨fun _ g => g = initial ∨ Sa g ∨ Sb g ∨ Sc g ∨ Sd g, .inl rfl, ?_⟩
  intro n g h
  rcases h with rfl | ha | hb | hc | hd
  · have ne : initial.pos.turn ≠ .black := by decide
    refine ⟨fun _ => ne, fun _ => ?_⟩
    rw [if_neg ne]
    intro w hw
    by_cases p : initialBoard w.src = some ⟨.white, .pawn⟩
    · by_cases s : w.dst.2 = 2 ∧ w.dst.1 ≠ 5
      · exact .inr (.inl (oa w hw ⟨p,s⟩))
      by_cases t : w.dst.2 = 3 ∧ (w.dst.1 = 1 ∨ w.dst.1 = 3 ∨ w.dst.1 = 7)
      · exact .inr (.inr (.inl (ob w hw ⟨p,t⟩)))
      exact .inr (.inr (.inr (.inl (oc w hw ⟨p,s,t⟩))))
    · exact .inr (.inr (.inr (.inr (od w hw p))))
  · obtain ⟨mate,next⟩ := sa g ha
    refine ⟨mate, fun live => ?_⟩
    specialize next live
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht] at next ⊢
      rcases next with claim | ⟨m,hm,tail⟩
      · exact .inl claim
      exact .inr ⟨m,hm,.inr (.inl tail)⟩
    · rw [if_neg ht] at next ⊢
      exact fun m hm => .inr (.inl (next m hm))
  · obtain ⟨mate,next⟩ := sb g hb
    refine ⟨mate, fun live => ?_⟩
    specialize next live
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht] at next ⊢
      rcases next with claim | ⟨m,hm,tail⟩
      · exact .inl claim
      exact .inr ⟨m,hm,.inr (.inr (.inl tail))⟩
    · rw [if_neg ht] at next ⊢
      exact fun m hm => .inr (.inr (.inl (next m hm)))
  · obtain ⟨mate,next⟩ := sc g hc
    refine ⟨mate, fun live => ?_⟩
    specialize next live
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht] at next ⊢
      rcases next with claim | ⟨m,hm,tail⟩
      · exact .inl claim
      exact .inr ⟨m,hm,.inr (.inr (.inr (.inl tail)))⟩
    · rw [if_neg ht] at next ⊢
      exact fun m hm => .inr (.inr (.inr (.inl (next m hm))))
  · obtain ⟨mate,next⟩ := sd g hd
    refine ⟨mate, fun live => ?_⟩
    specialize next live
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht] at next ⊢
      rcases next with claim | ⟨m,hm,tail⟩
      · exact .inl claim
      exact .inr ⟨m,hm,.inr (.inr (.inr (.inr tail)))⟩
    · rw [if_neg ht] at next ⊢
      exact fun m hm => .inr (.inr (.inr (.inr (next m hm))))
end OMA.R_wp_first_move_advantage_in_chess_R2_H2_R2
