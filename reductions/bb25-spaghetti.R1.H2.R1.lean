import OMAReductions.R_bb25_spaghetti_R1

-- Reduction bb25-spaghetti.R1.H2.R1 of step bb25-spaghetti.R1.H2
-- Credit: @PythonProgrammer77 with OpenAI Codex.
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Parent reduction by @Pampasgras, PR #402641.

/-!
# Two possible ways to cover a pair on Spaghetti's left stack

Use nearest-cell-first lists. The only instruction that puts a 2
on top of a 1 is A1 with a 1 on the left. In the short case of H1,
the next few steps cover that pair, then expose it in state B on 1
and in A on 4. Both exposures are safe.

In the long case it is buried under 4441, with nothing below it.
Any amount of work above that level is harmless. On first returning
across it, only A on 4 could leave in B. This single exact left list
is the test in H2. All three other exits leave in A and the resulting
unwind rejoins the short case. A return is never assumed.

The two tests suffice for *both* exclusions in R1.
-/

namespace OMA.R_bb25_spaghetti_R1_H2_R1
open OMA.S_bb25_spaghetti State Symbol

-- Observe births, with only a bounded inspection to the right.
def H1 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol), run n = some ⟨A, s1 :: l, s1, r⟩ →
    (∃ v, r = s0 :: s2 :: s0 :: v) ∨
    (l = [] ∧ ∃ v, r = s0 :: s2 :: s2 :: s2 :: v)

-- Observe a single exact list, regardless of the right stack.
def H2 : Prop :=
  ∀ (n : ℕ) (r : List Symbol),
    run n ≠ some ⟨A, [s4,s4,s4,s1,s2,s1], s4, r⟩

-- Induction for a fixed occurrence of the pair at a fixed depth
-- from the far end. The list above the pair may grow without bound.
private lemma track (l : List Symbol) (P : Cfg → Prop)
    (birth : ∀ n r, run n = some ⟨A, s1 :: l, s1, r⟩ →
      P ⟨A, s2 :: s1 :: l, r.headD s0, r.tail⟩)
    (keep : ∀ n c d, run n = some c → P c → step c = some d →
      (∃ u, d.l = u ++ s2 :: s1 :: l) → P d) :
    ∀ n c, run n = some c → (∃ u, c.l = u ++ s2 :: s1 :: l) → P c := by
  intro n
  induction n with
  | zero =>
    intro c he
    simp [run] at he
    subst c
    rintro ⟨u,hu⟩
    cases u <;> cases hu
  | succ n ih =>
    intro d hd tail
    cases hn : run n with
    | none => simp [run, hn] at hd
    | some c =>
      have h : step c = some d := by simpa only [run, hn, Option.bind_some] using hd
      by_cases prev : ∃ u, c.l = u ++ s2 :: s1 :: l
      · exact keep n c d hn (ih c hn prev) h tail
      obtain ⟨q,v,a,r⟩ := c
      have push (b : Symbol) (e : b :: v = d.l) : b = s2 ∧ v = s1 :: l := by
        obtain ⟨u,hu⟩ := tail
        rw [hu] at e
        cases u with
        | nil => exact List.cons.inj e
        | cons x u => exact (prev ⟨u,(List.cons.inj e).2⟩).elim
      have pop (e : v.tail = d.l) : False := by
        obtain ⟨u,hu⟩ := tail
        rw [hu] at e
        cases v with
        | nil => cases u <;> cases e
        | cons a v => exact prev ⟨a::u, congrArg (List.cons a) e⟩
      cases q <;> cases a <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at h
      all_goals subst d
      all_goals try exact (pop rfl).elim
      all_goals try (have eq := (push _ rfl).1; contradiction)
      have hv := (push _ rfl).2
      subst v
      exact birth n r hn

set_option maxHeartbeats 1800000 in
theorem both (hs : H1) (hb : H2) :
    OMA.R_bb25_spaghetti_R1.H1 ∧ OMA.R_bb25_spaghetti_R1.H2 := by
  have exclude (l : List Symbol) :
      ∀ n q h r, run n = some ⟨q, s2 :: s1 :: l, h, r⟩ →
        (q = A → h ≠ s2) ∧ (q = B → h ≠ s4) := by
    let b := s2 :: s1 :: l
    let P := fun c : Cfg =>
      (∃ r, c = ⟨A, b, s0, s2::s0::r⟩) ∨
      (∃ r, c = ⟨B, s1::b, s2, s0::r⟩) ∨
      (∃ r, c = ⟨B, s4::s1::b, s0, r⟩) ∨
      (l = [] ∧ ∃ r, c = ⟨A, b, s0, s2::s2::s2::r⟩) ∨
      (l = [] ∧ ∃ r, c = ⟨B, s1::b, s2, s2::s2::r⟩) ∨
      (l = [] ∧ ∃ r, c = ⟨B, s4::s1::b, s2, s2::r⟩) ∨
      (l = [] ∧ ∃ r, c = ⟨B, s4::s4::s1::b, s2, r⟩) ∨
      (l = [] ∧ ∃ u, c.l = u ++ [s4,s4,s4,s1,s2,s1]) ∨
      (∃ r, c = ⟨A, s4::s4::s1::b, s4, r⟩) ∨
      (∃ r, c = ⟨B, s4::s1::b, s4, r⟩) ∨
      (∃ r, c = ⟨A, s1::b, s4, r⟩) ∨
      (∃ r, c = ⟨B, b, s1, s2::r⟩) ∨
      (∃ r, c = ⟨A, s4::b, s2, r⟩) ∨
      (∃ r, c = ⟨A, b, s4, r⟩)
    have birth : ∀ n r, run n = some ⟨A, s1 :: l, s1, r⟩ →
        P ⟨A, b, r.headD s0, r.tail⟩ := by
      intro n r hr
      rcases hs n l r hr with ⟨v,rfl⟩|⟨e,v,rfl⟩
      · exact .inl ⟨v,rfl⟩
      · exact .inr (.inr (.inr (.inl ⟨e,v,rfl⟩)))
    have deep (n : ℕ) (c d : Cfg) (hc : run n = some c) (hd : step c = some d)
        (le : l = []) (u : List Symbol) (eq : c.l = u ++ [s4,s4,s4,s1,s2,s1]) :
        P d := by
      have cover (w) (he : d.l = w ++ [s4,s4,s4,s1,s2,s1]) : P d :=
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨le,w,he⟩)))))))
      obtain ⟨q,v,h,r⟩ := c
      change v = _ at eq
      subst v
      cases u with
      | cons a u =>
        cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hd
        all_goals subst d
        all_goals first | exact cover u rfl | exact cover (_::a::u) rfl
      | nil =>
        have left (v) (e : d = ⟨A,[s4,s4,s1,s2,s1],s4,v⟩) : P d := by
          subst d
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            (.inl ⟨v,by simp [b, le]⟩))))))))
        cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hd
        all_goals subst d
        all_goals first | exact cover [_] rfl | exact left _ rfl | exact (hb n r hc).elim
    have keep : ∀ n c d, run n = some c → P c → step c = some d →
        (∃ u, d.l = u ++ s2 :: s1 :: l) → P d := by
      intro n c d hc pc hd tail
      rcases pc with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨le,r,rfl⟩|⟨le,r,rfl⟩|
        ⟨le,r,rfl⟩|⟨le,r,rfl⟩|⟨le,u,eq⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
      case inr.inr.inr.inr.inr.inr.inr.inl => exact deep n c d hc hd le u eq
      all_goals simp only [step, table, Option.some.injEq, List.headD_cons, List.tail_cons] at hd
      all_goals subst d
      all_goals simp [P,b]
      all_goals try (apply Or.inl; assumption)
      · exact ⟨le, [], by simp [le]⟩
      · obtain ⟨u,hu⟩ := tail
        have he := congrArg List.length hu
        simp [b] at he
        omega
    intro n q h r hr
    have pc := track l P birth keep n _ hr ⟨[],rfl⟩
    rcases pc with ⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨_,v,e⟩|⟨_,v,e⟩|
      ⟨_,v,e⟩|⟨_,v,e⟩|⟨le,u,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩
    all_goals try (obtain ⟨rfl,he,rfl,rfl⟩ := Cfg.mk.inj e; simp)
    all_goals first
      | (have t := congrArg List.length he; simp [b] at t)
      | (have t := congrArg List.length e; simp [le] at t)
  exact ⟨fun n l r hr => (exclude l n A s2 r hr).1 rfl rfl,
    fun n l r hr => (exclude l n B s4 r hr).2 rfl rfl⟩

theorem main : H1 → H2 → OMA.R_bb25_spaghetti_R1.H2 :=
  fun a b => (both a b).2

end OMA.R_bb25_spaghetti_R1_H2_R1
