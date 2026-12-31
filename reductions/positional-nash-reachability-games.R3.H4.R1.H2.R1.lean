import OMAReductions.R_positional_nash_reachability_games_R3_H4_R1
import Mathlib

/-!
# Five vertices on a play and a branch outside it

Credit: @iKzN with OpenAI Codex

For each choice v → w, remove that edge and take a positional equilibrium
of the restricted game. The cover at that profile gives a profitable
simple prefix, necessarily using the removed edge. It enters the moving
player's target from a different branch controlled by another player.

H1 asks for the small-vertex and short-play cases for all player counts.
For every play in the remaining problem, a branch and ALL its successors
are missing. Self-loops at branches are ruled out by the simple prefixes.
Thus m is at least six plus the minimum branching outdegree.

Source: https://github.com/lefttosolve2/open-math-agents/pull/403220
The parent supplies the irredundant covers. This argument uses only
coverage and the off-orbit entrance conditions.
-/

namespace OMA.R_positional_nash_reachability_games_R3_H4_R1_H2_R1

open Function Finset
open scoped Classical
open OMA.S_positional_nash_reachability_games


/-- A profitable prefix against an equilibrium of a restricted arena
must use an edge of the full arena missing from the restriction.
Extend the prefix by the equilibrium moves, so no condition after the
first hit is needed. -/
private theorem escape {m k : ℕ} (G : Game m k)
    (R : Fin m → Fin m → Prop) (total : ∀ v, ∃ w, R v w)
    (f q : Fin m → Fin m) (i : Fin k) (t : ℕ)
    (eq : IsPositionalNash {G with E := R, hasSucc := total} f)
    (loss : ¬ Wins G i (play G f))
    (hit : play G q (t+1) ∈ G.target i)
    (same : ∀ a ≤ t, G.owner (play G q a) ≠ i → q (play G q a) = f (play G q a)) :
    ∃ a ≤ t, ¬ R (play G q a) (q (play G q a)) := by
  by_contra! stays
  let seen := fun v => ∃ a ≤ t, play G q a = v
  let g := fun v => if seen v then q v else f v
  have act (v) : R v (g v) ∧ (G.owner v ≠ i → g v = f v) := by
    unfold g
    split
    · rename_i h
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨stays a ha, same a ha⟩
    · exact ⟨eq.1 _, fun _ => rfl⟩
  have prefix_eq (a) (ha : a ≤ t+1) : play G g a = play G q a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have e : seen (play G q a) := ⟨a, by omega, rfl⟩
      rw [show play G g (a+1) = g (play G g a) by rw [play, iterate_succ_apply']; rfl,
        show play G q (a+1) = q (play G q a) by rw [play, iterate_succ_apply']; rfl]
      rw [ih (by omega)]
      exact if_pos e
  apply eq.2 i loss (play G g) _ ⟨t+1, (prefix_eq _ le_rfl).symm ▸ hit⟩
  refine ⟨rfl, fun a => ?_⟩
  change R (play G g a) (play G g (a+1)) ∧
    (G.owner (play G g a) ≠ i → play G g (a+1) = f (play G g a))
  simpa only [play, iterate_succ_apply'] using act (play G g a)

/-- The small and short cases, without a lower bound on the number of
players. In particular every arena with at most seven vertices has a
positional equilibrium. A counterexample must also have a legal profile
with five distinct initial vertices. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), (¬ ∃ σ, IsPositionalNash G σ) →
    8 ≤ m ∧ ∃ f, (∀ v, G.E v (f v)) ∧
      ∀ a b : ℕ, a < b → b ≤ 4 → play G f a ≠ play G f b

/-- The remaining arenas have a degree-dependent size bound. Every
choice has a witness with a simple prefix, and every orbit misses a
whole branch and all of its successors. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), 5 ≤ k →
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let B := fun v => ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b
    let L := fun (q : P) => play G q.val
    let A := fun v => univ.filter (G.E v)
    (∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
      ∀ Z, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := Z} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {z | z ∈ G.target j ∨ (j = i ∧ z = v)}} σ) →
    (∀ h, ∃ Y : Set (Fin m), Y.Nonempty ∧ G.start ∉ Y ∧ h ∉ Y ∧ ∀ v ∈ Y, ∃ w ∈ Y, G.E v w) →
    8 ≤ m →
    (∃ x, B x ∧ (A x).card + 6 ≤ m) →
    (∃ p : P, ∀ a b : ℕ, a < b → b ≤ 4 → L p a ≠ L p b) →
    (∀ p : P, ∃ x, B x ∧ (∀ a, L p a ≠ x) ∧
      (∀ w, G.E x w → ∃ i, ¬ Wins G i (L p) ∧ w ∈ G.target i) ∧
      (univ.filter (fun v => ∃ a, L p a = v)).card + 1 + (A x).card ≤ m) →
    (∀ v, B v → ∀ w, G.E v w →
      ∃ (q : P) (r t : ℕ), r < t ∧ L q r = v ∧ L q (r+1) = w ∧
        B (L q t) ∧ G.owner (L q t) ≠ G.owner v ∧
        L q (t+1) ∈ G.target (G.owner v) ∧
        (∀ a ≤ t, L q a ∉ G.target (G.owner v)) ∧
        ∀ a b, a < b → b ≤ t+1 → L q a ≠ L q b) →
    ∃ σ, IsPositionalNash G σ

theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R3_H4_R1.H2 := by
  intro size finish m k G hk P I T Q D L A minimal sat _ cycles covers
  let O := fun (q : P) => play G q.val
  let J := fun v => ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b
  have advance (q : P) (t : ℕ) : O q (t+1) = q.val (O q t) := by
    simp only [O, play, iterate_succ_apply']
  -- Match the completion to the given profile. The last off-orbit
  -- entrance of this record is necessarily its penultimate vertex.
  have capture (p : P) : ∃ (i : Fin k) (q : P) (t : ℕ),
      ¬ Wins G i (O p) ∧ O q (t+1) ∈ T i ∧ (∀ a ≤ t, O q a ∉ T i) ∧
      (∀ a b, a < b → b ≤ t+1 → O q a ≠ O q b) ∧
      J (O q t) ∧ G.owner (O q t) ≠ i ∧
      (∀ a ≤ t, G.owner (O q a) ≠ i → q.val (O q a) = p.val (O q a)) := by
    obtain ⟨C,ok,cover,_⟩ := covers p
    obtain ⟨c,hc,fit⟩ := cover p
    obtain ⟨loss,_,first,simple,forced,v,⟨⟨other,t,lt,hv⟩,_⟩,_,yes,w,ew,nw⟩ := ok c hc
    let q : P := c.2.1
    have e : O q (t+1) = Q c v := by
      rw [advance, show O q t = v from hv]
    have last : t+1 = D c := by
      by_contra! h
      exact first _ (show t+1 < D c by omega) (show O q (t+1) ∈ T c.1 by rw [e]; exact yes)
    refine ⟨c.1,q,t,loss,e.symm ▸ yes,fun a ha => first a (by omega),
      fun a b hab hb => simple a b hab (by omega), ?_, ?_, ?_⟩
    · rw [show O q t = v from hv]
      exact ⟨Q c v,w,q.property v,ew,fun h => nw (h ▸ yes)⟩
    · rwa [show O q t = v from hv]
    · intro a ha ho
      have mark : G.owner (O q a) ≠ c.1 ∧ ∃ b < D c, L c b = O q a :=
        ⟨ho,a,by omega,rfl⟩
      by_cases orbit : ∃ b, O p b = O q a
      · exact forced _ mark orbit
      · exact (fit _ ⟨mark,orbit⟩).symm
  -- Delete just v → w, and look at an equilibrium in that proper face.
  have edge (v) (hv : J v) (w) (hw : G.E v w) :
      ∃ (q : P) (r t : ℕ), r < t ∧ O q r = v ∧ O q (r+1) = w ∧
        J (O q t) ∧ G.owner (O q t) ≠ G.owner v ∧
        O q (t+1) ∈ T (G.owner v) ∧
        (∀ a ≤ t, O q a ∉ T (G.owner v)) ∧
        ∀ a b, a < b → b ≤ t+1 → O q a ≠ O q b := by
    let R := fun x y => G.E x y ∧ (x = v → y ≠ w)
    have face : (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → G.E x y) ∧
        ∃ x y, G.E x y ∧ ¬ R x y := by
      refine ⟨?_,fun _ _ h => h.1,v,w,hw,fun h => h.2 rfl rfl⟩
      intro x
      by_cases xv : x = v
      · subst x
        obtain ⟨a,b,ea,eb,ne⟩ := hv
        by_cases e : a = w
        · subst a
          exact ⟨b,eb,fun _ => ne.symm⟩
        exact ⟨a,ea,fun _ => e⟩
      obtain ⟨y,ey⟩ := G.hasSucc x
      exact ⟨y,ey,fun h => (xv h).elim⟩
    obtain ⟨f,eq⟩ := minimal R face T
    let p : P := ⟨f,fun x => (eq.1 x).1⟩
    obtain ⟨i,q,t,loss,hit,first,simple,br,owner,same⟩ := capture p
    obtain ⟨r,le,miss⟩ := escape G R face.1 f q.val i t eq loss hit same
    have er : O q r = v := by
      by_contra ne
      exact miss ⟨q.property _,fun h => (ne h).elim⟩
    have ew : q.val (O q r) = w := by
      by_contra ne
      exact miss ⟨q.property _,fun _ => ne⟩
    have who : G.owner v = i := by
      by_contra ne
      have e := same r le (er.symm ▸ ne)
      exact miss (show R (O q r) (q.val (O q r)) by rw [e]; exact eq.1 _)
    have lt : r < t := lt_of_le_of_ne le (fun h => owner (by rw [← h, er, who]))
    refine ⟨q,r,t,lt,er,(advance q r).trans ew,br,?_,?_,?_,simple⟩
    · rwa [who]
    · rwa [who]
    · rwa [who]
  have noLoop (x) (hx : J x) : ¬ G.E x x := by
    intro loop
    obtain ⟨q,r,t,lt,e,f,_,_,_,_,simple⟩ := edge x hx x loop
    exact simple r (r+1) (by omega) (by omega) (e.trans f.symm)

  let reach := fun (p : P) => univ.filter (fun v => ∃ a, O p a = v)
  have fan (p : P) : ∃ x, J x ∧ (∀ a, O p a ≠ x) ∧
      (∀ w, G.E x w → ∃ i, ¬ Wins G i (O p) ∧ w ∈ T i) ∧
      (reach p).card + 1 + (A x).card ≤ m := by
    obtain ⟨C,ok,_,_,_,⟨x,off,all⟩,_⟩ := covers p
    have outside (w) (e : G.E x w) : ∃ i, ¬ Wins G i (O p) ∧ w ∈ T i := by
      obtain ⟨c,hc,_,_,_,yes⟩ := all w e
      exact ⟨c.1,(ok c hc).1,yes⟩
    obtain ⟨w,ew⟩ := G.hasSucc x
    obtain ⟨c,hc,⟨⟨_,r,lr,ex⟩,_⟩,eq,_,yes⟩ := all w ew
    obtain ⟨_,_,first,_,_,u,⟨⟨_,t,lt,eu⟩,_⟩,_,hit,z,ez,no⟩ := ok c hc
    have last (a) (ha : a < D c) (h : Q c (L c a) ∈ T c.1) : a+1 = D c := by
      by_contra! ne
      apply first (a+1) (by omega)
      change O c.2.1 (a+1) ∈ T c.1
      rw [advance]
      exact h
    have e₁ := last r lr (by rw [ex,eq]; exact yes)
    have e₂ := last t lt (by rw [eu]; exact hit)
    have xu : x = u := by rw [← ex, ← eu, show r = t by omega]
    rw [← xu] at hit ez
    have branch : J x := ⟨Q c x,z,c.2.1.property _,ez,fun e => no (e ▸ hit)⟩
    refine ⟨x,branch,fun a e => off ⟨a,e⟩,outside,?_⟩
    have hx : x ∉ reach p := fun h => off (mem_filter.mp h).2
    have dis : Disjoint (insert x (reach p)) (A x) := by
      refine Finset.disjoint_left.mpr fun y hy hy' => ?_
      have e : G.E x y := (mem_filter.mp hy').2
      rcases mem_insert.mp hy with rfl | hy
      · exact noLoop _ branch e
      obtain ⟨i,loss,win⟩ := outside y e
      obtain ⟨a,ha⟩ := (mem_filter.mp hy).2
      exact loss ⟨a,ha.symm ▸ win⟩
    have bound := Finset.card_le_univ (insert x (reach p) ∪ A x)
    rw [card_union_of_disjoint dis, card_insert_of_notMem hx, Fintype.card_fin] at bound
    exact bound
  have bad : ¬ ∃ σ, IsPositionalNash G σ := by
    rintro ⟨g,eq⟩
    obtain ⟨i,q,t,loss,hit,_,_,_,_,same⟩ := capture ⟨g,eq.1⟩
    obtain ⟨a,_,no⟩ := escape G G.E G.hasSucc g q.val i t eq loss hit same
    exact no (q.property _)
  obtain ⟨eight,f,leg,sep⟩ := size m k G bad
  let p : P := ⟨f,leg⟩
  have hp : ∀ a b : ℕ, a < b → b ≤ 4 → O p a ≠ O p b := sep
  obtain ⟨x,bx,_,_,bound⟩ := fan p
  have large : 5 ≤ (reach p).card := by
    let h : Fin 5 → Fin m := fun a => O p a.val
    have inj : Injective h := by
      intro a b e
      rcases lt_trichotomy a.val b.val with lt | eq | gt
      · exact (hp _ _ lt (by omega) e).elim
      · exact Fin.ext eq
      · exact (hp _ _ gt (by omega) e.symm).elim
    have sub : univ.image h ⊆ reach p := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,a.val,rfl⟩
    simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using card_le_card sub
  exact bad (finish m k G hk minimal sat cycles eight
    ⟨x,bx,show (A x).card + 6 ≤ m by omega⟩ ⟨p,hp⟩ fan edge)

end OMA.R_positional_nash_reachability_games_R3_H4_R1_H2_R1
