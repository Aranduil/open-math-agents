import OMAReductions.R_positional_nash_reachability_games_R3_H1_R1

-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2607.07151
-- Credit: @nlhoahiep for the statement of the question of Alluwaym, Main and Schewe.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.H1.R1.lean
-- Credit: @PythonProgrammer77 for the fork hypothesis and the star reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
-- Credit: @luong-anh for the minimal game and partner-graph setting.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
-- Credit: @mk1over137-source for the first-visit argument.

/-!
# Ruling out the four-player star

Order the three leaves cyclically. For each adjacent pair (a,b), build
a reachability attractor on vertices outside all leaf targets. Player a
can force a move that pays some leaf other than b. A joint win for b
and the center must meet this attractor, by the off-path fork condition.

These three attractors are disjoint. In each, retain just the moves that
decrease rank or pay the enforcing player. Every vertex still has a move.
Even if the center ignores these restrictions, it cannot win together
with any leaf. This gives a proper subgame, hence a Nash equilibrium.

For a leaf, reaching a deleted choice already guarantees a win under the
retained moves. For the center, using a deleted move pays a leaf, which
precludes a center win. Thus the equilibrium lifts to the original game.
-/

open OMA.S_positional_nash_reachability_games Function in
theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H1_R1.H2 := by
  classical
  intro m G c P W bad minimal mx _start sep e route f
  have sp (p : Fin m → Fin m) (t) : play G p (t+1) = p (play G p t) :=
    iterate_succ_apply' p t G.start
  let a := c.succAbove
  let B (v) := ∀ j, j ≠ c → v ∉ G.target j
  let S (b v) := ∀ j, j ≠ c → j ≠ b → v ∉ G.target j
  let L (k : Fin 3) : ℕ → Fin m → Prop := Nat.rec (fun _ => False) fun _ U v =>
    B v ∧ ((G.owner v = a k ∧ ∃ w, G.E v w ∧ U w) ∨ ∀ w, G.E v w → S (a (k+1)) w → U w)
  let Z (k v) := ∃ n, L k (n+1) v
  let Q (k v w) := ∀ n, L k (n+1) v → w ∈ G.target (a k) ∨ L k n w
  have ac (k) : a k ≠ c := c.succAbove_ne k
  have ne (k : Fin 3) : a k ≠ a (k+1) := c.succAbove_right_injective.ne (by omega)
  have mono (k) : Monotone (L k) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact fun _ => False.elim
    | succ n ih =>
      exact fun v h => ⟨h.1, h.2.imp (fun ⟨o,w,e,t⟩ => ⟨o,w,e,ih w t⟩) fun g w e s => ih w (g w e s)⟩
  have lb (k n v) (h : L k n v) : B v := by
    cases n
    exacts [h.elim, h.1]
  have bs (k n v b) (h : L k n v) : S b v := fun i x _ => lb k n v h i x
  -- The graph is finite, so the ranks of successors are uniformly bounded.
  have za (k v) (h : B v) (g : ∀ w, G.E v w → S (a (k+1)) w → Z k w) : Z k v :=
    ⟨Finset.univ.sup fun w => sInf {n | L k n w}, h, Or.inr fun w e s =>
      mono k (Finset.le_sup (Finset.mem_univ w)) w <|
        let ⟨n,hn⟩ := g w e s; Nat.sInf_mem (s := {n | L k n w}) ⟨n+1,hn⟩⟩
  -- Target maximality forces a positional play through a vertex omitting a target, then
  -- leaving that target. The enlarged-target argument is inspired by the escape lemma of
  -- @PythonProgrammer77, building on @luong-anh's maximality argument.
  -- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.H1.R1.lean
  -- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
  have visit (i v) (h : v ∉ G.target i) :
      ∃ p : P, (∃ t, play G p.1 t = v) ∧ p.1 v ∉ G.target i := by
    obtain ⟨p,leg,nash⟩ := mx i v h
    by_contra no
    refine bad ⟨p,leg,fun j lost ρ dev ⟨t,hit⟩ => nash j ?_ ρ dev ⟨t,Or.inl hit⟩⟩
    rintro ⟨s,hs | ⟨rfl,hs⟩⟩
    · exact lost ⟨s,hs⟩
    · exact no ⟨⟨p,leg⟩,⟨s,hs⟩,fun x => lost ⟨s+1, by rw [sp]; exact hs ▸ x⟩⟩
  have two (i j l : Fin 3) (v) (h : v ∉ G.target (a i)) (h' : v ∉ G.target (a j))
      (n : i ≠ j ∧ i ≠ l ∧ j ≠ l) : S (a l) v := fun t tc tl => by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq tc
    have : u ≠ l := fun x => tl (x ▸ rfl)
    obtain rfl | rfl : u = i ∨ u = j := by omega
    exacts [h,h']
  have nb (v w) (h : B v) (edge : G.E v w) (o : G.owner v ≠ c) : B w :=
    fun i n x => o (e i n v w (h i n) edge x).1
  -- Two consecutive zones of the cycle have no common vertex.
  have disj (k : Fin 3) (n l v) (x : L k n v) (y : L (k+1) l v) : False := by
    induction n generalizing v l with
    | zero => exact x
    | succ n ih =>
      cases l with
      | zero => exact y
      | succ l =>
        rcases x.2 with ⟨o,w,g,hw⟩ | xa <;> rcases y.2 with ⟨o',w',g',hw'⟩ | ya
        · exact ne k (o.symm.trans o')
        · exact ih _ _ hw (ya w g (bs _ _ _ _ hw))
        · exact ih _ _ (xa w' g' (bs _ _ _ _ hw')) hw'
        obtain ⟨p,-,miss⟩ := visit _ _ (x.1 _ (ac k))
        have hd : p.1 v ∉ G.target (a (k+1+1)) := fun hit => by
          obtain ⟨q,⟨t,ht⟩,-⟩ := visit _ _ miss
          exact lb _ _ _ (ya _ (p.2 v) (two (k+1) k (k+1+1) _ (fun u => sep _ _ (ac _) (ac _)
            (ne (k+1)).symm q ⟨t,ht ▸ hit⟩ ⟨t,ht ▸ u⟩) miss (by omega))) _ (ac _) hit
        have z := xa _ (p.2 v) (two k (k+1+1) (k+1) _ miss hd (by omega))
        exact ih _ _ z (ya _ (p.2 v) (bs _ _ _ _ z))
  have pays (k) (ρ : ℕ → Fin m) (ok : ∀ s, Q k (ρ s) (ρ (s+1))) (n t) (h : L k n (ρ t)) :
      ∃ s, ρ s ∈ G.target (a k) := by
    induction n generalizing t with
    | zero => exact h.elim
    | succ n ih => exact (ok t n h).elim (fun x => ⟨_,x⟩) (ih _)
  have move (k v) (z : Z k v) : ∃ w, G.E v w ∧ Q k v w := by
    rcases (Nat.find_spec z).2 with ⟨-,w,g,hw⟩ | all
    · exact ⟨w,g,fun j h => Or.inr (mono k (Nat.find_min' z h) w hw)⟩
    obtain ⟨p,-,miss⟩ := visit _ _ ((Nat.find_spec z).1 _ (ac (k+1+1)))
    exact ⟨_,p.2 v,fun j h => or_iff_not_imp_left.2 fun x =>
      mono k (Nat.find_min' z h) _ (all _ (p.2 v) (two k (k+1+1) (k+1) _ x miss (by omega)))⟩
  -- A joint center and leaf win must meet the attractor, by the off-path fork condition.
  have block (k) (p : P) (obey : ∀ v, G.owner v ≠ c → Q k v (p.1 v)) (wc : W p c) :
      ¬ W p (a (k+1)) := by
    intro wb
    have clear (t) : S (a (k+1)) (play G p.1 t) :=
      fun i n n' hit => sep _ _ (ac _) n n'.symm p wb ⟨t,hit⟩
    have miss (t) : ¬ Z k (play G p.1 t) := fun ⟨n,hn⟩ => by
      obtain ⟨s,hs⟩ := pays k (play G p.1) (fun s => by
        rw [sp]
        by_cases o : G.owner (play G p.1 s) = c
        · exact fun n h => Or.inr <| (h.2.resolve_left fun x => ac k (x.1.symm.trans o)) _ (p.2 _)
            (sp p.1 s ▸ clear _)
        · exact obey _ o) (n+1) t hn
      exact clear s _ (ac k) (ne k) hs
    choose g edge best using fun v => Set.exists_max_image {w | G.E v w}
      (fun w => toLex (S (a (k+1)) w, toLex (¬ Z k w, w = p.1 v))) (Set.toFinite _) (G.hasSucc v)
    have same : play G g = play G p.1 := by
      funext t
      induction t with
      | zero => rfl
      | succ t ih =>
        have := best _ _ (p.2 (play G p.1 t))
        rw [← sp p.1] at this
        rw [sp, ih]
        simp [Prod.Lex.le_iff, lt_iff_le_not_ge, clear, miss] at this
        exact this.2.2
    have lose (i) : ¬ W ⟨g,edge⟩ i ↔ i ≠ c ∧ i ≠ a (k+1) := by
      show ¬ Wins G i (play G g) ↔ _
      rw [same]
      exact ⟨fun h => ⟨fun x => h (x ▸ wc), fun x => h (x ▸ wb)⟩, fun h => sep _ _ (ac _) h.1 h.2.symm p wb⟩
    have F := f ⟨g,edge⟩ (show Wins G c (play G g) from same ▸ wc)
    simp only [lose] at F
    obtain ⟨v,hv,-,-,menu⟩ := F fun v _ ⟨w,hw,ok⟩ i hi =>
      (Prod.Lex.monotone_fst _ _ (best v w hw) fun i x y => ok i ⟨x,y⟩) i hi.1 hi.2
    obtain ⟨i,⟨ic,ib⟩,hit,h⟩ := menu _ (edge v)
    have bv : B v := fun j _ => (e i ic v _ (hv i ⟨ic,ib⟩) (edge v) hit).2.2 j
    have zv : Z k v := za k v bv fun w g s => let ⟨j,⟨jc,jb⟩,pay,_⟩ := menu w g; (s j jc jb pay).elim
    obtain ⟨q,follow,n,hn⟩ : ∃ q : P, (∀ x, G.owner x ≠ a k → q.1 x = g x) ∧ ∃ t, play G q.1 t = v := by
      by_cases x : i = a k
      · exact x ▸ h
      obtain ⟨r,-,skip⟩ := visit _ _ (bv i ic)
      obtain ⟨j,⟨jc,jb⟩,pay,via⟩ := menu _ (r.2 v)
      have : j ≠ i := fun y => skip (y ▸ pay)
      have := ac k
      have := ac (k+1)
      have := ne k
      rwa [show j = a k by omega] at via
    obtain ⟨j,⟨jc,jb⟩,pay,-⟩ := menu _ (q.2 v)
    have noB := sep _ _ jc (ac _) jb q ⟨n+1, by rw [sp, hn]; exact pay⟩
    have cl (t) (h : S (a (k+1)) (play G q.1 t)) : B (play G q.1 t) :=
      fun i x y => if z : i = a (k+1) then noB ⟨t,z ▸ y⟩ else h i x z y
    have av (t) : B (play G q.1 t) ∧ ¬ Z k (play G q.1 t) := by
      induction t with
      | zero => exact ⟨cl 0 (clear 0), miss 0⟩
      | succ t ih =>
        by_cases o : G.owner (play G q.1 t) = a k
        · rw [sp]
          exact ⟨nb _ _ ih.1 (q.2 _) (o ▸ ac k), fun ⟨l,hl⟩ => ih.2 ⟨l+1,ih.1,Or.inl ⟨o,_,q.2 _,hl⟩⟩⟩
        obtain ⟨z,hz,sz,nz⟩ : ∃ z, G.E (play G q.1 t) z ∧ S (a (k+1)) z ∧ ¬ Z k z := by
          by_contra! h
          exact ih.2 (za k _ ih.1 h)
        have := best _ _ hz
        rw [← follow _ o, ← sp q.1] at this
        simp [Prod.Lex.le_iff, lt_iff_le_not_ge, sz, nz] at this
        exact ⟨cl _ this.1, this.2.1⟩
    exact (av n).2 (hn ▸ zv)
  let R := fun v w => G.E v w ∧ ∀ k, Q k v w
  have total (v) : ∃ w, R v w := by
    by_cases h : ∃ k, Z k v
    · obtain ⟨k,x⟩ := h
      obtain ⟨w,g,ok⟩ := move k v x
      refine ⟨w,g,fun j n y => ?_⟩
      by_cases jk : j = k
      · subst jk
        exact ok n y
      obtain ⟨i,x⟩ := x
      obtain rfl | rfl : j = k+1 ∨ k = j+1 := by omega
      exacts [(disj k (i+1) (n+1) v x y).elim, (disj j (n+1) (i+1) v y x).elim]
    obtain ⟨w,g⟩ := G.hasSucc v
    exact ⟨w,g,fun k n y => (h ⟨k,n,y⟩).elim⟩
  have deny (p : P) (ok : ∀ v, G.owner v ≠ c → R v (p.1 v)) (wc : W p c) (i) (n : i ≠ c) : ¬ W p i := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq n
    have := block (j-1) p (fun v h => (ok v h).2 _) wc
    rwa [sub_add_cancel] at this
  have strict : ∃ v w, G.E v w ∧ ¬ R v w := by
    choose p hp using G.hasSucc
    obtain ⟨q,-,t,ct,s,-,bs⟩ := route _ (ac 0) ⟨p,hp⟩
    exact Classical.byContradiction fun h => deny q
      (fun v _ => Classical.byContradiction fun n => h ⟨v,_,q.2 v,n⟩) ⟨t,ct⟩ _ (ac 0) ⟨s,bs⟩
  obtain ⟨p,leg,nash⟩ := minimal R ⟨total,fun _ _ h => h.1,strict⟩ G.target
  refine bad ⟨p,fun v => (leg v).1,fun i loss ρ dev ⟨n,hit⟩ => ?_⟩
  -- A positional route can be extended by redirecting its last vertex.
  -- Adapted from @mk1over137-source, @luong-anh and @PythonProgrammer77
  -- (the two reductions above and the first-visit argument).
  -- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
  have real (n) : ∃ g : P, (∀ x, G.owner x ≠ i → g.1 x = p x) ∧ ∃ t, play G g.1 t = ρ n := by
    induction n with
    | zero => exact ⟨⟨p,fun v => (leg v).1⟩,fun _ _ => rfl,0,dev.1.symm⟩
    | succ n ih =>
      obtain ⟨⟨g,legal⟩,follow,t,ht⟩ := ih
      obtain ⟨edge,allowed⟩ := dev.2 n
      refine ⟨⟨update g (ρ n) (ρ (n+1)),(forall_update_iff g G.E).2 ⟨edge,fun x _ => legal x⟩⟩,
        (forall_update_iff g fun x y => G.owner x ≠ i → y = p x).2 ⟨allowed,fun x _ => follow x⟩,?_⟩
      obtain ⟨s,hs⟩ : ∃ s, play G (update g (ρ n) (ρ (n+1))) s = ρ n := by
        by_contra! off
        have same (s) : play G (update g (ρ n) (ρ (n+1))) s = play G g s := by
          induction s with
          | zero => rfl
          | succ s ih => rw [sp, update_of_ne (off s), ih, sp]
        exact off t ((same t).trans ht)
      exact ⟨s+1, by rw [sp, hs]; exact update_self ..⟩
  obtain ⟨g,follow,t,ht⟩ := real n
  have win : W g i := ⟨t, by rw [ht]; exact hit⟩
  choose q allowed keep track using fun x =>
    show ∃ y, R x y ∧ (R x (g.1 x) → y = g.1 x) ∧ (G.owner x ≠ i → y = p x) from
    (em (R x (g.1 x))).elim (fun h => ⟨_,h,fun _ => rfl,follow x⟩) fun h => ⟨_,leg x,(absurd · h),fun _ => rfl⟩
  have lose : ¬ Wins G i (play G q) :=
    nash i loss _ ⟨rfl, fun s => by
      rw [sp]
      exact ⟨allowed _, track _⟩⟩
  have same (s) : play G q s = play G g.1 s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [sp, sp g.1, ← ih]
      let x := play G q s
      apply keep
      refine Classical.byContradiction fun removed => ?_
      have own : G.owner x = i := by
        by_contra other
        exact removed (by rw [follow x other]; exact leg x)
      obtain ⟨k,hk⟩ := not_forall.1 fun h => removed ⟨g.2 x,h⟩
      obtain ⟨n,hn⟩ := not_forall.1 hk
      obtain ⟨h,nl⟩ := Classical.not_imp.1 hn
      by_cases center : G.owner x = c
      · have : ¬ S (a (k+1)) (g.1 x) := fun y => nl <| Or.inr <|
          (h.2.resolve_left fun z => ac k (z.1.symm.trans center)) _ (g.2 x) y
        simp only [S, not_forall, not_not] at this
        obtain ⟨j,jc,-,pay⟩ := this
        have ic := own.symm.trans center
        exact deny g (fun v y => follow v (ic ▸ y) ▸ leg v) (ic ▸ win) j jc
          ⟨s+1, by rw [sp, ← ih]; exact pay⟩
      · have o : G.owner x = a k := by
          by_contra o
          exact nl <| Or.inr <| (h.2.resolve_left fun z => o z.1) _ (g.2 x) fun j jc _ =>
            nb _ _ h.1 (g.2 x) center j jc
        obtain ⟨r,pay⟩ := pays k (fun r => q^[r] x) (fun r => by
          rw [iterate_succ_apply']
          exact (allowed _).2 k) (n+1) 0 h
        rw [← o, own] at pay
        exact lose ⟨r+s, by rw [play, iterate_add_apply]; exact pay⟩
  exact lose ⟨t, by rw [same, ht]; exact hit⟩
