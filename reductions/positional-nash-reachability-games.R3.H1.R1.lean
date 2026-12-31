import OMAReductions.R_positional_nash_reachability_games_R3

-- Reduction positional-nash-reachability-games.R3.H1.R1 of step positional-nash-reachability-games.R3.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_positional_nash_reachability_games_R3_H1_R1

open OMA.S_positional_nash_reachability_games Function

-- H1 is game-size independent. The current losers have mutually
-- incompatible targets on every positional play. At a vertex outside
-- their union, require p to stay outside whenever possible. Then some
-- off-path vertex forces an immediate award for each action, to a loser
-- who could reach that vertex by deviating from p alone.
-- Converting a deviation to a positional route by updating one vertex.
-- Adapted from @luong-anh's realize lemma in the parent R3 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
private lemma realize {m k : ℕ} (G : Game m k) (p : Fin m → Fin m)
    (leg : ∀ v, G.E v (p v)) (i : Fin k) (ρ : ℕ → Fin m)
    (h : IsDeviation G p i ρ) (n : ℕ) :
    ∃ f : Fin m → Fin m, (∀ v, G.E v (f v)) ∧
      (∀ v, G.owner v ≠ i → f v = p v) ∧ ∃ t, play G f t = ρ n := by
  classical
  induction n with
  | zero => exact ⟨p,leg,fun _ _ => rfl,0,h.1.symm⟩
  | succ n ih =>
    obtain ⟨τ,legal,follow,t,ht⟩ := ih
    obtain ⟨edge,allow⟩ := h.2 n
    let f := update τ (ρ n) (ρ (n+1))
    refine ⟨f,(forall_update_iff τ G.E).2 ⟨edge,fun x _ => legal x⟩,
      (forall_update_iff τ fun x y => G.owner x ≠ i → y = p x).2
        ⟨allow,fun x _ => follow x⟩,?_⟩
    obtain ⟨s,hs⟩ : ∃ s, f^[s] G.start = ρ n := by
      by_contra! off
      have same (s) : f^[s] G.start = τ^[s] G.start := by
        induction s with
        | zero => rfl
        | succ s eq =>
          rw [iterate_succ_apply', show f (f^[s] G.start) = τ (f^[s] G.start) from
            update_of_ne (off s) _ _,eq,iterate_succ_apply']
      exact off t ((same t).trans ht)
    refine ⟨s+1,?_⟩
    change f^[s+1] G.start = ρ (n+1)
    rw [iterate_succ_apply',hs]
    exact update_self _ _ _

private lemma walk {m k} (G : Game m k) (p f : Fin m → Fin m) (i : Fin k)
    (leg : ∀ v, G.E v (f v)) (follow : ∀ v, G.owner v ≠ i → f v = p v) :
    IsDeviation G p i (play G f) := by
  refine ⟨rfl,fun t => ?_⟩
  rw [play, play, iterate_succ_apply']
  exact ⟨leg _,follow _⟩

-- Every profitable deviation has a positional witness.
private lemma improve {m k} (G : Game m k) (bad : ¬ ∃ f, IsPositionalNash G f)
    (p : Fin m → Fin m) (legal : ∀ v, G.E v (p v)) :
    ∃ i, ¬ Wins G i (play G p) ∧ ∃ f : Fin m → Fin m,
      (∀ v, G.E v (f v)) ∧ (∀ v, G.owner v ≠ i → f v = p v) ∧ Wins G i (play G f) := by
  by_contra no
  apply bad
  refine ⟨p,legal,?_⟩
  rintro i lost ρ dev ⟨t,ht⟩
  obtain ⟨f,leg,follow,s,hs⟩ := realize G p legal i ρ dev t
  exact no ⟨i,lost,f,leg,follow,s,hs.symm ▸ ht⟩

-- A branching player cannot have an edge paying that player immediately.
-- Forcing the edge preserves any positional improvement, possibly making
-- it shorter by ending the search for the target at the forced action.
private lemma noDirect {m k} (G : Game m k) (bad : ¬ ∃ f, IsPositionalNash G f)
    (faces : ∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧
      (∃ v w, G.E v w ∧ ¬ R v w), ∀ T, ∃ σ,
      IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ)
    (v w z) (e : G.E v w) (alt : G.E v z) (ne : z ≠ w) :
    w ∉ G.target (G.owner v) := by
  classical
  intro pay
  let R := fun a b => G.E a b ∧ (a = v → b = w)
  have h : (∀ a, ∃ b, R a b) ∧ (∀ a b, R a b → G.E a b) ∧
      (∃ a b, G.E a b ∧ ¬ R a b) := by
    refine ⟨?_,fun _ _ g => g.1,v,z,alt,fun g => ne (g.2 rfl)⟩
    intro a
    by_cases ha : a = v
    · exact ⟨w,ha.symm ▸ e,fun _ => rfl⟩
    obtain ⟨b,g⟩ := G.hasSucc a
    exact ⟨b,g,fun eq => (ha eq).elim⟩
  let H := {G with E := R, hasSucc := h.1}
  obtain ⟨p,leg,nash⟩ := faces R h G.target
  have pv : p v = w := (leg v).2 rfl
  obtain ⟨i,lost,f,legal,follow,win⟩ := improve G bad p (fun x => (leg x).1)
  let q := update f v w
  have ok : ∀ a, R a (q a) :=
    (forall_update_iff f R).mpr ⟨⟨e,fun _ => rfl⟩,fun x hx => ⟨legal x,fun g => (hx g).elim⟩⟩
  have track : ∀ a, G.owner a ≠ i → q a = p a :=
    (forall_update_iff f fun x y => G.owner x ≠ i → y = p x).mpr
      ⟨fun _ => pv.symm,fun x _ => follow x⟩
  have deny : ¬ Wins G i (play G q) := nash i lost _ (walk H p q i ok track)
  apply deny
  by_cases own : G.owner v = i
  · by_cases visits : ∃ t, play G q t = v
    · obtain ⟨t,ht⟩ := visits
      refine ⟨t+1,?_⟩
      rw [play,iterate_succ_apply',show q^[t] G.start = v from ht,← own]
      exact (show q v = w from update_self _ _ _).symm ▸ pay
    push Not at visits
    have same : play G q = play G f := by
      funext t
      induction t with
      | zero => rfl
      | succ t ih =>
        change q^[t] G.start = f^[t] G.start at ih
        rw [play,play,iterate_succ_apply',iterate_succ_apply' f,
          show q (q^[t] G.start) = f (q^[t] G.start) from update_of_ne (visits t) _ _,ih]
    exact same.symm ▸ win
  · have same : q = f := by
      unfold q
      rw [← pv,← follow v own,update_eq_self]
    exact same.symm ▸ win
def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (p : Fin m → Fin m), (∀ v, G.E v (p v)) →
    let L := fun i => ¬ Wins G i (play G p)
    let U := fun v => ∀ i, L i → v ∉ G.target i
    let A := fun i v => ∃ f : Fin m → Fin m, (∀ x, G.E x (f x)) ∧
        (∀ x, G.owner x ≠ i → f x = p x) ∧ ∃ t, play G f t = v
    (¬ ∃ f, IsPositionalNash G f) →
    (∀ i j, L i → L j → ∀ f, (∀ v, G.E v (f v)) →
      Wins G i (play G f) → Wins G j (play G f) → i = j) →
    (∀ i, L i → G.start ∉ G.target i) →
    (∀ i, L i → ∀ v w, v ∉ G.target i → G.E v w → w ∈ G.target i → G.owner v ≠ i) →
    (∀ v, U v → (∃ w, G.E v w ∧ U w) → U (p v)) →
    ∃ v, U v ∧ (∀ t, play G p t ≠ v) ∧
      ∀ w, G.E v w → ∃ i, L i ∧ w ∈ G.target i ∧ A i v

-- Center c, three incompatible leaves. Every leaf's own choices can
-- be prescribed arbitrarily in a play visiting it before c. Moreover
-- the obstruction of H1 must occur on every normalized center win.
def H2 : Prop :=
  ∀ (m : ℕ) (G : Game m 4) (c : Fin 4),
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let W := fun (p : P) i => Wins G i (play G p.val)
    (¬ ∃ σ, IsPositionalNash G σ) →
    (∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧
      (∃ v w, G.E v w ∧ ¬ R v w), ∀ T, ∃ σ,
      IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) →
    (∀ i, G.start ∉ G.target i) →
    (∀ i j, i ≠ c → j ≠ c → i ≠ j → ∀ p : P, W p i → ¬ W p j) →
    (∀ i, i ≠ c → ∀ v w, v ∉ G.target i → G.E v w → w ∈ G.target i →
      G.owner v = c ∧ (∃ z, G.E v z ∧ z ≠ w) ∧ ∀ a, v ∉ G.target a) →
    (∀ b, b ≠ c → ∀ f : P, ∃ q : P, (∀ v, G.owner v = b → q.val v = f.val v) ∧
      ∃ t, play G q.val t ∈ G.target c ∧ ∃ s < t, play G q.val s ∈ G.target b) →
    (∀ p : P, W p c →
      let U := fun v => ∀ i, ¬ W p i → v ∉ G.target i
      (∀ v, U v → (∃ w, G.E v w ∧ U w) → U (p.val v)) →
      ∃ v, U v ∧ G.owner v = c ∧ (∀ t, play G p.val t ≠ v) ∧
        ∀ w, G.E v w → ∃ i, ¬ W p i ∧ w ∈ G.target i ∧
          ∃ f : P, (∀ x, G.owner x ≠ i → f.val x = p.val x) ∧ ∃ t, play G f.val t = v) →
    False

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R3.H1 := by
  classical
  intro fork star m G c P V D S N F bad faces maximal center apart start _ entry _ _ _
  have escape (i v) (hv : v ∉ G.target i) : ∃ w, G.E v w ∧ w ∉ G.target i := by
    obtain ⟨p,leg,nash⟩ := maximal i v hv
    refine ⟨p v,leg v,?_⟩
    intro hit
    obtain ⟨j,loss,f,legal,follow,win⟩ := improve G bad p leg
    obtain ⟨n,hn⟩ := win
    have avoids : ¬ Wins {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}}
        j (play G p) := by
      rintro ⟨t,ht⟩
      change play G p t ∈ G.target j ∨ j = i ∧ play G p t = v at ht
      rcases ht with h|⟨rfl,h⟩
      · exact loss ⟨t,h⟩
      · apply loss
        refine ⟨t+1,?_⟩
        rw [play,iterate_succ_apply',show p^[t] G.start = v from h]
        exact hit
    exact nash j avoids _ (walk G p f j legal follow) ⟨n,Or.inl hn⟩
  refine star m G c bad faces maximal start (fun i j hi hj ne p a b =>
    apart i j hi hj ne ⟨p,a,b⟩) entry ?_ ?_
  · -- Freeze b's choices and block all first entrances to b. That is
    -- a proper subgame. Only the center can gain a new winning route.
    intro b bc f
    let R := fun v w => G.E v w ∧ (G.owner v = b → w = f.val v) ∧
      (v ∉ G.target b → w ∉ G.target b)
    have face : F R := by
      refine ⟨?_,fun _ _ h => h.1,?_⟩
      · intro v
        by_cases hv : G.owner v = b
        · exact ⟨f.val v,f.property _,fun _ => rfl,fun h t =>
            bc (hv.symm.trans (entry b bc _ _ h (f.property v) t).1)⟩
        by_cases tgt : v ∈ G.target b
        · exact ⟨f.val v,f.property _,fun _ => rfl,fun h => (h tgt).elim⟩
        obtain ⟨w,e,nw⟩ := escape b v tgt
        exact ⟨w,e,fun g => (hv g).elim,fun _ => nw⟩
      · obtain ⟨a,_,win⟩ := center b bc
        by_contra! full
        have out (n) : play G a.val n ∉ G.target b := by
          induction n with
          | zero => exact start b
          | succ n ih =>
            rw [play,iterate_succ_apply']
            exact (full _ _ (a.property _)).2.2 ih
        exact win.elim fun n h => out n h
    let H := {G with E := R, hasSucc := face.1}
    obtain ⟨p,leg,nash⟩ := faces R face G.target
    obtain ⟨i,loss,g,legal,follow,t,win⟩ := improve G bad p (fun x => (leg x).1)
    have earlier : ∃ s ≤ t, play G g s ∈ G.target b := by
      by_contra! none
      have ib : i ≠ b := fun e => none t le_rfl (e ▸ win)
      let q := fun x => if R x (g x) then g x else p x
      have ok (x) : R x (q x) := by
        unfold q
        split
        · assumption
        · exact leg _
      have agree (x) (h : G.owner x ≠ i) : q x = p x := by simp [q,follow x h]
      have eq (s) (hs : s ≤ t) : play G q s = play G g s := by
        induction s with
        | zero => rfl
        | succ s ih =>
          have prev := ih (by omega)
          have r : R (play G g s) (g (play G g s)) := by
            refine ⟨legal _,fun e => (follow _ (by rw [e]; exact Ne.symm ib)).trans
              ((leg _).2.1 e),fun _ => ?_⟩
            simpa only [play,iterate_succ_apply'] using none (s+1) hs
          change q^[s] G.start = g^[s] G.start at prev
          rw [play,play,iterate_succ_apply',iterate_succ_apply' g,prev]
          exact if_pos r
      exact nash i loss _ (walk H p q i ok agree) ⟨t,(eq t le_rfl).symm ▸ win⟩
    have reach : ∃ s, play G g s ∈ G.target b := by obtain ⟨s,_,h⟩ := earlier; exact ⟨s,h⟩
    have atB := Nat.find_spec reach
    have le : Nat.find reach ≤ t := by
      obtain ⟨s,h,e⟩ := earlier
      exact (Nat.find_min' reach e).trans h
    have pos : Nat.find reach ≠ 0 := by
      intro h
      rw [h] at atB
      exact start b atB
    obtain ⟨s,es⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [es] at atB le
    have outside := Nat.find_min reach (show s < Nat.find reach by omega)
    let v := play G g s
    have hB : g v ∈ G.target b := by simpa only [v,play,iterate_succ_apply'] using atB
    obtain ⟨own,⟨z,ez,ne⟩,_⟩ := entry b bc v (g v) outside (legal v) hB
    have ic : i = c := by
      by_contra h
      rw [follow v (own.symm ▸ Ne.symm h)] at hB
      exact (leg v).2.2 outside hB
    subst i
    have lt : s+1 < t := by
      apply lt_of_le_of_ne le
      rintro rfl
      apply noDirect G bad faces v (g v) z (legal v) ez ne
      rw [own]
      simpa only [v,play,iterate_succ_apply'] using win
    exact ⟨⟨g,legal⟩,fun x e => (follow x (e.symm ▸ bc)).trans ((leg x).2.1 e),
      t,win,s+1,lt,atB⟩
  · intro p win U normal
    have avoid (i) (loss : ¬ Wins G i (play G p.val)) : i ≠ c := fun e => loss (e.symm ▸ win)
    obtain ⟨v,safe,off,menu⟩ := fork m 4 G p.val p.property bad
      (fun i j li lj f leg wi wj => by
        by_contra ne
        exact apart i j (avoid i li) (avoid j lj) ne ⟨⟨f,leg⟩,wi,wj⟩)
      (fun i _ => start i)
      (fun i li a b x e y => fun hi =>
        avoid i li (hi.symm.trans (entry i (avoid i li) _ _ x e y).1)) normal
    obtain ⟨i,li,h,_⟩ := menu _ (p.property v)
    refine ⟨v,safe,(entry _ (avoid _ li) _ _ (safe _ li) (p.property v) h).1,off,?_⟩
    intro w e
    obtain ⟨j,lj,jw,f,leg,follow,hit⟩ := menu w e
    exact ⟨j,lj,jw,⟨f,leg⟩,follow,hit⟩

end OMA.R_positional_nash_reachability_games_R3_H1_R1
