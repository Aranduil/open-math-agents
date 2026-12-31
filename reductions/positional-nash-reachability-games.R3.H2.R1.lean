import OMAReductions.R_positional_nash_reachability_games_R3

-- Reduction positional-nash-reachability-games.R3.H2.R1 of step positional-nash-reachability-games.R3.H2
-- Credit: @iKzN

/-!
# Shared exits in the diamond case

The two non-partners cannot occur together on a positional play.
Use the rival's target as a safe exit when proving a unilateral loss (H1).
For every orbit winning both universal players, two candidate safety regions
must then have a common vertex with no common successor. Each losing player
controls all their own moves in their region, but a choice elsewhere needs
to protect only that player outside the intersection.

In particular, for EVERY completion that keeps the orbit and avoids both
targets wherever possible, BOTH unilateral searches can reach the same
forced exit before touching either target. Its owner is a universal player,
and there are exits towards each of the two targets.

Source: https://github.com/lefttosolve2/open-math-agents/pull/400662
Credit: @luong-anh for the parent case and the minimal-game setting.
-/

namespace OMA.R_positional_nash_reachability_games_R3_H2_R1
open OMA.S_positional_nash_reachability_games Function

def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (i j : Fin k) (σ : Fin m → Fin m) (X : Set (Fin m)),
    (¬ ∃ f, (∀ v, G.E v (f v)) ∧ Wins G i (play G f) ∧ Wins G j (play G f)) →
    (∀ v, G.E v (σ v)) → G.start ∈ X →
    (∀ v ∈ X, v ∉ G.target i) →
    (∀ v ∈ X, ∀ w, G.E v w → (G.owner v ≠ i → w = σ v) → w ∈ X ∨ w ∈ G.target j) →
    ∀ ρ, IsDeviation G σ i ρ → ¬ Wins G i ρ

def H2 : Prop :=
  ∀ (m : ℕ) (G : Game m 4) (x y a b : Fin 4),
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let W := fun (p : P) i => Wins G i (play G p.val)
    let N := fun i j => ∃ p, W p i ∧ W p j
    let T := G.target
    let D := fun p i => ¬ W p i ∧ ∃ ρ, IsDeviation G p.val i ρ ∧ Wins G i ρ
    (∀ p, ¬ (W p x ∧ W p y) → ∃ i, D p i) →
    (∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
      ∀ Z, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := Z} σ) →
    (∀ i v, v ∉ T i → ∃ σ, IsPositionalNash
      {G with target := fun j => {z | z ∈ T j ∨ (j = i ∧ z = v)}} σ) →
    x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → a ≠ b →
    ¬ N a b → (∀ i, i ≠ x → N x i) → (∀ i, i ≠ y → N y i) → (∀ i, G.start ∉ T i) →
    (∀ h, ∃ B : Set (Fin m), B.Nonempty ∧ G.start ∉ B ∧ h ∉ B ∧ ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    (∀ c, ∃ p : P, (∀ t, play G p.val t ∉ T c) ∧ ¬ D p c ∧
      ∀ i, D p i → i ≠ c ∧ N c i ∧
        ∀ ρ, IsDeviation G p.val i ρ → ∀ t, ρ t ∈ T i → ∃ s < t, ρ s ∈ T c) →
    let U := fun v => v ∉ T a ∧ v ∉ T b
    let A := fun (f : P) i => Relation.ReflTransGen
      (fun s t => G.E s t ∧ U t ∧ (G.owner s ≠ i → t = f.val s)) G.start
    let L := fun i j (X Y : Set (Fin m)) =>
      (∀ v ∈ X, v ∉ T i) ∧
      (∀ v ∈ X, G.owner v = i → ∀ w, G.E v w → w ∈ X ∨ w ∈ T j) ∧
      ∀ v ∈ X, v ∉ Y → ∃ w, G.E v w ∧ (w ∈ X ∨ w ∈ T j)
    let K := fun (p f : P) =>
      (∀ t, f.val (play G p.val t) = p.val (play G p.val t)) ∧
      ∀ v, U v → (∃ w, G.E v w ∧ U w) → U (f.val v)
    (∀ p, W p x → W p y → (∀ t, U (play G p.val t)) ∧
      (∀ X Y, (∀ t, play G p.val t ∈ X ∩ Y) → L a b X Y → L b a Y X →
        ∃ v ∈ X ∩ Y, ∀ w, G.E v w → w ∉ X ∩ Y) ∧
      (∃ f, K p f) ∧ ∀ f, K p f → ∃ v,
        A f a v ∧ A f b v ∧ U v ∧ (∀ t, play G p.val t ≠ v) ∧
        (G.owner v = x ∨ G.owner v = y) ∧ (∀ w, G.E v w → ¬ U w) ∧
        (∃ s, G.E v s ∧ s ∈ T a ∧ s ∉ T b) ∧ (∃ t, G.E v t ∧ t ∈ T b ∧ t ∉ T a)) →
    False

section

private theorem avoid_one {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (sat : ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ)
    (i : Fin k) (v : Fin m) (miss : v ∉ G.target i) :
    ∃ w, G.E v w ∧ w ∉ G.target i := by
  by_contra! all
  obtain ⟨σ, leg, eq⟩ := sat i v miss
  apply bad
  refine ⟨σ, leg, ?_⟩
  rintro j loss ρ dev ⟨t, hit⟩
  apply eq j _ ρ dev ⟨t, Or.inl hit⟩
  rintro ⟨n, hn⟩
  change play G σ n ∈ G.target j ∨ (j = i ∧ play G σ n = v) at hn
  rcases hn with win | ⟨rfl, e⟩
  · exact loss ⟨n, win⟩
  apply loss
  refine ⟨n+1, ?_⟩
  rw [play, iterate_succ_apply', show σ^[n] G.start = v from e]
  exact all _ (leg _)

private theorem own_avoid {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (minimal : ∀ R : Fin m → Fin m → Prop,
      ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
        ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ)
    (avoid : ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i)
    (v w : Fin m) (edge : G.E v w) (miss : v ∉ G.target (G.owner v)) :
    w ∉ G.target (G.owner v) := by
  intro hit
  classical
  obtain ⟨z, ez, no⟩ := avoid _ _ miss
  let R := fun x y => G.E x y ∧ (x = v → y = w)
  have h : (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → G.E x y) ∧ ∃ x y, G.E x y ∧ ¬ R x y := by
    refine ⟨?_, fun _ _ e => e.1, v, z, ez, fun e => no ((e.2 rfl).symm ▸ hit)⟩
    intro x
    by_cases xv : x = v
    · subst x
      exact ⟨w, edge, fun _ => rfl⟩
    obtain ⟨y, ey⟩ := G.hasSucc x
    exact ⟨y, ey, fun h => (xv h).elim⟩
  obtain ⟨σ, leg, eq⟩ := minimal R h G.target
  apply bad
  refine ⟨σ, fun x => (leg x).1, ?_⟩
  rintro i loss ρ dev win
  by_cases passes : G.owner v = i ∧ ∃ n, ρ n = v
  · obtain ⟨rfl, hv⟩ := passes
    let n := Nat.find hv
    have hn : ρ n = v := Nat.find_spec hv
    let τ := fun t => if t ≤ n then ρ t else σ^[t - n] v
    have follow (t : ℕ) (ht : n ≤ t) : τ t = σ^[t - n] v := by
      by_cases e : t = n
      · subst t
        simp [τ, hn]
      simp only [τ, if_neg (by omega : ¬ t ≤ n)]
    have ok : τ (n+1) ∈ G.target (G.owner v) := by
      rw [follow (n+1) (by omega), Nat.add_sub_cancel_left, iterate_one, (leg v).2 rfl]
      exact hit
    apply eq _ loss τ _ ⟨n+1, ok⟩
    refine ⟨by simpa [τ] using dev.1, ?_⟩
    intro t
    change R (τ t) (τ (t+1)) ∧ (G.owner (τ t) ≠ G.owner v → τ (t+1) = σ (τ t))
    by_cases ht : t < n
    · rw [show τ t = ρ t from if_pos ht.le, show τ (t+1) = ρ (t+1) from if_pos ht]
      exact ⟨⟨(dev.2 t).1, fun h => (Nat.find_min hv ht h).elim⟩, (dev.2 t).2⟩
    rw [follow _ (by omega : n ≤ t+1), follow t (by omega),
        show t+1-n = (t-n)+1 by omega, iterate_succ_apply']
    exact ⟨leg _, fun _ => rfl⟩
  apply eq _ loss ρ _ win
  refine ⟨dev.1, fun t => ⟨⟨(dev.2 t).1, ?_⟩, (dev.2 t).2⟩⟩
  intro e
  have ne : G.owner (ρ t) ≠ i := by rw [e]; exact fun a => passes ⟨a,t,e⟩
  exact ((dev.2 t).2 ne).trans ((leg _).2 e)

private theorem cases_four {x y a b : Fin 4}
    (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (ab : a ≠ b)
    (i : Fin 4) : i = x ∨ i = y ∨ i = a ∨ i = b := by
  have e : ({x,y,a,b} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem, xy,xa,xb,ya,yb,ab]
  have hi : i ∈ ({x,y,a,b} : Finset (Fin 4)) := e.symm ▸ Finset.mem_univ i
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

private theorem same_orbit {m k : ℕ} (G : Game m k) (p f : Fin m → Fin m)
    (agree : ∀ t, f (play G p t) = p (play G p t)) : play G f = play G p := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [play, iterate_succ_apply'] at ih ⊢
    rw [ih]
    exact agree t

private theorem no_three {m : ℕ} (G : Game m 4)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (avoid : ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i)
    (own : ∀ v w, G.E v w → v ∉ G.target (G.owner v) → w ∉ G.target (G.owner v))
    (p : Fin m → Fin m) (leg : ∀ v, G.E v (p v))
    (i : Fin 4) (wins : ∀ j, j ≠ i → Wins G j (play G p)) : False := by
  classical
  by_cases hi : Wins G i (play G p)
  · apply bad
    refine ⟨p, leg, ?_⟩
    intro j h
    exact (h (if e : j = i then e.symm ▸ hi else wins _ e)).elim
  have choose_next (v) : ∃ w, G.E v w ∧ ((∃ t, play G p t = v) → w = p v) ∧
        (v ∉ G.target i → w ∉ G.target i) := by
    by_cases h : ∃ t, play G p t = v
    · obtain ⟨t, rfl⟩ := h
      refine ⟨_,leg _,fun _ => rfl,fun _ e => hi ⟨t+1, ?_⟩⟩
      rw [play, iterate_succ_apply']
      exact e
    by_cases a : v ∉ G.target i
    · obtain ⟨w,hw,hb⟩ := avoid _ _ a
      exact ⟨w,hw,fun e => (h e).elim,fun _ => hb⟩
    exact ⟨_,leg v,fun _ => rfl,fun e => (a e).elim⟩
  choose f legal good guard using choose_next
  have same := same_orbit G p f fun t => good _ ⟨t, rfl⟩
  apply bad
  refine ⟨f, legal, ?_⟩
  rintro j loss ρ dev ⟨n, hit⟩
  rw [same] at loss
  have ji : j = i := Classical.byContradiction fun e => loss (wins _ e)
  subst i
  have miss (t : ℕ) : ρ t ∉ G.target j := by
    induction t with
    | zero => rw [dev.1]; exact fun a => hi ⟨0, a⟩
    | succ t ih =>
      by_cases h : G.owner (ρ t) = j
      · have aux := own _ _ (dev.2 t).1
        rw [h] at aux
        exact aux ih
      rw [(dev.2 t).2 h]
      exact guard _ ih
  exact miss _ hit


private theorem cut {m : ℕ} (G : Game m 4)
    (sealPath : ∀ (i j : Fin 4) (σ : Fin m → Fin m) (X : Set (Fin m)),
      (¬ ∃ f, (∀ v, G.E v (f v)) ∧ Wins G i (play G f) ∧ Wins G j (play G f)) →
      (∀ v, G.E v (σ v)) → G.start ∈ X →
      (∀ v ∈ X, v ∉ G.target i) →
      (∀ v ∈ X, ∀ w, G.E v w → (G.owner v ≠ i → w = σ v) → w ∈ X ∨ w ∈ G.target j) →
      ∀ ρ, IsDeviation G σ i ρ → ¬ Wins G i ρ)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (a b : Fin 4)
    (apart : ¬ ∃ f, (∀ v, G.E v (f v)) ∧ Wins G a (play G f) ∧ Wins G b (play G f))
    (p : Fin m → Fin m) (leg : ∀ v, G.E v (p v))
    (others : ∀ j, j ≠ a → j ≠ b → Wins G j (play G p))
    (X Y : Set (Fin m))
    (track : ∀ t, play G p t ∈ X ∩ Y)
    (ax : ∀ v ∈ X, v ∉ G.target a)
    (byy : ∀ v ∈ Y, v ∉ G.target b)
    (ox : ∀ v ∈ X, G.owner v = a → ∀ w, G.E v w → w ∈ X ∨ w ∈ G.target b)
    (oy : ∀ v ∈ Y, G.owner v = b → ∀ w, G.E v w → w ∈ Y ∨ w ∈ G.target a)
    (sx : ∀ v ∈ X, v ∉ Y → ∃ w, G.E v w ∧ (w ∈ X ∨ w ∈ G.target b))
    (sy : ∀ v ∈ Y, v ∉ X → ∃ w, G.E v w ∧ (w ∈ Y ∨ w ∈ G.target a)) :
    ∃ v ∈ X ∩ Y, ∀ w, G.E v w → w ∉ X ∩ Y := by
  classical
  by_contra! no
  have pick (v) : ∃ w, G.E v w ∧ ((∃ t, play G p t = v) → w = p v) ∧
      (v ∈ X → w ∈ X ∨ w ∈ G.target b) ∧ (v ∈ Y → w ∈ Y ∨ w ∈ G.target a) := by
    by_cases h : ∃ t, play G p t = v
    · obtain ⟨t, rfl⟩ := h
      have step := track (t+1)
      rw [play, iterate_succ_apply'] at step
      exact ⟨_,leg _,fun _ => rfl,fun _ => .inl step.1,fun _ => .inl step.2⟩
    by_cases x : v ∈ X
    · by_cases y : v ∈ Y
      · obtain ⟨w,e,x',y'⟩ := no v ⟨x,y⟩
        exact ⟨w,e,fun a => (h a).elim,fun _ => .inl x',fun _ => .inl y'⟩
      obtain ⟨w,e,s⟩ := sx v x y
      exact ⟨w,e,fun a => (h a).elim,fun _ => s,fun a => (y a).elim⟩
    by_cases y : v ∈ Y
    · obtain ⟨w,e,s⟩ := sy v y x
      exact ⟨w,e,fun a => (h a).elim,fun a => (x a).elim,fun _ => s⟩
    exact ⟨_,leg v,fun _ => rfl,fun a => (x a).elim,fun a => (y a).elim⟩
  choose σ legal same guardX guardY using pick
  have eq := same_orbit G p σ fun t => same _ ⟨t,rfl⟩
  apply bad
  refine ⟨σ, legal, ?_⟩
  intro i lose
  by_cases ia : i = a
  · subst i
    apply sealPath a b σ X apart legal (track 0).1 ax
    intro v hv w e follows
    by_cases own : G.owner v = a
    · exact ox v hv own w e
    rw [follows own]
    exact guardX v hv
  by_cases ib : i = b
  · subst i
    have rev : ¬ ∃ f, (∀ v, G.E v (f v)) ∧ Wins G b (play G f) ∧ Wins G a (play G f) := by
      rintro ⟨f,h,u,y⟩
      exact apart ⟨f,h,y,u⟩
    apply sealPath b a σ Y rev legal (track 0).2 byy
    intro v hv w e follows
    by_cases own : G.owner v = b
    · exact oy v hv own w e
    rw [follows own]
    exact guardY v hv
  rw [eq] at lose
  exact (lose (others i ia ib)).elim

end

theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R3.H2 := by
  intro barrier finish m G x y a b P D S N F bad minimal sat
    xy xa xb ya yb ab apart nx ny start cycles _corridor traps
  have avoid := avoid_one G bad sat
  have own := own_avoid G bad minimal avoid
  have outside : ∀ p : P, ¬ (Wins G x (play G p.val) ∧ Wins G y (play G p.val)) →
      ∃ i, D p i := by
    intro p _
    by_contra no
    apply bad
    exact ⟨p.val,p.property,fun i loss ρ dev hit => no ⟨i,loss,ρ,dev,hit⟩⟩
  have separate : ¬ ∃ f, (∀ v, G.E v (f v)) ∧ Wins G a (play G f) ∧ Wins G b (play G f) := by
    rintro ⟨f, h, ha, hb⟩
    exact apart ⟨⟨f,h⟩,ha,hb⟩
  have all := cases_four xy xa xb ya yb ab
  apply finish m G x y a b outside minimal sat xy xa xb ya yb ab apart nx ny start cycles traps
  intro p wx wy
  let U := fun v => v ∉ G.target a ∧ v ∉ G.target b
  have others (i) (ia : i ≠ a) (ib : i ≠ b) : Wins G i (play G p.val) := by
    rcases all i with rfl | rfl | h | h
    · exact wx
    · exact wy
    · exact (ia h).elim
    · exact (ib h).elim
  have safe (t : ℕ) : U (play G p.val t) := by
    constructor
    · intro h
      apply no_three G bad avoid own p.val p.property b
      intro i ib
      by_cases ia : i = a
      · subst i; exact ⟨t,h⟩
      exact others _ ia ib
    · intro h
      apply no_three G bad avoid own p.val p.property a
      intro i ia
      by_cases ib : i = b
      · subst i; exact ⟨t,h⟩
      exact others _ ia ib
  have block := cut G (barrier m 4 G) bad a b separate p.val p.property others
  refine ⟨safe,?_,?_,?_⟩
  · intro X Y track lx ly
    exact block X Y track lx.1 ly.1 lx.2.1 ly.2.1 lx.2.2 ly.2.2
  · classical
    have pick (v) : ∃ w, G.E v w ∧ ((∃ t, play G p.val t = v) → w = p.val v) ∧
        (U v → (∃ z, G.E v z ∧ U z) → U w) := by
      by_cases orbit : ∃ t, play G p.val t = v
      · obtain ⟨t,rfl⟩ := orbit
        refine ⟨_,p.property _,fun _ => rfl,fun _ _ => ?_⟩
        have h := safe (t+1)
        rw [show play G p.val (t+1) = p.val (play G p.val t) from iterate_succ_apply' _ _ _] at h
        exact h
      by_cases free : ∃ z, G.E v z ∧ U z
      · obtain ⟨z,e,h⟩ := free
        exact ⟨z,e,fun h => (orbit h).elim,fun _ _ => h⟩
      exact ⟨_,p.property v,fun _ => rfl,fun _ h => (free h).elim⟩
    choose f leg agree spare using pick
    exact ⟨⟨f,leg⟩,fun t => agree _ ⟨t,rfl⟩,spare⟩
  rintro f ⟨agree,spare⟩
  let Reach := fun (i : Fin 4) (v : Fin m) =>
    Relation.ReflTransGen
      (fun s t => G.E s t ∧ U t ∧ (G.owner s ≠ i → t = f.val s)) G.start v
  have clean {i v} (h : Reach i v) : U v := by
    cases h with
    | refl => exact ⟨start _,start _⟩
    | tail _ e => exact e.2.1
  have onpath (i : Fin 4) (t : ℕ) : Reach i (play G p.val t) := by
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      have move : play G p.val (t+1) = p.val (play G p.val t) := iterate_succ_apply' _ _ _
      exact ih.tail ⟨move.symm ▸ p.property _,safe _,fun _ => move.trans (agree t).symm⟩
  have solo (i j : Fin 4) (v : Fin m) (hv : Reach i v)
      (hj : v ∉ G.target i) (other : ∀ w, w ∉ G.target i → w ∉ G.target j → U w) :
      ∃ w, G.E v w ∧ (Reach i w ∨ w ∈ G.target j) := by
    by_cases ok : ∃ w, G.E v w ∧ U w
    · exact ⟨_, f.property v, Or.inl (hv.tail ⟨f.property v, spare v (clean hv) ok, fun _ => rfl⟩)⟩
    obtain ⟨w,e,s⟩ := avoid _ _ hj
    exact ⟨w,e,.inr (Classical.byContradiction fun h => ok ⟨w,e,other w s h⟩)⟩
  have closedA (v) (hv : Reach a v) (e : G.owner v = a) (w) (edge : G.E v w) :
      Reach a w ∨ w ∈ G.target b := by
    refine or_iff_not_imp_right.mpr fun no => hv.tail ⟨edge, ⟨?_,no⟩, fun ne => (ne e).elim⟩
    have h := own v w edge
    rw [e] at h
    exact h (clean hv).1
  have closedB (v) (hv : Reach b v) (e : G.owner v = b) (w) (edge : G.E v w) :
      Reach b w ∨ w ∈ G.target a := by
    refine or_iff_not_imp_right.mpr fun no => hv.tail ⟨edge, ⟨no,?_⟩, fun ne => (ne e).elim⟩
    have h := own v w edge
    rw [e] at h
    exact h (clean hv).2
  obtain ⟨v, ⟨ra,rb⟩, stop⟩ := block {v | Reach a v} {v | Reach b v}
    (fun t => ⟨onpath _ t,onpath _ t⟩) (fun _ h => (clean h).1) (fun _ h => (clean h).2)
    closedA closedB
    (fun v h _ => solo a b v h (clean h).1 (fun _ s t => ⟨s,t⟩))
    (fun v h _ => solo b a v h (clean h).2 (fun _ s t => ⟨t,s⟩))
  change Reach a v at ra
  change Reach b v at rb
  have uv := clean ra
  have ends (w) (edge : G.E v w) : ¬ U w := by
    intro uw
    have h := spare v uv ⟨w,edge,uw⟩
    exact stop _ (f.property v)
      ⟨ra.tail ⟨f.property v,h,fun _ => rfl⟩,rb.tail ⟨f.property v,h,fun _ => rfl⟩⟩
  obtain ⟨wa,ea,nob⟩ := avoid _ _ uv.2
  obtain ⟨wb,eb,noa⟩ := avoid _ _ uv.1
  have ha : wa ∈ G.target a := Classical.byContradiction fun h => ends _ ea ⟨h,nob⟩
  have hb : wb ∈ G.target b := Classical.byContradiction fun h => ends _ eb ⟨noa,h⟩
  refine ⟨v,ra,rb,uv,?_,?_,ends,⟨wa,ea,ha,nob⟩,⟨wb,eb,hb,noa⟩⟩
  · intro t h
    subst v
    apply ends _ (p.property _)
    have next := safe (t+1)
    rw [show play G p.val (t+1) = p.val (play G p.val t) from iterate_succ_apply' _ _ _] at next
    exact next
  · rcases all (G.owner v) with e | e | e | e
    · exact .inl e
    · exact .inr e
    · have h := own v wa ea
      rw [e] at h
      exact (h uv.1 ha).elim
    · have h := own v wb eb
      rw [e] at h
      exact (h uv.2 hb).elim

end OMA.R_positional_nash_reachability_games_R3_H2_R1
