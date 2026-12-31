import OMAReductions.R_positional_nash_reachability_games_R4
import Mathlib

/-!
# Positional Nash equilibria in reachability games with at most seven vertices

This proves H1 of the imported split: every multiplayer reachability game on at most
seven vertices, with any number of players, has a positional Nash equilibrium. It is a
small finite case. The general question stays open.

Choose a counterexample with as few edges as possible.
Fixing a branch shows each successor allows a play avoiding the owner's target.
Deleting an edge forces a simple winning path through that edge.
Conflicting choices outside each orbit leave at most four vertices on it.
The resulting constraints on branches force a path with five distinct vertices.
-/

namespace SevenVertices

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ} {G : Game m k} {σ : Fin m → Fin m} {i : Fin k}
  {v w : Fin m} {ρ : ℕ → Fin m}

def Legal (G : Game m k) (σ : Fin m → Fin m) : Prop :=
  ∀ x, G.E x (σ x)

def Branch (G : Game m k) (v : Fin m) : Prop :=
  ∀ x, ∃ y, G.E v y ∧ y ≠ x

def SimpleTo (ρ : ℕ → Fin m) (n : ℕ) : Prop :=
  ∀ a b, a < b → b ≤ n → ρ a ≠ ρ b

/-- Splice out the portion between two visits to the same vertex. -/
theorem shorter {a b n : ℕ} (hd : IsDeviation G σ i ρ)
    (hit : ρ n ∈ G.target i) (hab : a < b) (hbn : b ≤ n) (he : ρ a = ρ b) :
    ∃ t < n, ∃ τ, IsDeviation G σ i τ ∧ τ t ∈ G.target i := by
  let τ := fun t => if t ≤ a then ρ t else ρ (t + (b - a))
  have left (t : ℕ) (h : t ≤ a) : τ t = ρ t := if_pos h
  have right (t : ℕ) (h : a ≤ t) : τ t = ρ (t + (b - a)) := by
    rcases Nat.eq_or_lt_of_le h with eq | hlt
    · subst t
      rw [left a (Nat.le_refl a), show a + (b - a) = b by omega]
      exact he
    · exact if_neg (Nat.not_le_of_gt hlt)
  refine ⟨n - (b - a), by omega, τ, ⟨(left 0 (Nat.zero_le a)).trans hd.1, ?_⟩, ?_⟩
  · intro t
    by_cases h : t < a
    · rw [left t (by omega), left (t + 1) (by omega)]
      exact hd.2 t
    · rw [right t (by omega), right (t + 1) (by omega),
        show t + 1 + (b - a) = t + (b - a) + 1 by omega]
      exact hd.2 _
  · rw [right (n - (b - a)) (by omega), show n - (b - a) + (b - a) = n by omega]
    exact hit

theorem simpleWin (bad : ¬ ∃ f, IsPositionalNash G f) (hσ : Legal G σ) :
    ∃ i ρ n, ¬ Wins G i (play G σ) ∧ IsDeviation G σ i ρ ∧
      ρ n ∈ G.target i ∧ SimpleTo ρ n := by
  classical
  have spoil : ∃ i, ¬ Wins G i (play G σ) ∧
      ∃ n ρ, IsDeviation G σ i ρ ∧ ρ n ∈ G.target i := by
    by_contra h
    apply bad
    refine ⟨σ, hσ, ?_⟩
    rintro j lose τ hd ⟨n, hit⟩
    exact h ⟨j, lose, n, τ, hd, hit⟩
  obtain ⟨j, lose, ex⟩ := spoil
  obtain ⟨τ, hd, hit⟩ := Nat.find_spec ex
  refine ⟨j, τ, Nat.find ex, lose, hd, hit, ?_⟩
  intro a b hab hbn he
  obtain ⟨t, lt, h⟩ := shorter hd hit hab hbn he
  exact Nat.find_min ex lt h

/-- Safety asks only for one infinite legal play missing the target. -/
def Safe (G : Game m k) (i : Fin k) (x : Fin m) : Prop :=
  ∃ τ : ℕ → Fin m, τ 0 = x ∧ ∀ t, G.E (τ t) (τ (t + 1)) ∧ τ t ∉ G.target i

theorem Safe.miss (h : Safe G i v) : v ∉ G.target i := by
  obtain ⟨τ, h0, hs⟩ := h
  rw [← h0]
  exact (hs 0).2

theorem Safe.step (h : Safe G i v) : ∃ w, G.E v w ∧ Safe G i w := by
  obtain ⟨τ, h0, hs⟩ := h
  rw [← h0]
  exact ⟨τ 1, (hs 0).1, fun t => τ (t + 1), rfl, fun t => hs (t + 1)⟩

/-- Against a fixed profile even a deviating player cannot win from here. -/
def Blocked (G : Game m k) (σ : Fin m → Fin m) (i : Fin k) (x : Fin m) : Prop :=
  ∀ τ : ℕ → Fin m, τ 0 = x →
    (∀ t, G.E (τ t) (τ (t + 1)) ∧ (G.owner (τ t) ≠ i → τ (t + 1) = σ (τ t))) →
    ¬ Wins G i τ

theorem Blocked.step (h : Blocked G σ i v) (e : G.E v w)
    (follow : G.owner v ≠ i → w = σ v) : Blocked G σ i w := by
  rintro τ h0 hs ⟨t, hit⟩
  let π : ℕ → Fin m
    | 0 => v
    | n + 1 => τ n
  refine h π rfl ?_ ⟨t + 1, hit⟩
  intro n
  cases n with
  | zero =>
    change G.E v (τ 0) ∧ (G.owner v ≠ i → τ 0 = σ v)
    rw [h0]
    exact ⟨e, follow⟩
  | succ n => exact hs n

theorem Blocked.safe (h : Blocked G σ i v) (hσ : Legal G σ) : Safe G i v := by
  let τ := fun t : ℕ => σ^[t] v
  have hs (t : ℕ) : τ (t + 1) = σ (τ t) := Function.iterate_succ_apply' σ t v
  have edge (t : ℕ) : G.E (τ t) (τ (t + 1)) := by
    rw [hs]
    exact hσ _
  have lose := h τ rfl (fun t => ⟨edge t, fun _ => hs t⟩)
  exact ⟨τ, rfl, fun t => ⟨edge t, fun hit => lose ⟨t, hit⟩⟩⟩

/-- A finite walk that leaves a set crosses its boundary at some step. -/
theorem crossing {P : Fin m → Prop} {n : ℕ} (start : P (ρ 0)) (out : ¬ P (ρ n)) :
    ∃ a < n, P (ρ a) ∧ ¬ P (ρ (a + 1)) := by
  induction n with
  | zero => exact (out start).elim
  | succ n ih =>
    by_cases h : P (ρ n)
    · exact ⟨n, Nat.lt_succ_self _, h, out⟩
    · obtain ⟨a, ha, h1, h2⟩ := ih h
      exact ⟨a, Nat.lt_succ_of_lt ha, h1, h2⟩

end SevenVertices

namespace SevenVertices

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ} {G : Game m k} {v w : Fin m}

noncomputable def edges (G : Game m k) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter (fun e => G.E e.1 e.2)

theorem memEdges {e : Fin m × Fin m} : e ∈ edges G ↔ G.E e.1 e.2 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))

structure Critical (G : Game m k) : Prop where
  bad : ¬ ∃ f, IsPositionalNash G f
  smaller : ∀ H : Game m k, edges H ⊂ edges G → ∃ f, IsPositionalNash H f

theorem minimize (bad : ¬ ∃ f, IsPositionalNash G f) :
    ∃ H : Game m k, Critical H := by
  classical
  have ex : ∃ n, ∃ H : Game m k, (edges H).card = n ∧ ¬ ∃ f, IsPositionalNash H f :=
    ⟨_, G, rfl, bad⟩
  obtain ⟨H, size, h⟩ := Nat.find_spec ex
  refine ⟨H, h, ?_⟩
  intro K sub
  by_contra hk
  have lt := Finset.card_lt_card sub
  rw [size] at lt
  exact Nat.find_min ex lt ⟨K, rfl, hk⟩

/-- Restrict the choices at v. A profitable deviation must leave the region
blocked in the restricted game. The crossing is a removed move of its owner.
Following the restricted profile instead gives a safe retained successor. -/
theorem Critical.cut (c : Critical G) (keep : Fin m → Prop)
    (yes : ∃ w, G.E v w ∧ keep w) (no : ∃ w, G.E v w ∧ ¬ keep w) :
    (∃ w, keep w ∧ Safe G (G.owner v) w) ∧
    ∃ ρ : ℕ → Fin m, ∃ n a : ℕ, ρ 0 = G.start ∧
      (∀ t, G.E (ρ t) (ρ (t + 1))) ∧ SimpleTo ρ n ∧
      ρ n ∈ G.target (G.owner v) ∧ a < n ∧ ρ a = v ∧ ¬ keep (ρ (a + 1)) := by
  classical
  let H : Game m k := { G with
    E := fun x y => G.E x y ∧ (x = v → keep y)
    hasSucc := by
      intro x
      by_cases eq : x = v
      · subst x
        obtain ⟨y, e, h⟩ := yes
        exact ⟨y, e, fun _ => h⟩
      · obtain ⟨y, e⟩ := G.hasSucc x
        exact ⟨y, e, fun h => (eq h).elim⟩ }
  have sub : edges H ⊂ edges G := by
    constructor
    · intro e he
      exact memEdges.mpr (memEdges.mp he).1
    · obtain ⟨y, e, hy⟩ := no
      intro h
      have hv : (v, y) ∈ edges G := memEdges.mpr e
      exact hy ((memEdges.mp (h hv)).2 rfl)
  obtain ⟨σ, eq⟩ := c.smaller H sub
  have legal : Legal G σ := fun x => (eq.1 x).1
  obtain ⟨i, ρ, n, lose, hd, hit, simple⟩ := simpleWin c.bad legal
  have start : Blocked H σ i (ρ 0) := by
    rw [hd.1]
    exact fun τ h0 hs => eq.2 i lose τ ⟨h0, hs⟩
  have out : ¬ Blocked H σ i (ρ n) := fun h => (h.safe eq.1).miss hit
  obtain ⟨a, lt, ha, hb⟩ := crossing (P := Blocked H σ i) (ρ := ρ) start out
  have removed : ¬ H.E (ρ a) (ρ (a + 1)) :=
    fun e => hb (ha.step e (hd.2 a).2)
  have atV : ρ a = v := by
    by_contra ne
    exact removed ⟨(hd.2 a).1, fun e => (ne e).elim⟩
  have own : G.owner v = i := by
    rw [← atV]
    by_contra ne
    apply removed
    rw [(hd.2 a).2 ne]
    exact eq.1 _
  subst i
  refine ⟨?_, ρ, n, a, hd.1, fun t => (hd.2 t).1, simple, hit, lt, atV, ?_⟩
  · rw [atV] at ha
    have safe := (ha.step (eq.1 v) (fun _ => rfl)).safe eq.1
    obtain ⟨τ, h0, hs⟩ := safe
    exact ⟨σ v, (eq.1 v).2 rfl, τ, h0, fun t => ⟨(hs t).1.1, (hs t).2⟩⟩
  · exact fun h => removed ⟨(hd.2 a).1, fun _ => h⟩

theorem Critical.successor (c : Critical G) (b : Branch G v) (e : G.E v w) :
    Safe G (G.owner v) w := by
  obtain ⟨z, eq, safe⟩ := (c.cut (fun z => z = w) ⟨w, e, rfl⟩ (b w)).1
  exact eq ▸ safe

theorem Critical.witness (c : Critical G) (b : Branch G v) (e : G.E v w) :
    ∃ ρ : ℕ → Fin m, ∃ n a : ℕ, ρ 0 = G.start ∧
      (∀ t, G.E (ρ t) (ρ (t + 1))) ∧ SimpleTo ρ n ∧
      ρ n ∈ G.target (G.owner v) ∧ a + 1 < n ∧ ρ a = v ∧ ρ (a + 1) = w := by
  obtain ⟨ρ, n, a, h0, step, simple, hit, lt, hv, h⟩ :=
    (c.cut (fun z => z ≠ w) (b w) ⟨w, e, fun ne => ne rfl⟩).2
  have hw : ρ (a + 1) = w := Classical.byContradiction h
  have ne : a + 1 ≠ n := by
    intro he
    rw [← he, hw] at hit
    exact (c.successor b e).miss hit
  exact ⟨ρ, n, a, h0, step, simple, hit, by omega, hv, hw⟩

end SevenVertices

namespace SevenVertices

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ} {G : Game m k} {f : Fin m → Fin m} {i : Fin k}
  {x y : Fin m}

def OnOrbit (G : Game m k) (f : Fin m → Fin m) (x : Fin m) : Prop :=
  ∃ n, play G f n = x

theorem nextPlay (G : Game m k) (f : Fin m → Fin m) (n : ℕ) :
    play G f (n + 1) = f (play G f n) :=
  Function.iterate_succ_apply' f n G.start

theorem onStart (G : Game m k) (f : Fin m → Fin m) : OnOrbit G f G.start :=
  ⟨0, rfl⟩

theorem OnOrbit.next (h : OnOrbit G f x) : OnOrbit G f (f x) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, nextPlay G f n⟩

theorem OnOrbit.safe (h : OnOrbit G f x) (hf : Legal G f)
    (lose : ¬ Wins G i (play G f)) : Safe G i x := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun t => play G f (n + t), rfl, fun t => ⟨?_, fun hit => lose ⟨n + t, hit⟩⟩⟩
  change G.E (play G f (n + t)) (play G f (n + t + 1))
  rw [nextPlay]
  exact hf _

theorem Critical.ownMove (c : Critical G) (h : Safe G (G.owner x) x)
    (e : G.E x y) : Safe G (G.owner x) y := by
  by_cases b : Branch G x
  · exact c.successor b e
  obtain ⟨z, ez, hz⟩ := h.step
  by_cases eq : z = y
  · exact eq ▸ hz
  apply False.elim
  apply b
  intro u
  by_cases h' : y = u
  · exact ⟨z, ez, fun he => eq (he.trans h'.symm)⟩
  · exact ⟨y, e, h'⟩

/-- A move preserves safety for all players losing on the given orbit. -/
def Guards (G : Game m k) (f : Fin m → Fin m) (x y : Fin m) : Prop :=
  ∀ i, ¬ Wins G i (play G f) → Safe G i x → Safe G i y

theorem Critical.conflict (c : Critical G) (hf : Legal G f) :
    ∃ z, ¬ OnOrbit G f z ∧ ∀ u, G.E z u → ¬ Guards G f z u := by
  classical
  by_contra no
  have choices : ∀ x, ∃ y, G.E x y ∧ (OnOrbit G f x → y = f x) ∧ Guards G f x y := by
    intro x
    by_cases onPath : OnOrbit G f x
    · exact ⟨f x, hf x, fun _ => rfl, fun _ lose _ => onPath.next.safe hf lose⟩
    by_contra none
    exact no ⟨x, onPath, fun y e good =>
      none ⟨y, e, fun h => (onPath h).elim, good⟩⟩
  let g := fun x => Classical.choose (choices x)
  have spec (x : Fin m) : G.E x (g x) ∧ (OnOrbit G f x → g x = f x) ∧ Guards G f x (g x) :=
    Classical.choose_spec (choices x)
  have same (n : ℕ) : play G g n = play G f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [nextPlay, nextPlay, ih]
      exact (spec _).2.1 ⟨n, rfl⟩
  apply c.bad
  refine ⟨g, fun x => (spec x).1, ?_⟩
  rintro j lose ρ hd ⟨n, hit⟩
  have lost : ¬ Wins G j (play G f) := by
    rintro ⟨t, ht⟩
    exact lose ⟨t, (same t).symm ▸ ht⟩
  have inv (t : ℕ) : Safe G j (ρ t) := by
    induction t with
    | zero =>
      rw [hd.1]
      exact (onStart G f).safe hf lost
    | succ t ih =>
      by_cases own : G.owner (ρ t) = j
      · rw [← own] at ih ⊢
        exact c.ownMove ih (hd.2 t).1
      · rw [(hd.2 t).2 own]
        exact (spec _).2.2 j lost ih
  exact (inv n).miss hit

theorem unguarded (hf : Legal G f) (h : ¬ Guards G f x y) :
    ¬ OnOrbit G f y ∧ ∃ i, Safe G i x ∧ ¬ Safe G i y := by
  constructor
  · exact fun onPath => h fun _ lose _ => onPath.safe hf lose
  · by_contra no
    apply h
    intro j _ safe
    by_contra out
    exact no ⟨j, safe, out⟩

/-- The obstruction is a branch off the orbit, with two distinct successors
also off the orbit. Neither can be the branch itself. -/
theorem Critical.omitted (c : Critical G) (hf : Legal G f) :
    ∃ z u w, Branch G z ∧ ¬ OnOrbit G f z ∧ ¬ OnOrbit G f u ∧ ¬ OnOrbit G f w ∧
      z ≠ u ∧ z ≠ w ∧ u ≠ w := by
  obtain ⟨z, hz, h⟩ := c.conflict hf
  have diff (y : Fin m) (e : G.E z y) : z ≠ y := by
    intro he
    subst y
    exact h z e (fun _ _ safe => safe)
  obtain ⟨u, eu⟩ := G.hasSucc z
  obtain ⟨hu, j, safe, out⟩ := unguarded hf (h u eu)
  obtain ⟨w, ew, sw⟩ := safe.step
  have ne : u ≠ w := fun he => out (he.symm ▸ sw)
  have b : Branch G z := by
    intro x
    by_cases eq : w = x
    · exact ⟨u, eu, fun he => ne (he.trans eq.symm)⟩
    · exact ⟨w, ew, eq⟩
  exact ⟨z, u, w, b, hz, hu, (unguarded hf (h w ew)).1, diff u eu, diff w ew, ne⟩

end SevenVertices

namespace SevenVertices

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ} {G : Game m k} {f : Fin m → Fin m} {v w u y : Fin m}

theorem Critical.orbitBound (c : Critical G) (small : m ≤ 7) (hf : Legal G f)
    (L : List (Fin m)) (nd : L.Nodup) (onList : ∀ x ∈ L, OnOrbit G f x) :
    L.length ≤ 4 := by
  obtain ⟨z, a, b, _, hz, ha, hb, za, zb, ab⟩ := c.omitted hf
  have nz : z ∉ L := fun h => hz (onList z h)
  have na : a ∉ L := fun h => ha (onList a h)
  have nb : b ∉ L := fun h => hb (onList b h)
  have allDiff : (z :: a :: b :: L).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨za, zb, nz⟩, ⟨ab, na⟩, nb, nd⟩
  have bound := allDiff.length_le_card
  rw [Fintype.card_fin] at bound
  change L.length + 1 + 1 + 1 ≤ m at bound
  omega

/-- A simple path of five vertices would fit on a single positional orbit. -/
theorem Critical.noFive (c : Critical G) (small : m ≤ 7)
    (sv : G.E G.start v) (vw : G.E v w) (wu : G.E w u) (uy : G.E u y)
    (vs : v ≠ G.start) (ws : w ≠ G.start) (wv : w ≠ v)
    (us : u ≠ G.start) (uv : u ≠ v) (uw : u ≠ w)
    (ys : y ≠ G.start) (yv : y ≠ v) (yw : y ≠ w) (yu : y ≠ u) : False := by
  let f (x : Fin m) := if x = G.start then v else if x = v then w else
    if x = w then u else if x = u then y else Classical.choose (G.hasSucc x)
  have legal : Legal G f := by
    intro x
    unfold f
    split
    next h => exact h.symm ▸ sv
    split
    next h => exact h.symm ▸ vw
    split
    next h => exact h.symm ▸ wu
    split
    next h => exact h.symm ▸ uy
    · exact Classical.choose_spec (G.hasSucc x)
  have hs := onStart G f
  have hv : OnOrbit G f v := by simpa [f] using hs.next
  have hw : OnOrbit G f w := by simpa [f, vs] using hv.next
  have hu : OnOrbit G f u := by simpa [f, ws, wv] using hw.next
  have hy : OnOrbit G f y := by
    simpa [f, us, uv, uw] using hu.next
  have nd : [y, u, w, v, G.start].Nodup := by
    simp [vs, ws, wv, us, uv, uw, ys, yv, yw, yu]
  have bound := c.orbitBound small legal _ nd (by
    intro x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact hy
    · exact hu
    · exact hw
    · exact hv
    · exact hs)
  exact (by decide : ¬ 5 ≤ 4) bound

theorem Critical.short (c : Critical G) (small : m ≤ 7) {ρ : ℕ → Fin m} {n : ℕ}
    (h0 : ρ 0 = G.start) (step : ∀ t, G.E (ρ t) (ρ (t + 1))) (simple : SimpleTo ρ n) :
    n ≤ 3 := by
  by_contra h
  have ne (a b : ℕ) (hab : a < b) (hbn : b ≤ 4) : ρ b ≠ ρ a :=
    (simple a b hab (by omega)).symm
  have ns (b : ℕ) (hb : 0 < b) (hbn : b ≤ 4) : ρ b ≠ G.start := by
    rw [← h0]
    exact ne 0 b hb hbn
  have sv : G.E G.start (ρ 1) := h0 ▸ step 0
  exact c.noFive small sv (step 1) (step 2) (step 3)
    (ns 1 (by decide) (by decide))
    (ns 2 (by decide) (by decide)) (ne 1 2 (by decide) (by decide))
    (ns 3 (by decide) (by decide)) (ne 1 3 (by decide) (by decide)) (ne 2 3 (by decide) (by decide))
    (ns 4 (by decide) (by decide)) (ne 1 4 (by decide) (by decide))
    (ne 2 4 (by decide) (by decide)) (ne 3 4 (by decide) (by decide))

end SevenVertices

namespace SevenVertices

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ} {G : Game m k} {v w : Fin m}

/-- For an edge out of a branch other than the start, record the consequences
of having exactly four vertices in its simple winning path. -/
structure Link (G : Game m k) (v w : Fin m) : Prop where
  entry : G.E G.start v
  away : w ≠ G.start
  distinct : w ≠ v
  branch : Branch G w
  finish : ∃ x, G.E w x ∧ x ∈ G.target (G.owner v) ∧ x ≠ G.start ∧ x ≠ v ∧ x ≠ w

theorem Critical.link (c : Critical G) (small : m ≤ 7) (b : Branch G v)
    (vs : v ≠ G.start) (e : G.E v w) : Link G v w := by
  obtain ⟨ρ, n, a, h0, step, simple, hit, lt, hv, hw⟩ := c.witness b e
  have bound := c.short small h0 step simple
  have pos : a ≠ 0 := by
    intro eq
    subst a
    exact vs (hv.symm.trans h0)
  have ha : a = 1 := by omega
  have hn : n = 3 := by omega
  subst a
  subst n
  change ρ 2 = w at hw
  have sv : G.E G.start v := by
    rw [← h0, ← hv]
    exact step 0
  have wx : G.E w (ρ 3) := by
    rw [← hw]
    exact step 2
  have bw : Branch G w := by
    obtain ⟨z, wz, safe⟩ := (c.successor b e).step
    have ne : z ≠ ρ 3 := fun he => safe.miss (he.symm ▸ hit)
    intro y
    by_cases eq : ρ 3 = y
    · exact ⟨z, wz, fun h => ne (h.trans eq.symm)⟩
    · exact ⟨ρ 3, wx, eq⟩
  refine ⟨sv, ?_, ?_, bw, ρ 3, wx, hit, ?_, ?_, ?_⟩
  · rw [← hw, ← h0]
    exact (simple 0 2 (by decide) (by decide)).symm
  · rw [← hw, ← hv]
    exact (simple 1 2 (by decide) (by decide)).symm
  · rw [← h0]
    exact (simple 0 3 (by decide) (by decide)).symm
  · rw [← hv]
    exact (simple 1 3 (by decide) (by decide)).symm
  · rw [← hw]
    exact (simple 2 3 (by decide) (by decide)).symm

/-- On a reverse edge the owner of w could move directly to the only
possible last vertex of the winning path through a different move. -/
theorem Critical.noReverse (c : Critical G) (small : m ≤ 7)
    (vs : v ≠ G.start) (vw : G.E v w) (p : Link G v w) : ¬ G.E w v := by
  intro wv
  obtain ⟨u, wu, uv⟩ := p.branch v
  have q := c.link small p.branch p.away wu
  obtain ⟨y, uy, hit, ys, yw, yu⟩ := q.finish
  have yv : y ≠ v := fun he => (c.successor p.branch wv).miss (he ▸ hit)
  exact c.noFive small p.entry vw wu uy vs p.away p.distinct
    q.away uv q.distinct ys yv yw yu

theorem Critical.impossible (c : Critical G) (small : m ≤ 7) : False := by
  let f := fun x => Classical.choose (G.hasSucc x)
  have hf : Legal G f := fun x => Classical.choose_spec (G.hasSucc x)
  obtain ⟨v, _, _, bv, off, _⟩ := c.omitted hf
  have vs : v ≠ G.start := fun he => off (he.symm ▸ onStart G f)
  obtain ⟨w, vw⟩ := G.hasSucc v
  have p := c.link small bv vs vw
  obtain ⟨u, wu, uv⟩ := p.branch v
  have q := c.link small p.branch p.away wu
  obtain ⟨y, uy, yv⟩ := q.branch v
  have r := c.link small q.branch q.away uy
  have yw : y ≠ w := fun he => c.noReverse small p.away wu q (he ▸ uy)
  exact c.noFive small p.entry vw wu uy vs p.away p.distinct
    q.away uv q.distinct r.away yv yw r.distinct

end SevenVertices

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R4.H1 := by
  intro m k G small
  by_contra bad
  obtain ⟨H, c⟩ := SevenVertices.minimize bad
  exact c.impossible small
