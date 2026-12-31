import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3_H1_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H2.R1.H1.R3.H1.R1.H1
-- Credit: @ErwinTxp
-- Adapted from our proof for the cubic branch (Erdos64.erdos_64.R3.H2.R3.H1.R1.H1.R1.H1.R1.H1),
-- with a new certificate for eleven vertices, allowing the added degree-two vertex as root.
-- Related computational results for small graphs: Ducoffe and Dumitru
-- (arXiv 2609.28594). Here we allow one low-degree vertex, and check
-- only a search over rearrangements of the prefix of a longest path.
-- A longest path with one endpoint fixed. A node records a reordering of
-- its initial segment and two labels that may be skipped when selecting a
-- new neighbour of the free endpoint. Each leaf exhibits a square or octagon.
open SimpleGraph Finset
namespace PathPrefix

abbrev Chords := List (ℕ × ℕ)

def edge (E : Chords) (i j : ℕ) : Bool :=
  decide (j = i+1 ∨ i = j+1 ∨ (i,j) ∈ E ∨ (j,i) ∈ E)

def links (E : Chords) (z : ℕ) : ℕ → List ℕ → Bool
  | x, [] => edge E x z
  | x, y::ys => edge E x y && links E z y ys

def clean (n : ℕ) (xs : List ℕ) : Bool :=
  decide xs.Nodup && xs.all (fun i => decide (i < n))

inductive Plan
  | ring (a b : ℕ) (xs : List ℕ)
  | step (x : ℕ) (xs : List ℕ) (u v : ℕ) (choices : List Plan)

def verify (cap : ℕ) : ℕ → Chords → ℕ → Plan → Bool
  | 0, _, _, _ => false
  | _+1, E, m, .ring a b xs =>
    (xs.length == 2 || xs.length == 6) &&
    clean (m+1) (b :: (xs ++ [a])) && edge E a b && links E a b xs
  | d+1, E, m, .step x xs u v children =>
    (xs.length + 1 == m) && clean m (x :: xs) && links E m x xs &&
      (List.range cap).all fun y =>
        y == x || y == u || y == v ||
          verify cap d ((x,y)::E) (max m y) (children[y]?.getD (.ring 0 0 []))

variable {V : Type} {G : SimpleGraph V} {s r : V} {p : G.Walk s r}
  {E : Chords} {m x z : ℕ}

def Realized (p : G.Walk s r) (E : Chords) :=
  ∀ e ∈ E, G.Adj (p.getVert e.1) (p.getVert e.2)

def Target (G : SimpleGraph V) :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma actual (he : Realized p E) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : edge E i j) : G.Adj (p.getVert i) (p.getVert j) := by
  rcases of_decide_eq_true h with rfl | rfl | hit | hit
  · exact p.adj_getVert_succ hj
  · exact (p.adj_getVert_succ hi).symm
  · exact he (i,j) hit
  · exact (he (j,i) hit).symm

lemma prepend (he : Realized p E) (hz : z ≤ p.length) {t : V} (tail : G.Walk (p.getVert z) t)
    {xs : List ℕ} (h : links E z x xs) (lim : ∀ i ∈ x :: xs, i ≤ p.length) :
    ∃ q : G.Walk (p.getVert x) t,
      q.support = (x :: xs).map p.getVert ++ tail.support := by
  induction xs generalizing x with
  | nil =>
    exact ⟨.cons (actual he (lim x (by simp)) hz h) tail, rfl⟩
  | cons y ys ih =>
    simp only [links, Bool.and_eq_true] at h
    obtain ⟨q,hq⟩ := ih h.2 (fun i hi => lim i (List.mem_cons_of_mem _ hi))
    exact ⟨.cons (actual he (lim _ (by simp)) (lim y (by simp)) h.1) q,
      by simp only [Walk.support_cons, hq, List.map_cons, List.cons_append]⟩

lemma clean_spec {xs : List ℕ} {k : ℕ} (hp : p.IsPath) (h : clean k xs)
    (hm : k ≤ p.length + 1) :
    (xs.map p.getVert).Nodup ∧ ∀ i ∈ xs, i < k := by
  simp only [clean, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨List.Nodup.map_on ?_ h.1, h.2⟩
  intro a ha b hb eq
  have := h.2 a ha
  have := h.2 b hb
  exact hp.getVert_injOn (by change a ≤ _; omega) (by change b ≤ _; omega) eq

lemma ring_sound (he : Realized p E) (hp : p.IsPath) (hm : m ≤ p.length)
    {a b : ℕ} {xs : List ℕ}
    (size : xs.length = 2 ∨ xs.length = 6)
    (uniq : clean (m+1) (b :: (xs ++ [a])))
    (ab : edge E a b) (rest : links E a b xs) : Target G := by
  obtain ⟨nodup,lim⟩ := clean_spec hp uniq (by omega)
  have la : a ≤ p.length := by have := lim a (by simp); omega
  have lb : b ≤ p.length := by have := lim b (by simp); omega
  obtain ⟨q, hq⟩ := prepend he la (.nil : G.Walk (p.getVert a) (p.getVert a)) rest
    (fun i hi => by
      have := lim i (by simp at hi ⊢; tauto)
      omega)
  have path : q.IsPath := by
    rw [Walk.isPath_def, hq]
    simpa using nodup
  have len := q.length_support
  rw [hq, List.length_append, List.length_map, List.length_cons] at len
  have l : q.length = xs.length + 1 := by simpa [eq_comm] using len
  obtain ⟨k, hk, hlen⟩ : ∃ k : ℕ, 2 ≤ k ∧ q.length + 1 = 2^k := by
    rcases size with eq | eq
    · exact ⟨2, le_rfl, by omega⟩
    · exact ⟨3, by decide, by omega⟩
  refine ⟨k, _, .cons (actual he la lb ab) q, hk,
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, hlen⟩
  · simpa using path
  · rw [Walk.length_cons]; omega

lemma reroute (he : Realized p E) (hp : p.IsPath) (hm : m ≤ p.length)
    {xs : List ℕ} (len : xs.length + 1 = m) (uniq : clean m (x :: xs))
    (arc : links E m x xs) :
    ∃ q : G.Walk (p.getVert x) r, q.IsPath ∧ q.length = p.length ∧
      ∀ v ∈ q.support, v ∈ p.support := by
  obtain ⟨nodup, lim⟩ := clean_spec hp uniq (by omega)
  obtain ⟨q,hq⟩ := prepend he hm (p.drop m) arc
    (fun i hi => le_trans (le_of_lt (lim i hi)) hm)
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, hq]
    apply nodup.append (hp.drop m).support_nodup
    apply List.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,eq,hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
    rw [Walk.drop_getVert] at eq
    rw [Walk.drop_length] at hj
    have hi' := lim i hi
    have same := hp.getVert_injOn (show m+j ≤ p.length by omega)
      (show i ≤ p.length by omega) eq
    omega
  · have hy := q.length_support
    rw [hq, List.length_append, List.length_map, List.length_cons, Walk.length_support,
      Walk.drop_length] at hy
    omega
  · rw [hq]
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact p.getVert_mem_support i
    · obtain ⟨i,rfl,_⟩ := Walk.mem_support_iff_exists_getVert.mp h
      rw [Walk.drop_getVert]
      exact p.getVert_mem_support _

variable [Fintype V] [DecidableRel G.Adj]

lemma extend_or_chord
    (deg : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (hp : p.IsPath) (top : ∀ w (q : G.Walk w r), q.IsPath → q.length ≤ p.length)
    (he : Realized p E) (hm : m ≤ p.length) (u v : ℕ)
    {xs : List ℕ} (len : xs.length + 1 = m) (uniq : clean m (x :: xs))
    (arc : links E m x xs) :
    ∃ y, y ≤ p.length ∧ y ≠ x ∧ y ≠ u ∧ y ≠ v ∧ G.Adj (p.getVert x) (p.getVert y) := by
  classical
  obtain ⟨q, hq, size, incl⟩ := reroute he hp hm len uniq arc
  have hx := (clean_spec hp uniq (by omega)).2 x (by simp)
  have neq : p.getVert x ≠ r := by
    intro eq
    have := hp.getVert_injOn (show x ≤ p.length by omega) (le_refl p.length)
      (eq.trans p.getVert_length.symm)
    omega
  let skip : Finset V := {p.getVert u, p.getVert v}
  have small : skip.card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  have rich : skip.card < (G.neighborFinset (p.getVert x)).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt small (deg _ neq)
  obtain ⟨w, hw, fresh⟩ := exists_mem_notMem_of_card_lt_card rich
  have adj := (G.mem_neighborFinset _ _).mp hw
  have occurs : w ∈ q.support := by
    by_contra absent
    have mx := top w (.cons adj.symm q) (hq.cons absent)
    rw [Walk.length_cons] at mx
    omega
  obtain ⟨y,rfl,hy⟩ := Walk.mem_support_iff_exists_getVert.mp (incl w occurs)
  refine ⟨y,hy,?_,?_,?_,adj⟩
  · rintro rfl; exact adj.ne rfl
  · rintro rfl; exact fresh (by simp [skip])
  · rintro rfl; exact fresh (by simp [skip])

lemma verify_sound
    (deg : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (hp : p.IsPath) (top : ∀ w (q : G.Walk w r), q.IsPath → q.length ≤ p.length)
    {cap : ℕ} (hc : p.length < cap) (depth : ℕ) (cert : Plan)
    (he : Realized p E) (hm : m ≤ p.length)
    (ok : verify cap depth E m cert) : Target G := by
  induction depth generalizing E m cert with
  | zero => simp [verify] at ok
  | succ d ih =>
    cases cert with
    | ring a b xs =>
      simp only [verify, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      exact ring_sound he hp hm ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
    | step x xs u v kids =>
      simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, beq_iff_eq] at ok
      obtain ⟨y,hy,yx,yu,yv,adj⟩ := extend_or_chord deg hp top he hm u v
        ok.1.1.1 ok.1.1.2 ok.1.2
      have next := ok.2 y (lt_of_le_of_lt hy hc)
      have accept := next.resolve_left (by tauto)
      refine ih _ ?_ (max_le hm hy) accept
      intro e mem
      rcases List.mem_cons.mp mem with rfl | t
      · exact adj
      · exact he e t

/-- A single vertex, chosen as the fixed end, is allowed to have degree below three. -/
lemma force {cap depth : ℕ} (cert : Plan) (ok : verify cap depth [] 1 cert)
    (r : V) (start : 0 < G.degree r) (deg : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (n : Fintype.card V ≤ cap) : Target G := by
  classical
  let L := fun k : ℕ => ∃ (w : V) (p : G.Walk w r), p.IsPath ∧ p.length = k
  obtain ⟨v,rv⟩ := (G.degree_pos_iff_exists_adj r).mp start
  have one : L 1 := ⟨v,.cons rv.symm .nil, by simp [Walk.isPath_def,rv.ne.symm],rfl⟩
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨u,p,hp,e⟩ := Nat.findGreatest_spec pos one
  have top (w) (q : G.Walk w r) (hq : q.IsPath) : q.length ≤ p.length := by
    rw [e]
    exact le_of_not_gt fun lt =>
      Nat.findGreatest_is_greatest lt hq.length_lt.le ⟨w,q,hq,rfl⟩
  obtain ⟨w,q,hq,f⟩ := one
  exact verify_sound deg hp top (hp.length_lt.trans_le n) depth cert
    (fun e mem => by simp at mem) (f ▸ top w q hq) ok

/-- A placeholder at the three indices that the degree argument excludes. -/
def skip : Plan := .ring 0 0 []


def plan11 : Plan :=
  .step 0 [] 1 1 [
  skip, skip, .step 0 [1] 1 2 [
    skip, skip, skip, .ring 3 0 [1,2], .ring 4 0 [2,3], .step 1 [0,2,3,4] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [0,5], .ring 5 1 [2,0], .ring 6 1 [0,5], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [2,0,5,6,7,8], .ring 10 1 [0,5,6,7,8,9]]
    , .step 1 [0,2,3,4,5] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,6], .ring 6 1 [2,0], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .step 8 [7,6,5,4,3,2,0,1] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,1], .ring 3 8 [9,1,0,6,5,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,1,2,3,4,5], skip, skip, skip, .ring 10 8 [7,6,0,2,1,9]]
      , .ring 10 1 [2,0,6,7,8,9]]
    , .ring 7 0 [1,2,3,4,5,6], .ring 8 0 [2,3,4,5,6,7], .step 1 [0,2,3,4,5,6,7,8] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [2,0,9,8,7,6], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,5,4,3,2], .ring 1 8 [7,6], .ring 2 8 [9,0], .ring 3 8 [9,0,1,6,5,4], .ring 4 8 [7,6,1,0,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0,2,3,4,5], skip, skip, skip, .ring 10 8 [7,6,1,2,0,9]]
      , .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [0,9], .ring 9 1 [2,0], .ring 10 1 [0,9]]
    , .step 1 [0,2,3,4,5,6,7,8,9] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,10,9,8,7,6], .ring 6 1 [2,0,10,9,8,7], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [0,10], .ring 10 1 [2,0]]
    ]
  , .ring 3 0 [1,2], .step 0 [1,2,3] 1 4 [
    skip, skip, .ring 2 0 [4,3], .ring 3 0 [1,2], skip, .step 3 [2,1,0,4] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
    , .ring 6 0 [4,5], .ring 7 0 [1,2,3,4,5,6], .step 3 [2,1,0,4,5,6,7] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [2,1,0,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .step 2 [1,0,8,7,6,5,4,3] 1 3 [
        .ring 0 2 [3,4], skip, skip, skip, .ring 4 2 [1,0], .ring 5 2 [3,4], .ring 6 2 [3,9,8,0,4,5], .ring 7 2 [1,0,4,3,9,8], .ring 8 2 [1,0], .ring 9 2 [3,4,5,6,7,8], .ring 10 2 [3,9]]
      , .ring 10 3 [4,5,6,7,8,9]]
    , .step 3 [2,1,0,4,5,6,7,8] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0,9,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .step 1 [2,3,8,7,6,5,4,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,4], .ring 4 1 [2,3], .ring 5 1 [0,4], .ring 6 1 [0,9,8,3,4,5], .ring 7 1 [2,3,4,0,9,8], .ring 8 1 [0,9], .ring 9 1 [0,4,5,6,7,8], .ring 10 1 [0,9]]
      , .ring 9 3 [4,0], .ring 10 3 [4,5,6,7,8,9]]
    , .ring 10 0 [4,5,6,7,8,9]]
  , .step 0 [1,2,3,4] 1 5 [
    skip, skip, .step 1 [0,2,3,4] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [0,5], .ring 5 1 [2,0], .ring 6 1 [0,5], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [2,0,5,6,7,8], .ring 10 1 [0,5,6,7,8,9]]
    , .ring 3 0 [1,2], .step 3 [2,1,0,4] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
    , skip, .step 4 [3,2,1,0,5] 3 5 [
      .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [4,2,1,0,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,0,1,2,3,4] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [7,6,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,4,3,2,1,0], skip, skip, skip, .ring 10 8 [7,6,0,5,4,9]]
      , .ring 10 4 [5,0,6,7,8,9]]
    , .ring 7 0 [5,6], .step 4 [3,2,1,0,5,6,7] 3 5 [
      .step 3 [2,1,0,4,5,6,7] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .ring 9 3 [4,0,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , .ring 1 4 [3,2], .ring 2 4 [5,6,7,8,0,1], skip, skip, skip, .ring 6 4 [3,2,1,0,8,7], .ring 7 4 [5,6], .ring 8 4 [5,0], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [8,0], .ring 2 7 [8,9,4,5,0,1], .ring 3 7 [6,5,0,8,9,4], .ring 4 7 [6,5], .ring 5 7 [8,0], skip, skip, skip, .ring 9 7 [8,0,1,2,3,4], .ring 10 7 [8,9]]
      , .ring 10 4 [3,2,1,0,8,9]]
    , .step 4 [3,2,1,0,5,6,7,8] 3 5 [
      .step 3 [2,1,0,4,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0], .ring 10 3 [4,5,6,7,8,9]]
      , .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,4,3,2,1], .ring 1 8 [9,0], .ring 2 8 [7,6,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [7,6], .ring 5 8 [7,6], .ring 6 8 [9,0,1,2,3,4], skip, skip, skip, .ring 10 8 [7,6,4,5,0,9]]
      , .ring 7 4 [5,6], .step 7 [6,5,0,1,2,3,4,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [6,5,4,8,9,0], .ring 2 7 [8,9,0,5,4,3], .ring 3 7 [8,4], .ring 4 7 [6,5], .ring 5 7 [8,4], skip, skip, skip, .ring 9 7 [8,4,3,2,1,0], .ring 10 7 [8,9]]
      , .ring 9 4 [5,0], .step 8 [7,6,5,4,3,2,1,0,9] 7 9 [
        .ring 0 8 [7,6,5,4,10,9], .ring 1 8 [9,0], .ring 2 8 [9,10,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [9,10], .ring 5 8 [7,6], .step 7 [8,6,5,4,3,2,1,0,9] 6 8 [
          .ring 0 7 [6,5], .ring 1 7 [6,5,4,10,9,0], .ring 2 7 [6,8,9,10,4,3], .ring 3 7 [6,5,0,9,10,4], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
        , skip, skip, skip, .ring 10 8 [9,0,1,2,3,4]]
      ]
    , .step 4 [3,2,1,0,5,6,7,8,9] 3 5 [
      .ring 0 4 [5,6,7,8,9,10], .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8,9] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,1,0,10,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .ring 6 4 [5,0,10,9,8,7], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,10,9], .step 8 [7,6,5,0,1,2,3,4,9] 7 9 [
        .ring 0 8 [9,10], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,10,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,5,0,10,9], .ring 5 8 [7,6], .step 7 [8,6,5,0,1,2,3,4,9] 6 8 [
          .ring 0 7 [6,5], .ring 1 7 [6,5,4,9,10,0], .ring 2 7 [6,8,9,10,0,1], .ring 3 7 [6,5,0,10,9,4], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
        , skip, skip, skip, .ring 10 8 [9,4,3,2,1,0]]
      , .ring 10 4 [5,0]]
    ]
  , .step 0 [1,2,3,4,5] 1 6 [
    skip, skip, .step 1 [0,2,3,4,5] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,6], .ring 6 1 [2,0], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .step 8 [7,6,5,4,3,2,0,1] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,1], .ring 3 8 [9,1,0,6,5,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,1,2,3,4,5], skip, skip, skip, .ring 10 8 [7,6,0,2,1,9]]
      , .ring 10 1 [2,0,6,7,8,9]]
    , .ring 3 0 [1,2], .ring 4 0 [6,5], .step 4 [3,2,1,0,5] 3 5 [
      .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [4,2,1,0,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,0,1,2,3,4] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [7,6,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,4,3,2,1,0], skip, skip, skip, .ring 10 8 [7,6,0,5,4,9]]
      , .ring 10 4 [5,0,6,7,8,9]]
    , skip, .ring 7 0 [1,2,3,4,5,6], .ring 8 0 [6,7], .step 5 [4,3,2,1,0,6,7,8] 4 6 [
      .step 4 [3,2,1,0,5,6,7,8] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
          .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8], .ring 10 3 [2,4,5,6,0,9]]
        , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .ring 9 4 [5,0], .ring 10 4 [5,0,6,7,8,9]]
      , .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
          .ring 0 8 [7,6], .ring 1 8 [9,0], .ring 2 8 [7,6,0,9,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0], skip, skip, skip, .ring 10 8 [7,6,5,3,4,9]]
        , .ring 10 4 [3,5,6,7,8,9]]
      , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [6,7], .ring 9 5 [6,0], .ring 10 5 [4,3,2,1,0,9]]
    , .step 5 [4,3,2,1,0,6,7,8,9] 4 6 [
      .step 1 [2,3,4,5,0,6,7,8,9] 0 2 [
        skip, skip, skip, .step 4 [3,2,1,0,5,6,7,8,9] 3 5 [
          .ring 0 4 [3,1], .ring 1 4 [3,2], .ring 2 4 [3,1], skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .ring 9 4 [3,1,0,6,7,8], .ring 10 4 [5,0]]
        , .ring 4 1 [0,5], .ring 5 1 [0,6], .ring 6 1 [0,5], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [0,10], .ring 10 1 [0,5,6,7,8,9]]
      , .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8,9] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .ring 9 4 [5,3,2,1,0,10], .ring 10 4 [3,5,6,7,8,9]]
      , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [6,7], .ring 9 5 [4,3,2,1,0,10], .ring 10 5 [6,0]]
    ]
  , .ring 7 0 [1,2,3,4,5,6], .step 0 [1,2,3,4,5,6,7] 1 8 [
    skip, skip, .ring 2 0 [8,7,6,5,4,3], .ring 3 0 [1,2], .step 3 [2,1,0,4,5,6,7] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [2,1,0,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .step 2 [1,0,8,7,6,5,4,3] 1 3 [
        .ring 0 2 [3,4], skip, skip, skip, .ring 4 2 [1,0], .ring 5 2 [3,4], .ring 6 2 [3,9,8,0,4,5], .ring 7 2 [1,0,4,3,9,8], .ring 8 2 [1,0], .ring 9 2 [3,4,5,6,7,8], .ring 10 2 [3,9]]
      , .ring 10 3 [4,5,6,7,8,9]]
    , .step 4 [3,2,1,0,5,6,7] 3 5 [
      .step 3 [2,1,0,4,5,6,7] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .ring 9 3 [4,0,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , .ring 1 4 [3,2], .ring 2 4 [5,6,7,8,0,1], skip, skip, skip, .ring 6 4 [3,2,1,0,8,7], .ring 7 4 [5,6], .ring 8 4 [5,0], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [8,0], .ring 2 7 [8,9,4,5,0,1], .ring 3 7 [6,5,0,8,9,4], .ring 4 7 [6,5], .ring 5 7 [8,0], skip, skip, skip, .ring 9 7 [8,0,1,2,3,4], .ring 10 7 [8,9]]
      , .ring 10 4 [3,2,1,0,8,9]]
    , .ring 6 0 [8,7], .ring 7 0 [1,2,3,4,5,6], skip, .step 7 [6,5,4,3,2,1,0,8] 6 8 [
      .ring 0 7 [8,9], .ring 1 7 [8,0], .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,8,7,2,3,4], .ring 6 1 [2,7], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8], .ring 10 1 [0,9]]
      , .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,7,3,4], .ring 6 1 [0,8,7,3,4,5], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8], .ring 10 1 [0,9]]
      , .ring 4 7 [6,5], .ring 5 7 [8,0,1,2,3,4], skip, skip, skip, .ring 9 7 [8,0], .ring 10 7 [8,9]]
    , .ring 10 0 [8,9]]
  , .step 0 [1,2,3,4,5,6,7,8] 1 9 [
    skip, skip, .step 1 [0,2,3,4,5,6,7,8] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [2,0,9,8,7,6], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,5,4,3,2], .ring 1 8 [7,6], .ring 2 8 [9,0], .ring 3 8 [9,0,1,6,5,4], .ring 4 8 [7,6,1,0,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0,2,3,4,5], skip, skip, skip, .ring 10 8 [7,6,1,2,0,9]]
      , .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [0,9], .ring 9 1 [2,0], .ring 10 1 [0,9]]
    , .ring 3 0 [1,2], .step 3 [2,1,0,4,5,6,7,8] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0,9,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .step 1 [2,3,8,7,6,5,4,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,4], .ring 4 1 [2,3], .ring 5 1 [0,4], .ring 6 1 [0,9,8,3,4,5], .ring 7 1 [2,3,4,0,9,8], .ring 8 1 [0,9], .ring 9 1 [0,4,5,6,7,8], .ring 10 1 [0,9]]
      , .ring 9 3 [4,0], .ring 10 3 [4,5,6,7,8,9]]
    , .step 4 [3,2,1,0,5,6,7,8] 3 5 [
      .step 3 [2,1,0,4,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0], .ring 10 3 [4,5,6,7,8,9]]
      , .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,4,3,2,1], .ring 1 8 [9,0], .ring 2 8 [7,6,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [7,6], .ring 5 8 [7,6], .ring 6 8 [9,0,1,2,3,4], skip, skip, skip, .ring 10 8 [7,6,4,5,0,9]]
      , .ring 7 4 [5,6], .step 7 [6,5,0,1,2,3,4,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [6,5,4,8,9,0], .ring 2 7 [8,9,0,5,4,3], .ring 3 7 [8,4], .ring 4 7 [6,5], .ring 5 7 [8,4], skip, skip, skip, .ring 9 7 [8,4,3,2,1,0], .ring 10 7 [8,9]]
      , .ring 9 4 [5,0], .step 8 [7,6,5,4,3,2,1,0,9] 7 9 [
        .ring 0 8 [7,6,5,4,10,9], .ring 1 8 [9,0], .ring 2 8 [9,10,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [9,10], .ring 5 8 [7,6], .step 7 [8,6,5,4,3,2,1,0,9] 6 8 [
          .ring 0 7 [6,5], .ring 1 7 [6,5,4,10,9,0], .ring 2 7 [6,8,9,10,4,3], .ring 3 7 [6,5,0,9,10,4], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
        , skip, skip, skip, .ring 10 8 [9,0,1,2,3,4]]
      ]
    , .step 5 [4,3,2,1,0,6,7,8] 4 6 [
      .step 4 [3,2,1,0,5,6,7,8] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
          .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8], .ring 10 3 [2,4,5,6,0,9]]
        , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .ring 9 4 [5,0], .ring 10 4 [5,0,6,7,8,9]]
      , .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
          .ring 0 8 [7,6], .ring 1 8 [9,0], .ring 2 8 [7,6,0,9,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0], skip, skip, skip, .ring 10 8 [7,6,5,3,4,9]]
        , .ring 10 4 [3,5,6,7,8,9]]
      , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [6,7], .ring 9 5 [6,0], .ring 10 5 [4,3,2,1,0,9]]
    , .ring 7 0 [9,8], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
      .ring 0 7 [8,9], .ring 1 7 [8,0], .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,8,7,2,3,4], .ring 6 1 [2,7], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8], .ring 10 1 [0,9]]
      , .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,7,3,4], .ring 6 1 [0,8,7,3,4,5], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8], .ring 10 1 [0,9]]
      , .ring 4 7 [6,5], .ring 5 7 [8,0,1,2,3,4], skip, skip, skip, .ring 9 7 [8,0], .ring 10 7 [8,9]]
    , skip, .step 8 [7,6,5,4,3,2,1,0,9] 7 9 [
      .ring 0 8 [9,10], .ring 1 8 [9,0], .step 1 [2,3,4,5,6,7,8,9,0] 0 2 [
        skip, skip, skip, .ring 3 1 [2,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,2,3,4], .step 3 [4,5,6,7,8,2,1,0,9] 2 4 [
          .ring 0 3 [2,1], .ring 1 3 [4,5,6,7,8,2], skip, skip, skip, .ring 5 3 [2,8,9,0,1,6], .ring 6 3 [2,1], .ring 7 3 [2,8], .ring 8 3 [4,5,6,1,0,9], .ring 9 3 [2,8], .ring 10 3 [2,1,6,7,8,9]]
        , .ring 7 1 [2,8], .ring 8 1 [0,9], .ring 9 1 [0,10], .ring 10 1 [0,9]]
      , .step 4 [5,6,7,8,3,2,1,0,9] 3 5 [
        .ring 0 4 [5,6,7,8,9,10], .ring 1 4 [3,2], .ring 2 4 [3,8,9,10,0,1], skip, skip, skip, .step 1 [2,3,4,5,6,7,8,9,0] 0 2 [
          skip, skip, skip, .ring 3 1 [0,9,8,7,6,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,7,6,4], .ring 6 1 [0,9,8,3,4,5], .ring 7 1 [0,9,8,3,4,6], .ring 8 1 [0,9], .ring 9 1 [0,10], .ring 10 1 [0,9]]
        , .ring 7 4 [3,8], .ring 8 4 [3,2,1,0,10,9], .ring 9 4 [3,8], .ring 10 4 [5,6,7,8,9,0]]
      , .ring 4 8 [9,10,0,1,2,3], .ring 5 8 [7,6], .step 7 [8,6,5,4,3,2,1,0,9] 6 8 [
        .ring 0 7 [8,9], .ring 1 7 [8,6,5,4,3,2], .ring 2 7 [6,8,9,10,0,1], .ring 3 7 [6,8,9,0,1,2], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
      , skip, skip, skip, .ring 10 8 [9,0]]
    ]
  , .step 0 [1,2,3,4,5,6,7,8,9] 1 10 [
    skip, skip, .step 1 [0,2,3,4,5,6,7,8,9] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,10,9,8,7,6], .ring 6 1 [2,0,10,9,8,7], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [0,10], .ring 10 1 [2,0]]
    , .ring 3 0 [1,2], .ring 4 0 [10,9,8,7,6,5], .step 4 [3,2,1,0,5,6,7,8,9] 3 5 [
      .ring 0 4 [5,6,7,8,9,10], .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8,9] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,1,0,10,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8], .ring 10 3 [4,5,6,7,8,9]]
      , skip, skip, skip, .ring 6 4 [5,0,10,9,8,7], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,10,9], .step 8 [7,6,5,0,1,2,3,4,9] 7 9 [
        .ring 0 8 [9,10], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,10,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,5,0,10,9], .ring 5 8 [7,6], .step 7 [8,6,5,0,1,2,3,4,9] 6 8 [
          .ring 0 7 [6,5], .ring 1 7 [6,5,4,9,10,0], .ring 2 7 [6,8,9,10,0,1], .ring 3 7 [6,5,0,10,9,4], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
        , skip, skip, skip, .ring 10 8 [9,4,3,2,1,0]]
      , .ring 10 4 [5,0]]
    , .step 5 [4,3,2,1,0,6,7,8,9] 4 6 [
      .step 1 [2,3,4,5,0,6,7,8,9] 0 2 [
        skip, skip, skip, .step 4 [3,2,1,0,5,6,7,8,9] 3 5 [
          .ring 0 4 [3,1], .ring 1 4 [3,2], .ring 2 4 [3,1], skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,10,9], .ring 9 4 [3,1,0,6,7,8], .ring 10 4 [5,0]]
        , .ring 4 1 [0,5], .ring 5 1 [0,6], .ring 6 1 [0,5], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [0,10], .ring 10 1 [0,5,6,7,8,9]]
      , .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8,9] 3 5 [
        .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,10,9], .ring 9 4 [5,3,2,1,0,10], .ring 10 4 [3,5,6,7,8,9]]
      , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [6,7], .ring 9 5 [4,3,2,1,0,10], .ring 10 5 [6,0]]
    , .ring 7 0 [1,2,3,4,5,6], .ring 8 0 [10,9], .step 8 [7,6,5,4,3,2,1,0,9] 7 9 [
      .ring 0 8 [9,10], .ring 1 8 [9,0], .step 1 [2,3,4,5,6,7,8,9,0] 0 2 [
        skip, skip, skip, .ring 3 1 [2,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,10,9,8,7,6], .step 3 [4,5,6,7,8,2,1,0,9] 2 4 [
          .ring 0 3 [2,1], .ring 1 3 [4,5,6,7,8,2], skip, skip, skip, .ring 5 3 [2,8,9,0,1,6], .ring 6 3 [2,1], .ring 7 3 [2,8], .ring 8 3 [4,5,6,1,0,9], .ring 9 3 [2,8], .ring 10 3 [2,1,6,7,8,9]]
        , .ring 7 1 [2,8], .ring 8 1 [0,9], .ring 9 1 [0,10], .ring 10 1 [0,9]]
      , .step 4 [5,6,7,8,3,2,1,0,9] 3 5 [
        .ring 0 4 [5,6,7,8,9,10], .ring 1 4 [3,2], .ring 2 4 [3,8,9,10,0,1], skip, skip, skip, .step 1 [2,3,4,5,6,7,8,9,0] 0 2 [
          skip, skip, skip, .ring 3 1 [0,9,8,7,6,4], .ring 4 1 [2,3], .ring 5 1 [0,10,9,8,7,6], .ring 6 1 [0,10,9,8,3,4], .ring 7 1 [0,9,8,3,4,6], .ring 8 1 [0,9], .ring 9 1 [0,10], .ring 10 1 [0,9]]
        , .ring 7 4 [3,8], .ring 8 4 [3,2,1,0,10,9], .ring 9 4 [3,8], .ring 10 4 [5,6,7,8,9,0]]
      , .ring 4 8 [9,10,0,1,2,3], .ring 5 8 [7,6], .step 7 [8,6,5,4,3,2,1,0,9] 6 8 [
        .ring 0 7 [8,9], .ring 1 7 [8,6,5,4,3,2], .ring 2 7 [6,8,9,10,0,1], .ring 3 7 [6,8,9,0,1,2], .ring 4 7 [6,5], .ring 5 7 [8,6], skip, skip, skip, .ring 9 7 [6,8], .ring 10 7 [8,9]]
      , skip, skip, skip, .ring 10 8 [9,0]]
    , skip]
  ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2048 in
lemma checked : verify 11 6 [] 1 plan11 = true := by decide +kernel

end PathPrefix

-- We use the coefficient recurrence and incidence count of @wqty123
-- (proof of Erdos64.erdos_64.R1.H1.R1.H2.R1.H1.R3.H2, PR #228901)
-- in the opposite direction, proving nonvanishing on a given simple path.


open SimpleGraph Finset
open scoped Classical BigOperators

private noncomputable def walkEntry {V : Type} [Fintype V] (T : Finset (Sym2 V))
    (n : ℕ) (a b : V) : ZMod 2 :=
  (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ n) a b

private noncomputable def coeff {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (n : ℕ) (a b : V) : ZMod 2 :=
  ∑ T ∈ S.powerset, walkEntry T n a b

private theorem coeff_succ {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (n : ℕ) (a b : V) :
    coeff S (n+1) a b = ∑ z : V, (coeff S n z b - coeff (S.erase s(a,z)) n z b) := by
  classical
  unfold coeff
  calc
    _ = ∑ T ∈ S.powerset, ∑ z : V, if s(a,z) ∈ T then walkEntry T n z b else 0 := by
      apply sum_congr rfl
      intro T _
      simp only [walkEntry, pow_succ', Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply eq_sub_iff_add_eq.mpr
      have h : (S.erase s(a,z)).powerset = S.powerset.filter (fun T => s(a,z) ∉ T) := by
        ext T
        simp [Finset.subset_erase]
      rw [h, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun T _ => by by_cases hm : s(a,z) ∈ T <;> simp [hm]

private theorem coeff_zero {V : Type} [Fintype V] (S : Finset (Sym2 V)) (a b : V) :
    coeff S 0 a b = if S = ∅ ∧ a = b then 1 else 0 := by
  classical
  by_cases eq : a = b
  · subst b
    by_cases hs : S = ∅
    · simp [hs, coeff, walkEntry]
    · have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
      simp [coeff, walkEntry, card_powerset, hk, pow_succ, hs, show (2 : ZMod 2) = 0 by decide]
  · simp [coeff, walkEntry, eq]

private theorem count_incident {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) :
    p.edges.countP (fun e => v ∈ e) + (if v = a then 1 else 0) + (if v = b then 1 else 0)
      = 2 * p.support.count v := by
  induction p with
  | @nil a => by_cases h : v = a <;> simp [h, Ne.symm]
  | @cons a z b adj p ih =>
    have ne := adj.ne
    simp only [Walk.edges_cons, Walk.support_cons, List.countP_cons, Sym2.mem_iff,
      List.count_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split_ifs at * <;> grind



namespace PathCoefficient
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}

private theorem tooShort (n : ℕ) (S : Finset (Sym2 V)) (a b : V) (lt : n < S.card) :
    coeff S n a b = 0 := by
  induction n generalizing S a with
  | zero =>
    have ne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp lt)
    simp [coeff_zero, ne]
  | succ n ih =>
    rw [coeff_succ]
    apply sum_eq_zero
    intro z _
    have le : S.card ≤ (S.erase s(a,z)).card + 1 := by
      by_cases h : s(a,z) ∈ S
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    rw [ih S z (by omega), ih _ z (by omega), sub_zero]

private theorem along {p : G.Walk a b} (hp : p.IsPath) :
    coeff p.edges.toFinset p.length a b ≠ 0 := by
  induction p with
  | nil => simp [coeff_zero]
  | @cons a z b h p ih =>
    obtain ⟨path,fresh⟩ := (Walk.cons_isPath_iff h p).mp hp
    have absent (w : V) : s(a,w) ∉ p.edges.toFinset := fun mem =>
      fresh (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp mem))
    let S := insert s(a,z) p.edges.toFinset
    have card : S.card = p.length + 1 := by
      rw [show S = _ from rfl, card_insert_of_notMem (absent z),
        List.toFinset_card_of_nodup path.isTrail.edges_nodup, Walk.length_edges]
    rw [Walk.edges_cons, List.toFinset_cons, Walk.length_cons, coeff_succ]
    rw [Finset.sum_eq_single z]
    · rw [tooShort p.length S z b (by omega), Finset.erase_insert (absent z), zero_sub]
      exact neg_ne_zero.mpr (ih path)
    · intro w _ ne
      have out : s(a,w) ∉ S := by
        simp [S, absent, ne, h.ne]
      rw [Finset.erase_eq_of_notMem out, sub_self]
    · simp

omit [Fintype V] in
private theorem incidence {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    (p.edges.toFinset.filter (fun e => v ∈ e)).card ≤ 2 := by
  have := count_incident p v
  rw [← hp.isTrail.edges_nodup.card_eq_countP] at this
  have := List.nodup_iff_count_le_one.mp hp.support_nodup v
  omega

end PathCoefficient


open SimpleGraph Finset
namespace ViaTerminal

variable {V : Type} {G : SimpleGraph V} {x y : V}

/-- Only the two marked vertices are joined to the extra vertex. -/
def bridge (G : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some v => v = x ∨ v = y
    | some u, none => u = x ∨ u = y
    | none, none => False
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact G.symm.symm _ _ h
  loopless := by
    constructor
    intro u
    cases u
    · exact id
    · exact G.loopless.irrefl _

lemma restrictPath {a b : Option V} (p : (bridge G x y).Walk a b)
    (hp : p.IsPath) (out : none ∉ p.support) :
    ∃ u v : V, a = some u ∧ b = some v ∧ ∃ t : G.Walk u v, t.IsPath ∧ t.length = p.length ∧
      t.support.map some = p.support := by
  induction p with
  | @nil a =>
    cases a with
    | none => exact (out (by simp)).elim
    | some u => exact ⟨u,u,rfl,rfl,.nil,.nil,rfl,rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨hq,fresh⟩ := (Walk.cons_isPath_iff h p).mp hp
    obtain ⟨v,w,rfl,rfl,q,hq',size,eq⟩ := ih hq (by simp at out; exact out.2)
    cases a with
    | none => exact (out (by simp)).elim
    | some u =>
      have uv : G.Adj u v := h
      refine ⟨u,w,rfl,rfl,.cons uv q,hq'.cons ?_,by simp [size],by simp [eq]⟩
      intro mem
      apply fresh
      rw [← eq]
      exact List.mem_map_of_mem mem

/-- A witness with either a closing edge or the two prescribed endpoints. -/
def Witness (G : SimpleGraph V) (x y : V) :=
  ∃ (k : ℕ) (a b : V) (p : G.Walk a b), 2 ≤ k ∧ a ≠ b ∧ p.IsPath ∧
    ((G.Adj b a ∧ p.length + 1 = 2^k) ∨ (a = x ∧ b = y ∧ p.length + 2 = 2^k))

lemma through {k : ℕ} (hk : 2 ≤ k) (c : (bridge G x y).Walk none none)
    (hc : c.IsCycle) (size : c.length = 2^k) : Witness G x y := by
  have big := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  have nz : ¬ c.tail.Nil := by rw [← Walk.length_eq_zero_iff, Walk.length_tail]; omega
  have out : none ∉ c.tail.dropLast.support := by
    have h := hc.isPath_tail.support_nodup
    rw [← Walk.support_dropLast_concat nz, List.nodup_append] at h
    exact fun h' => h.2.2 none h' none (by simp) rfl
  obtain ⟨a,b,ha,hb,q,path,len,_⟩ := restrictPath _ hc.isPath_tail.dropLast out
  rw [Walk.length_dropLast, Walk.length_tail] at len
  have ha' : a = x ∨ a = y := by
    have h := Walk.adj_snd hc.not_nil
    rw [ha] at h
    exact h
  have hb' : b = x ∨ b = y := by
    have h := Walk.adj_penultimate nz
    rw [hb] at h
    exact h
  have ne : a ≠ b := by
    intro h
    have hx := path.getVert_injOn (show 0 ≤ q.length by omega)
      (le_refl q.length) (by simpa using h)
    omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · contradiction
  · exact ⟨k,_,_,q,hk,ne,path,.inr ⟨rfl,rfl,by omega⟩⟩
  · exact ⟨k,_,_,q.reverse,hk,ne.symm,path.reverse,.inr ⟨rfl,rfl,by rw [Walk.length_reverse]; omega⟩⟩
  · contradiction

lemma cut {k : ℕ} (hk : 2 ≤ k) {r : Option V} (c : (bridge G x y).Walk r r)
    (hc : c.IsCycle) (size : c.length = 2^k) : Witness G x y := by
  classical
  by_cases mem : none ∈ c.support
  · exact through hk _ (hc.rotate mem) (by rw [Walk.length_rotate, size])
  have out : none ∉ c.tail.support := by
    cases c with
    | nil => exact mem
    | cons h p => simpa using (show none ∉ p.support by simp at mem; exact mem.2)
  obtain ⟨a,b,ha,hb,p,path,len,_⟩ := restrictPath _ hc.isPath_tail out
  have adj : G.Adj b a := by
    have h := Walk.adj_snd hc.not_nil
    rw [ha,hb] at h
    exact h
  rw [Walk.length_tail] at len
  have := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  exact ⟨k,a,b,p,hk,adj.ne.symm,path,.inl ⟨adj,by omega⟩⟩


lemma rich [Fintype V] [DecidableRel G.Adj] [DecidableRel (bridge G x y).Adj]
    (dx : G.degree x = 2) (dy : G.degree y = 2)
    (rest : ∀ v, v ≠ x → v ≠ y → G.degree v = 3) :
    ∀ v, v ≠ none → 3 ≤ (bridge G x y).degree v := by
  classical
  rintro (_|v) hn
  · contradiction
  let S := (G.neighborFinset v).image some
  have size : S.card = G.degree v := by
    unfold S
    rw [Finset.card_image_of_injective _ (Option.some_injective V), card_neighborFinset_eq_degree]
  have sub : S ⊆ (bridge G x y).neighborFinset (some v) := by
    intro a h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    rw [mem_neighborFinset]
    exact (G.mem_neighborFinset _ _).mp hw
  rw [← card_neighborFinset_eq_degree]
  by_cases mark : v = x ∨ v = y
  · have h : none ∈ (bridge G x y).neighborFinset (some v) := by rw [mem_neighborFinset]; exact mark
    refine le_trans ?_ (card_le_card (insert_subset h sub))
    rw [card_insert_of_notMem (by simp [S]), size]
    rcases mark with rfl | rfl <;> omega
  · push Not at mark
    exact (show 3 ≤ S.card by rw [size, rest v mark.1 mark.2]).trans (card_le_card sub)

end ViaTerminal

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3_H1_R1.H1 := by
  classical
  intro V G _ _ x y size _ _ dx dy rest _
  let B := ViaTerminal.bridge G x y
  have pos : 0 < B.degree none := by
    apply (B.degree_pos_iff_exists_adj none).mpr
    exact ⟨some x,show x = x ∨ x = y from Or.inl rfl⟩
  have deg : ∀ v, v ≠ none → 3 ≤ B.degree v := ViaTerminal.rich dx dy rest
  have cap : Fintype.card (Option V) ≤ 11 := by rw [Fintype.card_option]; omega
  obtain ⟨k,r,c,hk,hc,length⟩ := PathPrefix.force PathPrefix.plan11 PathPrefix.checked
    none pos deg cap
  obtain ⟨l,a,b,p,hl,ne,hp,close⟩ := ViaTerminal.cut hk c hc length
  refine ⟨l,p.length,a,b,p.edges.toFinset,hl,ne,?_,?_,?_,
    PathCoefficient.incidence hp a,PathCoefficient.incidence hp b,PathCoefficient.along hp,close⟩
  · exact fun _ h => p.edges_subset_edgeSet (List.mem_toFinset.mp h)
  · rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  · exact fun v => (PathCoefficient.incidence hp v).trans (by decide)
