import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1

-- Step Erdos64.erdos_64.R3.H2.R3.H1.R1.H1.R1.H1.R1.H1
-- Credit: @ErwinTxp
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

def plan10 : Plan :=
  .step 0 [] 1 1 [
  skip, skip, .step 0 [1] 1 2 [
    skip, skip, skip, .ring 3 0 [1,2], .ring 4 0 [2,3], .step 1 [0,2,3,4] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [0,5], .ring 5 1 [2,0], .ring 6 1 [0,5], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [2,0,5,6,7,8]]
    , .step 1 [0,2,3,4,5] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,6], .ring 6 1 [2,0], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .step 8 [7,6,5,4,3,2,0,1] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,1], .ring 3 8 [9,1,0,6,5,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,1,2,3,4,5], skip, skip, skip]
      ]
    , .ring 7 0 [1,2,3,4,5,6], .ring 8 0 [2,3,4,5,6,7], .step 1 [0,2,3,4,5,6,7,8] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [2,0,9,8,7,6], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,5,4,3,2], .ring 1 8 [7,6], .ring 2 8 [9,0], .ring 3 8 [9,0,1,6,5,4], .ring 4 8 [7,6,1,0,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0,2,3,4,5], skip, skip, skip]
      , .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [0,9], .ring 9 1 [2,0]]
    ]
  , .ring 3 0 [1,2], .step 0 [1,2,3] 1 4 [
    skip, skip, .ring 2 0 [4,3], .ring 3 0 [1,2], skip, .step 3 [2,1,0,4] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0,5,6,7,8]]
    , .ring 6 0 [4,5], .ring 7 0 [1,2,3,4,5,6], .step 3 [2,1,0,4,5,6,7] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [2,1,0,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .step 2 [1,0,8,7,6,5,4,3] 1 3 [
        .ring 0 2 [3,4], skip, skip, skip, .ring 4 2 [1,0], .ring 5 2 [3,4], .ring 6 2 [3,9,8,0,4,5], .ring 7 2 [1,0,4,3,9,8], .ring 8 2 [1,0], .ring 9 2 [3,4,5,6,7,8]]
      ]
    , .step 3 [2,1,0,4,5,6,7,8] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0,9,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .step 1 [2,3,8,7,6,5,4,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,4], .ring 4 1 [2,3], .ring 5 1 [0,4], .ring 6 1 [0,9,8,3,4,5], .ring 7 1 [2,3,4,0,9,8], .ring 8 1 [0,9], .ring 9 1 [0,4,5,6,7,8]]
      , .ring 9 3 [4,0]]
    ]
  , .step 0 [1,2,3,4] 1 5 [
    skip, skip, .step 1 [0,2,3,4] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [0,5], .ring 5 1 [2,0], .ring 6 1 [0,5], .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [2,3,4,5,6,7], .ring 9 1 [2,0,5,6,7,8]]
    , .ring 3 0 [1,2], .step 3 [2,1,0,4] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0,5,6,7,8]]
    , skip, .step 4 [3,2,1,0,5] 3 5 [
      .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [4,2,1,0,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8]]
      , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,0,1,2,3,4] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [7,6,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,4,3,2,1,0], skip, skip, skip]
      ]
    , .ring 7 0 [5,6], .step 4 [3,2,1,0,5,6,7] 3 5 [
      .step 3 [2,1,0,4,5,6,7] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .ring 9 3 [4,0,5,6,7,8]]
      , .ring 1 4 [3,2], .ring 2 4 [5,6,7,8,0,1], skip, skip, skip, .ring 6 4 [3,2,1,0,8,7], .ring 7 4 [5,6], .ring 8 4 [5,0], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [8,0], .ring 2 7 [8,9,4,5,0,1], .ring 3 7 [6,5,0,8,9,4], .ring 4 7 [6,5], .ring 5 7 [8,0], skip, skip, skip, .ring 9 7 [8,0,1,2,3,4]]
      ]
    , .step 4 [3,2,1,0,5,6,7,8] 3 5 [
      .step 3 [2,1,0,4,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0]]
      , .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8]]
      , skip, skip, skip, .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,4,3,2,1], .ring 1 8 [9,0], .ring 2 8 [7,6,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [7,6], .ring 5 8 [7,6], .ring 6 8 [9,0,1,2,3,4], skip, skip, skip]
      , .ring 7 4 [5,6], .step 7 [6,5,0,1,2,3,4,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [6,5,4,8,9,0], .ring 2 7 [8,9,0,5,4,3], .ring 3 7 [8,4], .ring 4 7 [6,5], .ring 5 7 [8,4], skip, skip, skip, .ring 9 7 [8,4,3,2,1,0]]
      , .ring 9 4 [5,0]]
    ]
  , .step 0 [1,2,3,4,5] 1 6 [
    skip, skip, .step 1 [0,2,3,4,5] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [0,6], .ring 6 1 [2,0], .ring 7 1 [0,6], .ring 8 1 [2,3,4,5,6,7], .step 8 [7,6,5,4,3,2,0,1] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [9,1], .ring 3 8 [9,1,0,6,5,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,1,2,3,4,5], skip, skip, skip]
      ]
    , .ring 3 0 [1,2], .ring 4 0 [6,5], .step 4 [3,2,1,0,5] 3 5 [
      .ring 0 4 [5,6], .ring 1 4 [3,2], .step 3 [4,2,1,0,5] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [4,2,1,0,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,1,0,6,7,8]]
      , skip, skip, skip, .ring 6 4 [5,0], .ring 7 4 [5,6], .ring 8 4 [3,2,1,0,6,7], .step 8 [7,6,5,0,1,2,3,4] 7 9 [
        .ring 0 8 [7,6], .ring 1 8 [7,6,5,4,3,2], .ring 2 8 [7,6,0,5,4,3], .ring 3 8 [9,4], .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,4,3,2,1,0], skip, skip, skip]
      ]
    , skip, .ring 7 0 [1,2,3,4,5,6], .ring 8 0 [6,7], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
      .ring 0 8 [7,6], .ring 1 8 [9,0], .ring 2 8 [9,0,6,5,4,3], .step 5 [4,3,2,1,0,6,7,8] 4 6 [
        .ring 0 5 [6,7,8,3,2,1], .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8] 3 5 [
          .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [3,8], .ring 8 4 [5,3], .ring 9 4 [3,8]]
        , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [4,3], .ring 9 5 [6,0]]
      , .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0], skip, skip, skip]
    ]
  , .ring 7 0 [1,2,3,4,5,6], .step 0 [1,2,3,4,5,6,7] 1 8 [
    skip, skip, .ring 2 0 [8,7,6,5,4,3], .ring 3 0 [1,2], .step 3 [2,1,0,4,5,6,7] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [2,1,0,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .step 2 [1,0,8,7,6,5,4,3] 1 3 [
        .ring 0 2 [3,4], skip, skip, skip, .ring 4 2 [1,0], .ring 5 2 [3,4], .ring 6 2 [3,9,8,0,4,5], .ring 7 2 [1,0,4,3,9,8], .ring 8 2 [1,0], .ring 9 2 [3,4,5,6,7,8]]
      ]
    , .step 4 [3,2,1,0,5,6,7] 3 5 [
      .step 3 [2,1,0,4,5,6,7] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [4,0], .ring 9 3 [4,0,5,6,7,8]]
      , .ring 1 4 [3,2], .ring 2 4 [5,6,7,8,0,1], skip, skip, skip, .ring 6 4 [3,2,1,0,8,7], .ring 7 4 [5,6], .ring 8 4 [5,0], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [8,0], .ring 2 7 [8,9,4,5,0,1], .ring 3 7 [6,5,0,8,9,4], .ring 4 7 [6,5], .ring 5 7 [8,0], skip, skip, skip, .ring 9 7 [8,0,1,2,3,4]]
      ]
    , .ring 6 0 [8,7], .ring 7 0 [1,2,3,4,5,6], skip, .step 7 [6,5,4,3,2,1,0,8] 6 8 [
      .ring 0 7 [8,9], .ring 1 7 [8,0], .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,8,7,2,3,4], .ring 6 1 [2,7], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8]]
      , .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,7,3,4], .ring 6 1 [0,8,7,3,4,5], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8]]
      , .ring 4 7 [6,5], .ring 5 7 [8,0,1,2,3,4], skip, skip, skip, .ring 9 7 [8,0]]
    ]
  , .step 0 [1,2,3,4,5,6,7,8] 1 9 [
    skip, skip, .step 1 [0,2,3,4,5,6,7,8] 0 2 [
      skip, skip, skip, .ring 3 1 [0,2], .ring 4 1 [2,3], .ring 5 1 [2,0,9,8,7,6], .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,5,4,3,2], .ring 1 8 [7,6], .ring 2 8 [9,0], .ring 3 8 [9,0,1,6,5,4], .ring 4 8 [7,6,1,0,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0,2,3,4,5], skip, skip, skip]
      , .ring 7 1 [0,2,3,4,5,6], .ring 8 1 [0,9], .ring 9 1 [2,0]]
    , .ring 3 0 [1,2], .step 3 [2,1,0,4,5,6,7,8] 2 4 [
      .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0,9,8,7,6], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .step 1 [2,3,8,7,6,5,4,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,4], .ring 4 1 [2,3], .ring 5 1 [0,4], .ring 6 1 [0,9,8,3,4,5], .ring 7 1 [2,3,4,0,9,8], .ring 8 1 [0,9], .ring 9 1 [0,4,5,6,7,8]]
      , .ring 9 3 [4,0]]
    , .step 4 [3,2,1,0,5,6,7,8] 3 5 [
      .step 3 [2,1,0,4,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,0], skip, skip, skip, .ring 5 3 [4,0], .ring 6 3 [4,5], .ring 7 3 [2,1,0,4,5,6], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [4,0]]
      , .ring 1 4 [3,2], .step 3 [4,2,1,0,5,6,7,8] 2 4 [
        .ring 0 3 [2,1], .ring 1 3 [4,2], skip, skip, skip, .ring 5 3 [2,4], .ring 6 3 [4,5], .ring 7 3 [2,4,5,0,9,8], .ring 8 3 [2,1,0,5,6,7], .ring 9 3 [2,4,5,6,7,8]]
      , skip, skip, skip, .step 8 [7,6,5,4,3,2,1,0] 7 9 [
        .ring 0 8 [7,6,4,3,2,1], .ring 1 8 [9,0], .ring 2 8 [7,6,4,5,0,1], .ring 3 8 [7,6,5,0,1,2], .ring 4 8 [7,6], .ring 5 8 [7,6], .ring 6 8 [9,0,1,2,3,4], skip, skip, skip]
      , .ring 7 4 [5,6], .step 7 [6,5,0,1,2,3,4,8] 6 8 [
        .ring 0 7 [6,5], .ring 1 7 [6,5,4,8,9,0], .ring 2 7 [8,9,0,5,4,3], .ring 3 7 [8,4], .ring 4 7 [6,5], .ring 5 7 [8,4], skip, skip, skip, .ring 9 7 [8,4,3,2,1,0]]
      , .ring 9 4 [5,0]]
    , .step 8 [7,6,5,4,3,2,1,0] 7 9 [
      .ring 0 8 [7,6], .ring 1 8 [9,0], .ring 2 8 [9,0,6,5,4,3], .step 5 [4,3,2,1,0,6,7,8] 4 6 [
        .ring 0 5 [6,7,8,3,2,1], .ring 1 5 [6,0], .ring 2 5 [4,3], .step 4 [5,3,2,1,0,6,7,8] 3 5 [
          .ring 0 4 [5,6], .ring 1 4 [3,2], .ring 2 4 [5,3], skip, skip, skip, .ring 6 4 [3,5], .ring 7 4 [3,8], .ring 8 4 [5,3], .ring 9 4 [3,8]]
        , skip, skip, skip, .ring 7 5 [4,3,2,1,0,6], .ring 8 5 [4,3], .ring 9 5 [6,0]]
      , .ring 4 8 [7,6,0,1,2,3], .ring 5 8 [7,6], .ring 6 8 [9,0], skip, skip, skip]
    , .ring 7 0 [9,8], .step 7 [6,5,4,3,2,1,0,8] 6 8 [
      .ring 0 7 [8,9], .ring 1 7 [8,0], .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,8,7,2,3,4], .ring 6 1 [2,7], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8]]
      , .step 1 [2,3,4,5,6,7,8,0] 0 2 [
        skip, skip, skip, .ring 3 1 [0,8,7,6,5,4], .ring 4 1 [2,3], .ring 5 1 [0,9,8,7,3,4], .ring 6 1 [0,8,7,3,4,5], .ring 7 1 [0,8], .ring 8 1 [0,9], .ring 9 1 [0,8]]
      , .ring 4 7 [6,5], .ring 5 7 [8,0,1,2,3,4], skip, skip, skip, .ring 9 7 [8,0]]
    , skip]
  ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma checked : verify 10 6 [] 1 plan10 = true := by decide +kernel

theorem minThree (size : Fintype.card V ≤ 10) (d : 3 ≤ G.minDegree) : Target G := by
  have inn : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    rw [G.minDegree_of_subsingleton] at d
    omega
  obtain ⟨r⟩ := inn
  have deg (v) := d.trans (G.minDegree_le_degree v)
  exact force plan10 checked r (lt_of_lt_of_le (by decide : 0 < 3) (deg r))
    (fun v _ => deg v) size

end PathPrefix

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ size d _ _ _ _
  exact PathPrefix.minThree size d
