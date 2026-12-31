import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R1 of step opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1
-- Credit: @minimumnz

/-!
# Forced breaks in a cycle of missed pairs

The reduction works even without minimality. For each colour two vertex-disjoint
steps of the cycle fail to admit any forward route of that colour, even if all
vertices are available. The reverse routes are already forbidden. To see why,
suppose all steps away from y can be traversed. The reachable set of any other
vertex u can lose only u when shifted by f. Counting forces every remaining
step to be a direct arc of the chosen colour. At the change from an out-neighbour
of y to an in-neighbour this gives a rainbow triangle or a forbidden reverse path.

A second general constraint is palettes. Each vertex has an incoming and an
outgoing arc of one colour on a directed triangle, plus an incoming and an
outgoing arc in other colours. The argument works for arbitrary colour sets.

The open cases have a purely relational description. Each column of each relation
has a local decreasing-rank certificate, with converse ranks_sound. Reversal and
permutation of colours fix all four marked vertices up to the indicated pattern.
The last arc of the return to y marks a fifth vertex outside the pattern.
The first case puts three marked vertices in one monochromatic strong component.
The second forces a different colour continuing through the centre.

Credits. The missed-cycle observation is due to Shen Minggang. See Georgakopoulos
and Sprüssel, On 3-coloured tournaments, arXiv:0904.1967, Lemmas 2.1, 2.5, 2.7
and Proposition 2.4 for the related restrictions under minimality. The original
formalization is by @LAPRAI. We use crossing from @zxcipo753 in the parent reduction.
@Cameron-Lyons also uses transitive colour relations in the R1 branch.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles Relation
open OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4 (crossing)

variable {V I : Type} {G : Digraph V} {c : V → V → I} {f : V → V}


lemma surj {f : V → V}
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) :
    Function.Surjective f := by
  intro w
  have e := orb (Set.range f) ⟨f w,w,rfl⟩ (fun v _ => ⟨v,rfl⟩)
  exact (show w ∈ Set.range f by rw [e];exact Set.mem_univ _)

lemma asymm (ht : IsTournament G) {x y : V} (e : G.Adj x y) : ¬ G.Adj y x :=
  (ht.2 x y (by rintro rfl;exact ht.1 _ e)).mp e

lemma follows {R : V → V → Prop} {x y : V} (p : TransGen R x y) :
    (∃ u, R x u) ∧ (∃ v, R v y) := by
  induction p with
  | single e => exact ⟨⟨_,e⟩,⟨_,e⟩⟩
  | tail _ e ih => exact ⟨ih.1,⟨_,e⟩⟩

/-- Every vertex has a directed triangular detour with equal spoke colours.
The rest of the return path uses the colour of the opposite edge. -/
lemma wedge (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v w, w ≠ v →
      ((∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v))
    (z : V) : let y := f z; let x := f y
    ∃ u v k, ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) z u ∧
      G.Adj u v ∧ c u v = k ∧ ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) v x ∧
      G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ c y u ≠ k := by
  let y := f z
  let x := f y
  have ne (t : V) : f t ≠ t := by
    intro h
    have r := adj t
    exact ht.1 _ (h ▸ r)
  have xz : x ≠ z := by
    intro eq
    have r : G.Adj x y := adj y
    rw [eq] at r
    exact asymm ht (adj z) r
  have my (t : V) (k : I) : ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) t (f t) :=
    fun h => ((miss _ _ (ne t)).mp ⟨k,h⟩) rfl
  obtain ⟨k,p⟩ := (miss z x xz).mpr (ne y)
  obtain ⟨u,v,zu,⟨uv,r⟩,vx,yu,nyv⟩ :=
    crossing (P := G.Adj y) p (adj z) (asymm ht (adj y))
  have vy : G.Adj v y := (ht.2 v y (fun eq =>
    my z k (by rw [show f z = v from eq.symm];exact TransGen.trans_right zu (.single ⟨uv,r⟩)))).mpr nyv
  have uk : c y u ≠ k := fun eq => my y k (TransGen.trans_left (.single ⟨yu,eq⟩) (vx.head ⟨uv,r⟩))
  have vk : c v y ≠ k := fun eq => my z k (TransGen.trans_right (zu.tail ⟨uv,r⟩) (.single ⟨vy,eq⟩))
  exact ⟨u,v,k,zu,uv,r,vx,yu,vy,nr y u v yu uv vy (r.symm ▸ uk) (r.symm ▸ vk.symm),uk⟩

/-- An outgoing spoke forces an incoming arc of a different colour.
The endpoint of its path is determined by the missed-pair permutation. -/
lemma in_other (ht : IsTournament G) (onto : Function.Surjective f)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v w, w ≠ v →
      ((∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v))
    {y u : V} (yu : G.Adj y u) :
    ∃ t k, f t = u ∧ k ≠ c y u ∧ TransGen (fun a b => G.Adj a b ∧ c a b = k) t y := by
  obtain ⟨t,rfl⟩ := onto u
  have ne : y ≠ t := by rintro rfl;exact asymm ht yu (adj _)
  have nt : f t ≠ t := by
    intro h;have e := adj t;rw [h] at e;exact ht.1 _ e
  have ey : y ≠ f t := by intro h;rw [h] at yu;exact ht.1 _ yu
  obtain ⟨k,p⟩ := (miss t _ ne).mpr ey
  exact ⟨t,k,rfl,fun h => (miss t _ nt).mp ⟨k,p.tail ⟨yu,h.symm⟩⟩ rfl,p⟩

lemma out_other (ht : IsTournament G)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v w, w ≠ v →
      ((∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v))
    (inj : Function.Injective f)
    {y v : V} (vy : G.Adj v y) :
    ∃ k, k ≠ c v y ∧ TransGen (fun a b => G.Adj a b ∧ c a b = k) y (f v) := by
  have ne : f v ≠ y := by intro h;have e := adj v;rw [h] at e;exact asymm ht vy e
  have nt : f v ≠ v := by
    intro h;have e := adj v;rw [h] at e;exact ht.1 _ e
  have ev : v ≠ y := by rintro rfl;exact ht.1 _ vy
  obtain ⟨k,p⟩ := (miss y _ ne).mpr (fun he => ev (inj he))
  exact ⟨k,fun h => (miss v _ nt).mp ⟨k,p.head ⟨vy,h.symm⟩⟩ rfl,p⟩

theorem palettes (ht : IsTournament G) (perm : Function.Bijective f)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v w, w ≠ v →
      ((∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v))
    (y : V) :
    ∃ u v a b, G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ G.Adj u v ∧ c u v ≠ c y u ∧
      G.Adj a y ∧ c a y ≠ c v y ∧ G.Adj y b ∧ c y b ≠ c y u := by
  obtain ⟨z,rfl⟩ := perm.2 y
  obtain ⟨u,v,k,_,uv,uk,_,yu,vy,eq,ne⟩ := wedge ht nr adj miss z
  obtain ⟨t,i,_,ni,ri⟩ := in_other ht perm.2 adj miss yu
  obtain ⟨j,nj,rj⟩ := out_other ht adj miss perm.1 vy
  obtain ⟨a,ay,ca⟩ := (follows ri).2
  obtain ⟨b,yb,cb⟩ := (follows rj).1
  exact ⟨u,v,a,b,yu,vy,eq,uv,by rw [uk];exact ne.symm,ay,
    by rw [ca,← eq];exact ni,yb,by rw [cb,eq];exact nj⟩

open Finset

/-- A transitive relation misses every predecessor and covers the forward steps
away from y. A reachable set can lose just one vertex on shifting it one step.
Its unique loss is its own starting point. -/
lemma last_and_drop [Fintype V] {R : V → V → Prop} {y : V}
    (onto : Function.Surjective f) (refl : ∀ a, R a a)
    (tr : ∀ {u v w}, R u v → R v w → R u w)
    (no : ∀ v, ¬ R v (f v)) (line : ∀ v, v ≠ y → f v ≠ y → R (f v) v)
    {u : V} (uy : u ≠ y) :
    R u (f y) ∧ ∀ v, v ≠ y → u ≠ v → R u v → R u (f v) := by
  classical
  let S := univ.filter fun v => v ≠ y ∧ R u v
  have mu : u ∈ S := mem_filter.mpr ⟨mem_univ _,uy,refl u⟩
  let T := insert y (S.erase u)
  have sub : S ⊆ T.image f := by
    intro a ha
    obtain ⟨b,rfl⟩ := onto a
    obtain ⟨bn,ub⟩ := (mem_filter.mp ha).2
    refine mem_image.mpr ⟨b,?_,rfl⟩
    by_cases eq : b = y
    · rw [eq];exact mem_insert_self ..
    have ne : b ≠ u := by rintro rfl;exact no _ ub
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,
      mem_filter.mpr ⟨mem_univ _,eq,tr ub (line b eq bn)⟩⟩)
  have sz : (T.image f).card ≤ S.card :=
    card_image_le.trans ((card_insert_le _ _).trans (le_of_eq (card_erase_add_one mu)))
  have step (v) (hv : v ∈ T) : R u (f v) := by
    have m : f v ∈ S := (eq_of_subset_of_card_le sub sz).symm ▸ mem_image_of_mem _ hv
    exact (mem_filter.mp m).2.2
  exact ⟨step y (mem_insert_self ..), fun v vy uv p =>
    step v (mem_insert_of_mem (mem_erase.mpr ⟨uv.symm,mem_filter.mpr ⟨mem_univ _,vy,p⟩⟩))⟩

/-- If all the remaining consecutive steps can be traversed in the same relation,
that relation isolates y and contains every one of these steps as a direct arc. -/
lemma chain_rigid [Fintype V] {D : V → V → Prop} {y : V}
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (irr : ∀ v, ¬ D v v) (no : ∀ v, ¬ ReflTransGen D v (f v))
    (line : ∀ v, v ≠ y → f v ≠ y → ReflTransGen D (f v) v) :
    (∀ u, u ≠ y → ¬ ReflTransGen D y u) ∧
    (∀ u, u ≠ y → ¬ ReflTransGen D u y) ∧
    ∀ v, v ≠ y → f v ≠ y → D (f v) v := by
  have cut {u : V} (uy : u ≠ y) :=
    last_and_drop (surj orb) (fun _ => .refl) (fun p q => p.trans q) no line uy
  have out (u : V) (uy : u ≠ y) (p : ReflTransGen D y u) : False :=
    no y (p.trans (cut uy).1)
  have inc (u : V) (uy : u ≠ y) (p : ReflTransGen D u y) : False := by
    let S := {v | v ≠ y ∧ ReflTransGen D v y}
    have close (v : V) (h : v ∈ S) : f v ∈ S := by
      have fy : f v ≠ y := by
        intro eq
        exact no v (by rw [eq];exact h.2)
      exact ⟨fy,(line v h.1 fy).trans h.2⟩
    have h : y ∈ S := by rw [orb S ⟨u,uy,p⟩ close];exact Set.mem_univ _
    exact h.1 rfl
  refine ⟨out,inc,?_⟩
  intro v vy fy
  have neq : f v ≠ v := by
    intro h;exact no v (by rw [h])
  rcases (line v vy fy).cases_head with eq|⟨w,e,p⟩
  · exact False.elim (neq eq)
  by_cases wv : w = v
  · rwa [wv] at e
  have wy : w ≠ y := by rintro rfl;exact out _ vy p
  have a : ReflTransGen D (f v) w := .single e
  have b := (cut wy).2 v vy wv p
  have nw : f v ≠ w := by rintro rfl;exact irr _ e
  exact False.elim (no w (b.trans ((cut fy).2 w wy nw a)))

/-- Even after skipping any one vertex, some consecutive pair has no forward
monochromatic route in the prescribed colour. The route may use all vertices. -/
theorem gap [Fintype V]
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v k, ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) v (f v))
    (y : V) (k : I) :
    ∃ v, v ≠ y ∧ f v ≠ y ∧ ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) (f v) v := by
  let D := fun a b => G.Adj a b ∧ c a b = k
  have ne (t : V) : f t ≠ t := by
    intro h;have a := adj t;rw [h] at a;exact ht.1 _ a
  have no (t : V) : ¬ ReflTransGen D t (f t) := by
    intro p
    rcases p.cases_head with eq|⟨_,e,h⟩
    · exact ne t eq.symm
    · exact miss t k (.head' e h)
  by_contra fail
  have line (v : V) (vy : v ≠ y) (fy : f v ≠ y) : ReflTransGen D (f v) v :=
    (Classical.byContradiction (fun ng => fail ⟨v,vy,fy,ng⟩) : TransGen D (f v) v).to_reflTransGen
  obtain ⟨out,inc,arc⟩ := chain_rigid orb (fun v a => ht.1 _ a.1) no line
  let S := {v | G.Adj v y}
  have step (v : V) (vy : v ∈ S) : f v ∈ S := by
    have vy' : v ≠ y := by intro h;subst v;exact ht.1 _ vy
    have fy : f v ≠ y := by
      intro e;have h := adj v;rw [e] at h;exact asymm ht h vy
    apply (ht.2 _ _ fy).mpr
    intro yf
    obtain ⟨fv,fk⟩ := arc v vy' fy
    have ny : c y (f v) ≠ k := fun e => out _ fy (.single ⟨yf,e⟩)
    have nv : c v y ≠ k := fun e => inc _ vy' (.single ⟨vy,e⟩)
    have eq := nr y (f v) v yf fv vy (by rw [fk];exact ny) (by rw [fk];exact nv.symm)
    exact miss v (c v y) (.tail (.single ⟨vy,rfl⟩) ⟨yf,eq⟩)
  have mem : y ∈ S := by rw [orb _ ⟨f y,adj y⟩ step];exact Set.mem_univ _
  exact ht.1 y mem

/-- A directed triangle cannot consist entirely of missed pairs. -/
lemma no_three
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v k, ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) v (f v))
    (v : V) : f (f (f v)) ≠ v := by
  intro eq
  have av : G.Adj v (f (f v)) := by
    have e := adj (f (f v))
    rwa [eq] at e
  have first : c v (f (f v)) ≠ c (f (f v)) (f v) :=
    fun e => miss v _ (.tail (.single ⟨av,e⟩) ⟨adj _,rfl⟩)
  have second : c (f (f v)) (f v) ≠ c (f v) v := by
    intro e
    apply miss (f (f v)) (c (f v) v)
    rw [eq]
    exact .tail (.single ⟨adj _,e⟩) ⟨adj _,rfl⟩
  have third := nr _ _ _ av (adj _) (adj _) first second
  exact miss (f v) (c (f v) v) (.tail (.single ⟨adj _,rfl⟩) ⟨av,third⟩)

/-- In a cyclic list with no triangles, an edge family not covered by one vertex
contains a matching of size two. -/
lemma matching_two (inj : Function.Injective f)
    (ne : ∀ v, f (f (f v)) ≠ v) (P : V → Prop)
    (gapAt : ∀ y, ∃ v, v ≠ y ∧ f v ≠ y ∧ P v) (a : V) :
    ∃ u v, P u ∧ P v ∧ u ≠ v ∧ u ≠ f v ∧ f u ≠ v ∧ f u ≠ f v := by
  obtain ⟨r,_,_,pr⟩ := gapAt a
  obtain ⟨s,sr,fsr,ps⟩ := gapAt r
  by_cases se : s = f r
  · subst s
    obtain ⟨t,tr,ft,pt⟩ := gapAt (f r)
    by_cases te : f t = r
    · subst r
      exact ⟨f (f t),t,ps,pt,tr.symm,ft.symm,ne t,inj.ne tr.symm⟩
    · exact ⟨t,r,pt,pr,fun e => ft (congrArg f e),tr,te,ft⟩
  · exact ⟨s,r,ps,pr,sr,se,fsr,inj.ne sr⟩

theorem disjoint_gaps [Fintype V]
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ v k, ¬ TransGen (fun a b => G.Adj a b ∧ c a b = k) v (f v))
    (a : V) (k : I) :
    ∃ u v,
    (¬ TransGen (fun i j => G.Adj i j ∧ c i j = k) (f u) u) ∧
    (¬ TransGen (fun i j => G.Adj i j ∧ c i j = k) (f v) v) ∧
    u ≠ v ∧ u ≠ f v ∧ f u ≠ v ∧ f u ≠ f v :=
  matching_two (Finite.injective_iff_surjective.mpr (surj orb)) (no_three nr adj miss)
    _ (fun y => gap ht nr orb adj miss y k) a

/-- Certificates for a reflexive reach relation need only a decreasing rank for each target. -/
lemma ranks (D : V → V → Prop) (v : V) :
    ∃ d : V → ℕ, ∀ u, ReflTransGen D u v → u ≠ v →
      ∃ w, D u w ∧ ReflTransGen D w v ∧ d w < d u := by
  classical
  let P (u b : V) (n : ℕ) := ∃ p : ℕ → V,
    p 0 = u ∧ p n = b ∧ ∀ i < n, D (p i) (p (i+1))
  have someP {u b} (h : ReflTransGen D u b) : ∃ n, P u b n := by
    induction h with
    | refl => exact ⟨0,fun _ => u,rfl,rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | @tail a b _ e ih =>
      obtain ⟨n,p,pu,pn,ps⟩ := ih
      let q (j : ℕ) := if j ≤ n then p j else b
      refine ⟨n+1,q,by simp [q,pu],by simp [q],?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i;simpa only [q,if_pos (Nat.le_refl n),if_neg (Nat.not_succ_le_self n),pn] using e
      · simpa only [q,if_pos (show i ≤ n by omega),if_pos (show i+1 ≤ n by omega)] using ps i (by omega)
  have walk {p : ℕ → V} {n : ℕ} (h : ∀ i < n, D (p i) (p (i+1))) :
      ReflTransGen D (p 0) (p n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (fun i hi => h i (by omega))).tail (h n (by omega))
  let d (u : V) := if h : ReflTransGen D u v then Nat.find (someP h) else 0
  refine ⟨d,?_⟩
  intro u h ne
  have sp : P u v (d u) := by
    dsimp [d];rw [dif_pos h];exact Nat.find_spec _
  obtain ⟨p,pu,pv,s⟩ := sp
  have pos : 0 < d u := by
    by_contra! bad
    rw [show d u = 0 by omega,pu] at pv
    contradiction
  let q := fun i => p (i+1)
  have qt : q (d u - 1) = v := by unfold q;rw [Nat.sub_add_cancel pos];exact pv
  have qs : ∀ i < d u - 1, D (q i) (q (i+1)) := fun i hi => s (i+1) (by omega)
  have hq : ReflTransGen D (q 0) v := qt ▸ walk qs
  refine ⟨q 0,?_,hq,?_⟩
  · rw [← pu];exact s 0 pos
  · have le : d (q 0) ≤ d u - 1 := by
      unfold d
      rw [dif_pos hq]
      exact Nat.find_min' (someP hq) ⟨q,rfl,qt,qs⟩
    omega

/-- The converse. Ranks cannot certify an unreachable pair. -/
lemma ranks_sound {D R : V → V → Prop} {v : V} {d : V → ℕ}
    (step : ∀ u, R u v → u ≠ v → ∃ w, D u w ∧ R w v ∧ d w < d u)
    (u : V) (h : R u v) : ReflTransGen D u v := by
  suffices aux : ∀ n a, d a ≤ n → R a v → ReflTransGen D a v from aux _ u le_rfl h
  intro n
  induction n with
  | zero =>
    intro a le ha
    by_cases eq : a = v
    · rw [eq]
    obtain ⟨w,_,_,lt⟩ := step _ ha eq
    omega
  | succ n ih =>
    intro a le ha
    by_cases eq : a = v
    · rw [eq]
    obtain ⟨w,e,p,lt⟩ := step _ ha eq
    exact .head e (ih w (by omega) p)

lemma rev_orbit
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    {g : V → V} (gf : ∀ v, g (f v) = v) :
    ∀ S : Set V, S.Nonempty → (∀ v ∈ S, g v ∈ S) → S = Set.univ := by
  rintro S ⟨a,ha⟩ close
  apply Set.eq_univ_of_forall
  intro v
  by_contra nv
  have ct (x : V) (nx : x ∈ Sᶜ) : f x ∈ Sᶜ := by
    intro h
    exact nx (by simpa only [gf] using close (f x) h)
  have p : a ∈ Sᶜ := by rw [orb Sᶜ ⟨v,nv⟩ ct]; exact Set.mem_univ _
  exact p ha

lemma rev_misses
    (miss : ∀ u v, v ≠ u →
      ((∃ i, TransGen (fun a b => G.Adj a b ∧ c a b = i) u v) ↔ v ≠ f u))
    {g : V → V} (gf : ∀ v, g (f v) = v) (fg : ∀ v, f (g v) = v) :
    ∀ u v, v ≠ u →
      ((∃ i, TransGen (fun a b => G.Adj b a ∧ c b a = i) u v) ↔ v ≠ g u) := by
  intro u v ne
  constructor
  · rintro ⟨i,h⟩ eq
    exact ((miss v u ne.symm).mp ⟨i,TransGen.swap _ _ h⟩) (by rw [eq,fg])
  · intro nv
    have p : u ≠ f v := fun e => nv (by rw [e,gf])
    obtain ⟨i,h⟩ := (miss v u ne.symm).mpr p
    exact ⟨i,TransGen.swap _ _ h⟩

lemma relabel {J : Type} {p : I → J} (inj : Function.Injective p)
    (miss : ∀ u v, v ≠ u →
      ((∃ i, TransGen (fun a b => G.Adj a b ∧ c a b = i) u v) ↔ v ≠ f u)) :
    ∀ u v, v ≠ u →
      ((∃ j, TransGen (fun a b => G.Adj a b ∧ p (c a b) = j) u v) ↔ v ≠ f u) := by
  intro u v ne
  rw [← miss u v ne]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨x,_,eq⟩ := (follows h).1
    refine ⟨c u x, TransGen.mono (r := fun a b => G.Adj a b ∧ p (c a b) = j)
      (fun a b h => ⟨h.1,inj (h.2.trans eq.symm)⟩) u v h⟩
  · rintro ⟨i,h⟩
    exact ⟨p i, TransGen.mono (r := fun a b => G.Adj a b ∧ c a b = i)
      (fun a b h => ⟨h.1,congrArg p h.2⟩) u v h⟩

lemma rename_three (a b k : Fin 3) (ab : a ≠ b) (ka : k ≠ a) (kb : k ≠ b) :
    ∃ p : Fin 3 → Fin 3, Function.Injective p ∧ p a = 0 ∧ p b = 1 ∧ p k = 2 := by
  let p := fun i : Fin 3 => if i = a then (0 : Fin 3) else if i = b then 1 else 2
  have complete : ∀ r s t : Fin 3, r ≠ s → t ≠ r → t ≠ s →
      ∀ i : Fin 3, i = r ∨ i = s ∨ i = t := by decide
  refine ⟨p,?_,by simp [p],by simp [p,ab.symm],by simp [p,ka,kb]⟩
  intro i j h
  rcases complete a b k ab ka kb i with h1|h1|h1 <;>
    rcases complete a b k ab ka kb j with h2|h2|h2 <;> subst i <;> subst j <;>
    first | rfl | simp [p,ab.symm,ka,kb] at h

/-- The spoke belongs to a monochromatic strong component with at least three
named vertices y, w and t. The two arcs at y from this component are specified. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (c : V → V → Fin 3)
      (f : V → V) (R : Fin 3 → V → V → Prop),
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    Function.Bijective f →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ i u, R i u u) →
    (∀ i u v w, R i u v → R i v w → R i u w) →
    (∀ u v, G.Adj u v → R (c u v) u v) →
    (∀ i v, ∃ d : V → ℕ, ∀ u, R i u v → u ≠ v →
      ∃ w, G.Adj u w ∧ c u w = i ∧ R i w v ∧ d w < d u) →
    (∀ u v, (∃ i, R i u v) ↔ v ≠ f u) →
    (∀ y, ∃ u v a b, G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ G.Adj u v ∧
      c u v ≠ c y u ∧ G.Adj a y ∧ c a y ≠ c v y ∧ G.Adj y b ∧ c y b ≠ c y u) →
    (∀ i, ∃ u v, ¬ R i (f u) u ∧ ¬ R i (f v) v ∧
      u ≠ v ∧ u ≠ f v ∧ f u ≠ v ∧ f u ≠ f v) →
    ∀ x y z w t, f z = y → f y = x →
      c x y = 0 → c y z = 1 → G.Adj x z →
      G.Adj y w → c y w = 0 → G.Adj z w → c z w = 2 → G.Adj w x → c w x = 2 →
      t ≠ x → t ≠ y → t ≠ z → t ≠ w → G.Adj t y →
      ¬ R 2 w y → R 0 x w → R 2 z x → c t y = 0 →
      R 0 w t → R 0 w y → R 0 t w → R 0 y t → False

/-- The spoke has no monochromatic return of its own colour. The other return
has a forced last arc from outside the four marked vertices and continues to z. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (c : V → V → Fin 3)
      (f : V → V) (R : Fin 3 → V → V → Prop),
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    Function.Bijective f →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ i u, R i u u) →
    (∀ i u v w, R i u v → R i v w → R i u w) →
    (∀ u v, G.Adj u v → R (c u v) u v) →
    (∀ i v, ∃ d : V → ℕ, ∀ u, R i u v → u ≠ v →
      ∃ w, G.Adj u w ∧ c u w = i ∧ R i w v ∧ d w < d u) →
    (∀ u v, (∃ i, R i u v) ↔ v ≠ f u) →
    (∀ y, ∃ u v a b, G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ G.Adj u v ∧
      c u v ≠ c y u ∧ G.Adj a y ∧ c a y ≠ c v y ∧ G.Adj y b ∧ c y b ≠ c y u) →
    (∀ i, ∃ u v, ¬ R i (f u) u ∧ ¬ R i (f v) v ∧
      u ≠ v ∧ u ≠ f v ∧ f u ≠ v ∧ f u ≠ f v) →
    ∀ x y z w t, f z = y → f y = x →
      c x y = 0 → c y z = 1 → G.Adj x z →
      G.Adj y w → c y w = 0 → G.Adj z w → c z w = 2 → G.Adj w x → c w x = 2 →
      t ≠ x → t ≠ y → t ≠ z → t ≠ w → G.Adj t y →
      ¬ R 2 w y → R 0 x w → R 2 z x → c t y = 1 →
      ¬ R 0 w y → R 1 w t → R 1 w y → R 1 w z → R 1 t z → f w ≠ z → False

/-- Normal orientation with colours 0,1,2. The fourth vertex must return
to y. Its last incoming arc supplies a fifth distinct vertex. -/
lemma normal (same : H1) (other : H2) [Fintype V] {c : V → V → Fin 3}
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ u v, v ≠ u →
      ((∃ i, TransGen (fun a b => G.Adj a b ∧ c a b = i) u v) ↔ v ≠ f u))
    {x y z w : V} (zy : f z = y) (yx : f y = x)
    (a0 : c x y = 0) (a1 : c y z = 1) (xz : G.Adj x z)
    (yw : G.Adj y w) (cw : c y w = 0)
    (zw : G.Adj z w) (ck : c z w = 2) (wx : G.Adj w x) (cl : c w x = 2) : False := by
  let D := fun i a b => G.Adj a b ∧ c a b = i
  let R := fun i => ReflTransGen (D i)
  have ne (v : V) : f v ≠ v := by
    intro e;have p := adj v;rw [e] at p;exact ht.1 _ p
  have no (v : V) (i) : ¬ TransGen (D i) v (f v) :=
    fun p => (miss v _ (ne v)).mp ⟨i,p⟩ rfl
  have hit (u v : V) : (∃ i, R i u v) ↔ v ≠ f u := by
    by_cases e : v = u
    · subst v;exact iff_of_true ⟨0,.refl⟩ (ne _).symm
    refine ⟨?_,fun h => ?_⟩
    · rintro ⟨i,p⟩
      rcases ReflTransGen.cases_head p with eq|⟨b,r,s⟩
      · exact False.elim (e eq.symm)
      · exact (miss u v e).mp ⟨i,.head' r s⟩
    · obtain ⟨i,p⟩ := (miss u v e).mpr h
      exact ⟨i,p.to_reflTransGen⟩
  have perm : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr (surj orb),surj orb⟩
  have avoid (i) : ∃ u v, ¬ R i (f u) u ∧ ¬ R i (f v) v ∧ u ≠ v ∧
      u ≠ f v ∧ f u ≠ v ∧ f u ≠ f v := by
    obtain ⟨u,v,nu,nv,rest⟩ := disjoint_gaps ht nr orb adj no x i
    have pos {a} (q : R i (f a) a) : TransGen (D i) (f a) a := by
      rcases ReflTransGen.cases_head q with eq|⟨_,m,n⟩
      · exact False.elim (ne a eq)
      · exact .head' m n
    exact ⟨u,v,fun p => nu (pos p),fun p => nv (pos p),rest⟩
  have descent (i) (v) : ∃ d : V → ℕ, ∀ u, R i u v → u ≠ v →
      ∃ s, G.Adj u s ∧ c u s = i ∧ R i s v ∧ d s < d u := by
    obtain ⟨d,r⟩ := ranks (D i) v
    refine ⟨d,fun u p h => ?_⟩
    obtain ⟨s,⟨e,g⟩,q,b⟩ := r u p h
    exact ⟨s,e,g,q,b⟩
  have xy : G.Adj x y := yx ▸ adj y
  have yz : G.Adj y z := zy ▸ adj z
  have ywne : y ≠ w := by rintro rfl;exact ht.1 _ yw
  have xw : R 0 x w :=
    (ReflTransGen.single (show D 0 x y from ⟨xy,a0⟩)).tail ⟨yw,cw⟩
  have zx : R 2 z x :=
    (ReflTransGen.single (show D 2 z w from ⟨zw,ck⟩)).tail ⟨wx,cl⟩
  have forbid : ¬ R 2 w y := by
    intro p
    exact (hit z y).mp ⟨2,p.head ⟨zw,ck⟩⟩ zy.symm
  have get (i) (p : R i w y) :
      ∃ t, t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w ∧ G.Adj t y ∧ c t y = i ∧ R i w t := by
    rcases ReflTransGen.cases_tail p with eq|⟨t,q,ty,ci⟩
    · exact False.elim (ywne eq)
    have tx : t ≠ x := by
      intro eq
      subst t
      have i0 := ci.symm.trans a0
      rw [i0] at q
      exact (hit y x).mp ⟨0,q.head ⟨yw,cw⟩⟩ yx.symm
    exact ⟨t,tx,fun h => ht.1 _ (h ▸ ty),fun h => asymm ht yz (h ▸ ty),
      fun h => asymm ht yw (h ▸ ty),ty,ci,q⟩
  have a := same V G c f R ht nr perm orb adj (fun _ _ => .refl)
    (fun _ _ _ _ p q => p.trans q) (fun _ _ e => .single ⟨e,rfl⟩) descent hit
    (palettes ht perm nr adj miss) avoid x y z w
  have b := other V G c f R ht nr perm orb adj (fun _ _ => .refl)
    (fun _ _ _ _ p q => p.trans q) (fun _ _ e => .single ⟨e,rfl⟩) descent hit
    (palettes ht perm nr adj miss) avoid x y z w
  by_cases r : R 0 w y
  · obtain ⟨t,tx,ty,tz,tw,e,g,p⟩ := get 0 r
    exact a t zy yx a0 a1 xz yw cw zw ck wx cl tx ty tz tw e forbid xw zx
      g p r ((ReflTransGen.single ⟨e,g⟩).tail ⟨yw,cw⟩) (p.head ⟨yw,cw⟩)
  · have fy : y ≠ f w := by
      intro eq
      have uz : w ≠ z := by rintro rfl;exact ht.1 _ zw
      exact uz (perm.1 (eq.symm.trans zy.symm))
    obtain ⟨i,p⟩ := (hit w y).mpr fy
    have i1 : i = 1 := by
      have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
      rcases h with h|h|h
      · subst i;exact False.elim (r p)
      · exact h
      · subst i;exact False.elim (forbid p)
    subst i
    obtain ⟨t,tx,ty,tz,tw,e,g,q⟩ := get 1 p
    have wz : R 1 w z := p.tail ⟨yz,a1⟩
    exact b t zy yx a0 a1 xz yw cw zw ck wx cl tx ty tz tw e forbid xw zx
      g r q p wz ((ReflTransGen.single ⟨e,g⟩).tail ⟨yz,a1⟩) ((hit w z).mp ⟨1,wz⟩).symm

lemma oriented (same : H1) (other : H2) [Fintype V] {c : V → V → Fin 3}
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (adj : ∀ v, G.Adj (f v) v)
    (miss : ∀ u v, v ≠ u →
      ((∃ i, TransGen (fun a b => G.Adj a b ∧ c a b = i) u v) ↔ v ≠ f u))
    {x y z w : V} (zy : f z = y) (yx : f y = x)
    (diff : c x y ≠ c y z) (xz : G.Adj x z) {k : Fin 3}
    (ka : k ≠ c x y) (kb : k ≠ c y z)
    (zw : G.Adj z w) (ck : c z w = k) (wx : G.Adj w x) (cl : c w x = k)
    (yw : G.Adj y w) (cw : c y w = c x y) : False := by
  obtain ⟨p,inj,p0,p1,p2⟩ := rename_three _ _ _ diff ka kb
  refine normal same other (c := fun i j => p (c i j)) ht ?_ orb adj (relabel inj miss)
    zy yx p0 p1 xz yw ((congrArg p cw).trans p0)
    zw ((congrArg p ck).trans p2) wx ((congrArg p cl).trans p2)
  intro i j l a b d u v
  exact congrArg p (nr i j l a b d (fun e => u (congrArg p e)) (fun e => v (congrArg p e)))

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4.H1 := by
  intro same other V inst ne G c f ht nr orb adj miss _ z y x diff xz k ka kb w zw ck wx cl e
  rcases e with ⟨yw,cw⟩|⟨wy,cw⟩
  · exact oriented same other ht nr orb adj miss rfl rfl diff xz ka kb zw ck wx cl yw cw
  · let E := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr (surj orb),surj orb⟩
    let g := E.symm
    have gf (v : V) : g (f v) = v := E.symm_apply_apply v
    have fg (v : V) : f (g v) = v := E.apply_symm_apply v
    let T : Digraph V := ⟨fun i j => G.Adj j i⟩
    have tt : IsTournament T := ⟨ht.1,fun i j h => ht.2 j i h.symm⟩
    have path (v) : T.Adj (g v) v := by
      have a := adj (g v)
      rw [fg] at a
      exact a
    refine oriented same other (G := T) (c := fun i j => c j i)
      tt ?_ (rev_orbit orb gf) path (rev_misses miss gf fg)
      (gf y) (gf z) diff.symm xz kb ka wx cl zw ck wy cw
    intro a b d ab bd da nd ne'
    exact (nr a d b da bd ab ne'.symm nd.symm).symm

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R1

