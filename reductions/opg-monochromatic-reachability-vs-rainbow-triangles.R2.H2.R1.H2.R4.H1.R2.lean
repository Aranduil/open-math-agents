import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R2
-- Credit: @Dirac-sea1
-- Source: https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
-- SPDX-License-Identifier: Apache-2.0

/-!
# Path colours on the cycle of missed pairs

We reduce the two-arc return question to three open cases. Every path
colour here refers to a nonempty monochromatic walk in the given graph.
The two orientations of the last spoke are retained in every case.

* Two distinct vertices are mutually reachable in two colours. Then each
  has all three colours coming in and going out. The two pairs obtained
  by shifting one endpoint on the cycle have only the third colour.
* Otherwise every vertex meets every colour. If an ordered pair still
  has two path colours, minimise the sum of the two walk lengths. There
  are no repeated vertices or shared interiors. Proper chords on either
  path face backwards and all arcs across interiors have the third colour.
* Otherwise path colours are unique. Every colour joining the ends of a
  simple forward interval occurs on a step of that interval. At a change,
  the first and last intermediate vertices of a return have forced path
  colours to and from the centre. In particular the marked pair has both
  specified path colours, one each way. Three consecutive cycle steps
  cannot use three different colours.

The interval assertion concerns occurrence of a colour. It does not give
a path inside the interval. No subtournament minimality is assumed.

Background and credits. The cycle goes back to Shen Minggang. See
Georgakopoulos and Sprüssel, On 3-coloured tournaments, arXiv:0904.1967,
Lemmas 2.5 and 3.2–3.4 and Theorem 3.1 for related results under minimality.
Here we use entrances and exits along the orbit and monochromatic strong
components. The original formalization is by @LAPRAI. We use crossing from
@zxcipo753 in R4. The wedge argument in out_diff and the reversal of
directed walks are related to @minimumnz's R4.H1.R1, which splits on the
colour of a return to the centre and proves disjoint breaks.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles Relation
open OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4 (crossing)

variable {V : Type} {G : Digraph V} {c : V → V → Fin 3} {f : V → V}
  {R : Fin 3 → V → V → Prop}

private lemma onto
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) :
    Function.Surjective f := by
  intro x
  have h := orb (Set.range f) ⟨f x, x, rfl⟩ (fun v _ => ⟨v, rfl⟩)
  exact (show x ∈ Set.range f from h.symm ▸ Set.mem_univ x)

private lemma backward
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    {A : Set V} (ne : A.Nonempty) {y : V} (ny : y ∉ A) :
    ∃ v, v ∉ A ∧ f v ∈ A := by
  by_contra h
  have cl : ∀ v ∈ Aᶜ, f v ∈ Aᶜ := fun v hv hfv => h ⟨v, hv, hfv⟩
  obtain ⟨z, hz⟩ := ne
  have fail : z ∈ Aᶜ := (orb _ ⟨y, ny⟩ cl).symm ▸ Set.mem_univ z
  exact fail hz

/-- Two entrances to a finite set rule out a unique exit value. -/
private lemma second_exit [Fintype V] (inj : Function.Injective f)
    (A : Set V) {s t : V} (sn : s ∉ A) (tn : t ∉ A)
    (fs : f s ∈ A) (ft : f t ∈ A) (st : s ≠ t) (y : V) :
    ∃ r ∈ A, f r ∉ A ∧ f r ≠ y := by
  classical
  by_contra h
  let p (u : A) : V := if f u.val ∈ A then u.val else s
  have mem (u : A) : f (p u) ∈ A := by
    unfold p
    split
    · assumption
    · exact fs
  let g (u : A) : A := ⟨f (p u), mem u⟩
  have ix : Function.Injective g := by
    intro u v e
    have ev : p u = p v := inj (congrArg Subtype.val e)
    apply Subtype.ext
    unfold p at ev
    split at ev <;> split at ev
    · exact ev
    · exact False.elim (sn (ev ▸ u.property))
    · exact False.elim (sn (ev.symm ▸ v.property))
    · apply inj
      have hy (a : A) (ha : f a.val ∉ A) : f a.val = y :=
        Classical.byContradiction (fun bad => h ⟨a.val, a.property, ha, bad⟩)
      exact (hy u (by assumption)).trans (hy v (by assumption)).symm
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp ix) ⟨f t, ft⟩
  have pt : p u = t := inj (congrArg Subtype.val hu)
  unfold p at pt
  split at pt
  · exact tn (pt ▸ u.property)
  · exact st pt

private lemma take_step
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    {u v : V} (e : G.Adj u v) : R (c u v) u v :=
  (mat _ _ _).mpr (.single ⟨e, rfl⟩)

private lemma join_paths
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    {i : Fin 3} {u v w : V} (p : R i u v) (q : R i v w) : R i u w :=
  (mat _ _ _).mpr (((mat _ _ _).mp p).trans ((mat _ _ _).mp q))

private lemma ne_adj (ht : IsTournament G) {u v : V} (e : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact ht.1 _ e

private lemma asymmetric (ht : IsTournament G) {u v : V} (e : G.Adj u v) : ¬ G.Adj v u :=
  (ht.2 u v (ne_adj ht e)).mp e

private lemma mates
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    {i : Fin 3} {y r : V} (p : R i y r) (q : R i r y) :
    ∃ u, u ≠ y ∧ u ≠ r ∧ R i y u ∧ R i u y := by
  obtain ⟨u, ⟨yu, cu⟩, ur⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp p)
  obtain ⟨v, ⟨rv, cv⟩, vy⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp q)
  by_cases e : u = r
  · have vy' : v ≠ y := by
      intro h
      subst v
      subst u
      exact asymmetric ht yu rv
    refine ⟨v, vy', (ne_adj ht rv).symm, (mat _ _ _).mpr
      (((mat _ _ _).mp p).tail ⟨rv, cv⟩), ?_⟩
    rcases vy.cases_head with h | ⟨w, e, h⟩
    · exact (vy' h).elim
    · exact (mat _ _ _).mpr (.head' e h)
  exact ⟨u, (ne_adj ht yu).symm, e, (mat _ _ _).mpr (.single ⟨yu, cu⟩),
    (mat _ _ _).mpr (TransGen.trans_right ur ((mat _ _ _).mp q))⟩

/-- A nontrivial orbit has no point at which one outgoing colour suffices. -/
private lemma out_diff
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (perm : Function.Bijective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    (y : V) (b : Fin 3) : ∃ u, u ≠ y ∧ ∃ i, i ≠ b ∧ R i y u := by
  have ne (v : V) := ne_adj ht (adj v)
  have no (v : V) (i) (r : R i v (f v)) := ((hit v _ (ne v)).mp ⟨i, r⟩) rfl
  obtain ⟨z, hz⟩ := perm.2 y
  subst y
  have xz : f (f z) ≠ z := by
    intro e
    have h := adj (f z)
    rw [e] at h
    exact asymmetric ht (adj z) h
  obtain ⟨i, p⟩ := (hit z _ xz).mpr (ne _)
  obtain ⟨u,v,h,⟨uv,cu⟩,g,yu,nv⟩ :=
    crossing (P := G.Adj (f z)) ((mat _ _ _).mp p) (adj z) (asymmetric ht (adj (f z)))
  have vy : G.Adj v (f z) := by
    apply (ht.2 _ _ _).mpr nv
    intro e
    exact no z i ((mat _ _ _).mpr (by rw [← e]; exact .tail' h ⟨uv,cu⟩))
  have ni : c (f z) u ≠ i :=
    fun e => no (f z) i ((mat _ _ _).mpr (.head' ⟨yu,e⟩ (g.head ⟨uv,cu⟩)))
  have nj : c v (f z) ≠ i :=
    fun e => no z i ((mat _ _ _).mpr (.tail' (h.tail ⟨uv,cu⟩) ⟨vy,e⟩))
  have eq := nr _ _ _ yu uv vy (cu.symm ▸ ni) (cu.symm ▸ nj.symm)
  by_cases e : c (f z) u = b
  · have ny : f v ≠ f z := by intro he; have t := adj v; rw [he] at t; exact asymmetric ht vy t
    obtain ⟨j,pj⟩ := (hit _ _ ny).mpr (fun he => ne_adj ht vy (perm.1 he))
    refine ⟨_, ny, j, ?_, pj⟩
    intro h'
    have jv : c v (f z) = j := eq.symm.trans (e.trans h'.symm)
    exact no v j ((mat _ _ _).mpr (((mat _ _ _).mp pj).head ⟨vy,jv⟩))
  · exact ⟨_, (ne_adj ht yu).symm, _, e, take_step mat yu⟩

private lemma colour_choice :
    ∀ a k : Fin 3, a ≠ k → ∃ b, b ≠ a ∧ b ≠ k ∧
      ∀ i : Fin 3, i ≠ k → i = a ∨ i = b := by decide

private lemma miss_pair
    (ht : IsTournament G) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    (v : V) (i) (r : R i v (f v)) : False :=
  ((hit v _ (ne_adj ht (adj v))).mp ⟨i, r⟩) rfl

/-- A missing incident colour limits both directions of reachability at y.
Even a two-colour path palette is then impossible at y. -/
private lemma local_palettes
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (perm : Function.Bijective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    (y : V) (k a b : Fin 3)
    (ab : ∀ i, i ≠ k → i = a ∨ i = b)
    (lack : ¬ ∃ v, (G.Adj y v ∧ c y v = k) ∨ (G.Adj v y ∧ c v y = k)) :
    (∀ i v, R i y v ∨ R i v y → i = a ∨ i = b) ∧
    (∀ v, v ≠ y → R a y v → R b y v → False) ∧
    (∀ v, v ≠ y → R a v y → R b v y → False) := by
  have lim (i v) (h : R i y v ∨ R i v y) : i = a ∨ i = b := by
    apply ab
    rintro rfl
    rcases h with p | p
    · obtain ⟨u, e, _⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp p)
      exact lack ⟨u, Or.inl e⟩
    · obtain ⟨u, _, e⟩ := TransGen.tail'_iff.mp ((mat _ _ _).mp p)
      exact lack ⟨u, Or.inr e⟩
  refine ⟨lim, ?_, ?_⟩
  · intro v vy pa pb
    obtain ⟨t, rfl⟩ := perm.2 v
    have yt : y ≠ t := by rintro rfl; exact miss_pair ht adj hit _ _ pa
    obtain ⟨i, h⟩ := (hit t y yt).mpr vy.symm
    rcases lim i t (.inr h) with rfl | rfl
    · exact miss_pair ht adj hit _ _ (join_paths mat h pa)
    · exact miss_pair ht adj hit _ _ (join_paths mat h pb)
  · intro v vy pa pb
    have ny : f v ≠ y := by rintro rfl; exact miss_pair ht adj hit _ _ pa
    obtain ⟨i, h⟩ := (hit y (f v) ny).mpr (fun e => vy (perm.1 e))
    rcases lim i (f v) (.inl h) with rfl | rfl
    · exact miss_pair ht adj hit _ _ (join_paths mat pa h)
    · exact miss_pair ht adj hit _ _ (join_paths mat pb h)

/-- Crossing from an a-component to a b-component of y and back.
The modification of A ensures neither required leg is the missing pair. -/
private lemma bridge
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (inj : Function.Injective f) {A : Set V} {y r u : V}
    (ny : y ∉ A) (ar : r ∈ A) (ru : r ≠ u) (fu : f u ∉ A) (fy : f r ≠ y) :
    ∃ s, s ∉ A ∧ f s ∈ A ∧ s ≠ f r ∧ f s ≠ u := by
  let D := {v | (v ∈ A ∧ v ≠ u) ∨ v = f r}
  have nd : y ∉ D := fun h => h.elim (fun h => ny h.1) fy.symm
  obtain ⟨s, ns, fs⟩ := backward orb (A := D) ⟨r, .inl ⟨ar, ru⟩⟩ nd
  rcases fs with ⟨hs, xu⟩ | e
  · refine ⟨s, ?_, hs, fun e => ns (.inr e), xu⟩
    intro h
    exact ns (.inl ⟨h, fun e => fu (e ▸ hs)⟩)
  · exact (ns (.inl ((inj e).symm ▸ (show r ∈ A ∧ r ≠ u from ⟨ar, ru⟩)))).elim

/-- If one colour is absent at y, two other vertices lie together in two
different monochromatic strong components, one of the colours being absent at y. -/
private lemma double_component [Fintype V]
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    (y : V) (k : Fin 3)
    (lack : ¬ ∃ v, (G.Adj y v ∧ c y v = k) ∨ (G.Adj v y ∧ c v y = k)) :
    ∃ r u a, r ≠ u ∧ a ≠ k ∧ R a r u ∧ R a u r ∧ R k r u ∧ R k u r := by
  have perm : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr (onto orb), onto orb⟩
  have no := miss_pair ht adj hit
  let a := c (f y) y
  have ay : R a (f y) y := take_step mat (adj y)
  have ak : a ≠ k := fun e => lack ⟨f y, .inr ⟨adj y,e⟩⟩
  obtain ⟨b, _, _, ab⟩ := colour_choice a k ak
  obtain ⟨lim, left, right⟩ := local_palettes ht mat perm adj hit y k a b ab lack
  let A := {v | v ≠ y ∧ R a y v}
  have ny : y ∉ A := fun (h : y ≠ y ∧ R a y y) => h.1 rfl
  have nfy : f y ∉ A := fun h => no _ _ h.2
  have ne : A.Nonempty := by
    obtain ⟨v, vy, i, ib, p⟩ := out_diff ht nr mat perm adj hit y b
    have ia := (lim i v (.inl p)).resolve_right ib
    exact ⟨v, vy, ia ▸ p⟩
  have enter (s) : s ∉ A ∧ f s ∈ A ↔ s ≠ y ∧ R b y s ∧ R b s y := by
    constructor
    · rintro ⟨sn, fs⟩
      have sy : s ≠ y := by rintro rfl; exact nfy fs
      have na : ¬ R a s y := fun p => no s a (join_paths mat p fs.2)
      have nf : s ≠ f y := by rintro rfl; exact na ay
      obtain ⟨i, pi⟩ := (hit y _ sy).mpr nf
      obtain ⟨j, pj⟩ := (hit s _ sy.symm).mpr fs.1.symm
      have ib := (lim i s (.inl pi)).resolve_left (fun e => sn ⟨sy, e ▸ pi⟩)
      have jb := (lim j s (.inr pj)).resolve_left (fun e => na (e ▸ pj))
      exact ⟨sy, ib ▸ pi, jb ▸ pj⟩
    · rintro ⟨sy, ps, qs⟩
      have fy : f s ≠ y := fun e => no s b (e.symm ▸ qs)
      obtain ⟨j, pj⟩ := (hit y _ fy).mpr (fun e => sy (perm.1 e))
      have ja := (lim j (f s) (.inl pj)).resolve_right
        (fun e => no s b (join_paths mat qs (e ▸ pj)))
      exact ⟨fun h => left s sy h.2 ps, fy, ja ▸ pj⟩
  obtain ⟨s, sn, fs⟩ := backward orb ne ny
  obtain ⟨_, ps, qs⟩ := (enter s).mp ⟨sn, fs⟩
  obtain ⟨t, ty, ts, pt, qt⟩ := mates ht mat ps qs
  obtain ⟨tn, ft⟩ := (enter t).mpr ⟨ty, pt, qt⟩
  obtain ⟨r, ar, fr, fry⟩ := second_exit perm.1 A sn tn fs ft ts.symm y
  obtain ⟨i, pi⟩ := (hit y _ fry).mpr (fun e => ar.1 (perm.1 e))
  have ib := (lim i (f r) (.inl pi)).resolve_left (fun e => fr ⟨fry, e ▸ pi⟩)
  obtain ⟨j, pj⟩ := (hit r _ ar.1.symm).mpr fry.symm
  have ja := (lim j r (.inr pj)).resolve_right
    (fun e => no r b (join_paths mat (e ▸ pj) (ib ▸ pi)))
  have qr : R a r y := ja ▸ pj
  obtain ⟨u, uy, ur, pu, qu⟩ := mates ht mat ar.2 qr
  have au : u ∈ A := ⟨uy, pu⟩
  have leg (p q : V) (ap : p ∈ A) (aq : q ∈ A) (pq : p ≠ q)
      (rp : R a p y) (rq : R a q y) : R k p q := by
    have fq : f q ∉ A := fun h => no q a (join_paths mat rq h.2)
    have fpy : f p ≠ y := fun e => no p a (e.symm ▸ rp)
    obtain ⟨l, nl, fl, np, nq⟩ := bridge orb perm.1 ny ap pq fq fpy
    obtain ⟨ly, pl, ql⟩ := (enter l).mp ⟨nl,fl⟩
    obtain ⟨d, pd⟩ := (hit p l (fun e => nl (e.symm ▸ ap))).mpr np
    obtain ⟨e, pe⟩ := (hit l q (fun e => nl (e ▸ aq))).mpr nq.symm
    have dk : d = k := by
      by_contra h
      rcases ab d h with rfl | rfl
      · exact nl ⟨ly, join_paths mat ap.2 pd⟩
      · exact right p ap.1 rp (join_paths mat pd ql)
    have ek : e = k := by
      by_contra h
      rcases ab e h with rfl | rfl
      · exact right l ly (join_paths mat pe rq) ql
      · exact left q aq.1 aq.2 (join_paths mat pl pe)
    exact join_paths mat (dk ▸ pd) (ek ▸ pe)
  exact ⟨r,u,a,ur.symm,ak,join_paths mat qr pu,join_paths mat qu ar.2,
    leg r u ar au ur.symm qr qu, leg u r au ar ur qu qr⟩

private lemma third_unique :
    ∀ a b k i : Fin 3, a ≠ b → a ≠ k → b ≠ k → i ≠ a → i ≠ k → i = b := by
  intro a b k i
  omega

/-- A cycle step x → s leaving a k-component in a different colour a.
Every other member u is reached from s only in the remaining colour b.
The route must have an interior vertex, which sees x and u in different colours. -/
private lemma split_leg
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    {x s u : V} {a b k : Fin 3}
    (xs : G.Adj x s) (ca : c x s = a) (xu : x ≠ u) (ab : a ≠ b)
    (ak : a ≠ k) (bk : b ≠ k) (toU : R k x u) (toX : R k u x)
    (no : ∀ i, R i s x → False)
    (out : ∀ v, v ≠ x → v ≠ s → ∃ i, R i s v)
    (inc : ∀ v, v ≠ x → v ≠ s → ∃ i, R i v x) :
    ∃ p, p ≠ x ∧ p ≠ u ∧ R a p x ∧ R b p u := by
  have ax : R a x s := ca ▸ take_step mat xs
  have us : u ≠ s := by
    rintro rfl
    exact ak (one _ _ _ _ xu ax toU)
  obtain ⟨j, pj⟩ := out u xu.symm us
  have bj : j = b := third_unique a b k j ab ak bk
    (fun e => ak (one _ _ _ _ xu (join_paths mat ax (e ▸ pj)) toU))
    (fun e => no k (join_paths mat (e ▸ pj) toX))
  have bu : R b s u := bj ▸ pj
  have not_arc : ¬ G.Adj s u := by
    intro su
    obtain ⟨v,w,h,⟨vw,cw⟩,g,sv,ns⟩ :=
      crossing (P := G.Adj s) ((mat _ _ _).mp toX) su (asymmetric ht xs)
    have wx : R k x w := (mat _ _ _).mpr
      (TransGen.trans_left ((mat _ _ _).mp toU) (h.tail ⟨vw,cw⟩))
    have ws : G.Adj w s := by
      apply (ht.2 _ _ _).mpr ns
      rintro rfl
      exact ak (one _ _ _ _ (ne_adj ht xs) ax wx)
    have vs : c s v ≠ k := fun e => no _ ((mat _ _ _).mpr (.head' ⟨sv,e⟩ (g.head ⟨vw,cw⟩)))
    have bs : c s v = b := by
      apply third_unique a b k _ ab ak bk _ vs
      intro e
      have xv : x ≠ v := by rintro rfl; exact asymmetric ht xs sv
      have pv := (mat k x v).mpr (TransGen.trans_left ((mat _ _ _).mp toU) h)
      exact ak (one _ _ _ _ xv (join_paths mat ax (e ▸ take_step mat sv)) pv)
    have nw : c w s ≠ b := by
      intro e
      have wu : w ≠ u := by rintro rfl; exact asymmetric ht su ws
      have pu := (mat k w u).mpr (TransGen.trans_right g ((mat _ _ _).mp toU))
      exact bk (one _ _ _ _ wu (join_paths mat (e ▸ take_step mat ws) bu) pu)
    have nk : c w s ≠ k := fun e => ak
      (one _ _ _ _ (ne_adj ht xs) ax (join_paths mat wx (e ▸ take_step mat ws)))
    exact nw ((nr s v w sv vw ws (cw.symm ▸ vs) (cw.symm ▸ nk.symm)).symm.trans bs)
  obtain ⟨p,⟨sp,cb⟩,tail⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp bu)
  have pu : p ≠ u := by rintro rfl; exact not_arc sp
  have px : p ≠ x := by rintro rfl; exact asymmetric ht xs sp
  have bp : R b p u := by
    rcases tail.cases_head with e | ⟨v,h,g⟩
    · exact (pu e).elim
    · exact (mat _ _ _).mpr (.head' h g)
  obtain ⟨i, pi⟩ := inc p px (ne_adj ht sp).symm
  have sb : R b s p := (mat _ _ _).mpr (.single ⟨sp,cb⟩)
  have ia : i = a := third_unique b a k i ab.symm bk ak
    (fun e => no _ (join_paths mat sb (e ▸ pi)))
    (fun e => bk (one _ _ _ _ pu bp (join_paths mat (e ▸ pi) toU)))
  exact ⟨p,px,pu,ia ▸ pi,bp⟩

/-- In an instance with unique path colours, opposite non-component
colours at two different vertices of a strong component are impossible. -/
private lemma component_ends
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {x s u r : V} {a b k : Fin 3} (fs : f s = x) (fu : f u = r)
    (ca : c x s = a) (cb : c r u = b) (xu : x ≠ u)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (toU : R k x u) (toX : R k u x) : False := by
  subst x
  subst r
  have no := miss_pair ht adj hit
  obtain ⟨p,px,pu,pa,pb⟩ := split_leg ht nr mat one (adj s) ca xu ab ak bk toU toX
    (no s) (fun v vx vs => (hit s _ vs).mpr vx)
    (fun v vx vs => (hit v _ vx.symm).mpr (fun e => vs (inj e.symm)))
  let T : Digraph V := ⟨fun i j => G.Adj j i⟩
  have tt : IsTournament T := ⟨ht.1,fun i j h => ht.2 j i h.symm⟩
  have rev (i j l) (e : T.Adj i j) (d : T.Adj j l) (g : T.Adj l i)
      (n : c j i ≠ c l j) (m : c l j ≠ c i l) : c j i = c i l :=
    (nr _ _ _ g d e m.symm n.symm).symm
  have paths (i v w) : R i w v ↔ TransGen (fun a b => T.Adj a b ∧ c b a = i) v w :=
    ⟨fun h => TransGen.swap _ _ ((mat _ _ _).mp h),
      fun h => (mat _ _ _).mpr (TransGen.swap _ _ h)⟩
  obtain ⟨q,_,_,qb,qa⟩ := split_leg (R := fun i v w => R i w v)
    (c := fun v w => c w v) tt rev paths
    (fun i j v w vw => one i j w v vw.symm) (adj u : T.Adj u (f u))
    cb xu.symm ab.symm bk ak toU toX (no u)
    (fun v vu vr => (hit v _ vr.symm).mpr (fun e => vu (inj e.symm)))
    (fun v vu vr => (hit u _ vu).mpr vr)
  by_cases e : p = q
  · subst q
    obtain ⟨v,vx,vu,xv,xb⟩ := mates ht mat toU toX
    have uv := join_paths mat toX xv
    have vu' := join_paths mat xb toU
    have pv : p ≠ v := by rintro rfl; exact ak (one _ _ _ _ px pa xb)
    by_cases ep : G.Adj p v
    · have h := take_step mat ep
      have nk : c p v ≠ k := fun e => ak
        (one _ _ _ _ px pa (join_paths mat (e ▸ h) xb))
      have na : c p v ≠ a := fun e => ak
        (one _ _ _ _ vx.symm (join_paths mat qa (e ▸ h)) xv)
      have nb := third_unique a b k _ ab ak bk na nk
      exact bk (one _ _ _ _ vu.symm (join_paths mat qb (nb ▸ h)) uv)
    · have h := take_step mat ((ht.2 _ _ pv.symm).mpr ep)
      have nk : c v p ≠ k := fun e => ak
        (one _ _ _ _ px.symm qa (join_paths mat xv (e ▸ h)))
      have na : c v p ≠ a := fun e => ak
        (one _ _ _ _ vx (join_paths mat (e ▸ h) pa) xb)
      have nb := third_unique a b k _ ab ak bk na nk
      exact bk (one _ _ _ _ vu (join_paths mat (nb ▸ h) pb) vu')
  · exact ab (one _ _ _ _ e (join_paths mat pa qa) (join_paths mat pb qb))

private lemma along {n : ℕ} (hn : 1 < n) (P : ℕ → Prop) (first : P 1)
    (step : ∀ i, 0 < i → i + 1 < n → P i → P (i + 1)) : P (n - 1) := by
  have all (j : ℕ) (hj : 0 < j) (jn : j < n) : P j := by
    induction j with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · simpa only [h] using first
      exact step i (by omega) jn (ih (by omega) (by omega))
  exact all _ (by omega) (by omega)

/-- In a shortest interval with an extra colour k, compare every interior
vertex with both ends. A return other than k propagates its colour down
the interval. A k return gives a third vertex of the k-component that
propagates the colour of the first step. -/
private lemma interval_core
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {k : Fin 3} {n : ℕ} (hn : 1 < n) (p : ℕ → V)
    (edge : ∀ i, i < n → f (p (i + 1)) = p i)
    (distinct : ∀ i j, i < j → j ≤ n → p i ≠ p j)
    (main : R k (p 0) (p n))
    (short : ∀ i, 0 < i → i < n → ¬ R k (p 0) (p i) ∧ ¬ R k (p i) (p n)) : False := by
  let x := p 0
  let u := p n
  let a := c x (p 1)
  let b := c (p (n-1)) u
  have fs : f (p 1) = x := edge 0 (by omega)
  have fu : f u = p (n-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using edge (n-1) (by omega)
  have xu : x ≠ u := distinct 0 n (by omega) le_rfl
  have xs : G.Adj x (p 1) := fs ▸ adj (p 1)
  have ru : G.Adj (p (n-1)) u := fu ▸ adj u
  have ax : R a x (p 1) := take_step mat xs
  have bu : R b (p (n-1)) u := take_step mat ru
  have neq (i) (hi : 0 < i) (ni : i < n) : x ≠ p i ∧ p i ≠ u :=
    ⟨distinct _ _ hi ni.le, distinct _ _ ni le_rfl⟩
  have no := miss_pair ht adj hit
  have ends (i) (hi : 0 < i) (ni : i < n) :
      ∃ l j, l ≠ k ∧ j ≠ k ∧ l ≠ j ∧ R l x (p i) ∧ R j (p i) u := by
    obtain ⟨dx,du⟩ := neq i hi ni
    obtain ⟨l,pl⟩ := (hit x _ dx.symm).mpr
      (fun h => distinct 0 (i+1) (by omega) ni (inj ((edge i ni).trans h)).symm)
    have h : f (p i) = p (i-1) := by
      simpa only [Nat.sub_add_cancel hi] using edge (i-1) (by omega)
    obtain ⟨j,pj⟩ := (hit _ u du.symm).mpr
      (fun e => distinct (i-1) n (by omega) le_rfl (e.trans h).symm)
    have lk : l ≠ k := fun e => (short _ hi ni).1 (e ▸ pl)
    exact ⟨l,j,lk,fun e => (short _ hi ni).2 (e ▸ pj),
      fun e => lk (one _ _ _ _ xu (join_paths mat pl (e.symm ▸ pj)) main),pl,pj⟩
  obtain ⟨d,ret⟩ := (hit u x xu).mpr (fun e =>
    distinct 0 (n-1) (by omega) (by omega) (e.trans fu))
  by_cases dk : d = k
  · subst d
    obtain ⟨v,vx,vu,xv,vx'⟩ := mates ht mat main ret
    have vu' := join_paths mat vx' main
    have ak : a ≠ k := fun e => (short 1 (by omega) hn).1 (e ▸ ax)
    have bk : b ≠ k := fun e => (short (n-1) (by omega) (by omega)).2 (e ▸ bu)
    have away (i) (hi : 0 < i) (ni : i < n) : v ≠ p i :=
      fun e => (short _ hi ni).1 (e ▸ xv)
    have last : R a x (p (n-1)) := by
      apply along hn (fun i => R a x (p i)) ax
      intro i hi ni prev
      obtain ⟨l,j,lk,jk,lj,pl,pj⟩ := ends i hi (by omega)
      obtain ⟨m,h,mk,hk,mh,pm,ph⟩ := ends (i+1) (by omega) ni
      have vp := away i hi (by omega)
      have vq := away (i+1) (by omega) ni
      obtain ⟨t,pt⟩ := (hit v _ vp.symm).mpr
        (fun e => vq (inj (e.symm.trans (edge i (by omega)).symm)))
      obtain ⟨s,ps⟩ := (hit _ v vq).mpr (fun e => vp (e.trans (edge i (by omega))))
      have tk : t ≠ k := fun e => (short i hi (by omega)).1 (join_paths mat xv (e ▸ pt))
      have tj : t ≠ j := fun e => jk
        (one _ _ _ _ vu (join_paths mat (e ▸ pt) pj) vu')
      have tl := third_unique j l k _ lj.symm jk lk tj tk
      have sk : s ≠ k := fun e =>
        (short (i+1) (by omega) ni).2 (join_paths mat (e ▸ ps) vu')
      have sm : s ≠ m := fun e => mk
        (one _ _ _ _ vx.symm (join_paths mat pm (e ▸ ps)) xv)
      have st : s ≠ t := fun e =>
        no (p (i+1)) s ((edge i (by omega)).symm ▸ join_paths mat ps (e.symm ▸ pt))
      have tm := third_unique s m k _ sm sk mk st.symm tk
      have la := one _ _ _ _ (neq i hi (by omega)).1 pl prev
      exact (tm.symm.trans (tl.trans la)) ▸ pm
    have ab : a ≠ b := fun e =>
      ak (one _ _ _ _ xu (join_paths mat last (e.symm ▸ bu)) main)
    exact component_ends ht nr mat one inj adj hit fs fu rfl rfl xu ab ak bk main ret
  · have first : R d x (p 1) := by
      obtain ⟨l,j,lk,jk,lj,pl,pj⟩ := ends 1 (by omega) hn
      have dj : d ≠ j := fun e => no _ _ (fs.symm ▸ join_paths mat (e.symm ▸ pj) ret)
      exact (third_unique j l k _ lj.symm jk lk dj dk).symm ▸ pl
    have last : R d x (p (n-1)) := by
      apply along hn (fun i => R d x (p i)) first
      intro i hi ni prev
      obtain ⟨l,j,lk,jk,lj,pl,pj⟩ := ends (i+1) (by omega) ni
      have dj : d ≠ j := fun e =>
        no _ _ ((edge i (by omega)).symm ▸
          join_paths mat (e.symm ▸ pj) (join_paths mat ret prev))
      exact (third_unique j l k _ lj.symm jk lk dj dk).symm ▸ pl
    exact no _ _ (fu.symm ▸ join_paths mat ret last)

/-- In unique palettes, a colour joining the ends of an interval of the
cycle must actually occur on that interval. No minimality of the tournament
is needed. -/
private lemma interval_colour
    (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    (k : Fin 3) (n : ℕ) (p : ℕ → V) (hn : 0 < n)
    (edge : ∀ i, i < n → f (p (i + 1)) = p i)
    (distinct : ∀ i j, i < j → j ≤ n → p i ≠ p j)
    (main : R k (p 0) (p n)) :
    ∃ i, i < n ∧ c (p i) (p (i+1)) = k := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      have e : G.Adj (p 0) (p 1) := (edge 0 hn) ▸ adj (p 1)
      exact ⟨0,hn,one _ _ _ _ (ne_adj ht e) (take_step mat e) main⟩
    by_contra bad
    apply interval_core ht nr mat one inj adj hit (by omega : 1 < n) p edge distinct main
    intro i hi ni
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := ih i ni p hi
        (fun j hj => edge j (by omega))
        (fun j l jl li => distinct j l jl (by omega)) h
      exact bad ⟨j,by omega,e⟩
    · intro h
      have tail : R k (p (i+0)) (p (i+(n-i))) := by rwa [Nat.add_zero,Nat.add_sub_of_le ni.le]
      obtain ⟨j,hj,e⟩ := ih (n-i) (by omega) (fun l => p (i+l)) (by omega)
        (fun j hj => edge (i+j) (by omega))
        (fun j l jl li => distinct (i+j) (i+l) (by omega) (by omega)) tail
      exact bad ⟨i+j,by omega,e⟩

/-- A double u → v locks v → f(u) and the successor of v → u
to the remaining colour. The endpoints need not be neighbours. -/
private lemma locked
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {u v : V} {a b k : Fin 3} (uv : u ≠ v) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (pa : R a u v) (pb : R b u v) :
    R k v (f u) ∧ (∀ i, R i v (f u) → i = k) ∧
      ∀ z, f z = v → R k z u ∧ ∀ i, R i z u → i = k := by
  have no := miss_pair ht adj hit
  have fv : f u ≠ v := fun e => no _ _ (e.symm ▸ pa)
  have lock (i) (p : R i v (f u)) : i = k :=
    third_unique a k b _ ak ab bk.symm
      (fun e => no _ _ (join_paths mat pa (e ▸ p)))
      (fun e => no _ _ (join_paths mat pb (e ▸ p)))
  obtain ⟨i,pi⟩ := (hit v _ fv).mpr (fun e => uv (inj e))
  refine ⟨lock i pi ▸ pi,lock,?_⟩
  intro z zf
  subst v
  have side (j) (p : R j z u) : j = k :=
    third_unique a k b _ ak ab bk.symm
      (fun e => no _ _ (join_paths mat (e ▸ p) pa))
      (fun e => no _ _ (join_paths mat (e ▸ p) pb))
  obtain ⟨j,pj⟩ := (hit z u (fun e => fv (congrArg f e))).mpr uv
  exact ⟨side j pj ▸ pj,side⟩

private lemma full_vertex
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (perm : Function.Bijective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {u v : V} {a b : Fin 3} (uv : u ≠ v) (ab : a ≠ b)
    (pa : R a u v) (qa : R a v u) (pb : R b u v) (qb : R b v u) :
    ∀ i, (∃ w, G.Adj u w ∧ c u w = i) ∧ (∃ w, G.Adj w u ∧ c w u = i) := by
  intro i
  have ends : (∃ t, R i u t) ∧ (∃ s, R i s u) := by
    by_cases ia : i = a
    · subst i
      exact ⟨⟨_,pa⟩,⟨_,qa⟩⟩
    by_cases ib : i = b
    · subst i
      exact ⟨⟨_,pb⟩,⟨_,qb⟩⟩
    obtain ⟨z,hz⟩ := perm.2 v
    exact ⟨⟨_,(locked ht mat perm.1 adj hit uv.symm ab (Ne.symm ia) (Ne.symm ib) qa qb).1⟩,
      ⟨_,(locked ht mat perm.1 adj hit uv ab (Ne.symm ia) (Ne.symm ib) pa pb).2.2 z hz |>.1⟩⟩
  obtain ⟨⟨t,pt⟩,⟨s,ps⟩⟩ := ends
  obtain ⟨w,hw,_⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp pt)
  obtain ⟨r,_,hr⟩ := TransGen.tail'_iff.mp ((mat _ _ _).mp ps)
  exact ⟨⟨w,hw⟩,⟨r,hr⟩⟩

/-- Give an actual walk an integer length. -/
private lemma numbered {E : V → V → Prop} {x y : V} (h : TransGen E x y) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = x ∧ p n = y ∧ ∀ i, i < n → E (p i) (p (i+1)) := by
  induction h with
  | @single v g =>
    refine ⟨1, fun i => if i = 0 then x else v, rfl, rfl, ?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact g
  | @tail u v _ g ih =>
    obtain ⟨n,p,p0,pn,steps⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then p i else v, by simpa using p0, by simp, ?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      simpa only [le_refl, if_true, Nat.not_succ_le_self, if_false, pn] using g
    · simpa only [if_pos (by omega : i ≤ n), if_pos (by omega : i+1 ≤ n)]
        using steps i (by omega)

private lemma combine {E : V → V → Prop} {x v y : V} {m n : ℕ}
    (s : ∃ p : ℕ → V, p 0 = x ∧ p m = v ∧ ∀ i, i < m → E (p i) (p (i+1)))
    (t : ∃ q : ℕ → V, q 0 = v ∧ q n = y ∧ ∀ i, i < n → E (q i) (q (i+1))) :
    ∃ w : ℕ → V, w 0 = x ∧ w (m+n) = y ∧ ∀ i, i < m+n → E (w i) (w (i+1)) := by
  obtain ⟨p,rfl,rfl,h⟩ := s
  obtain ⟨q,q0,rfl,g⟩ := t
  let w (i) := if i < m then p i else q (i-m)
  have left (i) (hi : i ≤ m) : w i = p i := by
    rcases hi.eq_or_lt with e | e
    · subst i
      simp [w,q0]
    · exact if_pos e
  have right (i) (hi : m ≤ i) : w i = q (i-m) := if_neg (not_lt.mpr hi)
  refine ⟨w,left 0 (by omega),?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left]
  intro i hi
  by_cases im : i < m
  · rw [left i im.le,left (i+1) im]
    exact h i im
  · rw [right i (by omega),right (i+1) (by omega),show i+1-m=i-m+1 by omega]
    exact g _ (by omega)

/-- A shortest pair of differently coloured paths has no shortcuts along
either arm. Every proper nonconsecutive chord goes backwards. -/
private lemma arm
    (ht : IsTournament G)
    {D : Fin 3 → V → V → ℕ → Prop}
    (step : ∀ u v, G.Adj u v → D (c u v) u v 1)
    (cat : ∀ i x v y m n, D i x v m → D i v y n → D i x y (m+n))
    {a b : Fin 3} {m n : ℕ} {p : ℕ → V}
    (lo : ∀ i j x y l r, i ≠ j → x ≠ y → D i x y l → D j x y r → m+n ≤ l+r)
    (ab : a ≠ b) (neq : p 0 ≠ p m) (hn : 0 < n)
    (path : ∀ i j, i ≤ j → j ≤ m → D a (p i) (p j) (j-i))
    (other : D b (p 0) (p m) n) :
    (∀ i j, i < j → j ≤ m → p i ≠ p j) ∧
      ∀ i j, i+1 < j → j ≤ m → (0 < i ∨ j < m) → G.Adj (p j) (p i) := by
  have early (i) (im : i ≤ m) : D a (p 0) (p i) i := by
    simpa only [Nat.sub_zero] using path 0 i (by omega) im
  have sep (i j) (ij : i < j) (jm : j ≤ m) : p i ≠ p j := by
    intro e
    have short := cat _ _ _ _ _ _ (early i (by omega)) (e.symm ▸ path j m jm le_rfl :
      D a (p i) (p m) (m-j))
    have bound := lo _ _ _ _ _ _ ab neq short other
    omega
  refine ⟨sep, ?_⟩
  intro i j ij jm proper
  have diff := sep i j (by omega) jm
  apply (ht.2 _ _ diff.symm).mpr
  intro e
  have d := step _ _ e
  by_cases h : c (p i) (p j) = a
  · rw [h] at d
    have short := cat _ _ _ _ _ _ (cat _ _ _ _ _ _ (early i (by omega)) d)
      (path j m jm le_rfl)
    have bound := lo _ _ _ _ _ _ ab neq short other
    omega
  · have bound := lo _ _ _ _ _ _ h diff d (path i j (by omega) jm)
    omega

private lemma interiors
    {D : Fin 3 → V → V → ℕ → Prop}
    (step : ∀ u v, G.Adj u v → D (c u v) u v 1)
    (cat : ∀ i x v y m n, D i x v m → D i v y n → D i x y (m+n))
    {a b k : Fin 3} {m n : ℕ} {p q : ℕ → V}
    (lo : ∀ i j x y l r, i ≠ j → x ≠ y → D i x y l → D j x y r → m+n ≤ l+r)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (first : p 0 = q 0) (last : p m = q n)
    (path : ∀ i j, i ≤ j → j ≤ m → D a (p i) (p j) (j-i))
    (more : ∀ i j, i ≤ j → j ≤ n → D b (q i) (q j) (j-i))
    (sp : ∀ i j, i < j → j ≤ m → p i ≠ p j)
    (sq : ∀ i j, i < j → j ≤ n → q i ≠ q j)
    (i j : ℕ) (hi : 0 < i) (im : i < m) (hj : 0 < j) (jn : j < n) :
    p i ≠ q j ∧ (G.Adj (p i) (q j) → c (p i) (q j) = k) := by
  have t := path 0 i (by omega) im.le
  rw [first] at t
  have u := more 0 j (by omega) jn.le
  have neq := sq 0 j hj jn.le
  constructor
  · intro e
    rw [e] at t
    have h := lo _ _ _ _ _ _ ab neq t u
    omega
  intro h
  have d := step _ _ h
  apply third_unique a k b _ ak ab bk.symm
  · intro e
    rw [e] at d
    have bd := lo _ _ _ _ _ _ ab neq (cat _ _ _ _ _ _ t d) u
    omega
  · intro e
    rw [e] at d
    have tail := more j n jn.le le_rfl
    rw [← last] at tail
    have bd := lo _ _ _ _ _ _ ab (sp i m im le_rfl)
      (path i m im.le le_rfl) (cat _ _ _ _ _ _ d tail)
    omega

/-- Minimum total length gives two disjoint interiors, with only
third-colour arcs between them, in addition to backwards proper chords. -/
private lemma fork
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v)
    (multi : ∃ x y a b, x ≠ y ∧ a ≠ b ∧ R a x y ∧ R b x y) :
    let path := fun (i : Fin 3) (p : ℕ → V) (m : ℕ) =>
      (∀ t, t < m → G.Adj (p t) (p (t+1)) ∧ c (p t) (p (t+1)) = i) ∧
      (∀ t l, t < l → l ≤ m → p t ≠ p l) ∧
      ∀ t l, t+1 < l → l ≤ m → (0 < t ∨ l < m) → G.Adj (p l) (p t)
    ∃ a b k p q m n, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ 0 < m ∧ 0 < n ∧
      p 0 = q 0 ∧ p m = q n ∧ path a p m ∧ path b q n ∧
      ∀ i j, 0 < i → i < m → 0 < j → j < n → p i ≠ q j ∧
        ((G.Adj (p i) (q j) ∧ c (p i) (q j) = k) ∨
         (G.Adj (q j) (p i) ∧ c (q j) (p i) = k)) := by
  classical
  let D (i : Fin 3) (x y : V) (m : ℕ) := ∃ p : ℕ → V,
    p 0 = x ∧ p m = y ∧ ∀ j, j < m → G.Adj (p j) (p (j+1)) ∧ c (p j) (p (j+1)) = i
  let W (d : ℕ) := ∃ a b x y m n, a ≠ b ∧ x ≠ y ∧
    D a x y m ∧ D b x y n ∧ d = m+n
  have ex : ∃ d, W d := by
    obtain ⟨x,y,a,b,xy,ab,t,u⟩ := multi
    obtain ⟨m,p,hp⟩ := numbered ((mat _ _ _).mp t)
    obtain ⟨n,q,hq⟩ := numbered ((mat _ _ _).mp u)
    exact ⟨m+n,a,b,x,y,m,n,ab,xy,⟨p,hp⟩,⟨q,hq⟩,rfl⟩
  obtain ⟨a,b,x,y,m,n,ab,xy,t,u,hd⟩ := Nat.find_spec ex
  have lo (i j s t l r) (ij : i ≠ j) (st : s ≠ t) (pi : D i s t l) (pj : D j s t r) :
      m+n ≤ l+r := hd ▸ Nat.find_min' ex (m := l+r) ⟨i,j,s,t,l,r,ij,st,pi,pj,rfl⟩
  have lo' (i j s t l r) (ij : i ≠ j) (st : s ≠ t) (pi : D i s t l) (pj : D j s t r) :
      n+m ≤ l+r := by rw [Nat.add_comm n m]; exact lo _ _ _ _ _ _ ij st pi pj
  have step (s t) (e : G.Adj s t) : D (c s t) s t 1 := by
    refine ⟨fun l => if l = 0 then s else t,rfl,rfl,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨e,rfl⟩
  have cat (i x v y m n) (s : D i x v m) (t : D i v y n) : D i x y (m+n) :=
    combine (E := fun u w => G.Adj u w ∧ c u w = i) s t
  have sub (d) (p : ℕ → V) (l : ℕ)
      (h : ∀ i, i < l → G.Adj (p i) (p (i+1)) ∧ c (p i) (p (i+1)) = d)
      (i j) (ij : i ≤ j) (jl : j ≤ l) : D d (p i) (p j) (j-i) := by
    refine ⟨fun k => p (i+k),rfl,?_,fun k hk => h (i+k) (by omega)⟩
    exact congrArg p (Nat.add_sub_of_le ij)
  obtain ⟨p,p0,pm,ps⟩ := t
  obtain ⟨q,q0,qn,qs⟩ := u
  have start := p0.trans q0.symm
  have finish := pm.trans qn.symm
  have xp : p 0 ≠ p m := by rw [p0,pm]; exact xy
  have xq : q 0 ≠ q n := by rw [q0,qn]; exact xy
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => xp (congrArg p e.symm))
  have np : 0 < n := Nat.pos_of_ne_zero (fun e => xq (congrArg q e.symm))
  have ap := arm ht step cat lo ab xp np (sub a p m ps) ⟨q,start.symm,finish.symm,qs⟩
  have aq := arm ht step cat lo' ab.symm xq mp (sub b q n qs) ⟨p,start,finish,ps⟩
  obtain ⟨k,ka,kb,_⟩ := colour_choice a b ab
  refine ⟨a,b,k,p,q,m,n,ab,ka.symm,kb.symm,mp,np,start,finish,⟨ps,ap⟩,⟨qs,aq⟩,?_⟩
  intro i j hi im hj jn
  obtain ⟨ij,left⟩ := interiors step cat lo ab ka.symm kb.symm start finish
    (sub a p m ps) (sub b q n qs) ap.1 aq.1 i j hi im hj jn
  refine ⟨ij,?_⟩
  by_cases e : G.Adj (p i) (q j)
  · exact .inl ⟨e,left e⟩
  · have g := (ht.2 _ _ ij.symm).mpr e
    exact .inr ⟨g,(interiors step cat lo' ab.symm kb.symm ka.symm start.symm finish.symm
      (sub b q n qs) (sub a p m ps) aq.1 ap.1 j i hj jn hi im).2 g⟩

/-- The first step away from z cannot end in the a-component of y. -/
private lemma no_turn
    (ht : IsTournament G)
    (nr : ∀ u v t, G.Adj u v → G.Adj v t → G.Adj t u →
      c u v ≠ c v t → c v t ≠ c t u → c u v = c t u)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun u v => G.Adj u v ∧ c u v = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    {y z w : V} {a b k : Fin 3}
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (yz : G.Adj y z) (cb : c y z = b) (zw : G.Adj z w) (ck : c z w = k)
    (no : ∀ i, R i z y → False) (toW : R a y w) (toY : R a w y) : False := by
  have byz : R b y z := cb ▸ take_step mat yz
  have kzw : R k z w := ck ▸ take_step mat zw
  let P (t : V) := G.Adj z t ∧ c z t = k
  have ny : ¬ P y := fun h => asymmetric ht yz h.1
  obtain ⟨p,q,h,⟨pq,dc⟩,g,⟨zp,cp⟩,nq⟩ :=
    crossing (P := P) ((mat _ _ _).mp toY) ⟨zw,ck⟩ ny
  have aq : R a y q := (mat _ _ _).mpr
    (TransGen.trans_left ((mat _ _ _).mp toW) (h.tail ⟨pq,dc⟩))
  have qz : q ≠ z := fun e => ab (one _ _ _ _ (ne_adj ht yz) (e ▸ aq) byz)
  by_cases d : G.Adj z q
  · have qy : q ≠ y := by rintro rfl; exact asymmetric ht yz d
    have na : c z q ≠ a := fun e => no a ((mat _ _ _).mpr (.head' ⟨d,e⟩ g))
    have eq := third_unique a b k _ ab ak bk na (fun e => nq ⟨d,e⟩)
    exact ab (one _ _ _ _ qy.symm aq (join_paths mat byz (eq ▸ take_step mat d)))
  · have qd := (ht.2 _ _ qz).mpr d
    have na : c q z ≠ a := fun e => ab
      (one _ _ _ _ (ne_adj ht yz) (join_paths mat aq (e ▸ take_step mat qd)) byz)
    have eq : c q z = k :=
      (nr _ _ _ zp pq qd (by rw [cp,dc]; exact ak.symm)
        (by rw [dc]; exact na.symm)).symm.trans cp
    have qw : q ≠ w := by rintro rfl; exact nq ⟨zw,ck⟩
    have hq := (mat a q w).mpr (TransGen.trans_right g ((mat _ _ _).mp toW))
    exact ak (one _ _ _ _ qw hq (join_paths mat (eq ▸ take_step mat qd) kzw))

/-- A first vertex on a return in k must reach the centre in b.
For a return of two steps, reversal determines the opposite direction too. -/
private lemma first_vertex
    (ht : IsTournament G)
    (nr : ∀ u v t, G.Adj u v → G.Adj v t → G.Adj t u →
      c u v ≠ c v t → c v t ≠ c t u → c u v = c t u)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun u v => G.Adj u v ∧ c u v = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    {x y z w : V} {a b k : Fin 3}
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (xy : G.Adj x y) (ca : c x y = a) (yz : G.Adj y z) (cb : c y z = b)
    (zy : ∀ i, R i z y → False) (yx : ∀ i, R i y x → False)
    (out : ∀ v, v ≠ y → v ≠ x → ∃ i, R i y v)
    (inc : ∀ v, v ≠ y → v ≠ z → ∃ i, R i v y)
    (zw : G.Adj z w) (ck : c z w = k) (wx : R k w x) (ne : w ≠ x) : R b w y := by
  have kz : R k z w := ck ▸ take_step mat zw
  have wy : w ≠ y := fun e => zy _ (e ▸ kz)
  obtain ⟨j,pj⟩ := inc w wy (ne_adj ht zw).symm
  by_cases jb : j = b
  · exact jb ▸ pj
  have ja := third_unique b a k _ ab.symm bk ak jb (fun e =>
    zy _ (join_paths mat kz (e ▸ pj)))
  have aw : R a w y := ja ▸ pj
  let K := fun u v => G.Adj u v ∧ c u v = k
  have near (t : V) (nt : t ≠ x) (p : ReflTransGen K w t) (q : R k t x) : R b y t := by
    have ty : t ≠ y := fun e => yx _ (e ▸ q)
    obtain ⟨i,pi⟩ := out t ty nt
    have ik : i ≠ k := fun e => yx _ (join_paths mat (e ▸ pi) q)
    have ia : i ≠ a := by
      intro e
      have at' : R a y t := e ▸ pi
      rcases p.cases_head with h | ⟨u,d,g⟩
      · exact no_turn ht nr mat one ab ak bk yz cb zw ck zy (h.symm ▸ at') aw
      · by_cases h : w = t
        · exact no_turn ht nr mat one ab ak bk yz cb zw ck zy (h.symm ▸ at') aw
        · exact ak (one _ _ _ _ h (join_paths mat aw at') ((mat _ _ _).mpr (.head' d g)))
    exact (third_unique a b k _ ab ak bk ia ik) ▸ pi
  have yw : G.Adj y w := by
    apply (ht.2 _ _ wy.symm).mpr
    intro e
    have h := one _ _ _ _ wy (take_step mat e) aw
    have he := nr _ _ _ yz zw e (by rw [cb,ck]; exact bk) (by rw [ck,h]; exact ak.symm)
    exact ab (h.symm.trans (he.symm.trans cb))
  obtain ⟨p,q,h,⟨pq,cq⟩,g,yp,nq⟩ :=
    crossing (P := G.Adj y) ((mat _ _ _).mp wx) yw (asymmetric ht xy)
  have px : p ≠ x := by rintro rfl; exact asymmetric ht xy yp
  have bp := near p px h ((mat _ _ _).mpr (.head' ⟨pq,cq⟩ g))
  have cp := one _ _ _ _ (ne_adj ht yp) (take_step mat yp) bp
  have zq : R k z q := (mat _ _ _).mpr
    (TransGen.trans_left ((mat _ _ _).mp kz) (h.tail ⟨pq,cq⟩))
  have qy := (ht.2 _ _ (show q ≠ y from fun e => zy _ (e ▸ zq))).mpr nq
  have nk : c q y ≠ k := fun e => zy _ (join_paths mat zq (e ▸ take_step mat qy))
  have bq : c q y = b :=
    (nr _ _ _ yp pq qy (by rw [cp,cq]; exact bk) (by rw [cq]; exact nk.symm)).symm.trans cp
  have qx : q ≠ x := by rintro rfl; exact ab (ca.symm.trans bq)
  have bqy : R b q y := bq ▸ take_step mat qy
  have hq : ReflTransGen K w q := h.tail ⟨pq,cq⟩
  obtain ⟨t,⟨qt,ct⟩,g'⟩ : ∃ t, K q t ∧ ReflTransGen K t x := by
    rcases g.cases_head with e | e
    · exact (qx e).elim
    · exact e
  have byq := near q qx hq ((mat _ _ _).mpr (.head' ⟨qt,ct⟩ g'))
  have tx : t = x := by
    by_contra dn
    have tk : R k t x := by
      rcases g'.cases_head with e | ⟨l,d,j'⟩
      · exact (dn e).elim
      · exact (mat _ _ _).mpr (.head' d j')
    have byt := near t dn (hq.tail ⟨qt,ct⟩) tk
    exact bk (one _ _ _ _ (ne_adj ht qt) (join_paths mat bqy byt) (ct ▸ take_step mat qt))
  subst t
  let T : Digraph V := ⟨fun u v => G.Adj v u⟩
  have tt : IsTournament T := ⟨ht.1,fun i j h => ht.2 j i h.symm⟩
  have rev (i j l) (e : T.Adj i j) (d : T.Adj j l) (g : T.Adj l i)
      (n : c j i ≠ c l j) (m : c l j ≠ c i l) : c j i = c i l :=
    (nr _ _ _ g d e m.symm n.symm).symm
  have paths (i v w) : R i w v ↔ TransGen (fun a b => T.Adj a b ∧ c b a = i) v w :=
    ⟨fun h => TransGen.swap _ _ ((mat _ _ _).mp h),
      fun h => (mat _ _ _).mpr (TransGen.swap _ _ h)⟩
  exact (no_turn (R := fun i v w => R i w v) (c := fun v w => c w v)
    tt rev paths (fun i j v w vw => one i j w v vw.symm) ab.symm bk ak
    (xy : T.Adj y x) ca (qt : T.Adj x q) ct yx bqy byq).elim

private lemma return_edges
    (ht : IsTournament G)
    (nr : ∀ u v t, G.Adj u v → G.Adj v t → G.Adj t u →
      c u v ≠ c v t → c v t ≠ c t u → c u v = c t u)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun u v => G.Adj u v ∧ c u v = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {x y z : V} {a b k : Fin 3} (fy : f y = x) (fz : f z = y)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (ca : c x y = a) (cb : c y z = b) :
    G.Adj x z ∧ R k z x ∧
    (∀ w, G.Adj z w → c z w = k → R k w x → R b w y) ∧
    (∀ w, R k z w → G.Adj w x → c w x = k → R a y w) := by
  have xy : G.Adj x y := fy ▸ adj y
  have yz : G.Adj y z := fz ▸ adj z
  have no := miss_pair ht adj hit
  have zy (i) (p : R i z y) := no z i (fz.symm ▸ p)
  have yx (i) (p : R i y x) := no y i (fy.symm ▸ p)
  have xz : x ≠ z := by rintro rfl; exact asymmetric ht xy yz
  have third (i) (p : R i z x) : i = k :=
    third_unique a k b _ ak ab bk.symm
      (fun e => zy _ (join_paths mat (e ▸ p : R a z x) (ca ▸ take_step mat xy)))
      (fun e => yx _ (join_paths mat (cb ▸ take_step mat yz) (e ▸ p : R b z x)))
  have chord : G.Adj x z := by
    apply (ht.2 _ _ xz).mpr
    intro e
    have ck := third _ (take_step mat e)
    have h := nr _ _ _ xy yz e (by rw [ca,cb]; exact ab) (by rw [cb,ck]; exact bk)
    exact ak (ca.symm.trans (h.trans ck))
  obtain ⟨j,pj⟩ := (hit _ _ xz).mpr (fun e => ne_adj ht xy (e.trans fz))
  have out (v) (vy : v ≠ y) (vx : v ≠ x) : ∃ i, R i y v :=
    (hit _ _ vy).mpr (fun e => vx (e.trans fy))
  have inc (v) (vy : v ≠ y) (vz : v ≠ z) : ∃ i, R i v y :=
    (hit _ _ vy.symm).mpr (fun e => vz (inj (e.symm.trans fz.symm)))
  refine ⟨chord,third _ pj ▸ pj,?_,?_⟩
  · intro w zw ck wx
    exact first_vertex ht nr mat one ab ak bk xy ca yz cb zy yx out inc zw ck wx
      (by rintro rfl; exact asymmetric ht chord zw)
  · intro w zw wx ck
    let T : Digraph V := ⟨fun u v => G.Adj v u⟩
    have tt : IsTournament T := ⟨ht.1,fun i j h => ht.2 j i h.symm⟩
    have rev (i j l) (e : T.Adj i j) (d : T.Adj j l) (g : T.Adj l i)
        (n : c j i ≠ c l j) (m : c l j ≠ c i l) : c j i = c i l :=
      (nr _ _ _ g d e m.symm n.symm).symm
    have paths (i v w) : R i w v ↔ TransGen (fun a b => T.Adj a b ∧ c b a = i) v w :=
      ⟨fun h => TransGen.swap _ _ ((mat _ _ _).mp h),
        fun h => (mat _ _ _).mpr (TransGen.swap _ _ h)⟩
    exact first_vertex (R := fun i v w => R i w v) (c := fun v w => c w v)
      tt rev paths (fun i j v w vw => one i j w v vw.symm) ab.symm bk ak
      (yz : T.Adj z y) cb (xy : T.Adj y x) ca yx zy inc out
      (wx : T.Adj x w) ck zw (by rintro rfl; exact asymmetric ht chord wx)

/-- At a step y → z, y and z cannot share a third vertex through
different strong components of the other colours. -/
private lemma overlapping
    (ht : IsTournament G)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun u v => G.Adj u v ∧ c u v = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {y z q : V} {a b k : Fin 3} (fz : f z = y) (yz : R b y z)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (qy : q ≠ y) (yq : R k y q) (ry : R k q y) (zq : R a z q) (qz : R a q z)
    (yn : y ≠ z) : False := by
  obtain ⟨v,vq,vz,qv,vq'⟩ := mates ht mat qz zq
  have va := join_paths mat vq' qz
  have vy : v ≠ y := fun e => ab (one _ _ _ _ yn (e ▸ va) yz)
  obtain ⟨i,pi⟩ := (hit v y vy.symm).mpr (fun e => vz (inj (e.symm.trans fz.symm)))
  have ia : i ≠ a := fun e =>
    ak (one _ _ _ _ qy (join_paths mat qv (e ▸ pi)) ry)
  have ik : i ≠ k := fun e =>
    ak (one _ _ _ _ vq vq' (join_paths mat (e ▸ pi) yq))
  have ib := third_unique a b k _ ab ak bk ia ik
  exact ab (one _ _ _ _ vz va (join_paths mat (ib ▸ pi) yz))

/-- With unique path colours, three consecutive cycle steps cannot
use three different colours. -/
private lemma no_three
    (ht : IsTournament G)
    (nr : ∀ u v t, G.Adj u v → G.Adj v t → G.Adj t u →
      c u v ≠ c v t → c v t ≠ c t u → c u v = c t u)
    (mat : ∀ i u v, R i u v ↔ TransGen (fun u v => G.Adj u v ∧ c u v = i) u v)
    (one : ∀ i j u v, u ≠ v → R i u v → R j u v → i = j)
    (inj : Function.Injective f) (adj : ∀ v, G.Adj (f v) v)
    (hit : ∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v))
    {x y z v : V} {a b k : Fin 3} (fy : f y = x) (fz : f z = y) (fv : f v = z)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ca : c x y = a) (cb : c y z = b) (ck : c z v = k) : False := by
  have xy : G.Adj x y := fy ▸ adj y
  have yz : G.Adj y z := fz ▸ adj z
  have zv : G.Adj z v := fv ▸ adj v
  have no := miss_pair ht adj hit
  have zy (i) (p : R i z y) := no z i (fz.symm ▸ p)
  have yx (i) (p : R i y x) := no y i (fy.symm ▸ p)
  have vz (i) (p : R i v z) := no v i (fv.symm ▸ p)
  obtain ⟨xz,zx,first,_⟩ := return_edges ht nr mat one inj adj hit fy fz ab ak bk ca cb
  obtain ⟨yv,vy,_,last⟩ := return_edges ht nr mat one inj adj hit fz fv bk ab.symm ak.symm cb ck
  have xv : x ≠ v := by rintro rfl; exact asymmetric ht xz zv
  obtain ⟨i,pi⟩ := (hit v x xv).mpr (fun e => ne_adj ht xz (e.trans fv))
  have ia : i ≠ a := fun e => bk
    (one _ _ _ _ (ne_adj ht xz).symm (last x (e ▸ pi) xy ca) zx)
  have ik : i ≠ k := fun e => ab
    (one _ _ _ _ (ne_adj ht yv).symm vy (first v zv ck (e ▸ pi)))
  have vx : R b v x := (third_unique a b k _ ab ak bk ia ik) ▸ pi
  have byz : R b y z := cb ▸ take_step mat yz
  obtain ⟨p,q,h,⟨pq,cq⟩,g,yp,nq⟩ :=
    crossing (P := G.Adj y) ((mat _ _ _).mp vx) yv (asymmetric ht xy)
  have px : R b p x := (mat _ _ _).mpr (.head' ⟨pq,cq⟩ g)
  have vq : R b v q := (mat _ _ _).mpr (.tail' h ⟨pq,cq⟩)
  have cp : c y p = k := by
    apply third_unique a k b _ ak ab bk.symm
    · intro e
      have ap : R a y p := e ▸ take_step mat yp
      rcases h.cases_head with t | ⟨l,d,h'⟩
      · exact no_turn ht nr mat one ab ak bk yz cb zv ck zy (t.symm ▸ ap) vy
      · by_cases t : v = p
        · exact no_turn ht nr mat one ab ak bk yz cb zv ck zy (t.symm ▸ ap) vy
        exact ab (one _ _ _ _ t (join_paths mat vy ap) ((mat _ _ _).mpr (.head' d h')))
    · exact fun e => yx _ (join_paths mat (e ▸ take_step mat yp) px)
  have qz : q ≠ z := fun e => vz _ (e ▸ vq)
  have qy : q ≠ y := by
    intro e
    rcases g.cases_head with t | ⟨l,d,g'⟩
    · exact ne_adj ht xy (t.symm.trans e)
    · exact yx b (e ▸ (mat b q x).mpr (.head' d g'))
  have qd := (ht.2 _ _ qy).mpr nq
  have qa : c q y = a := by
    by_cases eq : q = x
    · exact eq.symm ▸ ca
    have qv : q ≠ v := by rintro rfl; exact asymmetric ht yv qd
    have qx : R b q x := by
      rcases g.cases_head with t | ⟨l,d,g'⟩
      · exact (eq t).elim
      · exact (mat _ _ _).mpr (.head' d g')
    have qb : c q y ≠ b := fun e =>
      vz _ (join_paths mat vq (join_paths mat (e ▸ take_step mat qd) byz))
    apply third_unique b a k _ ab.symm bk ak qb
    intro e
    have ry : R k q y := e ▸ take_step mat qd
    obtain ⟨j,pj⟩ := (hit y q qy).mpr (fun e => eq (e.trans fy))
    have jk := third_unique a k b j ak ab bk.symm
      (fun e => ab (one _ _ _ _ qv.symm (join_paths mat vy (e ▸ pj)) vq))
      (fun e => yx _ (join_paths mat (e ▸ pj) qx))
    have yq : R k y q := jk ▸ pj
    obtain ⟨l,pl⟩ := (hit q z qz.symm).mpr (fun e => qv (inj (e.symm.trans fv.symm)))
    have la := third_unique b a k l ab.symm bk ak
      (fun e => vz _ (join_paths mat vq (e ▸ pl)))
      (fun e => bk (one _ _ _ _ eq qx (join_paths mat (e ▸ pl) zx)))
    obtain ⟨d,pd⟩ := (hit z q qz).mpr (fun e => qy (e.trans fz))
    have da := third_unique b a k d ab.symm bk ak
      (fun e => bk (one _ _ _ _ qy.symm (join_paths mat byz (e ▸ pd)) yq))
      (fun e => zy _ (join_paths mat (e ▸ pd) ry))
    exact overlapping ht mat one inj hit fz byz ab ak bk qy yq ry (da ▸ pd) (la ▸ pl)
      (ne_adj ht yz)
  have eq := nr _ _ _ yp pq qd (by rw [cp,cq]; exact bk.symm) (by rw [cq,qa]; exact ab.symm)
  exact ak (qa.symm.trans (eq.symm.trans cp))

/-- Two vertices are together in two different monochromatic strong components.
Both have all six directed colour incidences. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t →
      R i u v → R i v u → R j u v → R j v u →
      (∀ r, r = u ∨ r = v → ∀ l,
        (∃ s, G.Adj r s ∧ c r s = l) ∧ (∃ s, G.Adj s r ∧ c s r = l)) →
      (∀ r s, (r = u ∧ s = v) ∨ (r = v ∧ s = u) →
        R t s (f r) ∧ (∀ l, R l s (f r) → l = t) ∧
        ∀ d, f d = s → R t d r ∧ ∀ l, R l d r → l = t) → False

/-- Some ordered pair has two path colours but no two vertices are mutually
reachable in two colours. Choose two arms of minimum total length. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      (∀ r i, ∃ s, (G.Adj r s ∧ c r s = i) ∨ (G.Adj s r ∧ c s r = i)) →
      (∀ u v i j, u ≠ v → i ≠ j → R i u v → R i v u → R j u v → R j v u → False) →
      (∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
        R t v (f u) ∧ (∀ l, R l v (f u) → l = t) ∧
        ∀ d, f d = v → R t d u ∧ ∀ l, R l d u → l = t) →
      let path := fun (i : Fin 3) (p : ℕ → V) (m : ℕ) =>
        (∀ t, t < m → G.Adj (p t) (p (t+1)) ∧ c (p t) (p (t+1)) = i) ∧
        (∀ t l, t < l → l ≤ m → p t ≠ p l) ∧
        ∀ t l, t+1 < l → l ≤ m → (0 < t ∨ l < m) → G.Adj (p l) (p t)
      ∀ d e h p q m n, d ≠ e → d ≠ h → e ≠ h → 0 < m → 0 < n →
      p 0 = q 0 → p m = q n → path d p m → path e q n →
      (∀ i j, 0 < i → i < m → 0 < j → j < n → p i ≠ q j ∧
        ((G.Adj (p i) (q j) ∧ c (p i) (q j) = h) ∨
         (G.Adj (q j) (p i) ∧ c (q j) (p i) = h))) → False

/-- Path colours are unique. They obey the interval condition, both spoke
reachability conditions and the restriction on three consecutive steps. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      (∀ r i, ∃ s, (G.Adj r s ∧ c r s = i) ∨ (G.Adj s r ∧ c s r = i)) →
      (∀ i j u v, u ≠ v → R i u v → R j u v → i = j) →
      (∀ i (n : ℕ) (p : ℕ → V), 0 < n →
        (∀ j, j < n → f (p (j+1)) = p j) →
        (∀ j l, j < l → l ≤ n → p j ≠ p l) →
        R i (p 0) (p n) → ∃ j, j < n ∧ c (p j) (p (j+1)) = i) →
      R a y w → R b w y →
      (∀ r s t i j l, f s = r → f t = s → i ≠ j → i ≠ l → j ≠ l →
        c r s = i → c s t = j → G.Adj r t ∧ R l t r ∧
        (∀ u, G.Adj t u → c t u = l → R l u r → R j u s) ∧
        (∀ u, R l t u → G.Adj u r → c u r = l → R i s u)) →
      (∀ s, let d := c (f (f (f s))) (f (f s)); let e := c (f (f s)) (f s)
        let h := c (f s) s
        d = e ∨ e = h ∨ d = h) → False

theorem main : H1 → H2 → H3 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4.H1 := by
  intro h1 h2 h3 V inst ne G c f ht nr orb adj hit _ z y x ab xz k ka kb w zw ck wx cl spoke
  let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
  have mat (i u v) : R i u v ↔ TransGen (fun a b => G.Adj a b ∧ c a b = i) u v := Iff.rfl
  have perm : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr (onto orb),onto orb⟩
  have single (u v i j) (uv : u ≠ v) (ij : i ≠ j)
      (pa : R i u v) (qa : R i v u) (pb : R j u v) (qb : R j v u) : False := by
    obtain ⟨t,ti,tj,_⟩ := colour_choice i j ij
    apply h1 V G c f ht nr orb adj hit z ab xz k ka kb w zw ck wx cl spoke
      u v i j t uv ij ti.symm tj.symm pa qa pb qb
    · rintro r (rfl | rfl)
      · exact full_vertex ht mat perm adj hit uv ij pa qa pb qb
      · exact full_vertex ht mat perm adj hit uv.symm ij qa pa qb pb
    · rintro r s (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact locked ht mat perm.1 adj hit uv ij ti.symm tj.symm pa pb
      · exact locked ht mat perm.1 adj hit uv.symm ij ti.symm tj.symm qa qb
  have incident (r i) : ∃ s, (G.Adj r s ∧ c r s = i) ∨ (G.Adj s r ∧ c s r = i) := by
    by_contra lack
    obtain ⟨u,v,j,uv,ji,pa,qa,pb,qb⟩ := double_component ht nr orb mat adj hit r i lack
    exact single _ _ _ _ uv ji pa qa pb qb
  by_cases multi : ∃ u v i j, u ≠ v ∧ i ≠ j ∧ R i u v ∧ R j u v
  · obtain ⟨d,e,h,p,q,m,n,de,dh,eh,pm,qn,first,last,pp,pq,middle⟩ := fork ht mat multi
    exact h2 V G c f ht nr orb adj hit z ab xz k ka kb w zw ck wx cl spoke incident single
      (fun _ _ _ _ _ => locked ht mat perm.1 adj hit)
      d e h p q m n de dh eh pm qn first last pp pq middle
  have one (i j u v) (uv : u ≠ v) (a : R i u v) (b : R j u v) : i = j :=
    Classical.byContradiction (fun h => multi ⟨u,v,i,j,uv,h,a,b⟩)
  obtain ⟨_,_,start,finish⟩ := return_edges ht nr mat one perm.1 adj hit
    (show f y = x from rfl) (show f z = y from rfl) ab ka.symm kb.symm rfl rfl
  refine h3 V G c f ht nr orb adj hit z ab xz k ka kb w zw ck wx cl spoke incident one
    (interval_colour ht nr mat one perm.1 adj hit)
    (finish w (ck ▸ take_step mat zw) wx cl) (start w zw ck (cl ▸ take_step mat wx))
    (fun _ _ _ _ _ _ => return_edges ht nr mat one perm.1 adj hit) ?_
  intro s d e h
  by_cases de : d = e
  · exact .inl de
  by_cases eh : e = h
  · exact .inr (.inl eh)
  by_cases dh : d = h
  · exact .inr (.inr dh)
  exact (no_three ht nr mat one perm.1 adj hit
    (show f (f (f s)) = f (f (f s)) from rfl)
    (show f (f s) = f (f s) from rfl) (show f s = f s from rfl) de dh eh rfl rfl rfl).elim

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2
