import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H2_R1

-- Credit: @BAIPIAOKER
-- V. Faber, arXiv:2509.13432, Problem 6.6.
-- We label vertices by directed edges of the quotient given by alternating
-- classes. For order at most ten the quotient must be a bidirected cycle.
-- The construction of the two factors below works for cycles of any size.
-- The common-head equivalence and its transport use our earlier periodic case,
-- Left to Solve receipt 175214, for the complementary branch.

open OMA.S_arxiv_2509_13432
open Function Relation Equiv
open scoped Classical

namespace ArcGraph

variable {n r : ℕ}

variable {E : Fin n → Fin n → Prop}

private abbrev C (E : Fin n → Fin n → Prop) :=
  EqvGen (fun a b => ∃ z, E a z ∧ E b z)

private abbrev D (E : Fin n → Fin n → Prop) :=
  EqvGen (fun a b => ∃ z, E z a ∧ E z b)

private theorem cs {x y : Fin n} (h : C E x y) : C E y x :=
  EqvGen.symm _ _ h

private theorem ct {x y z : Fin n} (h : C E x y) (g : C E y z) : C E x z :=
  EqvGen.trans _ _ _ h g

private theorem move {x y : Fin n} (h : C E x y) (f : Fin n → Fin n)
    (hf : ∀ u v, E u v → E (f u) (f v)) : C E (f x) (f y) := by
  induction h with
  | rel a b e =>
    obtain ⟨z, h₁, h₂⟩ := e
    exact .rel _ _ ⟨f z, hf _ _ h₁, hf _ _ h₂⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact cs ih
  | trans _ _ _ _ _ h₁ h₂ => exact ct h₁ h₂

private theorem targets (deg : ∀ x, {y | E x y}.ncard = 2) (x : Fin n) :
    ∃ y z, E x y ∧ E x z ∧ y ≠ z := by
  obtain ⟨y, hy, z, hz, ne⟩ := (Set.one_lt_ncard (s := {y | E x y})).mp
    (by rw [deg]; decide)
  exact ⟨y, z, hy, hz, ne⟩

-- Moving from the tails of two edges to their heads changes C into D.
private theorem heads (deg : ∀ x, {y | E x y}.ncard = 2)
    {x y : Fin n} (h : C E x y) : ∀ u v, E x u → E y v → D E u v := by
  induction h with
  | rel a b e =>
    obtain ⟨z, h₁, h₂⟩ := e
    exact fun u v hu hv => .trans u z v (.rel _ _ ⟨a, hu, h₁⟩) (.rel _ _ ⟨b, h₂, hv⟩)
  | refl a => exact fun u v hu hv => .rel u v ⟨a, hu, hv⟩
  | symm _ _ _ ih => exact fun u v hu hv => .symm v u (ih v u hv hu)
  | trans _ b _ _ _ h₁ h₂ =>
    obtain ⟨w, _, hw, _⟩ := targets deg b
    exact fun u v hu hv => .trans u w v (h₁ u w hu hw) (h₂ w v hw hv)

private abbrev cls (E : Fin n → Fin n → Prop) (x : Fin n) := {y | C E x y}

private theorem labels (E : Fin n → Fin n → Prop) :
    ∃ r : ℕ, ∃ h : Fin n → Fin r, Surjective h ∧ ∀ x y, h x = h y ↔ C E x y := by
  classical
  let e := Fintype.equivFin (Set.range (cls E))
  refine ⟨_, fun x => e ⟨cls E x, x, rfl⟩, ?_, ?_⟩
  · intro i
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := e.surjective i
    exact ⟨x, rfl⟩
  · intro x y
    rw [e.injective.eq_iff, Subtype.ext_iff]
    change cls E x = cls E y ↔ C E x y
    constructor
    · intro he
      change y ∈ cls E x
      rw [he]
      exact .refl _
    · intro hc
      exact Set.ext fun z => ⟨fun hx => ct (cs hc) hx, fun hy => ct hc hy⟩

private theorem dual (deg : ∀ x, {y | E x y}.ncard = 2)
    (h : Fin n → Fin r) (he : ∀ x y, h x = h y ↔ C E x y)
    (p : Fin n → Fin n) (hp : ∀ y, E (p y) y) :
    ∀ x y, h (p x) = h (p y) ↔ D E x y := by
  intro x y
  constructor
  · intro e
    exact heads deg ((he _ _).mp e) x y (hp x) (hp y)
  · intro hxy
    induction hxy with
    | rel a b rel =>
      obtain ⟨z,ha,hb⟩ := rel
      exact (he _ _).mpr (ct (.rel _ _ ⟨a,hp a,ha⟩) (.rel _ _ ⟨b,hb,hp b⟩))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

private def Homogeneous (t h : Fin n → Fin r) : Prop :=
  ∀ x y, ∃ (g : Perm (Fin n)) (f : Perm (Fin r)), g x = y ∧
    (∀ z, t (g z) = f (t z)) ∧ ∀ z, h (g z) = f (h z)

-- Automorphisms induce the same permutation on both ends of every arrow.
private theorem induce (vt : vertexTransitive E)
    (t h : Fin n → Fin r) (onto : Surjective h)
    (he : ∀ x y, h x = h y ↔ C E x y)
    (pred : ∀ y, ∃ x, E x y)
    (send : ∀ x y, E x y → h x = t y) : Homogeneous t h := by
  intro x y
  obtain ⟨g, hg, aut⟩ := vt x y
  choose a ha using onto
  let F : Fin r → Fin r := fun i => h (g (a i))
  have mapH (z : Fin n) : h (g z) = F (h z) :=
    (he _ _).mpr (move ((he _ _).mp (ha (h z)).symm) g (fun u v => (aut u v).mpr))
  have sur : Surjective F := by
    intro i
    obtain ⟨w, hw⟩ := g.surjective (a i)
    exact ⟨h w, by rw [← mapH, hw, ha]⟩
  refine ⟨g, Equiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr sur, sur⟩, hg, ?_, mapH⟩
  intro z
  obtain ⟨w,hw⟩ := pred z
  change t (g z) = F (t z)
  rw [← send _ _ ((aut w z).mpr hw), mapH, send _ _ hw]

private theorem uniform (h : Fin n → Fin r) (onto : Surjective h)
    (act : ∀ x y, ∃ (g : Perm (Fin n)) (f : Perm (Fin r)),
      g x = y ∧ ∀ z, h (g z) = f (h z)) (i : Fin r) :
    r * {x | h x = i}.ncard = n := by
  classical
  have le (j k : Fin r) : {x | h x = j}.ncard ≤ {x | h x = k}.ncard := by
    obtain ⟨x,rfl⟩ := onto j
    obtain ⟨y,rfl⟩ := onto k
    obtain ⟨g,f,hg,eq⟩ := act x y
    refine Set.ncard_le_ncard_of_injOn g ?_ g.injective.injOn
    intro a ha
    change h a = h x at ha
    change h (g a) = h y
    rw [eq, ha, ← eq, hg]
  have val (j : Fin r) : Fintype.card {x // h x = j} = {x | h x = i}.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {x | h x = j}).trans (le_antisymm (le j i) (le i j))
  have count := Fintype.card_congr (Equiv.sigmaFiberEquiv h)
  rw [Fintype.card_sigma, Fintype.card_fin] at count
  simpa only [val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using count

variable {t h : Fin n → Fin r}

-- If the partition by heads refined that by tails, their surjections
-- onto the same finite set would give the very same equivalence.
private theorem distinctTails (st : Surjective t) (sh : Surjective h)
    (diff : ¬ ∀ x y, h x = h y ↔ t x = t y) :
    ∃ x y, h x = h y ∧ t x ≠ t y := by
  by_contra! refines
  choose a ha using sh
  let F : Fin r → Fin r := fun i => t (a i)
  have e (x) : F (h x) = t x := refines _ _ (ha _)
  have sur : Surjective F := by
    intro i
    obtain ⟨x,rfl⟩ := st i
    exact ⟨_,e x⟩
  exact diff fun x y => ⟨refines x y, fun q =>
    Finite.injective_iff_surjective.mpr sur ((e x).trans (q.trans (e y).symm))⟩

private theorem noDiagonal (act : Homogeneous t h)
    (div : ∃ x y, h x = h y ∧ t x ≠ t y) (x : Fin n) : t x ≠ h x := by
  intro eq
  have all (u : Fin n) : t u = h u := by
    obtain ⟨g,f,rfl,gt,gh⟩ := act x u
    rw [gt,gh,eq]
  obtain ⟨a,b,e,ne⟩ := div
  exact ne ((all a).trans (e.trans (all b).symm))

private theorem labelCount (nl : ∀ x, t x ≠ h x)
    (div : ∃ x y, h x = h y ∧ t x ≠ t y) : 3 ≤ r := by
  obtain ⟨x,y,e,ne⟩ := div
  have b : 2 < (Set.univ : Set (Fin r)).ncard :=
    (Set.two_lt_ncard (s := (Set.univ : Set (Fin r)))).mpr ⟨t x,Set.mem_univ _,t y,Set.mem_univ _,h x,Set.mem_univ _,
      ne,nl x,fun q => nl y (q.trans e)⟩
  rw [Set.ncard_univ, Nat.card_fin] at b
  exact b

-- A repeated arrow would give two distinct parallel copies of every
-- arrow. Two different tails at a fixed head would then use four slots.
private theorem simple (act : Homogeneous t h)
    (div : ∃ x y, h x = h y ∧ t x ≠ t y)
    (small : ∀ i, {z | h z = i}.ncard ≤ 3) :
    ∀ x y, t x = t y → h x = h y → x = y := by
  intro x y et eh
  by_contra ne
  let bucket (u : Fin n) := {z | h z = h u ∧ t z = t u}
  have two (u : Fin n) : 2 ≤ (bucket u).ncard := by
    obtain ⟨g,f,rfl,gt,gh⟩ := act x u
    apply (Set.one_lt_ncard (s := bucket (g x))).mpr
    refine ⟨g x, ⟨rfl,rfl⟩, g y, ?_, g.injective.ne ne⟩
    exact ⟨by rw [gh,gh,eh], by rw [gt,gt,et]⟩
  obtain ⟨a,b,he,nq⟩ := div
  have dis : Disjoint (bucket a) (bucket b) :=
    Set.disjoint_left.mpr fun _ ha hb => nq (ha.2.symm.trans hb.2)
  have sub : bucket a ∪ bucket b ⊆ {z | h z = h a} := by
    rintro z (hz|hz)
    · exact hz.1
    · exact hz.1.trans he.symm
  have bd := (Set.ncard_le_ncard sub).trans (small _)
  rw [Set.ncard_union_eq dis] at bd
  have := two a
  have := two b
  omega

private theorem double (act : Homogeneous t h)
    (st : Surjective t) (sh : Surjective h) (size : n ≤ 10)
    (nl : ∀ x, t x ≠ h x)
    (div : ∃ x y, h x = h y ∧ t x ≠ t y) (lo : 3 ≤ r) :
    r ≤ 5 ∧ (∀ i, {x | t x = i}.ncard = 2) ∧
    (∀ i, {x | h x = i}.ncard = 2) ∧
    (∀ x y, t x = t y → h x = h y → x = y) := by
  have H (i) := uniform h sh (fun x y => by
    obtain ⟨g,f,e,_,hf⟩ := act x y
    exact ⟨g,f,e,hf⟩) i
  have T (i) := uniform t st (fun x y => by
    obtain ⟨g,f,e,tf,_⟩ := act x y
    exact ⟨g,f,e,tf⟩) i
  have small (i) : {x | h x = i}.ncard ≤ 3 := by
    have b := (Nat.mul_le_mul_right {x | h x = i}.ncard lo).trans ((H i).le.trans size)
    omega
  have uq := simple act div small
  obtain ⟨a,b,e,ne⟩ := div
  have two : 2 ≤ {x | h x = h a}.ncard :=
    (Set.one_lt_ncard (s := {x | h x = h a})).mpr
      ⟨a,rfl,b,e.symm,fun q => ne (congrArg t q)⟩
  have rbound := (Nat.mul_le_mul_left r two).trans ((H _).le.trans size)
  have val : {x | h x = h a}.ncard = 2 := by
    have inj : Set.InjOn t {x | h x = h a} :=
      fun x hx y hy eq => uq x y eq ((show h x = h a from hx).trans (show h y = h a from hy).symm)
    have lt : {x | h x = h a}.ncard ≤ ({h a}ᶜ : Set (Fin r)).ncard := by
      refine Set.ncard_le_ncard_of_injOn t ?_ inj
      intro x hx he
      exact nl x ((show t x = h a from he).trans (show h x = h a from hx).symm)
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at lt
    by_contra bad
    have large : 4 * 3 ≤ n := by
      rw [← H (h a)]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have count := H (h a)
  rw [val] at count
  refine ⟨by omega, ?_, ?_, uq⟩
  · intro i
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) ((T i).trans count.symm)
  · intro i
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) ((H i).trans count.symm)

private theorem reversible (lo : 3 ≤ r) (hi : r ≤ 5)
    (t h : Fin n → Fin r)
    (tc : ∀ i, {x | t x = i}.ncard = 2)
    (hc : ∀ i, {x | h x = i}.ncard = 2)
    (uniq : ∀ x y, t x = t y → h x = h y → x = y)
    (nl : ∀ x, t x ≠ h x)
    (sym : ∀ x y, ∃ f : Perm (Fin r), f (t x) = t y ∧ f (h x) = h y ∧
      ∀ z, ∃ w, t w = f (t z) ∧ h w = f (h z)) :
    ∀ x, ∃ y, t y = h x ∧ h y = t x := by
  let L (i j : Fin r) := ∃ x, t x = i ∧ h x = j
  have out (i) : 2 ≤ {j | L i j}.ncard := by
    rw [← tc i]
    refine Set.ncard_le_ncard_of_injOn h (fun x hx => ⟨x, hx, rfl⟩) ?_
    intro x hx y hy e
    exact uniq _ _ ((show t x = i from hx).trans (show t y = i from hy).symm) e
  have inc (i) : 2 ≤ {j | L j i}.ncard := by
    rw [← hc i]
    refine Set.ncard_le_ncard_of_injOn t (fun x hx => ⟨x, rfl, hx⟩) ?_
    intro x hx y hy e
    exact uniq _ _ e ((show h x = i from hx).trans (show h y = i from hy).symm)
  intro x
  by_contra noRev
  -- Arc transitivity would then rule out opposite arcs everywhere.
  have asym (i j : Fin r) (a : L i j) (b : L j i) : False := by
    obtain ⟨u,rfl,rfl⟩ := a
    obtain ⟨v,vt,vh⟩ := b
    obtain ⟨g,gt,gh,hg⟩ := sym u x
    obtain ⟨w,wt,wh⟩ := hg v
    exact noRev ⟨w, by rw [wt,vt,gh], by rw [wh,vh,gt]⟩
  -- Four distinct neighbours force every pair to be adjacent.
  have adj (i j : Fin r) (ne : i ≠ j) : L i j ∨ L j i := by
    by_contra absent
    have sep : Disjoint {z | L i z} {z | L z i} :=
      Set.disjoint_left.mpr (fun z hi hz => asym i z hi hz)
    have ds : Disjoint ({i, j} : Set (Fin r)) ({z | L i z} ∪ {z | L z i}) := by
      refine Set.disjoint_left.mpr ?_
      intro z hz hL
      rcases (show z = i ∨ z = j from hz) with hiz | hjz
      · subst z
        obtain ⟨u,ut,uh⟩ : L i i := Or.elim hL id id
        exact nl u (ut.trans uh.symm)
      · subst z
        exact absent hL
    have count := Set.ncard_le_ncard (Set.subset_univ
      (({i, j} : Set (Fin r)) ∪ ({z | L i z} ∪ {z | L z i})))
    rw [Set.ncard_union_eq ds, Set.ncard_pair ne, Set.ncard_union_eq sep,
      Set.ncard_univ, Nat.card_fin] at count
    have h₁ := out i
    have h₂ := inc i
    omega
  -- The stabilizer of a vertex interchanges its two outgoing neighbours,
  -- which would reverse the arc between them.
  obtain ⟨a, b, hab, eq⟩ := Set.ncard_eq_two.mp (tc (t x))
  have ha : t a = t x := by
    change a ∈ {w | t w = t x}
    rw [eq]
    exact Or.inl rfl
  have hb : t b = t x := by
    change b ∈ {w | t w = t x}
    rw [eq]
    exact Or.inr rfl
  have ne : h a ≠ h b := fun e => hab (uniq _ _ (ha.trans hb.symm) e)
  obtain ⟨f, ft, fa, act⟩ := sym a b
  have aut (i j : Fin r) : L i j → L (f i) (f j) := by
    rintro ⟨w,rfl,rfl⟩
    exact act w
  have fixed : f (t x) = t x := (congrArg f ha.symm).trans (ft.trans hb)
  have fb : f (h b) = h a := by
    have ex : L (f (t x)) (f (h b)) := aut _ _ ⟨b, hb, rfl⟩
    rw [fixed] at ex
    obtain ⟨w, hw, he⟩ := ex
    have mem : w ∈ {v | t v = t x} := hw
    rw [eq] at mem
    rcases (show w = a ∨ w = b from mem) with rfl | rfl
    · exact he.symm
    · exact (ne (f.injective (fa.trans he))).elim
  rcases adj _ _ ne with h₁ | h₁
  · have h₂ := aut _ _ h₁
    rw [fa,fb] at h₂
    exact asym _ _ h₁ h₂
  · have h₂ := aut _ _ h₁
    rw [fa,fb] at h₂
    exact asym _ _ h₁ h₂

-- The backwards walk P cannot reach the reverse of its starting arc.
private theorem cycleNoReverse (P B : Perm (Fin n))
    (pbp : ∀ x, P (B (P x)) = B x)
    (dif : ∀ x, P x ≠ B x) (rev : ∀ x, B x ≠ x) :
    ∀ (d : ℕ) x, (P ^ d) x ≠ B x
  | 0, x => by simpa using (rev x).symm
  | 1, x => by simpa using dif x
  | d + 2, x => by
    intro e
    rw [pow_succ', pow_succ, Perm.mul_apply, Perm.mul_apply] at e
    exact cycleNoReverse P B pbp dif rev d (P x) (P.injective (e.trans (pbp x).symm))

-- A short cycle would contain every head, since its heads are closed
-- under taking the head of either possible continuation.
private theorem cycleOrbitSize {E : Fin n → Fin n → Prop}
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (P : Perm (Fin n)) (h : Fin n → Fin r) (onto : Surjective h)
    (step : ∀ x y z, h x = h y → E y z → h z = h (P x) ∨ h z = h (P⁻¹ x))
    (x : Fin n) (d : ℕ) (hd : 0 < d) (closed : (P ^ d) x = x) : r ≤ d := by
  let g : Fin d → Fin r := fun i => h ((P ^ i.val) x)
  have reach (z : Fin n) : ∃ i, g i = h z := by
    induction conn x z with
    | refl => exact ⟨⟨0,hd⟩, by simp [g]⟩
    | @tail y z _ hyz ih =>
      obtain ⟨i,hi⟩ := ih
      rcases step ((P ^ i.val) x) y z hi hyz with e | e
      · by_cases b : i.val + 1 < d
        · refine ⟨⟨i.val + 1,b⟩, ?_⟩
          dsimp [g]
          rw [pow_succ', Perm.mul_apply, e]
        · refine ⟨⟨0,hd⟩, ?_⟩
          have hi' : i.val + 1 = d := by omega
          rw [← hi', pow_succ', Perm.mul_apply] at closed
          simpa [g,closed] using e.symm
      · by_cases b : i.val = 0
        · refine ⟨⟨d - 1,by omega⟩, ?_⟩
          have back : (P ^ (d - 1)) x = P⁻¹ x := by
            apply P.injective
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hd, closed, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          simpa [g, b, back] using e.symm
        · refine ⟨⟨i.val - 1,by omega⟩, ?_⟩
          have back : (P ^ (i.val - 1)) x = P⁻¹ ((P ^ i.val) x) := by
            apply P.injective
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i.val),
              ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          exact (congrArg h back).trans e.symm
  have sur : Surjective g := by
    intro j
    obtain ⟨z,rfl⟩ := onto j
    exact reach z
  simpa using Fintype.card_le_of_surjective g sur

private theorem cycleDifferentHeads {E : Fin n → Fin n → Prop}
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (P B : Perm (Fin n)) (h : Fin n → Fin r) (onto : Surjective h)
    (step : ∀ x y z, h x = h y → E y z → h z = h (P x) ∨ h z = h (P⁻¹ x))
    (noRev : ∀ (d : ℕ) x, (P ^ d) x ≠ B x)
    (same : ∀ x y, h y = h x → y = x ∨ y = P (B x))
    (y : Fin n) : Injective (fun i : Fin r => h ((P ^ i.val) y)) := by
  have sep (i j : Fin r) (lt : i < j) (e : h ((P ^ i.val) y) = h ((P ^ j.val) y)) : False := by
    let x := (P ^ i.val) y
    let d := j.val - i.val
    have pos : 0 < d := Nat.sub_pos_of_lt lt
    have add : d + i.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt lt)
    have eq : (P ^ d) x = (P ^ j.val) y := by
      dsimp [x]
      rw [← Perm.mul_apply, ← pow_add, add]
    rcases same x ((P ^ d) x) (by rw [eq]; exact e.symm) with same' | rev
    · have le := cycleOrbitSize conn P h onto step x d pos same'
      omega
    · have succ : d - 1 + 1 = d := Nat.sub_add_cancel pos
      apply noRev (d-1) x
      apply P.injective
      rw [← Perm.mul_apply, ← pow_succ', succ, rev]
  intro i j e
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (sep i j hlt e).elim
  · exact he
  · exact (sep j i hgt e.symm).elim

-- Swap the two vertices over each head.
private theorem cycleTwins (h : Fin n → Fin r) (hc : ∀ i, {x | h x = i}.ncard = 2) :
    ∃ L : Perm (Fin n), (∀ x, h (L x) = h x) ∧ (∀ x, L x ≠ x) ∧
      (∀ x, L (L x) = x) ∧ (∀ x y, h y = h x → y = x ∨ y = L x) := by
  have other (x : Fin n) : ∃ y, h y = h x ∧ y ≠ x := by
    obtain ⟨a,ha,b,hb,ne⟩ := (Set.one_lt_ncard (s := {z | h z = h x})).mp (by rw [hc]; decide)
    by_cases e : a = x
    · exact ⟨b,hb,fun t => ne (e.trans t.symm)⟩
    · exact ⟨a,ha,e⟩
  choose f he hn using other
  have dich (x y : Fin n) (hy : h y = h x) : y = x ∨ y = f x := by
    by_contra! bad
    have := (Set.two_lt_ncard (s := {z | h z = h x})).mpr
      ⟨y,hy,x,rfl,f x,he x,bad.1,bad.2,(hn x).symm⟩
    rw [hc] at this
    exact lt_irrefl _ this
  have inv : Involutive f := fun x =>
    (dich x (f (f x)) ((he _).trans (he _))).resolve_right (hn _)
  exact ⟨⟨f,f,inv,inv⟩, he, hn, inv, dich⟩

private theorem cycleChoice {α : Type} {f : Fin 2 → α} {x : α}
    (ne : f 0 ≠ f 1) (he : x = f 0 ∨ x = f 1) : ∃! i, f i = x := by
  have inj : Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne, ne.symm]
  rcases he with rfl | rfl
  · exact ⟨0,rfl,fun _ hy => inj hy⟩
  · exact ⟨1,rfl,fun _ hy => inj hy⟩

private theorem cycleFactors {E : Fin n → Fin n → Prop} (lo : 2 ≤ r)
    (t h : Fin n → Fin r)
    (hc : ∀ i, {x | h x = i}.ncard = 2)
    (uniq : ∀ x y, t x = t y → h x = h y → x = y)
    (nl : ∀ x, t x ≠ h x)
    (onto : Surjective h)
    (edge : ∀ x y, E x y ↔ h x = t y)
    (conn : ∀ x y, ReflTransGen E x y)
    (rev : ∀ x, ∃ y, t y = h x ∧ h y = t x) :
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (let G := Subgroup.closure (Set.range F)
       let X := (F 0)⁻¹ * F 1
       (∀ (i : Fin 2) x, h ((X ^ i.val) x) = h x) ∧
       (∀ x y, h y = h x → ∃! i : Fin 2, (X ^ i.val) x = y) ∧
       ∃ g : Fin r → Perm (Fin n), (∀ i, g i ∈ G) ∧
          (∀ y, Injective (fun i => h (g i y))) ∧
          1 ∈ Set.range g ∧ (F 0)⁻¹ ∈ Set.range g) := by
  choose b tb hb using rev
  have inv (x : Fin n) : b (b x) = x := uniq _ _ ((tb _).trans (hb _)) ((hb _).trans (tb _))
  let B : Perm (Fin n) := ⟨b,b,inv,inv⟩
  have Bt (x) : t (B x) = h x := tb x
  have Bh (x) : h (B x) = t x := hb x
  have BB (x) : B (B x) = x := inv x
  have bn (x) : B x ≠ x := fun eq => nl x ((congrArg t eq).symm.trans (Bt x))
  obtain ⟨L,hl,ln,ll,twins⟩ := cycleTwins h hc
  let P := L * B
  have pdef (x) : P x = L (B x) := rfl
  have adef (x) : P⁻¹ x = B (L x) := by
    apply P.injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, pdef, BB, ll]
  have pb (x) : P (B x) = L x := by rw [pdef, BB]
  have pbp (x) : P (B (P x)) = B x := by rw [pb, pdef, ll]
  have dif (x) : P x ≠ B x := ln (B x)
  have succs (x z) (e : h x = t z) : z = P⁻¹ x ∨ z = B x := by
    rcases twins x (B z) ((Bh z).trans e.symm) with h₁ | h₂
    · exact Or.inr ((BB z).symm.trans (congrArg B h₁))
    · exact Or.inl ((BB z).symm.trans ((congrArg B h₂).trans (adef x).symm))
  have step (x y z) (e : h x = h y) (a : E y z) :
      h z = h (P x) ∨ h z = h (P⁻¹ x) := by
    rcases succs x z (e.trans ((edge _ _).mp a)) with hz | hz
    · exact Or.inr (congrArg h hz)
    · exact Or.inl ((congrArg h hz).trans (hl (B x)).symm)
  let F : Fin 2 → Perm (Fin n) := ![P⁻¹, B]
  have f0 : F 0 = P⁻¹ := rfl
  have f1 : F 1 = B := rfl
  have X : (F 0)⁻¹ * F 1 = L := by
    rw [f0, f1, inv_inv]
    exact Perm.ext pb
  refine ⟨F, ?_, ?_, ?_⟩
  · intro v i
    apply (edge _ _).mpr
    fin_cases i
    · change h v = t (P⁻¹ v)
      rw [adef, Bt, hl]
    · exact (Bt v).symm
  · intro v u hvu
    apply cycleChoice (f := fun i => F i v)
    · rw [f0, f1, adef]
      exact B.injective.ne (ln v)
    · exact succs v u ((edge v u).mp hvu)
  · dsimp only
    rw [X]
    refine ⟨?_, ?_, fun i => P ^ i.val, ?_, ?_, ?_, ?_⟩
    · intro i x
      fin_cases i <;> simp [hl]
    · intro x y e
      apply cycleChoice (f := fun i : Fin 2 => (L ^ i.val) x)
      · change (L ^ (0 : ℕ)) x ≠ (L ^ (1 : ℕ)) x
        simpa using (ln x).symm
      · change y = (L ^ (0 : ℕ)) x ∨ y = (L ^ (1 : ℕ)) x
        simpa using twins x y e
    · intro i
      apply Subgroup.pow_mem
      have mem : F 0 ∈ Subgroup.closure (Set.range F) := Subgroup.subset_closure ⟨0, rfl⟩
      simpa only [f0,inv_inv] using (Subgroup.closure (Set.range F)).inv_mem mem
    · exact cycleDifferentHeads conn P B h onto step (cycleNoReverse P B pbp dif bn)
        (fun x y e => by rw [pb]; exact twins x y e)
    · exact ⟨⟨0,by omega⟩, pow_zero P⟩
    · exact ⟨⟨1,by omega⟩, (pow_one P).trans (by rw [f0,inv_inv])⟩

end ArcGraph

open ArcGraph

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn size E _ conn vt deg _ different _
  have pred (y : Fin n) : ∃ x, E x y := by
    let z : Fin n := ⟨0,hn⟩
    obtain ⟨u,_,hu,_⟩ := targets deg z
    obtain ⟨f,rfl,aut⟩ := vt u y
    exact ⟨f z,(aut _ _).mpr hu⟩
  obtain ⟨r,h,sh,he⟩ := labels E
  choose p hp using pred
  let t : Fin n → Fin r := fun x => h (p x)
  have send (x y) (e : E x y) : h x = t y :=
    (he _ _).mpr (.rel _ _ ⟨y,e,hp y⟩)
  have st : Surjective t := by
    intro i
    obtain ⟨x,rfl⟩ := sh i
    obtain ⟨y,_,hy,_⟩ := targets deg x
    exact ⟨y,(send _ _ hy).symm⟩
  have act := induce vt t h sh he (fun y => ⟨p y,hp y⟩) send
  have div := distinctTails st sh (fun eq => different fun x y =>
    (he x y).symm.trans ((eq x y).trans (dual deg h he p hp x y)))
  have nl := noDiagonal act div
  have lo := labelCount nl div
  obtain ⟨hi,tc,hc,uniq⟩ := double act st sh size nl div lo
  have edge (x y) : E x y ↔ h x = t y := by
    have sub : {z | E x z} ⊆ {z | t z = h x} := fun z hz => (send x z hz).symm
    have eq := Set.eq_of_subset_of_ncard_le sub ((tc _).le.trans (deg x).ge)
    change y ∈ {z | E x z} ↔ _
    rw [eq]
    exact eq_comm
  have rev := reversible lo hi t h tc hc uniq nl (by
    intro x y
    obtain ⟨g,f,hg,gt,gh⟩ := act x y
    exact ⟨f, (gt x).symm.trans (congrArg t hg), (gh x).symm.trans (congrArg h hg),
      fun z => ⟨g z,gt z,gh z⟩⟩)
  obtain ⟨F,valid,cov,step,orb,cols⟩ :=
    cycleFactors (by omega) t h hc uniq nl sh edge conn rev
  exact ⟨F,valid,cov,Or.inl ⟨r,2,by decide,h,step,orb,Or.inl cols⟩⟩
