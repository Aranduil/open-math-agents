import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H1_R1

-- Credit: @BAIPIAOKER
-- V. Faber, arXiv:2509.13432, Problem 6.6.
-- In the periodic branch unequal alternating partitions force at least
-- six vertices per layer, except for the binary shift of length two.

open OMA.S_arxiv_2509_13432
open Function Relation
open scoped Classical

namespace LayerBound

variable {n k : ℕ} {E : Fin n → Fin n → Prop} {l : Fin n → ZMod k}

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

private theorem same (step : ∀ x y, E x y → l y = l x + 1)
    {x y : Fin n} (h : C E x y) : l x = l y := by
  induction h with
  | rel a b e =>
    obtain ⟨z, h₁, h₂⟩ := e
    exact add_right_cancel ((step _ _ h₁).symm.trans (step _ _ h₂))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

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

private theorem separate (deg : ∀ x, {y | E x y}.ncard = 2)
    (pred : ∀ y, ∃ x, E x y) (step : ∀ x y, E x y → l y = l x + 1)
    (different : ¬ ∀ x y, C E x y ↔ D E x y) :
    ∃ x y, l x = l y ∧ ¬ C E x y := by
  by_contra! full
  apply different
  intro x y
  constructor
  · intro h
    obtain ⟨a, ha⟩ := pred x
    obtain ⟨b, hb⟩ := pred y
    have e : l a = l b :=
      add_right_cancel ((step _ _ ha).symm.trans ((same step h).trans (step _ _ hb)))
    exact heads deg (full a b e) x y ha hb
  · intro h
    apply full
    induction h with
    | rel a b e =>
      obtain ⟨z, h₁, h₂⟩ := e
      exact (step _ _ h₁).trans (step _ _ h₂).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private theorem transport (conn : ∀ x y, ReflTransGen E x y)
    (step : ∀ x y, E x y → l y = l x + 1)
    (f : Fin n → Fin n) (hf : ∀ u v, E u v → E (f u) (f v))
    (x y : Fin n) (e : l x = l y) : l (f x) = l (f y) := by
  have shift (z : Fin n) : l (f z) - l z = l (f x) - l x := by
    induction conn x z with
    | refl => rfl
    | tail _ edge ih =>
      rw [step _ _ (hf _ _ edge), step _ _ edge, add_sub_add_right_eq_sub, ih]
  have h := shift y
  rw [e] at h
  exact sub_left_inj.mp h.symm

private theorem onto [NeZero k] (deg : ∀ x, {y | E x y}.ncard = 2)
    (step : ∀ x y, E x y → l y = l x + 1) (a : Fin n) : Surjective l := by
  have walk (d : ℕ) : ∃ x, l x = l a + d := by
    induction d with
    | zero => exact ⟨a, by simp⟩
    | succ d ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, _, hy, _⟩ := targets deg x
      exact ⟨y, by rw [step _ _ hy, hx, Nat.cast_succ, add_assoc]⟩
  intro i
  obtain ⟨x, hx⟩ := walk (i - l a).val
  exact ⟨x, by rw [hx, ZMod.natCast_zmod_val, add_sub_cancel]⟩

-- A copy of a fixed layer can be placed in each of the k different layers.
private theorem narrow [NeZero k] (conn : ∀ x y, ReflTransGen E x y)
    (vt : vertexTransitive E) (step : ∀ x y, E x y → l y = l x + 1)
    (sur : Surjective l) (small : n < 6 * k) (i : ZMod k) :
    {x | l x = i}.ncard ≤ 5 := by
  classical
  obtain ⟨a, ha⟩ := sur i
  choose b hb using sur
  choose f hf he using fun j => vt a (b j)
  let L := {x | l x = i}
  let F : ZMod k × ↥L → Fin n := fun u => f u.1 u.2
  have coord (u : ZMod k × ↥L) : l (F u) = u.1 := by
    have e : l a = l u.2 := ha.trans (show l u.2 = i from u.2.property).symm
    have t := transport conn step (f u.1) (fun x y => (he u.1 x y).mpr) a u.2 e
    rw [hf, hb] at t
    exact t.symm
  have inj : Injective F := by
    rintro ⟨j, x⟩ ⟨r, y⟩ h
    have eq : j = r := (coord (j, x)).symm.trans ((congrArg l h).trans (coord (r, y)))
    subst r
    exact Prod.ext rfl (Subtype.ext ((f j).injective h))
  have h := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin] at h
  change L.ncard ≤ 5
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  by_contra! bad
  have h' := Nat.mul_le_mul_left k (show 6 ≤ _ from bad)
  rw [Nat.mul_comm k 6] at h'
  exact (not_le_of_gt small) (h'.trans h)

private abbrev cls (E : Fin n → Fin n → Prop) (x : Fin n) := {y | C E x y}

private theorem away {x y : Fin n} (h : ¬ C E x y) : Disjoint (cls E x) (cls E y) :=
  Set.disjoint_left.mpr fun _ hx hy => h (ct hx (cs hy))

-- All the classes have the same size. They cannot be singletons because
-- choosing one successor at each vertex would already hit every vertex.
private theorem lower (vt : vertexTransitive E)
    (deg : ∀ x, {y | E x y}.ncard = 2) (x : Fin n) : 2 ≤ (cls E x).ncard := by
  have somePair : ∃ a b, C E a b ∧ a ≠ b := by
    by_contra! eq
    choose f g hf hg hne using targets deg
    have inj : Injective f := by
      intro a b h
      exact eq _ _ (.rel _ _ ⟨f b, h ▸ hf a, hf b⟩)
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj (g x)
    have e := eq y x (.rel _ _ ⟨g x, hy ▸ hf y, hg x⟩)
    exact hne x (e ▸ hy)
  obtain ⟨a, b, hab, ne⟩ := somePair
  obtain ⟨f, h, e⟩ := vt a x
  subst x
  exact (Set.one_lt_ncard (s := cls E (f a))).mpr
    ⟨f a, .refl _, f b, move hab f (fun u v => (e u v).mpr), f.injective.ne ne⟩

private theorem other (conn : ∀ x y, ReflTransGen E x y)
    (vt : vertexTransitive E) (step : ∀ x y, E x y → l y = l x + 1)
    (sep : ∃ x y, l x = l y ∧ ¬ C E x y) (x : Fin n) :
    ∃ y, l x = l y ∧ ¬ C E x y := by
  obtain ⟨a,b,eq,h⟩ := sep
  obtain ⟨f, rfl, e⟩ := vt a x
  refine ⟨f b, transport conn step f (fun u v => (e u v).mpr) a b eq, ?_⟩
  intro bad
  apply h
  have back (u v : Fin n) (huv : E u v) : E (f.symm u) (f.symm v) := by
    apply (e _ _).mp
    simpa using huv
  simpa using move bad f.symm back

private theorem sublayer (step : ∀ x y, E x y → l y = l x + 1)
    {x : Fin n} {i : ZMod k} (h : l x = i) : cls E x ⊆ {y | l y = i} :=
  fun _ hy => (same step hy).symm.trans h

private theorem upper (vt : vertexTransitive E)
    (step : ∀ x y, E x y → l y = l x + 1)
    (width : ∀ i, {x | l x = i}.ncard ≤ 5)
    (opp : ∀ x, ∃ y, l x = l y ∧ ¬ C E x y) (x : Fin n) : (cls E x).ncard ≤ 2 := by
  obtain ⟨y, eq, h⟩ := opp x
  obtain ⟨f,hf,aut⟩ := vt x y
  have le : (cls E x).ncard ≤ (cls E y).ncard := by
    refine Set.ncard_le_ncard_of_injOn f ?_ f.injective.injOn
    intro a ha
    rw [← hf]
    exact move ha f (fun u v => (aut u v).mpr)
  have b := (Set.ncard_le_ncard (Set.union_subset (sublayer step (x := x) rfl)
    (sublayer step eq.symm))).trans (width (l x))
  rw [Set.ncard_union_eq (away h)] at b
  omega

private theorem cover (step : ∀ x y, E x y → l y = l x + 1)
    (lo : ∀ x, 2 ≤ (cls E x).ncard)
    (width : ∀ i, {x | l x = i}.ncard ≤ 5)
    {x y z : Fin n} (ey : l x = l y) (ez : l x = l z)
    (hy : ¬ C E x y) (hz : ¬ C E x z) : C E y z := by
  by_contra h
  have b := (Set.ncard_le_ncard (Set.union_subset (Set.union_subset
    (sublayer step (x := x) rfl) (sublayer step ey.symm))
      (sublayer step ez.symm))).trans (width (l x))
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨away hz, away h⟩),
    Set.ncard_union_eq (away hy)] at b
  have := lo x
  have := lo y
  have := lo z
  omega

private theorem pair {S : Set (Fin n)} (small : S.ncard ≤ 2)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    {z : Fin n} (hz : z ∈ S) : z = x ∨ z = y := by
  by_contra! h
  exact (not_lt_of_ge small) ((Set.two_lt_ncard (s := S)).mpr
    ⟨z,hz,x,hx,y,hy,h.1,h.2,ne⟩)

-- If every pair of successors lay in one class, the two equivalences
-- would coincide. Transitivity carries a separated pair to every vertex.
private theorem splitNext (vt : vertexTransitive E)
    (deg : ∀ x, {y | E x y}.ncard = 2) (pred : ∀ y, ∃ x, E x y)
    (hi : ∀ x, (cls E x).ncard ≤ 2)
    (different : ¬ ∀ x y, C E x y ↔ D E x y) (x : Fin n) :
    ∃ y z, E x y ∧ E x z ∧ ¬ C E y z := by
  have ex : ∃ a b c, E a b ∧ E a c ∧ ¬ C E b c := by
    by_contra! all
    apply different
    intro u v
    constructor
    · intro huv
      obtain ⟨a, ha⟩ := pred u
      obtain ⟨y,z,hy,hz,ne⟩ := targets deg a
      have h : v = y ∨ v = z := pair (hi u) (all a u y ha hy) (all a u z ha hz) ne huv
      exact .rel _ _ ⟨a, ha, h.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hz)⟩
    · intro h
      induction h with
      | rel a b e =>
        obtain ⟨z, h₁, h₂⟩ := e
        exact all z a b h₁ h₂
      | refl => exact .refl _
      | symm _ _ _ ih => exact cs ih
      | trans _ _ _ _ _ h₁ h₂ => exact ct h₁ h₂
  obtain ⟨a,b,c,hb,hc,ne⟩ := ex
  obtain ⟨f,rfl,e⟩ := vt a x
  refine ⟨f b, f c, (e _ _).mpr hb, (e _ _).mpr hc, fun h => ne ?_⟩
  have back (u v : Fin n) (huv : E u v) : E (f.symm u) (f.symm v) := by
    apply (e _ _).mp
    simpa using huv
  simpa using move h f.symm back

private theorem color (sur : Surjective l)
    (step : ∀ x y, E x y → l y = l x + 1)
    (lo : ∀ x, 2 ≤ (cls E x).ncard)
    (width : ∀ i, {x | l x = i}.ncard ≤ 5) :
    ∃ a : Fin n → ZMod 2, ∀ x y, l x = l y → (a x = a y ↔ C E x y) := by
  choose r hr using sur
  let a (x : Fin n) : ZMod 2 := if C E (r (l x)) x then 0 else 1
  refine ⟨a, ?_⟩
  intro x y h
  dsimp [a]
  rw [← h]
  by_cases hx : C E (r (l x)) x
  · rw [if_pos hx]
    by_cases hy : C E (r (l x)) y
    · rw [if_pos hy]
      exact iff_of_true rfl (ct (cs hx) hy)
    · rw [if_neg hy]
      exact iff_of_false zero_ne_one (fun he => hy (ct hx he))
  · rw [if_neg hx]
    by_cases hy : C E (r (l x)) y
    · rw [if_pos hy]
      exact iff_of_false one_ne_zero (fun he => hx (ct hy (cs he)))
    · rw [if_neg hy]
      exact iff_of_true rfl (cover step lo width (hr _) ((hr _).trans h) hx hy)

-- The first bit labels the class of a vertex. The second labels the
-- class of its predecessors, which all have the same first bit.
private theorem encode (step : ∀ x y, E x y → l y = l x + 1)
    (sur : Surjective l) (pred : ∀ y, ∃ x, E x y)
    (hi : ∀ x, (cls E x).ncard ≤ 2)
    (splitNext' : ∀ x, ∃ y z, E x y ∧ E x z ∧ ¬ C E y z)
    (a : Fin n → ZMod 2) (ha : ∀ x y, l x = l y → (a x = a y ↔ C E x y)) :
    ∃ e : Fin n ≃ ZMod k × (ZMod 2 → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod 2, i ≠ 0 → (e u).2 i = (e v).2 (i+1) := by
  choose p hp using pred
  let b := fun x => a (p x)
  have nextBit (x y) (h : E x y) : b y = a x := by
    have e := add_right_cancel ((step _ _ (hp y)).symm.trans (step _ _ h))
    exact (ha _ _ e).mpr (.rel _ _ ⟨y, hp y, h⟩)
  have both (x) (i : ZMod 2) : ∃ y, E x y ∧ a y = i := by
    obtain ⟨y,z,hy,hz,ne⟩ := splitNext' x
    have neq : a y ≠ a z := fun eq =>
      ne ((ha y z ((step _ _ hy).trans (step _ _ hz).symm)).mp eq)
    have two : ∀ u v w : ZMod 2, u ≠ v → u = w ∨ v = w := by decide
    rcases two _ _ i neq with h | h
    · exact ⟨y,hy,h⟩
    · exact ⟨z,hz,h⟩
  have realize (j : ZMod k) (s t : ZMod 2) : ∃ x, l x = j ∧ a x = s ∧ b x = t := by
    obtain ⟨u,hu⟩ := sur (j-1-1)
    obtain ⟨v,hv,ev⟩ := both u t
    obtain ⟨x,hx,ex⟩ := both v s
    exact ⟨x, by rw [step _ _ hx, step _ _ hv, hu, sub_add_cancel, sub_add_cancel],
      ex, (nextBit _ _ hx).trans ev⟩
  have unique (x y) (e : l x = l y) (s : a x = a y) (t : b x = b y) : x = y := by
    obtain ⟨z,hz,ez,tz⟩ := realize (l x) (a x) (b x + 1)
    have xz : x ≠ z := by
      rintro rfl
      exact (show ∀ t : ZMod 2, t ≠ t+1 by decide) _ tz
    have h := pair (hi x) (show C E x x from .refl _)
      ((ha _ _ hz.symm).mp ez.symm) xz ((ha _ _ e).mp s)
    rcases h with h | h
    · exact h.symm
    · have bad := (t.trans (congrArg b h)).trans tz
      exact ((show ∀ t : ZMod 2, t ≠ t+1 by decide) _ bad).elim
  let f : Fin n → ZMod k × (ZMod 2 → ZMod 2) :=
    fun x => (l x, fun i => if i = 0 then a x else b x)
  have inj : Injective f := by
    intro x y h
    apply unique x y (congrArg Prod.fst h)
    · simpa [f] using congrArg (fun u : ZMod k × (ZMod 2 → ZMod 2) => u.2 0) h
    · simpa [f] using congrArg (fun u : ZMod k × (ZMod 2 → ZMod 2) => u.2 1) h
  have onto' : Surjective f := by
    rintro ⟨j,g⟩
    obtain ⟨x,hx,ax,bx⟩ := realize j (g 0) (g 1)
    refine ⟨x, Prod.ext hx ?_⟩
    funext i
    rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · simp [f, ax]
    · simp [f, bx]
  refine ⟨Equiv.ofBijective f ⟨inj,onto'⟩, ?_⟩
  intro x y
  change E x y ↔ l y = l x + 1 ∧ ∀ i : ZMod 2, i ≠ 0 → (f y).2 i = (f x).2 (i+1)
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · intro h
    refine ⟨step _ _ h, fun i hne => ?_⟩
    have e : i = 1 := (show ∀ i : ZMod 2, i ≠ 0 → i = 1 by decide) i hne
    simp [f, e, one, nextBit _ _ h]
  · rintro ⟨hy, eq⟩
    have ey : b y = a x := by simpa [f, one] using eq 1 one_ne_zero
    obtain ⟨z,hz,ez⟩ := both x (a y)
    have zy := unique z y ((step _ _ hz).trans hy.symm) ez ((nextBit _ _ hz).trans ey.symm)
    exact zy ▸ hz

/-- This applies to all periods, with no upper bound on the order. -/
private theorem six (hn : 0 < n) (conn : ∀ x y, ReflTransGen E x y)
    (vt : vertexTransitive E) (deg : ∀ x, {y | E x y}.ncard = 2)
    (different : ¬ ∀ x y, C E x y ↔ D E x y)
    (hk : 2 ≤ k) (step : ∀ x y, E x y → l y = l x + 1)
    (noShift : ¬ ∃ e : Fin n ≃ ZMod k × (ZMod 2 → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod 2, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) : 6 * k ≤ n := by
  by_contra! small
  let _ : NeZero k := ⟨by omega⟩
  let z : Fin n := ⟨0, hn⟩
  have pred (y : Fin n) : ∃ x, E x y := by
    obtain ⟨u,_,hu,_⟩ := targets deg z
    obtain ⟨f, rfl, e⟩ := vt u y
    exact ⟨f z, (e _ _).mpr hu⟩
  have sur := onto deg step z
  have width := narrow conn vt step sur small
  have opp := other conn vt step (separate deg pred step different)
  have hi := upper vt step width opp
  obtain ⟨a, ha⟩ := color sur step (lower vt deg) width
  exact noShift (encode step sur pred hi (splitNext vt deg pred hi different) a ha)

end LayerBound

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn bound E _ conn vt deg noShift _ different period
  obtain ⟨k, hk, l, step⟩ := period
  have size := LayerBound.six hn conn vt deg different hk step
    (fun ⟨e, he⟩ => noShift ⟨k, 2, hk, by decide, e, he⟩)
  omega
