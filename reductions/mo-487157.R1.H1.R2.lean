import OMAReductions.R_mo_487157_R1
import Mathlib

-- Credit: @Qwert-ly
namespace OMA.R_mo_487157_R1_H1_R2
open OMA.S_mo_487157 Finset

/- A discrete crossing argument. On the product of two walks, record which
side of each coordinate cut the other walker is on. Around a unit square
of parameters, at least one comparison is constant. -/

private abbrev Axis := Cell → ℤ

private def Near (u v : ℤ) := u ≤ v + 1 ∧ v ≤ u + 1

private def Step (X Y : Axis) (a b : Cell) :=
  (Y a = Y b ∧ Near (X a) (X b)) ∨ (X a = X b ∧ Near (Y a) (Y b))

private structure Frame (X Y : Axis) : Prop where
  inj : ∀ a b, X a = X b → Y a = Y b → a = b
  step : ∀ a b, |a.1 - b.1| + |a.2 - b.2| = 1 → Step X Y a b

section Crossing
variable {X Y : Axis} {A B : Finset Cell}

private def bit (X : Axis) (a b : Cell) : ZMod 2 := if X a ≤ X b then 1 else 0

private def flux (X Y : Axis) (a b c d : Cell) : ZMod 2 :=
  (bit X c d - bit X a b) * bit Y b a

private lemma square (F : Frame X Y) (D : Disjoint A B)
    {a c b d : Cell} (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B) (hd : d ∈ B)
    (ac : Step X Y a c) (bd : Step X Y b d) :
    flux X Y a b c b + flux X Y c b c d =
      flux X Y a b a d + flux X Y a d c d := by
  have sep (u v) (hu : u ∈ A) (hv : v ∈ B) : X u ≠ X v ∨ Y u ≠ Y v := by
    by_contra! h
    exact disjoint_left.mp D hu (F.inj u v h.1 h.2 ▸ hv)
  have e₁ := sep a b ha hb
  have e₂ := sep a d ha hd
  have e₃ := sep c b hc hb
  have e₄ := sep c d hc hd
  have fixed :
      ((X a ≤ X b ↔ X c ≤ X b) ∧ (X a ≤ X b ↔ X a ≤ X d) ∧
        (X a ≤ X b ↔ X c ≤ X d)) ∨
      ((Y b ≤ Y a ↔ Y d ≤ Y a) ∧ (Y b ≤ Y a ↔ Y b ≤ Y c)) := by
    unfold Step Near at ac bd
    rcases ac with h | h <;> rcases bd with g | g <;> omega
  unfold flux bit
  rcases fixed with ⟨h,i,j⟩ | ⟨h,i⟩
  · simp [← h, ← i, ← j]
  · simp only [← h, ← i]
    ring

private def Walk (A : Finset Cell) (a b : Cell) :=
  Relation.ReflTransGen (fun u v : Cell =>
    u ∈ A ∧ v ∈ A ∧ |u.1 - v.1| + |u.2 - v.2| = 1) a b

-- Integrate along the first walk. Moving the test point changes the
-- integral by just the fluxes at the two endpoints.
private lemma integrate (F : Frame X Y) (D : Disjoint A B)
    {l r u v : Cell} (w : Walk A l r)
    (bot : ∀ a ∈ A, Y u ≤ Y a) (top : ∀ a ∈ A, Y a ≤ Y v) (hv : v ∈ B) :
    ∃ f : Cell → ZMod 2, f u = bit X r u - bit X l u ∧ f v = 0 ∧
      ∀ b ∈ B, ∀ d ∈ B, Step X Y b d →
        f b + flux X Y r b r d = flux X Y l b l d + f d := by
  unfold Walk at w
  induction w with
  | refl => exact ⟨fun _ => 0, by simp, rfl, fun _ _ _ _ _ => by simp⟩
  | @tail a c _ e ih =>
    obtain ⟨f, h, g, move⟩ := ih
    obtain ⟨ha,hc,adj⟩ := e
    refine ⟨fun b => f b + flux X Y a b c b, ?_, ?_, ?_⟩
    · simp only [h, flux, show bit Y u a = 1 by simp [bit, bot a ha]]
      ring
    · simp only [g, zero_add]
      by_cases he : Y v ≤ Y a
      · have s := F.step a c adj
        have h₁ : X a ≠ X v := fun eq =>
          disjoint_left.mp D ha (F.inj a v eq (le_antisymm (top a ha) he) ▸ hv)
        have h₂ : Y c = Y v → X c ≠ X v := fun eq ex =>
          disjoint_left.mp D hc (F.inj c v ex eq ▸ hv)
        have t := top a ha
        unfold Step Near at s
        have eq : X c ≤ X v ↔ X a ≤ X v := by omega
        simp [flux, bit, eq]
      · simp [flux, bit, he]
    · intro b hb d hd s
      have q := square F D ha hc hb hd (F.step a c adj) s
      rw [add_assoc, q, ← add_assoc, move b hb d hd s, add_assoc]

private lemma crossing (F : Frame X Y) (D : Disjoint A B)
    (ca : SideConnected A) (cb : SideConnected B)
    {l r u v : Cell} (hl : l ∈ A) (hr : r ∈ A) (hu : u ∈ B) (hv : v ∈ B)
    (x : ∀ b ∈ B, X l ≤ X b ∧ X b ≤ X r)
    (y : ∀ a ∈ A, Y u ≤ Y a ∧ Y a ≤ Y v) : False := by
  obtain ⟨f,h,g,m⟩ := integrate F D (show Walk A l r from ca.2 l hl r hr)
    (fun a ha => (y a ha).1) (fun a ha => (y a ha).2) hv
  have const (b : Cell) (hb : b ∈ B) :
      f b - bit X r b * bit Y b r = -1 := by
    induction cb.2 u hu b hb with
    | refl =>
      rw [h, show bit X l u = 1 by simp [bit, (x u hu).1],
        show bit Y u r = 1 by simp [bit, (y r hr).1]]
      ring
    | @tail b d _ e ih =>
      obtain ⟨hb',hd,s⟩ := e
      have st := F.step b d s
      have q := m b hb' d hd st
      have eq : bit X r d * bit Y b r = bit X r d * bit Y d r := by
        by_cases ex : X r ≤ X d
        · have nd : Y r ≠ Y d := fun ey => disjoint_left.mp D hr
            (F.inj r d (le_antisymm ex (x d hd).2) ey ▸ hd)
          have nb : X b = X d → Y r ≠ Y b := fun e' ey => disjoint_left.mp D hr
            (F.inj r b ((le_antisymm ex (x d hd).2).trans e'.symm) ey ▸ hb')
          unfold Step Near at st
          have iff : Y b ≤ Y r ↔ Y d ≤ Y r := by omega
          simp [bit, iff]
        · simp [bit, ex]
      unfold flux at q
      rw [show bit X l b = 1 by simp [bit, (x b hb').1],
        show bit X l d = 1 by simp [bit, (x d hd).1], sub_self, zero_mul,
        zero_add, sub_mul, eq] at q
      rw [← q, ← ih hb']
      ring
  have z := const v hv
  have edge : ¬ (X r ≤ X v ∧ Y v ≤ Y r) := fun e =>
    disjoint_left.mp D hr (F.inj r v (le_antisymm e.1 (x v hv).2)
      (le_antisymm (y r hr).2 e.2) ▸ hv)
  have zero : bit X r v * bit Y v r = 0 := by
    unfold bit
    split_ifs <;> first | solve | simp | tauto
  rw [g, zero, sub_zero] at z
  exact (by decide : (0 : ZMod 2) ≠ -1) z

end Crossing

/- Projections and the cost of a bounding box. -/

private def coord (v : Bool) (z : Cell) : ℤ := if v then z.2 else z.1

private def width (X : Axis) (T : Finset Cell) : ℤ := (T.image X).card

private def cnt (X : Axis) (T : Finset Cell) (j : ℤ) : ℤ :=
  (T.filter fun z => X z = j).card

private lemma cnt_nn (X T j) : 0 ≤ cnt X T j := Int.natCast_nonneg _

private lemma cnt_pos {X T j} : 0 < cnt X T j ↔ ∃ z ∈ T, X z = j := by
  simp [cnt, card_pos, Finset.Nonempty]

private lemma cnt_sum {X : Axis} {T : Finset Cell} {S : Finset ℤ}
    (h : ∀ z ∈ T, X z ∈ S) : ∑ j ∈ S, cnt X T j = T.card := by
  unfold cnt
  exact_mod_cast (card_eq_sum_card_fiberwise (f := X) (s := T) (t := S) h).symm

private structure Span (X : Axis) (T : Finset Cell) (l w : ℤ) : Prop where
  bound : ∀ z ∈ T, l ≤ X z ∧ X z < l + w
  hit : ∀ j, l ≤ j → j < l + w → 0 < cnt X T j
  pos : 0 < w

private lemma Span.ends {X T l w} (s : Span X T l w) :
    (∃ a ∈ T, X a = l) ∧ (∃ b ∈ T, X b = l + w - 1) :=
  ⟨cnt_pos.mp (s.hit l le_rfl (by have := s.pos; omega)),
   cnt_pos.mp (s.hit _ (by have := s.pos; omega) (by omega))⟩

private lemma Span.size {X T l w} (s : Span X T l w) : width X T = w := by
  have e : T.image X = Ico l (l+w) := by
    ext j
    rw [mem_image, mem_Ico]
    exact ⟨by rintro ⟨z,hz,rfl⟩; exact s.bound z hz,
      fun h => cnt_pos.mp (s.hit j h.1 h.2)⟩
  unfold width
  rw [e, Int.card_Ico]
  have := s.pos
  omega

private lemma getSpan {X Y T} (F : Frame X Y) (C : SideConnected T) :
    ∃ l, Span X T l (width X T) := by
  obtain ⟨a,ha,lo⟩ := exists_min_image T X C.1
  obtain ⟨b,hb,hi⟩ := exists_max_image T X C.1
  have s : Span X T (X a) (X b - X a + 1) := by
    refine ⟨fun z hz => ⟨lo z hz, by have := hi z hz; omega⟩, ?_, by have := lo b hb; omega⟩
    intro j hj hj'
    have walk (d) (w : Walk T a d) : X d < j ∨ 0 < cnt X T j := by
      unfold Walk at w
      induction w with
      | refl =>
        rcases hj.eq_or_lt with e | e
        · exact Or.inr (cnt_pos.mpr ⟨a,ha,e⟩)
        · exact Or.inl e
      | @tail c d _ e ih =>
        rcases ih with lt | ok
        · by_cases eq : X d = j
          · exact Or.inr (cnt_pos.mpr ⟨d,e.2.1,eq⟩)
          have step := F.step c d e.2.2
          unfold Step Near at step
          left
          omega
        · exact Or.inr ok
    exact (walk b (C.2 a ha b hb)).resolve_left (by omega)
  exact ⟨X a, s.size.symm ▸ s⟩

private lemma Frame.rev {X Y} (F : Frame X Y) : Frame Y X :=
  ⟨fun a b h k => F.inj a b k h, fun a b e => (F.step a b e).symm⟩

private lemma usual (v : Bool) : Frame (coord v) (coord (!v)) := by
  constructor
  · intro a b
    cases v <;> simp [coord, Prod.ext_iff] <;> tauto
  · intro a b e
    have h := abs_nonneg (a.1-b.1)
    have g := abs_nonneg (a.2-b.2)
    have := abs_le.mp (show |a.1-b.1| ≤ 1 by omega)
    have := abs_le.mp (show |a.2-b.2| ≤ 1 by omega)
    have z : a.1 = b.1 ∨ a.2 = b.2 := by
      by_contra! ne
      have := abs_pos.mpr (sub_ne_zero.mpr ne.1)
      have := abs_pos.mpr (sub_ne_zero.mpr ne.2)
      omega
    cases v <;> simp [Step, Near, coord] <;> omega

private lemma box_cost {X Y T} (F : Frame X Y) (C : SideConnected T) :
    width X T + width Y T ≤ (T.card : ℤ) + 1 := by
  obtain ⟨a,ha⟩ := C.1
  let good (U : Finset Cell) :=
    U ⊆ T ∧ a ∈ U ∧ (U.image X).card + (U.image Y).card ≤ U.card + 1
  classical
  have init : {a} ∈ T.powerset.filter good := by simp [good,ha]
  obtain ⟨U,hU,hmax⟩ := exists_max_image _ Finset.card ⟨_,init⟩
  obtain ⟨sub,au,cost⟩ := (mem_filter.mp hU).2
  have all (z) (hz : z ∈ T) : z ∈ U := by
    induction C.2 a ha z hz with
    | refl => exact au
    | @tail b c _ e ih =>
      by_contra out
      have bu := ih e.1
      have inc (Z : Axis) : ((insert c U).image Z).card ≤ (U.image Z).card + 1 := by
        rw [image_insert]
        exact card_insert_le _ _
      have same (Z : Axis) (eq : Z b = Z c) : (insert c U).image Z = U.image Z := by
        rw [image_insert, ← eq, insert_eq_of_mem (mem_image_of_mem Z bu)]
      have sub' : insert c U ⊆ T := insert_subset e.2.1 sub
      have mem : insert c U ∈ T.powerset.filter good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr sub', sub', mem_insert_of_mem au, ?_⟩
        rw [card_insert_of_notMem out]
        rcases F.step b c e.2.2 with h | h
        · rw [same Y h.1]
          have := inc X
          omega
        · rw [same X h.1]
          have := inc Y
          omega
      have := hmax _ mem
      rw [card_insert_of_notMem out] at this
      omega
  have eq : T = U := Subset.antisymm (fun ⦃z⦄ hz => all z hz) sub
  unfold width
  rw [eq]
  exact_mod_cast cost

/- Congruence transports the entire sequence of slice counts, up to
translation and reversal. -/

private def MatchAxis (X : Axis) (T : Finset Cell) (Z : Axis) (U : Finset Cell) :=
  ∃ d : ℤ, (∀ j, cnt X T j = cnt Z U (d+j)) ∨ (∀ j, cnt X T j = cnt Z U (d-j))

private lemma transport {X Z : Axis} {T U : Finset Cell} {f : Cell → Cell}
    (inj : Function.Injective f) (im : ∀ y, y ∈ U ↔ ∃ x ∈ T, y = f x)
    (d e : ℤ) (sg : e = 1 ∨ e = -1) (eq : ∀ x, Z (f x) = d + e * X x) :
    MatchAxis X T Z U := by
  have cnts (j : ℤ) : cnt X T j = cnt Z U (d + e*j) := by
    have h : (U.filter fun y => Z y = d + e*j) =
        (T.filter fun x => X x = j).image f := by
      ext y
      rw [mem_filter, im, mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,he⟩
        rw [eq] at he
        refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
        rcases sg with rfl | rfl <;> simp at he <;> omega
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨ht,hj⟩ := mem_filter.mp hx
        exact ⟨⟨x,ht,rfl⟩, by rw [eq,hj]⟩
    unfold cnt
    rw [h,card_image_of_injective _ inj]
  refine ⟨d,?_⟩
  rcases sg with rfl | rfl
  · left; simpa using cnts
  · right; simpa [sub_eq_add_neg] using cnts

private lemma axes {T U} (h : Congruent T U) (v : Bool) :
    (MatchAxis (coord v) T (coord v) U ∧ MatchAxis (coord (!v)) T (coord (!v)) U) ∨
    (MatchAxis (coord v) T (coord (!v)) U ∧ MatchAxis (coord (!v)) T (coord v) U) := by
  obtain ⟨d,r,s,b,hr,hs,h⟩ := h
  let f (z : Cell) : Cell :=
    (d.1 + r * coord b z, d.2 + s * coord (!b) z)
  have im : ∀ y, y ∈ U ↔ ∃ x ∈ T, y = f x := by
    cases b <;> simpa [f,coord] using h
  have inj : Function.Injective f := by
    intro a c he
    have e : d.1 + r * coord b a = d.1 + r * coord b c := congrArg Prod.fst he
    have g : d.2 + s * coord (!b) a = d.2 + s * coord (!b) c := congrArg Prod.snd he
    apply (usual b).inj
    · rcases hr with rfl | rfl <;> simpa using e
    · rcases hs with rfl | rfl <;> simpa using g
  have u := transport (X := coord b) (Z := coord false) inj im d.1 r hr (fun _ => rfl)
  have w := transport (X := coord (!b)) (Z := coord true) inj im d.2 s hs (fun _ => rfl)
  cases v <;> cases b
  · exact Or.inl ⟨u,w⟩
  · exact Or.inr ⟨w,u⟩
  · exact Or.inl ⟨w,u⟩
  · exact Or.inr ⟨u,w⟩

private lemma Span.test {X T l w} (s : Span X T l w) (j) :
    0 < cnt X T j ↔ l ≤ j ∧ j < l+w := by
  refine ⟨?_, fun h => s.hit j h.1 h.2⟩
  intro h
  obtain ⟨z,hz,rfl⟩ := cnt_pos.mp h
  exact s.bound z hz

private lemma align {X Z T U l r w v}
    (a : Span X T l w) (b : Span Z U r v) (m : MatchAxis X T Z U) :
    w = v ∧ ((∀ j, cnt X T (l+j) = cnt Z U (r+j)) ∨
      (∀ j, cnt X T (l+j) = cnt Z U (r+(w-1-j)))) := by
  obtain ⟨d,h | h⟩ := m
  · have e (j) := (a.test j).symm.trans ((iff_of_eq (congrArg (0 < ·) (h j))).trans (b.test _))
    have := a.pos
    have := b.pos
    have e₁ := e l
    have e₂ := e (l+w-1)
    have e₃ := e (r-d)
    have e₄ := e (r+v-1-d)
    refine ⟨by omega, Or.inl ?_⟩
    intro j
    rw [h, show d+(l+j) = r+j by omega]
  · have e (j) := (a.test j).symm.trans ((iff_of_eq (congrArg (0 < ·) (h j))).trans (b.test _))
    have := a.pos
    have := b.pos
    have e₁ := e l
    have e₂ := e (l+w-1)
    have e₃ := e (d-r)
    have e₄ := e (d-(r+v-1))
    refine ⟨by omega, Or.inr ?_⟩
    intro j
    rw [h, show d-(l+j) = r+(w-1-j) by omega]

private lemma MatchAxis.size {X Y Z W T U}
    (m : MatchAxis X T Z U) (f : Frame X Y) (g : Frame Z W)
    (c : SideConnected T) (d : SideConnected U) : width X T = width Z U := by
  obtain ⟨_,a⟩ := getSpan f c
  obtain ⟨_,b⟩ := getSpan g d
  exact (align a b m).1

private def flip (p : ℕ) (X : Axis) (z : Cell) := (p : ℤ) - 1 - X z

private lemma reversed (p : ℕ) (X T j) : cnt (flip p X) T j = cnt X T ((p : ℤ)-1-j) := by
  unfold cnt
  congr 2
  apply filter_congr
  intro z _
  change (p : ℤ)-1-X z = j ↔ X z = (p : ℤ)-1-j
  omega

private lemma reflectSize (p : ℕ) (X T) : width (flip p X) T = width X T := by
  have eq : T.image (flip p X) = (T.image X).image (fun x => (p : ℤ)-1-x) := by
    rw [image_image]; rfl
  unfold width
  rw [eq, card_image_of_injective _ (by intro x y; simp)]

private lemma MatchAxis.reflect {X T U} (m : MatchAxis X T X U) (p : ℕ) :
    MatchAxis (flip p X) T (flip p X) U := by
  obtain ⟨d,h | h⟩ := m
  · refine ⟨-d, Or.inl fun j => ?_⟩
    rw [reversed,reversed,h]
    congr 1
    omega
  · refine ⟨2*(p-1 : ℤ)-d, Or.inr fun j => ?_⟩
    rw [reversed,reversed,h]
    congr 1
    omega

/- Board coordinates may be exchanged and the first one reflected. -/

private structure Tiling (p : ℕ) (t : Fin p → Finset Cell) : Prop where
  large : 5 ≤ p
  prime : p.Prime
  pieces : ∀ i, (t i).card = p ∧ SideConnected (t i)
  congr : ∀ i j, Congruent (t i) (t j)
  disj : ∀ i j, i ≠ j → Disjoint (t i) (t j)
  cover : ∀ z : Cell, (∃ i, z ∈ t i) ↔
    0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)
  short : ∀ i v x, x ∈ t i → ∀ y ∈ t i, coord v x = 0 → coord v y ≠ (p : ℤ)-1
  edge : ∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ)-1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ)-1)

private structure Board (p : ℕ) (t : Fin p → Finset Cell) (X Y : Axis) (L S : ℤ)
    : Prop extends Tiling p t, Frame X Y where
  bounds : ∀ i z, z ∈ t i → 0 ≤ X z ∧ X z < p ∧ 0 ≤ Y z ∧ Y z < p
  full : ∀ x y : ℤ, 0 ≤ x → x < p → 0 ≤ y → y < p →
    ∃ i, ∃ z ∈ t i, X z = x ∧ Y z = y
  touch : ∀ i, ∃ z ∈ t i, X z = 0 ∨ X z = (p : ℤ)-1 ∨ Y z = 0 ∨ Y z = (p : ℤ)-1
  dim : ∀ i, (width X (t i) = L ∧ width Y (t i) = S) ∨
    (width X (t i) = S ∧ width Y (t i) = L)
  same : ∀ i j, width X (t i) ≠ width Y (t j) → MatchAxis X (t i) X (t j)

variable {p : ℕ} {t : Fin p → Finset Cell} {X Y : Axis} {L S k s : ℤ}

private lemma makeBoard (T : Tiling p t) (v : Bool)
    (dims : ∀ i, (width (coord v) (t i) = L ∧ width (coord (!v)) (t i) = S) ∨
      (width (coord v) (t i) = S ∧ width (coord (!v)) (t i) = L)) :
    Board p t (coord v) (coord (!v)) L S := by
  refine ⟨T,usual v,?_,?_,?_,dims,?_⟩
  · intro i z hz
    have h := (T.cover z).mp ⟨i,hz⟩
    cases v <;> simp [coord] <;> omega
  · intro x y hx hx' hy hy'
    cases v
    · obtain ⟨i,hi⟩ := (T.cover (x,y)).mpr ⟨hx,hx',hy,hy'⟩
      exact ⟨i,(x,y),hi,rfl,rfl⟩
    · obtain ⟨i,hi⟩ := (T.cover (y,x)).mpr ⟨hy,hy',hx,hx'⟩
      exact ⟨i,(y,x),hi,rfl,rfl⟩
  · intro i
    have e := T.edge i
    push Not at e
    obtain ⟨z,hz,g⟩ := e
    have b := (T.cover z).mp ⟨i,hz⟩
    refine ⟨z,hz,?_⟩
    cases v <;> simp [coord] <;> omega
  · intro i j ne
    rcases axes (T.congr i j) v with h | h
    · exact h.1
    · exact (ne (h.1.size (usual v) (usual v).rev (T.pieces i).2 (T.pieces j).2)).elim

private lemma Board.reflect (B : Board p t X Y L S) : Board p t (flip p X) Y L S := by
  refine ⟨B.toTiling,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro a b h g
    exact B.inj a b (by unfold flip at h; omega) g
  · intro a b e
    have h := B.step a b e
    unfold Step Near at h ⊢
    unfold flip
    omega
  · intro i z hz
    have := B.bounds i z hz
    unfold flip
    omega
  · intro x y hx hx' hy hy'
    obtain ⟨i,z,hz,e,g⟩ := B.full ((p : ℤ)-1-x) y (by omega) (by omega) hy hy'
    exact ⟨i,z,hz,by unfold flip; omega,g⟩
  · intro i
    obtain ⟨z,hz,e⟩ := B.touch i
    exact ⟨z,hz,by unfold flip; omega⟩
  · intro i
    simpa only [reflectSize] using B.dim i
  · intro i j h
    rw [reflectSize] at h
    exact (B.same i j h).reflect p

private lemma Board.column (B : Board p t X Y L S) (j : ℤ) (I : Finset (Fin p)) :
    ∃ R : Finset ℤ, (↑R.card : ℤ) = ∑ i ∈ I, cnt X (t i) j ∧
      ∀ y, y ∈ R ↔ ∃ i ∈ I, ∃ z ∈ t i, X z = j ∧ Y z = y := by
  let U (i) := (t i).filter fun z => X z = j
  let V := I.biUnion U
  have dis : (I : Set (Fin p)).PairwiseDisjoint U := by
    intro i _ a _ h
    exact (B.disj i a h).mono (filter_subset _ _) (filter_subset _ _)
  have test (z) (hz : z ∈ V) : X z = j := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).2
  have inj : Set.InjOn Y V := fun a ha b hb e =>
    B.inj a b ((test a ha).trans (test b hb).symm) e
  refine ⟨V.image Y,?_,?_⟩
  · rw [card_image_iff.mpr inj]
    unfold V
    rw [card_biUnion dis, Nat.cast_sum]
    rfl
  · intro y
    simp only [V,U,mem_image,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨z,⟨i,hi,hz,e⟩,g⟩
      exact ⟨i,hi,z,hz,e,g⟩
    · rintro ⟨i,hi,z,hz,e,g⟩
      exact ⟨z,⟨i,hi,hz,e⟩,g⟩

private lemma Board.total (B : Board p t X Y L S) (j : ℤ) (hj : 0 ≤ j) (hj' : j < p) :
    ∑ i, cnt X (t i) j = p := by
  obtain ⟨R,eq,h⟩ := B.column j univ
  have e : R = Ico 0 (p : ℤ) := by
    ext y
    rw [h,mem_Ico]
    constructor
    · rintro ⟨i,_,z,hz,_,rfl⟩
      exact (B.bounds i z hz).2.2
    · rintro ⟨hy,hy'⟩
      obtain ⟨i,g⟩ := B.full j y hj hj' hy hy'
      exact ⟨i,mem_univ _,g⟩
  rw [← eq,e]
  simp

private structure Scene (p : ℕ) (t : Fin p → Finset Cell) (X Y : Axis)
    (L k s : ℤ) (x : Fin p → ℤ) : Prop extends Board p t X Y L (s+1) where
  len : L+k = p
  gap : k < L
  small : 1 ≤ s
  sk : s ≤ k
  rect : s+1 < L
  xs : ∀ i, Span X (t i) (x i) (width X (t i))
  inner : ∀ i, width X (t i) = s+1 → k < L-s
  away : ∀ i, width X (t i) = s+1 → L-s ≤ x i

variable {x : Fin p → ℤ}

private def vert (t : Fin p → Finset Cell) (X : Axis) (s : ℤ) :=
  univ.filter fun i => width X (t i) = s+1

private def lefts (x : Fin p → ℤ) := univ.filter fun i => x i = 0

private def rest (t : Fin p → Finset Cell) (X : Axis) (s : ℤ) (x : Fin p → ℤ) :=
  univ.filter fun i => width X (t i) ≠ s+1 ∧ x i ≠ 0

private def col (t : Fin p → Finset Cell) (X : Axis) (I : Finset (Fin p)) (j : ℤ) :=
  ∑ i ∈ I, cnt X (t i) j

private lemma col_nn (t : Fin p → Finset Cell) (X I j) : 0 ≤ col t X I j :=
  sum_nonneg fun _ _ => cnt_nn _ _ _

private lemma Scene.range (C : Scene p t X Y L k s x) (i) :
    0 ≤ x i ∧ x i + width X (t i) ≤ p := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := (C.xs i).ends
  have := C.bounds i a ha
  have := C.bounds i b hb
  omega

private lemma Scene.left (C : Scene p t X Y L k s x) (i) (h : x i = 0) :
    Span X (t i) 0 L := by
  have a := C.away i
  have := C.rect
  have d : width X (t i) = L := by
    rcases C.dim i with g | g
    · exact g.1
    · have := a g.1; omega
  simpa only [h,d] using C.xs i

private lemma Scene.splitSum (C : Scene p t X Y L k s x) (f : Fin p → ℤ) :
    ∑ i ∈ lefts x, f i + ∑ i ∈ rest t X s x, f i + ∑ i ∈ vert t X s, f i =
      ∑ i, f i := by
  unfold lefts rest vert
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := C.away i
  have := C.rect
  by_cases e : width X (t i) = s+1
  · simp [e, show x i ≠ 0 by omega]
  · by_cases g : x i = 0 <;> simp [g,e]

private lemma Scene.count (C : Scene p t X Y L k s x) :
    (↑(lefts x).card : ℤ) + (rest t X s x).card + (vert t X s).card = p := by
  simpa using C.splitSum (fun _ => 1)

private lemma Scene.sum (C : Scene p t X Y L k s x) (j : ℤ) (h : 0 ≤ j) (g : j < p) :
    col t X (lefts x) j + col t X (rest t X s x) j + col t X (vert t X s) j = p :=
  (C.splitSum fun i => cnt X (t i) j).trans (C.total j h g)

private lemma Scene.empty (C : Scene p t X Y L k s x) (j : ℤ) (h : j < L-s) :
    col t X (vert t X s) j = 0 := by
  apply sum_eq_zero
  intro i hi
  have := C.away i (mem_filter.mp hi).2
  have := (C.xs i).test j
  have := cnt_nn X (t i) j
  omega

private lemma col_min {I : Finset (Fin p)} {j : ℤ}
    (h : ∀ i ∈ I, 0 < cnt X (t i) j) : (I.card : ℤ) ≤ col t X I j := by
  simpa [col] using (sum_le_sum (s := I) (f := fun _ => (1 : ℤ))
    (g := fun i => cnt X (t i) j) fun i hi => by have := h i hi; omega)

private lemma Scene.other (C : Scene p t X Y L k s x) (i) (hi : i ∈ rest t X s x) :
    0 < x i ∧ x i ≤ k ∧ width X (t i) = L ∧ width Y (t i) = s+1 := by
  have := (mem_filter.mp hi).2
  have := C.range i
  have := C.dim i
  have := C.len
  omega

private lemma Scene.central (C : Scene p t X Y L k s x) {j : ℤ} (h : k ≤ j) (g : j < L) :
    (↑(rest t X s x).card : ℤ) ≤ col t X (rest t X s x) j ∧
    col t X (vert t X s) j ≤ (vert t X s).card := by
  have a : (↑(rest t X s x).card : ℤ) ≤ col t X (rest t X s x) j := by
    apply col_min
    intro i hi
    have := C.other i hi
    exact (C.xs i).hit j (by omega) (by omega)
  have := C.sk
  have := C.small
  have := C.len
  have b : (↑(lefts x).card : ℤ) ≤ col t X (lefts x) j :=
    col_min fun i hi => (C.left i (mem_filter.mp hi).2).hit j (by omega) (by omega)
  have := C.sum j (by omega) (by omega)
  have := C.count
  exact ⟨a, by omega⟩

private lemma sumCap {a b c : ℤ} {f : ℤ → ℤ} (h : a ≤ b)
    (g : ∀ j, a ≤ j → j < b → f j ≤ c) :
    ∑ j ∈ Ico a b, f j ≤ (b-a)*c := by
  calc
    _ ≤ ∑ _j ∈ Ico a b, c := sum_le_sum fun j hj => g j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, Int.card_Ico, Int.toNat_of_nonneg (by omega)]

private lemma splitInterval {a b c : ℤ} (f : ℤ → ℤ) (h : a ≤ b) (g : b ≤ c) :
    (∑ j ∈ Ico a b, f j) + ∑ j ∈ Ico b c, f j = ∑ j ∈ Ico a c, f j := by
  rw [← sum_union (Ico_disjoint_Ico_consecutive a b c), Ico_union_Ico_eq_Ico h g]

private lemma Scene.vbound (C : Scene p t X Y L k s x) (tight : k < L-s) :
    (↑(vert t X s).card : ℤ)*(p-s) ≤ k*p ∧ 2*(↑(vert t X s).card : ℤ) < p := by
  have len := C.len
  have := C.small
  have := C.sk
  let V := vert t X s
  have eq : ∑ j ∈ Ico (L-s) (p : ℤ), col t X V j = (V.card : ℤ)*p := by
    unfold col
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ V, (p : ℤ) := by
        apply sum_congr rfl
        intro i hi
        refine (cnt_sum ?_).trans (congrArg Nat.cast (C.pieces i).1)
        intro z hz
        have := C.away i (mem_filter.mp hi).2
        have := (C.xs i).bound z hz
        have := C.bounds i z hz
        exact mem_Ico.mpr (by omega)
      _ = _ := by simp
  have a := sumCap (f := col t X V) (c := (V.card : ℤ)) (show L-s ≤ L by omega)
    (fun _ h g => (C.central (by omega) g).2)
  have b := sumCap (f := col t X V) (c := (p : ℤ)) (show L ≤ (p : ℤ) by omega)
    (fun j h g => by
      have := C.sum j (by omega) g
      have := col_nn t X (lefts x) j
      have := col_nn t X (rest t X s x) j
      unfold V
      omega)
  have eq' := splitInterval (f := col t X V) (show L-s ≤ L by omega)
    (show L ≤ (p : ℤ) by omega)
  have h : (V.card : ℤ)*(p-s) ≤ k*p := by
    rw [eq] at eq'
    rw [show (p : ℤ)-L = k by omega] at b
    rw [show L-(L-s) = s by omega] at a
    linarith
  refine ⟨h,?_⟩
  change 2*(V.card : ℤ) < p
  by_contra! hh
  have pos : 0 < (p : ℤ) := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (p : ℤ)-s by omega),
    mul_pos pos (show 0 < (p : ℤ)-s-2*k by omega)]

-- The two corner tiles reserve a cell each in the top and bottom bands.
private lemma Scene.band (C : Scene p t X Y L k s x) (tight : k < L-s)
    {j : ℤ} (hj : 0 ≤ j) (jk : j < k) :
    (p : ℤ)-2*s ≤ col t X (lefts x) j := by
  have len := C.len
  have sk := C.sk
  have sm := C.small
  let band := Ico (0 : ℤ) (s+1) ∪ Ico ((p : ℤ)-1-s) p
  obtain ⟨R,eq,test⟩ := C.column j (rest t X s x)
  have near (i) (h : width Y (t i) = s+1) (a b) (ha : a ∈ t i) (hb : b ∈ t i) :
      Y a ≤ Y b + s ∧ Y b ≤ Y a + s := by
    obtain ⟨_,u⟩ := getSpan C.toFrame.rev (C.pieces i).2
    have := u.bound a ha
    have := u.bound b hb
    omega
  have sub : R ⊆ band := by
    intro y hy
    obtain ⟨i,hi,z,hz,ez,rfl⟩ := (test y).mp hy
    obtain ⟨a,ha,e⟩ := C.touch i
    have d := C.other i hi
    have := near i d.2.2.2 a z ha hz
    have := (C.xs i).bound a ha
    have := (C.xs i).bound z hz
    have := C.bounds i z hz
    simp only [band, mem_union, mem_Ico]
    omega
  have corner (y : ℤ) (e : y = 0 ∨ y = (p : ℤ)-1) :
      ∃ r ∈ band, r ∉ R ∧ r ≤ y+s ∧ y ≤ r+s := by
    obtain ⟨i,a,ha,ex,ey⟩ := C.full 0 y le_rfl (by omega) (by omega) (by omega)
    have := (C.xs i).bound a ha
    have := C.range i
    have xi : x i = 0 := by omega
    have u := C.left i xi
    have := u.size
    have := C.dim i
    have := C.rect
    obtain ⟨b,hb,eb⟩ := cnt_pos.mp (u.hit j hj (by omega))
    have := near i (by omega) a b ha hb
    have := C.bounds i b hb
    refine ⟨Y b, by simp only [band,mem_union,mem_Ico]; omega, ?_, by omega, by omega⟩
    intro mem
    obtain ⟨l,hl,c,hc,ec,g⟩ := (test _).mp mem
    have := C.other l hl
    exact disjoint_left.mp (C.disj i l (by rintro rfl; omega)) hb
      (C.inj c b (ec.trans eb.symm) g ▸ hc)
  obtain ⟨a,ha,na,h₁,_⟩ := corner 0 (Or.inl rfl)
  obtain ⟨b,hb,nb,_,h₂⟩ := corner ((p : ℤ)-1) (Or.inr rfl)
  have cap := card_le_card (show insert a (insert b R) ⊆ band from
    insert_subset ha (insert_subset hb sub))
  rw [card_insert_of_notMem (by simp [na, show a ≠ b by omega]), card_insert_of_notMem nb] at cap
  have size := card_union_le (Ico (0 : ℤ) (s+1)) (Ico ((p : ℤ)-1-s) p)
  rw [Int.card_Ico,Int.card_Ico] at size
  have := C.sum j hj (by omega)
  have := C.empty j (by omega)
  change (↑R.card : ℤ) = col t X (rest t X s x) j at eq
  unfold band at cap
  omega

/- Count the two possible profiles of tiles starting on the left edge. -/

private lemma product_prime {a b : ℤ} (hp : p.Prime)
    (ha : 0 < a) (ha' : a < p) (hb : 0 ≤ b) (eq : a*b = p) : a = 1 := by
  have h : a.toNat ∣ p := ⟨b.toNat, by
    rw [← Int.toNat_mul ha.le hb,eq,Int.toNat_natCast]⟩
  rcases (Nat.dvd_prime hp).mp h with h | h <;> omega

private lemma oddP (hp : p.Prime) (h : 5 ≤ p) : (p : ℤ) % 2 = 1 := by
  have := hp.eq_two_or_odd
  omega

private lemma reverseSum (g : ℤ → ℤ) (L : ℤ) :
    ∑ j ∈ Ico 0 L, g (L-1-j) = ∑ j ∈ Ico 0 L, g j := by
  apply sum_bij (fun j _ => L-1-j)
  · intro j hj
    rw [mem_Ico] at hj ⊢
    omega
  · intro a _ b _ h
    omega
  · intro b hb
    rw [mem_Ico] at hb
    exact ⟨L-1-b,mem_Ico.mpr (by omega),by omega⟩
  · intros; rfl

private def mix (g : ℤ → ℤ) (L A B j : ℤ) := A*g (L-1-j) + B*g j

private structure Book (p : ℕ) (L k s V A B : ℤ) (g : ℤ → ℤ) : Prop where
  hp : p.Prime
  large : 5 ≤ p
  len : L+k = p
  gap : k < L
  small : 1 ≤ s
  sk : s ≤ k
  vpos : 0 < V
  apos : 0 < A
  bpos : 0 < B
  room : A+B+V ≤ p
  pos : ∀ j, 0 ≤ j → j < L → 0 < g j
  mass : ∑ j ∈ Ico 0 L, g j = p
  diff : g (L-1) < g 0
  start : A*g (L-1) + B*g 0 = p
  last : A*g 0 + B*g (L-1) ≤ A+B+V
  cap : ∀ j, 0 ≤ j → j < L → mix g L A B j ≤ p
  mid : ∀ j, k ≤ j → j < L → mix g L A B j ≤ A+B+V
  front : ∀ j, 0 ≤ j → j < k → (p : ℤ)-2*s ≤ mix g L A B j


private def Profile (X : Axis) (U : Finset Cell) (l L : ℤ) (g : ℤ → ℤ) :=
  (∀ j, cnt X U (l+j) = g j) ∨ (∀ j, cnt X U (l+j) = g (L-1-j))

private lemma Scene.profiles (C : Scene p t X Y L k s x) (i) (hi : x i = 0) :
    ∃ g : ℤ → ℤ, Profile X (t i) 0 L g ∧ g (L-1) ≤ g 0 ∧
      (∀ j, 0 ≤ j → j < L → 0 < g j) ∧ (∑ j ∈ Ico 0 L, g j = p) ∧
      ∀ a, width X (t a) = L → Profile X (t a) (x a) L g := by
  have u := C.left i hi
  have r := C.rect
  have m : ∑ j ∈ Ico 0 L, cnt X (t i) j = p := by
    rw [cnt_sum (fun z hz => mem_Ico.mpr (by have := u.bound z hz; omega)), (C.pieces i).1]
  have a (b) (h : width X (t b) = L) : Profile X (t b) (x b) L (cnt X (t i)) := by
    have := u.size
    have := C.dim i
    have d := C.same b i (by omega)
    simpa only [Profile,h,zero_add] using (align (C.xs b) u d).2
  by_cases e : cnt X (t i) (L-1) ≤ cnt X (t i) 0
  · exact ⟨cnt X (t i), Or.inl (by simp), e,fun j h g => u.hit j h (by omega),m,a⟩
  · refine ⟨fun j => cnt X (t i) (L-1-j), Or.inr (by simp), by simp; omega,
      fun j h g => u.hit _ (by omega) (by omega), (reverseSum _ L).trans m, ?_⟩
    intro b h
    rcases a b h with q | q
    · right; simpa using q
    · exact Or.inl q

private lemma classify {I : Finset (Fin p)} {g : ℤ → ℤ}
    (h : ∀ i ∈ I, Profile X (t i) 0 L g) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ A+B = I.card ∧
      ∀ j, col t X I j = mix g L A B j := by
  classical
  let P (i) := ∀ j, cnt X (t i) j = g (L-1-j)
  refine ⟨(I.filter P).card,(I.filter (fun i => ¬P i)).card,
    Int.natCast_nonneg _, Int.natCast_nonneg _, ?_, ?_⟩
  · exact_mod_cast card_filter_add_card_filter_not (s := I) P
  intro j
  unfold col mix
  rw [← sum_filter_add_sum_filter_not I P]
  congr 1
  · rw [sum_congr rfl (g := fun _ => g (L-1-j))
      (fun i hi => (show P i from (mem_filter.mp hi).2) j), sum_const,nsmul_eq_mul]
  · rw [sum_congr rfl (g := fun _ => g j) (fun i hi => by
      have q := h i (mem_filter.mp hi).1
      simp only [Profile,zero_add] at q
      exact (q.resolve_right (mem_filter.mp hi).2) j),sum_const,nsmul_eq_mul]

private lemma Scene.ends (C : Scene p t X Y L k s x) :
    col t X (lefts x) 0 = p ∧ 1 < (lefts x).card ∧ (lefts x).card < p := by
  have len := C.len
  have gap := C.gap
  have := C.sk
  have := C.small
  have e : col t X (lefts x) 0 = p := by
    have z : col t X (rest t X s x) 0 = 0 := by
      apply sum_eq_zero
      intro i hi
      have := C.other i hi
      have := (C.xs i).test 0
      have := cnt_nn X (t i) 0
      omega
    have := C.sum 0 le_rfl (by omega)
    have := C.empty 0 (by omega)
    omega
  obtain ⟨i,a,ha,ea,_⟩ := C.full 0 0 le_rfl (by omega) le_rfl (by omega)
  have := C.range i
  have := (C.xs i).bound a ha
  have h : x i = 0 := by omega
  have mem : i ∈ lefts x := mem_filter.mpr ⟨mem_univ _,h⟩
  refine ⟨e,?_,?_⟩
  · by_contra! he
    have pos := card_pos.mpr (show (lefts x).Nonempty from ⟨i,mem⟩)
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (lefts x).card = 1 by omega)
    rw [hb,mem_singleton] at mem
    subst b
    unfold col at e
    rw [hb,sum_singleton] at e
    obtain ⟨c,hc,ec⟩ := (C.left i h).ends.2
    have lt := card_lt_card (show (t i).filter (fun z => X z = 0) ⊂ t i from
      ⟨filter_subset _ _,fun hh => by have := (mem_filter.mp (hh hc)).2; omega⟩)
    unfold cnt at e
    rw [(C.pieces i).1] at lt
    omega
  · obtain ⟨b,z,hz,ez,_⟩ := C.full ((p : ℤ)-1) 0 (by omega) (by omega) le_rfl (by omega)
    have lt : lefts x ⊂ univ := by
      refine ⟨subset_univ _,fun hh => ?_⟩
      have := (C.left b (mem_filter.mp (hh (mem_univ b))).2).bound z hz
      omega
    simpa using card_lt_card lt

private lemma Scene.data (C : Scene p t X Y L k s x) (i) (hi : x i = 0) :
    ∃ (g : ℤ → ℤ) (A B : ℤ), Book p L k s (vert t X s).card A B g ∧
      Profile X (t i) 0 L g ∧
      (∀ a, width X (t a) = L → Profile X (t a) (x a) L g) ∧
      A+B = (lefts x).card ∧ ∀ j, col t X (lefts x) j = mix g L A B j := by
  obtain ⟨g,hg,d,pos,m,prof⟩ := C.profiles i hi
  obtain ⟨A,B,ha,hb,ab,f⟩ := classify (I := lefts x) (t := t) (X := X) (g := g)
    (L := L) (fun a h => by
      have h' := (mem_filter.mp h).2
      simpa only [h'] using prof a (C.left a h').size)
  have len := C.len
  have gap := C.gap
  have := C.sk
  have := C.small
  obtain ⟨start,n₁,n₂⟩ := C.ends
  rw [f,mix,sub_zero] at start
  have no (a : ℤ) (h : 0 < a) (e : (A+B)*a = p) : False := by
    have := product_prime C.prime (by omega) (by omega) h.le e
    omega
  have lo := pos (L-1) (by omega) (by omega)
  have hi' := pos 0 le_rfl (by omega)
  have ap : 0 < A := by
    by_contra! h
    exact no _ hi' (by rw [show A = 0 by omega] at start ⊢; simpa using start)
  have bp : 0 < B := by
    by_contra! h
    exact no _ lo (by rw [show B = 0 by omega] at start ⊢; simpa using start)
  have diff : g (L-1) < g 0 := by
    by_contra! h
    have eq := le_antisymm d h
    rw [eq] at start
    exact no _ hi' (by rw [add_mul]; exact start)
  have c := C.count
  have mid (j) (h : k ≤ j) (e : j < L) :
      mix g L A B j ≤ A+B+(vert t X s).card := by
    have := (C.central h e).1
    have := C.sum j (by omega) (by omega)
    have := col_nn t X (vert t X s) j
    rw [← f]
    omega
  have last := mid (L-1) (by omega) (by omega)
  rw [mix,sub_self] at last
  have vp : 0 < (↑(vert t X s).card : ℤ) := by
    nlinarith [mul_pos ap (show 0 < g 0-1 by omega),
      mul_nonneg hb (show 0 ≤ g (L-1)-1 by omega)]
  refine ⟨g,A,B,⟨C.prime,C.large,len,gap,C.small,C.sk,vp,ap,bp,by omega,pos,m,
    diff,start,last,?_,mid,?_⟩,hg,prof,ab,f⟩
  · intro j h e
    have := C.sum j h (by omega)
    have := col_nn t X (rest t X s x) j
    have := col_nn t X (vert t X s) j
    rw [← f]
    omega
  · intro j h e
    rw [← f]
    by_cases tight : k < L-s
    · exact C.band tight h e
    · have mem : (vert t X s).Nonempty := card_pos.mp (by omega)
      obtain ⟨b,hb'⟩ := mem
      have := C.inner b (mem_filter.mp hb').2
      omega

variable {V A B : ℤ} {g : ℤ → ℤ}

private lemma sumFloor {a b d : ℤ} {f : ℤ → ℤ} (h : a ≤ b)
    (g : ∀ j, a ≤ j → j < b → d ≤ f j) :
    (b-a)*d ≤ ∑ j ∈ Ico a b, f j := by
  calc
    _ = ∑ _j ∈ Ico a b, d := by rw [sum_const,nsmul_eq_mul,Int.card_Ico,Int.toNat_of_nonneg (by omega)]
    _ ≤ _ := sum_le_sum fun j hj => g j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2

private lemma Book.sparse (D : Book p L k s V A B g) (big : 4 ≤ g (L-1)+g 0)
    (h : 2*k ≤ L) : ∃ j, 0 ≤ j ∧ j < k ∧ g j = 1 ∧ g (L-1-j) = 1 := by
  have := D.small
  have := D.sk
  have len := D.len
  let f (j : ℤ) := g j + g (L-1-j)
  have rev : ∑ j ∈ Ico 0 k, g (L-1-j) = ∑ j ∈ Ico (L-k) L, g j := by
    apply sum_bij (fun j _ => L-1-j)
    · intro j hj
      rw [mem_Ico] at hj ⊢
      omega
    · intro a _ b _ e
      omega
    · intro b hb
      rw [mem_Ico] at hb
      exact ⟨L-1-b,mem_Ico.mpr (by omega),by omega⟩
    · intros; rfl
  have cap : ∑ j ∈ Ico 0 k, f j ≤ 3*k := by
    unfold f
    rw [sum_add_distrib,rev]
    have := splitInterval g (show 0 ≤ k by omega) (show k ≤ L-k by omega)
    have := splitInterval g (show 0 ≤ L-k by omega) (show L-k ≤ L by omega)
    have := sumFloor (f := g) (d := 1) (show k ≤ L-k by omega)
      (fun j a b => by have := D.pos j (by omega) (by omega); omega)
    have := D.mass
    omega
  by_contra! bad
  have lb : ∑ j ∈ Ico 0 k, (3 : ℤ) < ∑ j ∈ Ico 0 k, f j := by
    apply sum_lt_sum
    · intro j hj
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      have := D.pos j a (by omega)
      have := D.pos (L-1-j) (by omega) (by omega)
      have := bad j a b
      unfold f
      omega
    · exact ⟨0,mem_Ico.mpr (by omega),by unfold f; rw [sub_zero]; omega⟩
  rw [sum_const,nsmul_eq_mul,Int.card_Ico] at lb
  omega

private lemma Book.pair (D : Book p L k s V A B g) (h : L < 2*k) :
    ∃ j, 0 ≤ j ∧ j < k ∧ g j + g (L-1-j) ≤ 3 := by
  have gap := D.gap
  have len := D.len
  by_contra! bad
  have lb := sumFloor (f := fun j => g j + g (L-1-j)) (d := 4) (show 0 ≤ L by omega)
    (fun j a b => by
      by_cases e : j < k
      · have := bad j a e; omega
      · have := bad (L-1-j) (by omega) (by omega)
        rw [sub_sub_cancel] at this
        omega)
  rw [sum_add_distrib,reverseSum,D.mass] at lb
  omega

private lemma Book.finish (D : Book p L k s V A B g) (big : 4 ≤ g (L-1)+g 0) :
    (p : ℤ) < 4*k ∧ (p : ℤ) < 8*s ∧
    (3*k < p → (p : ℤ) < 4*s ∧
      ((g (L-1) = 1 ∧ g 0 = 3) ∨ (g (L-1) = 1 ∧ g 0 = 4) ∨
        (g (L-1) = 2 ∧ g 0 = 3))) := by
  have len := D.len
  have gap := D.gap
  have sk := D.sk
  have sm := D.small
  have ap := D.apos
  have bp := D.bpos
  have odd := oddP D.hp D.large
  have lo := D.pos (L-1) (by omega) (by omega)
  have diff := D.diff
  have cost : (g (L-1)+g 0)*(A+B) ≤ 2*p := by
    linarith only [D.start,D.last,D.room]
  have half : 2*(A+B) ≤ p := by
    nlinarith only [cost,mul_le_mul_of_nonneg_right big (show 0 ≤ A+B by omega)]
  by_cases h : 2*k ≤ L
  · obtain ⟨j,hj,jk,e,f⟩ := D.sparse big h
    have u := D.front j hj jk
    rw [mix,e,f,mul_one,mul_one] at u
    refine ⟨by omega,by omega,fun lt => ⟨by omega,?_⟩⟩
    have bound : g (L-1)+g 0 < 6 := by
      by_contra! ge
      nlinarith only [cost, mul_le_mul_of_nonneg_right ge (show 0 ≤ A+B by omega),
        show (p : ℤ) < 3*(A+B) by omega]
    omega
  · obtain ⟨j,hj,jk,e⟩ := D.pair (by omega)
    have u := D.front j hj jk
    have a := D.pos j hj (by omega)
    have b := D.pos (L-1-j) (by omega) (by omega)
    have aa : 3*A+B ≤ p := by
      nlinarith only [D.last,D.room,mul_le_mul_of_nonneg_left (show 3 ≤ g 0 by omega) ap.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ g (L-1) by omega) bp.le]
    have bb : A+3*B ≤ p := by
      nlinarith only [D.start,mul_le_mul_of_nonneg_left (show 3 ≤ g 0 by omega) bp.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ g (L-1) by omega) ap.le]
    have ub : 4*mix g L A B j ≤ 3*p := by
      unfold mix
      rcases (show g j = 1 ∧ g (L-1-j) ≤ 2 ∨ g j ≤ 2 ∧ g (L-1-j) = 1 by omega) with e | e
      · rw [e.1,mul_one]
        nlinarith only [aa,half,mul_le_mul_of_nonneg_left e.2 ap.le]
      · rw [e.2,mul_one]
        nlinarith only [bb,half,mul_le_mul_of_nonneg_left e.1 bp.le]
    exact ⟨by omega,by omega,by intro; omega⟩

/- The exceptional pair (1,2). Equality in the bound on the number
of starters would force a common divisor at two reflected columns. -/

private lemma Scene.strict (C : Scene p t X Y L k s x)
    (D : Book p L k s (vert t X s).card A B g)
    (n : A+B = (lefts x).card) (f : ∀ j, col t X (lefts x) j = mix g L A B j)
    (one : g (L-1) = 1) (two : g 0 = 2) : (↑(vert t X s).card : ℤ) < B := by
  have eq := D.start
  rw [one,two] at eq
  have sm := D.small
  have sk := D.sk
  have len := D.len
  have gap := D.gap
  have ap := D.apos
  have bp := D.bpos
  have cnts := C.count
  have vp := D.vpos
  have tight : k < L-s := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (vert t X s).card by omega)
    exact C.inner i (mem_filter.mp hi).2
  by_contra! ge
  have er : rest t X s x = ∅ := card_eq_zero.mp (by omega)
  have cover (j) (h : 0 ≤ j) (e : j < L-s) : mix g L A B j = p := by
    have q := C.sum j h (by omega)
    rw [C.empty j e,er,f] at q
    simpa [col] using q
  have q := cover s (by omega) (by omega)
  have r := cover (L-1-s) (by omega) (by omega)
  rw [mix] at q
  rw [mix,sub_sub_cancel] at r
  have ne : A ≠ B := by
    intro e
    have := D.large
    have := product_prime (a := 3) (b := B) D.hp (by omega) (by omega) bp.le (by omega)
    omega
  have same : g (L-1-s) = g s := by
    have z : (A-B)*(g (L-1-s)-g s) = 0 := by linarith only [q,r]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
  rw [same,← add_mul] at q
  have := product_prime D.hp (by omega) (by omega) (D.pos s (by omega) (by omega)).le q
  omega

private lemma Book.thick (D : Book p L k s V A B g)
    (one : g (L-1) = 1) (two : g 0 = 2) (lt : V < B) :
    2*k ≤ L ∧ (∀ j, 0 ≤ j → j < k → g j = 2 ∧ g (L-1-j) = 1) ∧
    (∀ j, k ≤ j → j < L → g j = 1) := by
  have eq := D.start
  rw [one,two] at eq
  have sm := D.small
  have sk := D.sk
  have len := D.len
  have gap := D.gap
  have ap := D.apos
  have bp := D.bpos
  have base (j) (h : 0 ≤ j) (e : j < L) : A ≤ A*g (L-1-j) := by
    simpa using mul_le_mul_of_nonneg_left
      (show 1 ≤ g (L-1-j) by have := D.pos (L-1-j) (by omega) (by omega); omega) ap.le
  have mid (j) (h : k ≤ j) (e : j < L) : g j = 1 := by
    have := D.pos j (by omega) e
    by_contra bad
    have q := D.mid j h e
    unfold mix at q
    nlinarith only [q,base j (by omega) e,lt,
      mul_le_mul_of_nonneg_left (show 2 ≤ g j by omega) bp.le]
  have upper (j) (h : 0 ≤ j) (e : j < k) : g j ≤ 2 := by
    have q := D.cap j h (by omega)
    unfold mix at q
    exact le_of_mul_le_mul_left (by have := base j h (by omega); omega : B*g j ≤ B*2) bp
  have first (j) (h : 0 ≤ j) (e : j < k) : g j = 2 ∧ g (L-1-j) = 1 := by
    have a : g j = 2 := by
      by_contra bad
      have l : ∑ i ∈ Ico 0 k, g i < ∑ _i ∈ Ico 0 k, (2 : ℤ) := by
        apply sum_lt_sum
        · intro i hi
          exact upper i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
        · exact ⟨j,mem_Ico.mpr ⟨h,e⟩,lt_of_le_of_ne (upper j h e) bad⟩
      have r := sumCap (f := g) (c := 1) gap.le (fun i u v => (mid i u v).le)
      have := splitInterval g (show 0 ≤ k by omega) gap.le
      have := D.mass
      rw [sum_const,nsmul_eq_mul,Int.card_Ico] at l
      omega
    have q := D.cap j h (by omega)
    rw [mix,a] at q
    have v := D.pos (L-1-j) (by omega) (by omega)
    have u : g (L-1-j) ≤ 1 := le_of_mul_le_mul_left
      (show A*g (L-1-j) ≤ A*1 by omega) ap
    exact ⟨a,by omega⟩
  refine ⟨?_,first,mid⟩
  by_contra! bad
  have := first (k-1) (by omega) (by omega)
  have := first (L-1-(k-1)) (by omega) (by omega)
  omega

private lemma Scene.right (C : Scene p t X Y L k s x)
    (tight : k < L-s) (full : col t X (lefts x) (k-1) = p)
    (prof : ∀ a, width X (t a) = L → Profile X (t a) (x a) L g) :
    ∀ i ∈ rest t X s x, Profile X (t i) k L g := by
  have := C.sk
  have := C.small
  have := C.len
  have := C.gap
  have u := C.sum (k-1) (by omega) (by omega)
  rw [full,C.empty _ (by omega)] at u
  intro i hi
  have a := C.other i hi
  have le : cnt X (t i) (k-1) ≤ col t X (rest t X s x) (k-1) :=
    single_le_sum (f := fun l => cnt X (t l) (k-1)) (fun _ _ => cnt_nn _ _ _) hi
  have := (C.xs i).test (k-1)
  have eq : x i = k := by omega
  simpa only [eq] using prof i a.2.2.1

private lemma Scene.exclude (C : Scene p t X Y L k s x) (tight : k < L-s)
    (D : Book p L k s (vert t X s).card A B g)
    (prof : ∀ a, width X (t a) = L → Profile X (t a) (x a) L g)
    (n : A+B = (lefts x).card) (f : ∀ j, col t X (lefts x) j = mix g L A B j) :
    4 ≤ g (L-1)+g 0 := by
  have sm := D.small
  have sk := D.sk
  have len := D.len
  have gap := D.gap
  have ap := D.apos
  have vp := D.vpos
  have diff := D.diff
  have := D.pos (L-1) (by omega) (by omega)
  by_contra! bad
  have one : g (L-1) = 1 := by omega
  have two : g 0 = 2 := by omega
  obtain ⟨wide,first,mid⟩ := D.thick one two (C.strict D n f one two)
  have full : col t X (lefts x) (k-1) = p := by
    obtain ⟨a,b⟩ := first (k-1) (by omega) (by omega)
    rw [f,mix,a,b,← D.start,one,two]
  have right := C.right tight full prof
  have cnts := C.count
  by_cases h : 4*k < p
  · let j := 2*k
    have hl : col t X (lefts x) j = A+B := by
      unfold j
      rw [f,mix,mid _ (by omega) (by omega),mid _ (by omega) (by omega),mul_one,mul_one]
    have hr : col t X (rest t X s x) j = (rest t X s x).card := by
      unfold col
      have q (i) (hi : i ∈ rest t X s x) : cnt X (t i) j = 1 := by
        rw [show j = k+k by unfold j; omega]
        rcases right i hi with e | e
        · rw [e,mid _ (by omega) (by omega)]
        · rw [e,mid _ (by omega) (by omega)]
      rw [sum_congr rfl q]
      simp
    have u := C.sum j (by unfold j; omega) (by unfold j; omega)
    rw [hl,hr,C.empty j (by unfold j; omega)] at u
    omega
  · have odd := oddP D.hp D.large
    have strict : 2*k < L := by
      by_contra! ne
      have := D.large
      have := product_prime (a := 3) (b := k) D.hp (by omega) (by omega) (by omega) (by omega)
      omega
    have hl : col t X (lefts x) k = A+B := by
      rw [f,mix,mid _ (by omega) (by omega),mid _ (by omega) (by omega),mul_one,mul_one]
    have more : col t X (lefts x) (L-k) = A*2+B := by
      rw [f,mix,(first _ (by omega) (by omega)).1,mid _ (by omega) (by omega),mul_one]
    have hr : col t X (rest t X s x) k ≤ col t X (rest t X s x) (L-k) := by
      apply sum_le_sum
      intro i hi
      have e : 0 ≤ L-2*k := by omega
      have u : L-2*k < k := by omega
      rcases right i hi with q | q
      · have a := q 0
        have b := q (L-2*k)
        rw [add_zero,two] at a
        rw [show k+(L-2*k) = L-k by omega,(first _ e u).1] at b
        omega
      · have a := q 0
        rw [add_zero,sub_zero,one] at a
        have := (C.central (j := L-k) (by omega) (by omega)).1
        have d := C.other i hi
        have := (C.xs i).hit (L-k) (by omega) (by omega)
        omega
    have u := C.sum k (by omega) (by omega)
    rw [hl,C.empty k tight] at u
    have v := C.sum (L-k) (by omega) (by omega)
    rw [more] at v
    have := col_nn t X (vert t X s) (L-k)
    omega

/- Orient the board using a blocker. A vertical tile contained in its
columns would necessarily cross it. -/

private lemma Board.separate (D : Board p t X Y L (s+1))
    (len : L+k = p) (rect : s+1 < L)
    (i) (hi : Span X (t i) 0 L)
    (block : ∀ z ∈ t i, k ≤ Y z ∧ Y z < L)
    (j) (hj : Span X (t j) (x j) (s+1)) : L-s ≤ x j := by
  by_contra! bad
  have wi := hi.size
  have wj := hj.size
  have ne : i ≠ j := by rintro rfl; omega
  have wy : width Y (t j) = L := by have := D.dim j; omega
  obtain ⟨m,h⟩ := getSpan D.toFrame.rev (D.pieces j).2
  rw [wy] at h
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hi.ends
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := h.ends
  apply crossing D.toFrame (D.disj i j ne) (D.pieces i).2 (D.pieces j).2 ha hb hu hv
  · intro z hz
    have := D.bounds j z hz
    have := hj.bound z hz
    omega
  · intro z hz
    have := D.bounds j u hu
    have := D.bounds j v hv
    have := block z hz
    omega

private lemma Board.normal (D : Board p t X Y L (s+1)) (len : L+k = p)
    (sm : 1 ≤ s) (sk : s ≤ k) (tight : k < L-s)
    (i) (wi : width X (t i) = L) (start : ∃ z ∈ t i, X z = 0)
    (block : ∀ z ∈ t i, k ≤ Y z ∧ Y z < L) :
    ∃ x, Scene p t X Y L k s x ∧ x i = 0 := by
  choose x xs using fun j => getSpan D.toFrame (D.pieces j).2
  obtain ⟨z,hz,e⟩ := start
  obtain ⟨a,ha,ea⟩ := (xs i).ends.1
  have := (xs i).bound z hz
  have := D.bounds i a ha
  have zero : x i = 0 := by omega
  have rect : s+1 < L := by omega
  have u := xs i
  rw [zero,wi] at u
  refine ⟨x,⟨D,len,by omega,sm,sk,rect,xs,fun _ _ => tight,?_⟩,zero⟩
  intro j hj
  exact D.separate (x := x) len rect i u block j (by rw [← hj]; exact xs j)

private lemma Board.both (D : Board p t X Y L (s+1)) (len : L+k = p)
    (sm : 1 ≤ s) (sk : s ≤ k) (gap : k < L) (rect : s+1 < L) :
    ∃ i, width X (t i) = s+1 := by
  by_contra! bad
  choose x xs using fun j => getSpan D.toFrame (D.pieces j).2
  have C : Scene p t X Y L k s x :=
    ⟨D,len,gap,sm,sk,rect,xs,fun i h => (bad i h).elim,fun i h => (bad i h).elim⟩
  obtain ⟨i,z,hz,e,_⟩ := D.full 0 0 le_rfl (by omega) le_rfl (by omega)
  have := (xs i).bound z hz
  have := C.range i
  obtain ⟨_,_,_,book,_⟩ := C.data i (by omega)
  have v := book.vpos
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (vert t X s).card by omega)
  exact bad j (mem_filter.mp hj).2

private lemma Board.result (D : Board p t X Y L (s+1)) (len : L+k = p)
    (sm : 1 ≤ s) (sk : s ≤ k) (tight : k < L-s)
    (i) (wi : width X (t i) = L) (start : ∃ z ∈ t i, X z = 0)
    (block : ∀ z ∈ t i, k ≤ Y z ∧ Y z < L) :
    let n : ℤ := (vert t X s).card
    let a := min (cnt X (t i) 0) (cnt X (t i) (L-1))
    let b := max (cnt X (t i) 0) (cnt X (t i) (L-1))
    (p : ℤ) < 4*k ∧ (p : ℤ) < 8*s ∧ 0 < n ∧ n*(p-s) ≤ k*p ∧ 2*n < p ∧
    a < b ∧ 4 ≤ a+b ∧ (3*k < p → (p : ℤ) < 4*s ∧
      ((a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3))) := by
  obtain ⟨x,C,h⟩ := D.normal len sm sk tight i wi start block
  obtain ⟨g,A,B,d,q,pr,n,f⟩ := C.data i h
  have big := C.exclude tight d pr n f
  obtain ⟨a,b,c⟩ := d.finish big
  have diff := d.diff
  have ends :
      min (cnt X (t i) 0) (cnt X (t i) (L-1)) = g (L-1) ∧
      max (cnt X (t i) 0) (cnt X (t i) (L-1)) = g 0 := by
    rcases q with q | q <;> have h₁ := q 0 <;> have h₂ := q (L-1) <;>
      simp only [zero_add,sub_zero,sub_self] at h₁ h₂ <;> omega
  dsimp only
  rw [ends.1,ends.2]
  exact ⟨a,b,d.vpos,(C.vbound tight).1,(C.vbound tight).2,diff,big,c⟩

/- The center tile supplies a long direction. Its boundary contact gives
the lower bound for L, and its short projection controls the other case. -/

private def Dims (t : Fin p → Finset Cell) (k s : ℤ) :=
  ∀ i v, (width (coord v) (t i) = p-k ∧ width (coord (!v)) (t i) = s+1) ∨
    (width (coord v) (t i) = s+1 ∧ width (coord (!v)) (t i) = p-k)

private def Block (t : Fin p → Finset Cell) (k : ℤ) :=
  ∃ i v, width (coord v) (t i) = p-k ∧
    ∀ z ∈ t i, k ≤ coord (!v) z ∧ coord (!v) z < p-k

private lemma Tiling.dims (T : Tiling p t) (i) (v : Bool)
    (h : width (coord v) (t i) = p-k) (e : width (coord (!v)) (t i) = s+1) :
    Dims t k s := by
  intro j b
  have c := (T.pieces i).2
  have d := (T.pieces j).2
  have u : (width (coord b) (t i) = p-k ∧ width (coord (!b)) (t i) = s+1) ∨
      (width (coord b) (t i) = s+1 ∧ width (coord (!b)) (t i) = p-k) := by
    cases b <;> cases v
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨e,h⟩
    · exact Or.inr ⟨e,h⟩
    · exact Or.inl ⟨h,e⟩
  rcases axes (T.congr i j) b with a | a
  · rw [← a.1.size (usual b) (usual b) c d,← a.2.size (usual b).rev (usual b).rev c d]
    exact u
  · rw [← a.1.size (usual b) (usual b).rev c d,← a.2.size (usual b).rev (usual b) c d]
    omega

private lemma Tiling.box (T : Tiling p t) :
    ∃ k s : ℤ, 1 ≤ s ∧ s ≤ k ∧ k ≤ (p : ℤ)/2 ∧ Dims t k s ∧
      (k+s ≤ (p : ℤ)/2 → Block t k) := by
  let n := (p : ℤ)/2
  have large := T.large
  have odd := oddP T.prime large
  have nn : 0 ≤ n ∧ n < p ∧ 2*n+1 = p := by unfold n; omega
  obtain ⟨i,hc⟩ := (T.cover (n,n)).mpr ⟨nn.1,nn.2.1,nn.1,nn.2.1⟩
  obtain ⟨v,ord⟩ : ∃ v, width (coord (!v)) (t i) ≤ width (coord v) (t i) := by
    rcases le_total (width (coord true) (t i)) (width (coord false) (t i)) with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let X := coord v
  let Y := coord (!v)
  let k := (p : ℤ)-width X (t i)
  let s := width Y (t i)-1
  have h : width X (t i) = p-k := by unfold k; omega
  have e : width Y (t i) = s+1 := by unfold s; omega
  have dims := T.dims i v h e
  have D := makeBoard T v (fun j => dims j v)
  have f : Frame X Y := usual v
  have conn := (T.pieces i).2
  obtain ⟨a,sa⟩ := getSpan f conn
  obtain ⟨b,sb⟩ := getSpan f.rev conn
  rw [h] at sa
  rw [e] at sb
  change width Y (t i) ≤ width X (t i) at ord
  have sk : s ≤ k := by
    have cost := box_cost f conn
    rw [(T.pieces i).1] at cost
    omega
  have kp : 0 < k := by
    obtain ⟨⟨u,hu,eu⟩,⟨w,hw,ew⟩⟩ := sa.ends
    have bu := (D.bounds i u hu).1
    have bw := (D.bounds i w hw).2.1
    change 0 ≤ X u at bu
    change X w < p at bw
    have off : X u = 0 → X w ≠ (p : ℤ)-1 := T.short i v u hu w hw
    omega
  have sm : 1 ≤ s := by
    by_contra! bad
    have inj : Set.InjOn X (t i) := by
      intro u hu w hw eq
      have := sb.bound u hu
      have := sb.bound w hw
      exact f.inj u w eq (by omega)
    unfold width at h
    rw [card_image_iff.mpr inj,(T.pieces i).1] at h
    omega
  have ca := sa.bound _ hc
  have cb := sb.bound _ hc
  rw [show X (n,n) = n by cases v <;> rfl] at ca
  rw [show Y (n,n) = n by cases v <;> rfl] at cb
  have gap : k ≤ n := by
    obtain ⟨z,hz,edge⟩ := D.touch i
    change X z = 0 ∨ X z = (p : ℤ)-1 ∨ Y z = 0 ∨ Y z = (p : ℤ)-1 at edge
    have := sa.bound z hz
    have := sb.bound z hz
    omega
  refine ⟨k,s,sm,sk,gap,dims,fun small => ⟨i,v,h,?_⟩⟩
  intro z hz
  have := sb.bound z hz
  change k ≤ Y z ∧ Y z < p-k
  change k+s ≤ n at small
  omega

private lemma Board.orient (D : Board p t X Y L (s+1)) (len : L+k = p)
    (sm : 1 ≤ s) (sk : s ≤ k) (i) (wi : width X (t i) = L)
    (block : ∀ z ∈ t i, k ≤ Y z ∧ Y z < L) :
    k < L-s ∧ ∃ r : Bool, let Z := if r then flip p X else X
      Board p t Z Y L (s+1) ∧ width Z (t i) = L ∧
      (∃ z ∈ t i, Z z = 0) ∧ vert t Z s = vert t X s := by
  obtain ⟨l,u⟩ := getSpan D.toFrame.rev (D.pieces i).2
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := u.ends
  have := block a ha
  have := block b hb
  have := D.dim i
  have tight : k < L-s := by omega
  obtain ⟨z,hz,e⟩ := D.touch i
  have := block z hz
  refine ⟨tight,?_⟩
  rcases (show X z = 0 ∨ X z = (p : ℤ)-1 by omega) with h | h
  · exact ⟨false,D,wi,⟨z,hz,h⟩,rfl⟩
  · refine ⟨true,D.reflect,(reflectSize p X (t i)).trans wi,
      ⟨z,hz,show flip p X z = 0 by unfold flip; omega⟩,?_⟩
    simp [vert,reflectSize]

/-- No tile has its short projection inside the common central interval. -/
def H1 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ k s : ℤ, 1 ≤ s → s ≤ k → k ≤ (p : ℤ)/2 → (p : ℤ) < 4*k →
    let c (v : Bool) (z : Cell) := if v then z.2 else z.1
    let w (i : Fin p) (v : Bool) : ℤ := ((t i).image (c v)).card
    (∀ i v, (w i v = p-k ∧ w i (!v) = s+1) ∨ (w i v = s+1 ∧ w i (!v) = p-k)) →
    (s+1 < p-k → ∀ v, ∃ i, w i v = p-k) →
    (¬ ∃ i v, w i v = p-k ∧ ∀ z ∈ t i, k ≤ c (!v) z ∧ c (!v) z < p-k) →
    (p : ℤ)/2 < k+s → ∀ i, Straight (t i)

/-- A blocker, oriented to start at zero, with restricted end counts. -/
def H2 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ k s : ℤ, 1 ≤ s → s ≤ k → k ≤ (p : ℤ)/2 → (p : ℤ) < 4*k →
    let c (v : Bool) (z : Cell) := if v then z.2 else z.1
    let w (i : Fin p) (v : Bool) : ℤ := ((t i).image (c v)).card
    (∀ i v, (w i v = p-k ∧ w i (!v) = s+1) ∨ (w i v = s+1 ∧ w i (!v) = p-k)) →
    2*k+s < p → (p : ℤ) < 8*s →
    ∀ i v, w i v = p-k → (∀ z ∈ t i, k ≤ c (!v) z ∧ c (!v) z < p-k) →
    let V : ℤ := (univ.filter fun j => w j v = s+1).card
    0 < V → V*(p-s) ≤ k*p → 2*V < p →
    ∀ r : Bool, let x := if r then (fun z => (p : ℤ)-1-c v z) else c v
    (∃ z ∈ t i, x z = 0) →
    let f (j : ℤ) : ℤ := ((t i).filter fun z => x z = j).card
    let a := min (f 0) (f (p-k-1))
    let b := max (f 0) (f (p-k-1))
    a < b → 4 ≤ a+b →
    (3*k < p → (p : ℤ) < 4*s ∧
      ((a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3))) →
    ∀ i, Straight (t i)

theorem main : H1 → H2 → OMA.R_mo_487157_R1.H1 := by
  intro h₁ h₂ p t large ht hs he
  have T : Tiling p t :=
    ⟨large,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2,hs,he⟩
  obtain ⟨k,s,sm,sk,kn,dims,center⟩ := T.box
  have odd := oddP T.prime large
  have len : (p : ℤ)-k+k = p := by omega
  by_cases block : Block t k
  · obtain ⟨i,v,wi,hb⟩ := block
    have D := makeBoard T v (fun j => dims j v)
    obtain ⟨tight,r,E,u,start,eq⟩ := D.orient len sm sk i wi hb
    have res := E.result len sm sk tight i u start hb
    dsimp only at res
    rw [eq] at res
    obtain ⟨hk,h8,vp,vb,half,diff,big,extra⟩ := res
    exact h₂ p t large ht hs he k s sm sk kn hk dims (by omega) h8 i v wi hb
      vp vb half r start diff big extra
  · have sum : (p : ℤ)/2 < k+s := lt_of_not_ge (fun h => block (center h))
    refine h₁ p t large ht hs he k s sm sk kn (by omega) dims ?_ block sum
    intro rect v
    have D := makeBoard T (!v) (fun j => dims j (!v))
    obtain ⟨i,h⟩ := D.both len sm sk (by omega) rect
    have := dims i v
    refine ⟨i,?_⟩
    change width (coord v) (t i) = p-k
    omega

end OMA.R_mo_487157_R1_H1_R2
