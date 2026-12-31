import OMAStatements.S_arxiv_1809_03717_c2
import Mathlib

namespace OMA.P_arxiv_1809_03717_c2

open OMA.S_arxiv_1809_03717_c2 Set Function
open Classical

/-- The active cell in a finite interval travels right and wraps at the end. -/
def Adj (a b : Fin 3) : Prop :=
  a ≤ b ∧ b.val ≤ a.val + 1 ∧ (a = 1 → b = 2)

structure Clock (f : ℤ → ℤ → Fin 3) (l r : ℤ) : Prop where
  bounds : l ≤ r
  ends : ∀ y, f l y ≤ 1 ∧ 1 ≤ f r y
  adj : ∀ x y, l ≤ x → x < r → Adj (f x y) (f (x+1) y)
  move : ∀ x y, l ≤ x → x < r → (f x y = 1 ↔ f (x+1) (y+1) = 1)

variable {f : ℤ → ℤ → Fin 3} {l r : ℤ}

theorem Clock.active (h : Clock f l r) (y : ℤ) :
    ∃ x, l ≤ x ∧ x ≤ r ∧ f x y = 1 := by
  have step : ∀ n : ℕ, l + n ≤ r → 1 ≤ f (l+n) y →
      ∃ x, l ≤ x ∧ x ≤ l+n ∧ f x y = 1 := by
    intro n
    induction n with
    | zero =>
      intro _ he
      simp only [Nat.cast_zero, add_zero] at he ⊢
      exact ⟨l, le_rfl, le_rfl, le_antisymm (h.ends y).1 he⟩
    | succ n ih =>
      intro hn he
      rw [Nat.cast_succ, ← add_assoc] at hn he ⊢
      by_cases ht : f (l+n+1) y = 1
      · exact ⟨_, by omega, le_rfl, ht⟩
      have ha := h.adj (l+n) y (by omega) (by omega)
      obtain ⟨x,hx,hx',hxe⟩ := ih (by omega) (by unfold Adj at ha; omega)
      exact ⟨x,hx,by omega,hxe⟩
  have he : l + (r-l).toNat = r := by have := h.bounds; omega
  have hd := step (r-l).toNat (by omega) (by rw [he]; exact (h.ends y).2)
  rw [he] at hd
  exact hd

theorem Clock.unique (h : Clock f l r) (y : ℤ) {a b : ℤ} (ha : l ≤ a)
    (hb : b ≤ r) (hab : a ≤ b) (ha' : f a y = 1) (hb' : f b y = 1) : a = b := by
  by_contra hne
  have ht : ∀ n : ℕ, a+1+n ≤ r → f (a+1+n) y = 2 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using (h.adj a y ha (by omega)).2.2 ha'
    | succ n ih =>
      intro hn
      rw [Nat.cast_succ, ← add_assoc] at hn ⊢
      have hp := (h.adj (a+1+n) y (by omega) (by omega)).1
      rw [ih (by omega)] at hp
      omega
  have e : a+1+(b-a-1).toNat = b := by omega
  have he := ht (b-a-1).toNat (by omega)
  rw [e,hb'] at he
  contradiction

theorem Clock.travel (h : Clock f l r) (x y : ℤ) (hx : l ≤ x) (n : ℕ)
    (hr : x+n ≤ r) : f x y = 1 ↔ f (x+n) (y+n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact (ih (by omega)).trans (h.move _ _ (by omega) (by omega))

theorem Clock.wrap (h : Clock f l r) (y : ℤ) : f r y = 1 ↔ f l (y+1) = 1 := by
  obtain ⟨a,ha,ha',hu⟩ := h.active y
  obtain ⟨b,hb,hb',hv⟩ := h.active (y+1)
  constructor
  · intro he
    by_contra hn
    have hl : l ≤ b-1 := by
      by_contra nt
      rw [show l = b by omega] at hn
      exact hn hv
    have ht := (h.move (b-1) y hl (by omega)).mpr (by simpa using hv)
    have := h.unique y hl le_rfl (by omega) ht he
    omega
  · intro he
    by_contra hn
    have hl : a < r := by
      by_contra nt
      rw [show r = a by omega] at hn
      exact hn hu
    have ht := (h.move a y ha hl).mp hu
    have := h.unique (y+1) le_rfl (by omega) (by omega) he ht
    omega

theorem Clock.first (h : Clock f l r) (y : ℤ) (hy : f l y = 1) :
    f l (y+(r-l+1)) = 1 ∧ ∀ z, y < z → z < y+(r-l+1) → f l z ≠ 1 := by
  have hb := h.bounds
  have he := (h.travel l y le_rfl (r-l).toNat (by omega)).mp hy
  rw [show l+(r-l).toNat = r by omega] at he
  refine ⟨?_, fun z hz hz' ht => ?_⟩
  · rw [show y+(r-l+1) = y+(r-l).toNat+1 by omega]
    exact (h.wrap _).mp he
  have hw := (h.travel l y le_rfl (z-y).toNat (by omega)).mp hy
  rw [show y+(z-y).toNat = z by omega] at hw
  have := h.unique z le_rfl (by omega) (by omega) ht hw
  omega

theorem Clock.compare {g : ℤ → ℤ → Fin 3} {a b : ℤ}
    (h : Clock f l r) (k : Clock g a b)
    (sync : ∀ y, f r y = 1 ↔ g a y = 1) : r-l+1 = b-a+1 := by
  obtain ⟨x,hx,hx',he⟩ := h.active 0
  have hm := (h.travel x 0 hx (r-x).toNat (by omega)).mp he
  rw [show x+(r-x).toNat = r by omega] at hm
  let y : ℤ := 0 + (r-x).toNat
  have hl := h.first (y+1) ((h.wrap y).mp hm)
  have hg := k.first y ((sync y).mp hm)
  have hn : ∀ z, f l (z+1) = 1 ↔ g a z = 1 :=
    fun z => (h.wrap z).symm.trans (sync z)
  rcases lt_trichotomy (r-l+1) (b-a+1) with lt|eq|gt
  · have v := hl.1
    rw [show y+1+(r-l+1) = y+(r-l+1)+1 by omega] at v
    exact (hg.2 _ (by have := h.bounds; omega) (by omega) ((hn _).mp v)).elim
  · exact eq
  · exact (hl.2 (y+(b-a+1)+1) (by have := k.bounds; omega) (by omega)
      ((hn _).mpr hg.1)).elim

abbrev Tile := Bool × Bool × Bool × Fin 3 × Fin 3

def mark (a : Tile) := a.1
def prev (a : Tile) := a.2.1
def more (a : Tile) := (a.2.2).1
def left (a : Tile) := (a.2.2).2.1
def right (a : Tile) := (a.2.2).2.2

def Rules (a b c d e : Tile) : Prop :=
  (mark a = mark c) ∧
  (mark a = true → mark b = false ∧ left a ≤ 1 ∧ right a = 0) ∧
  (mark b = true → 1 ≤ left a ∧ 1 ≤ right a) ∧
  (mark b = false → Adj (left a) (left b) ∧ Adj (right a) (right b) ∧
    (left a = 1 ↔ left d = 1) ∧ (mark a = false → (right a = 1 ↔ right d = 1))) ∧
  (prev b = true ↔ prev a = true ∨ mark a = true) ∧
  (more a = true ↔ more b = true ∨ mark b = true) ∧
  (mark b = true → prev b = true → more b = true → (left a = 1 ↔ right e = 1))

def Valid (x : Config Tile) : Prop :=
  ∀ i y : ℤ, Rules (x (i,y)) (x (i+1,y)) (x (i,y+1)) (x (i+1,y+1)) (x (i+2,y))

def columns (x : Config Tile) : Set ℤ := {i | mark (x (i,0)) = true}

variable {x : Config Tile}

theorem Valid.vert (h : Valid x) (i y : ℤ) : mark (x (i,y)) = true ↔ i ∈ columns x := by
  suffices mark (x (i,y)) = mark (x (i,0)) by rw [this]; rfl
  have pos : ∀ n : ℕ, mark (x (i,n)) = mark (x (i,0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_succ]; exact (h i n).1.symm.trans ih
  have neg : ∀ n : ℕ, mark (x (i,-↑n)) = mark (x (i,0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := (h i (-↑n-1)).1
      rw [sub_add_cancel] at ht
      rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg]
      exact ht.trans ih
  cases y with
  | ofNat n => exact pos n
  | negSucc n => exact neg (n+1)

theorem Valid.prevMark (h : Valid x) (y i : ℤ) (hi : i ∈ columns x) (n : ℕ) :
    prev (x (i+1+n,y)) = true := by
  induction n with
  | zero => simpa using (((h i y).2.2).2.2).1.mpr (Or.inr ((h.vert i y).mpr hi))
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact (((h _ y).2.2).2.2).1.mpr (Or.inl ih)

theorem Valid.nextMark (h : Valid x) (y i : ℤ) (hi : i ∈ columns x) (n : ℕ) :
    more (x (i-1-n,y)) = true := by
  induction n with
  | zero =>
    have ht := ((((h (i-1) y).2.2).2.2).2).1
    rw [sub_add_cancel] at ht
    simpa using ht.mpr (Or.inr ((h.vert i y).mpr hi))
  | succ n ih =>
    have ht := ((((h (i-1-↑n-1) y).2.2).2.2).2).1
    rw [sub_add_cancel] at ht
    rw [Nat.cast_succ, ← sub_sub]
    exact ht.mpr (Or.inl ih)

theorem Valid.growing (h : Valid x) : Growing (columns x) := by
  have dist : ∀ i j, Gap (columns x) i j → i+2 ≤ j := by
    rintro i j ⟨hi,hj,lt,_⟩
    have hw := (h i 0).2.1 ((h.vert i 0).mpr hi)
    by_contra hn
    rw [show j = i+1 by omega] at hj
    have := (h.vert _ 0).mpr hj
    rw [hw.1] at this
    contradiction
  refine ⟨dist, ?_⟩
  intro i j k hij hjk
  have d := dist i j hij
  have e := dist j k hjk
  have L : Clock (fun a y => left (x (a,y))) i (j-1) := by
    refine ⟨by omega, fun y => ⟨((h i y).2.1 ((h.vert i y).mpr hij.1)).2.1, ?_⟩,
      fun a y ha hb => ?_, fun a y ha hb => ?_⟩
    · have t := ((h (j-1) y).2.2).1
      rw [sub_add_cancel] at t
      exact (t ((h.vert j y).mpr hij.2.1)).1
    · exact (((h a y).2.2).2.1 (Bool.eq_false_iff.mpr (fun v =>
        (hij.2.2).2 _ ((h.vert _ _).mp v) (by omega) (by omega)))).1
    · exact ((((h a y).2.2).2.1 (Bool.eq_false_iff.mpr (fun v =>
        (hij.2.2).2 _ ((h.vert _ _).mp v) (by omega) (by omega)))).2.2).1
  have R : Clock (fun a y => right (x (a,y))) (j+1) (k-1) := by
    refine ⟨by omega, fun y => ⟨?_, ?_⟩, fun a y ha hb => ?_, fun a y ha hb => ?_⟩
    · have t := (h j y).2.1 ((h.vert j y).mpr hjk.1)
      have u := (((h j y).2.2).2.1 t.1).2.1
      rw [t.2.2] at u
      unfold Adj at u
      omega
    · have t := ((h (k-1) y).2.2).1
      rw [sub_add_cancel] at t
      exact (t ((h.vert k y).mpr hjk.2.1)).2
    · exact (((h a y).2.2).2.1 (Bool.eq_false_iff.mpr (fun v =>
        (hjk.2.2).2 _ ((h.vert _ _).mp v) (by omega) (by omega)))).2.1
    · exact ((((h a y).2.2).2.1 (Bool.eq_false_iff.mpr (fun v =>
        (hjk.2.2).2 _ ((h.vert _ _).mp v) (by omega) (by omega)))).2.2).2
        (Bool.eq_false_iff.mpr (fun v => (hjk.2.2).2 _ ((h.vert _ _).mp v) (by omega) (by omega)))
  have hsync : ∀ y, left (x (j-1,y)) = 1 ↔ right (x (j+1,y)) = 1 := by
    intro y
    have t := ((((h (j-1) y).2.2).2.2).2).2
    rw [sub_add_cancel, show j-1+2 = j+1 by omega] at t
    have a := h.prevMark y i hij.1 (j-i-1).toNat
    have b := h.nextMark y k hjk.2.1 (k-j-1).toNat
    rw [show i+1+(j-i-1).toNat = j by omega] at a
    rw [show k-1-(k-j-1).toNat = j by omega] at b
    exact t ((h.vert j y).mpr hjk.1) a b
  have := L.compare R hsync
  omega

variable {m : Set ℤ}

theorem gapAfter {i : ℤ} (hi : i ∈ m) (h : ∃ x ∈ m, i < x) : ∃ j, Gap m i j := by
  obtain ⟨j,⟨hj,hj'⟩,hmin⟩ := Int.exists_least_of_bdd (P := fun x => x ∈ m ∧ i < x)
    ⟨i, fun _ hx => hx.2.le⟩ h
  exact ⟨j,hi,hj,hj',fun k hk hki hkj => hkj.not_ge (hmin k ⟨hk,hki⟩)⟩

theorem gapBefore {j : ℤ} (hj : j ∈ m) (h : ∃ x ∈ m, x < j) : ∃ i, Gap m i j := by
  obtain ⟨i,⟨hi,hi'⟩,hmax⟩ := Int.exists_greatest_of_bdd (P := fun x => x ∈ m ∧ x < j)
    ⟨j, fun _ hx => hx.2.le⟩ h
  exact ⟨i,hi,hj,hi',fun k hk hik hkj => hik.not_ge (hmax k ⟨hk,hkj⟩)⟩

theorem firstGap (h : Growing m) (he : ∃ i j, Gap m i j) :
    ∃ i j, Gap m i j ∧ ∀ z ∈ m, i ≤ z := by
  obtain ⟨d,⟨i,j,hij,hd⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun d => ∃ i j, Gap m i j ∧ d = j-i)
    ⟨0, by rintro _ ⟨i,j,hij,rfl⟩; exact sub_nonneg.mpr (hij.2.2).1.le⟩
    (by obtain ⟨i,j,hij⟩ := he; exact ⟨_,i,j,hij,rfl⟩)
  refine ⟨i,j,hij,fun z hz => ?_⟩
  by_contra hn
  obtain ⟨k,hki⟩ := gapBefore hij.1 ⟨z,hz,by omega⟩
  have := h.2 k i j hki hij
  have := hmin (i-k) ⟨k,i,hki,rfl⟩
  omega

theorem determined {m n : Set ℤ} (hm : Growing m) (hn : Growing n)
    (tail : ∀ z, (∃ a ∈ m, z ≤ a) → ∃ b ∈ n, z ≤ b)
    (d : ℕ) (i j z : ℤ) (hmij : Gap m i j) (hnij : Gap n i j)
    (hz : z ∈ m) (hij : j ≤ z) (hd : z-j ≤ d) : z ∈ n := by
  induction d generalizing i j with
  | zero => rw [show z = j by omega]; exact hnij.2.1
  | succ d ih =>
    rcases eq_or_lt_of_le hij with e|lt
    · exact e ▸ hnij.2.1
    obtain ⟨k,hjk⟩ := gapAfter hmij.2.1 ⟨z,hz,lt⟩
    obtain ⟨a,ha,ha'⟩ := tail z ⟨z,hz,le_rfl⟩
    obtain ⟨b,hjb⟩ := gapAfter hnij.2.1 ⟨a,ha,by omega⟩
    have e := hm.2 i j k hmij hjk
    have e' := hn.2 i j b hnij hjb
    rw [show b = k by omega] at hjb
    have hk := (hjk.2.2).1
    have hle : k ≤ z := by
      by_contra ht
      exact (hjk.2.2).2 z hz lt (by omega)
    exact ih j k hjk hjb hle (by omega)

def headPair (m : Set ℤ) (i j : ℤ) : Prop :=
  (Gap m i j ∧ ∀ z ∈ m, i ≤ z) ∨ (i = j ∧ m ⊆ {i})

theorem headExists (hm : Growing m) : ∃ i j, headPair m i j := by
  by_cases he : ∃ i j, Gap m i j
  · obtain ⟨i,j,h⟩ := firstGap hm he
    exact ⟨i,j,Or.inl h⟩
  by_cases hn : m.Nonempty
  · obtain ⟨i,hi⟩ := hn
    refine ⟨i,i,Or.inr ⟨rfl,fun z hz => ?_⟩⟩
    change z = i
    rcases lt_trichotomy z i with lt|eq|gt
    · obtain ⟨k,hk⟩ := gapAfter hz ⟨i,hi,lt⟩
      exact (he ⟨z,k,hk⟩).elim
    · exact eq
    · obtain ⟨k,hk⟩ := gapAfter hi ⟨z,hz,gt⟩
      exact (he ⟨i,k,hk⟩).elim
  exact ⟨0,0,Or.inr ⟨rfl,fun z hz => (hn ⟨z,hz⟩).elim⟩⟩

theorem tailExists (m : Set ℤ) (hne : m.Nonempty) : ∃ t : Option ℤ, ∀ z : ℤ,
    (∃ a ∈ m, z ≤ a) ↔ (t = none ∨ ∃ a, t = some a ∧ z ≤ a) := by
  by_cases hb : ∃ u : ℤ, ∀ a ∈ m, a ≤ u
  · obtain ⟨a,ha,hu⟩ := Int.exists_greatest_of_bdd (P := fun z => z ∈ m) hb hne
    refine ⟨some a,fun z => ?_⟩
    simp only [reduceCtorEq, false_or, Option.some.injEq]
    exact ⟨by rintro ⟨b,hb,hz⟩; exact ⟨a,rfl,hz.trans (hu b hb)⟩,by rintro ⟨_,rfl,hz⟩; exact ⟨a,ha,hz⟩⟩
  refine ⟨none,fun z => ?_⟩
  simp only [true_or, iff_true]
  by_contra hn
  exact hb ⟨z,fun a ha => le_of_not_ge (fun h => hn ⟨a,ha,h⟩)⟩

def RowCode (m : Set ℤ) (c : ℤ × ℤ × Option ℤ × Bool) : Prop :=
  headPair m c.1 c.2.1 ∧ (m.Nonempty ↔ (c.2.2).2 = true) ∧
  (m.Nonempty → ∀ z : ℤ, (∃ a ∈ m, z ≤ a) ↔
    ((c.2.2).1 = none ∨ ∃ a, (c.2.2).1 = some a ∧ z ≤ a))

theorem rowCode (hm : Growing m) : ∃ c, RowCode m c := by
  obtain ⟨i,j,hij⟩ := headExists hm
  by_cases he : m.Nonempty
  · obtain ⟨t,ht⟩ := tailExists m he
    exact ⟨(i,j,t,true),hij,iff_of_true he rfl,fun _ => ht⟩
  exact ⟨(i,j,none,false),hij,iff_of_false he (by simp),fun h => (he h).elim⟩

theorem codeSubset {n : Set ℤ} {c : ℤ × ℤ × Option ℤ × Bool}
    (hm : Growing m) (hn : Growing n) (a : RowCode m c) (b : RowCode n c) :
    m ⊆ n := by
  intro z hz
  have hmne : m.Nonempty := ⟨z,hz⟩
  have hnne := b.2.1.mpr (a.2.1.mp hmne)
  rcases a.1 with ⟨g,hl⟩|⟨e,s⟩ <;> rcases b.1 with ⟨g',_⟩|⟨e',s'⟩
  · rcases eq_or_lt_of_le (hl z hz) with eq|lt
    · exact eq ▸ g'.1
    have hle : c.2.1 ≤ z := by
      by_contra nf
      exact (g.2.2).2 z hz lt (by omega)
    exact determined hm hn (fun t => (a.2.2 hmne t).trans (b.2.2 hnne t).symm |>.mp)
      (z-c.2.1).toNat _ _ z g g' hz hle (by omega)
  · have := (g.2.2).1
    omega
  · have := (g'.2.2).1
    omega
  · obtain ⟨u,hu⟩ := hnne
    have h1 : z = c.1 := s hz
    have h2 : u = c.1 := s' hu
    exact (h1.trans h2.symm).symm ▸ hu

theorem countStripes : stripes.Countable := by
  have h : ∀ x : stripes, ∃ c, ∃ m, Growing m ∧ (∀ p, x.val p = true ↔ p.1 ∈ m) ∧
      RowCode m c := by
    intro x
    obtain ⟨m,hm,hx⟩ := x.property
    obtain ⟨c,hc⟩ := rowCode hm
    exact ⟨c,m,hm,hx,hc⟩
  choose code hc using h
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := code)
  intro x y he
  obtain ⟨m,hm,hx,ha⟩ := hc x
  obtain ⟨n,hn,hy,hb⟩ := hc y
  rw [← he] at hb
  have eq : m = n := Subset.antisymm (codeSubset hm hn ha hb) (codeSubset hn hm hb ha)
  apply Subtype.ext
  funext p
  exact Bool.eq_iff_iff.mpr ((hx p).trans (eq ▸ (hy p).symm))

def Window (m : Set ℤ) (x : ℤ) (p : ℤ × ℤ) : Prop :=
  Gap m p.1 p.2 ∧ p.1 ≤ x ∧ x < p.2

def Has (m : Set ℤ) (x : ℤ) := ∃ i ∈ m, i ≤ x
def Future (m : Set ℤ) (x : ℤ) := ∃ j ∈ m, x < j

theorem windowExists {x : ℤ} (h : Has m x) (k : Future m x) : ∃ p, Window m x p := by
  obtain ⟨i,⟨hi,hi'⟩,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => i ∈ m ∧ i ≤ x)
    ⟨x,fun i h => h.2⟩ h
  obtain ⟨j,⟨hj,hj'⟩,hmin⟩ := Int.exists_least_of_bdd (P := fun j => j ∈ m ∧ x < j)
    ⟨x,fun j h => h.2.le⟩ k
  refine ⟨(i,j),⟨hi,hj,by omega,fun a ha ha' ha'' => ?_⟩,hi',hj'⟩
  rcases le_or_gt a x with h|h
  · exact ha'.not_ge (hmax _ ⟨ha,h⟩)
  · exact ha''.not_ge (hmin _ ⟨ha,h⟩)

theorem windowUnique {x : ℤ} {p q : ℤ × ℤ} (a : Window m x p) (b : Window m x q) :
    p = q := by
  obtain ⟨⟨h1,h2,_,h3⟩,h4,h5⟩ := a
  obtain ⟨⟨g1,g2,_,g3⟩,g4,g5⟩ := b
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with lt|eq|gt
    · exact (h3 _ g1 lt (by omega)).elim
    · exact eq
    · exact (g3 _ h1 gt (by omega)).elim
  · rcases lt_trichotomy p.2 q.2 with lt|eq|gt
    · exact (g3 _ h2 (by omega) lt).elim
    · exact eq
    · exact (h3 _ g2 (by omega) gt).elim

def tick (n a t : ℤ) : Fin 3 :=
  if a < t % n then 0 else if a = t % n then 1 else 2

theorem tickEq (n a t : ℤ) : tick n a t = 1 ↔ a = t % n := by
  unfold tick
  split_ifs <;> simp_all <;> omega

theorem tickAdj (n a t : ℤ) : Adj (tick n a t) (tick n (a+1) t) := by
  unfold tick Adj
  split_ifs <;> omega

theorem tickMove (n a t : ℤ) (h : 0 ≤ a) (ha : a+1 < n) :
    tick n a t = 1 ↔ tick n (a+1) (t+1) = 1 := by
  rw [tickEq,tickEq,Int.add_emod]
  have hm := Int.emod_nonneg t (show n ≠ 0 by omega)
  have hm' := Int.emod_lt_of_pos t (show 0 < n by omega)
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (1:ℤ)) (by omega : 1 < n)]
  by_cases he : t % n + 1 < n
  · rw [Int.emod_eq_of_lt (by omega) he]
    omega
  rw [show t % n + 1 = n by omega,Int.emod_self]
  omega

noncomputable def timers (m : Set ℤ) (x y : ℤ) : Fin 3 × Fin 3 :=
  if h : ∃ p, Window m x p then
    let p := h.choose
    (tick (p.2-p.1) (x-p.1) y, tick (p.2-p.1-1) (x-p.1-1) (y+1))
  else if Has m x then (0,0) else (2,2)

theorem timersAt {x i j : ℤ} (h : Window m x (i,j)) (y : ℤ) :
    timers m x y = (tick (j-i) (x-i) y,tick (j-i-1) (x-i-1) (y+1)) := by
  have hw : ∃ p, Window m x p := ⟨_,h⟩
  rw [timers,dif_pos hw,windowUnique hw.choose_spec h]

noncomputable def tiling (m : Set ℤ) : Config Tile := fun p =>
  (decide (p.1 ∈ m), decide (∃ i ∈ m, i < p.1), decide (Future m p.1), timers m p.1 p.2)

theorem noWindow {x : ℤ} (h : ¬ (Has m x ∧ Future m x)) :
    ¬ ∃ p, Window m x p := by
  rintro ⟨p,hp,h1,h2⟩
  exact h ⟨⟨p.1,hp.1,h1⟩,⟨p.2,hp.2.1,h2⟩⟩

theorem startTimers (hm : Growing m) {x : ℤ} (hx : x ∈ m) (y : ℤ) :
    (timers m x y).1 ≤ 1 ∧ (timers m x y).2 = 0 := by
  have h : Has m x := ⟨_,hx,le_rfl⟩
  by_cases f : Future m x
  · obtain ⟨j,hj⟩ := gapAfter hx f
    rw [timersAt (show Window m x (x,j) from ⟨hj,le_rfl,(hj.2.2).1⟩)]
    have d := hm.1 _ _ hj
    have e := Int.emod_nonneg y (show j-x ≠ 0 by omega)
    have e' := Int.emod_nonneg (y+1) (show j-x-1 ≠ 0 by omega)
    simp only [tick]
    split_ifs <;> omega
  rw [timers,dif_neg (noWindow (fun e => f e.2)),if_pos h]
  exact ⟨by decide,rfl⟩

theorem endTimers (hm : Growing m) {x : ℤ} (hx : x+1 ∈ m) (y : ℤ) :
    1 ≤ (timers m x y).1 ∧ 1 ≤ (timers m x y).2 := by
  by_cases h : Has m x
  · obtain ⟨i,hi,hi'⟩ := h
    obtain ⟨j,hj⟩ := gapBefore hx ⟨i,hi,by omega⟩
    rw [timersAt (show Window m x (j,x+1) from ⟨hj,by have := (hj.2.2).1; omega,by omega⟩)]
    have d := hm.1 _ _ hj
    have e := Int.emod_lt_of_pos y (show 0 < x+1-j by omega)
    have e' := Int.emod_lt_of_pos (y+1) (show 0 < x+1-j-1 by omega)
    simp only [tick]
    split_ifs <;> omega
  rw [timers,dif_neg (noWindow (fun e => h e.1)),if_neg h]
  exact ⟨by decide,by decide⟩

theorem nextTimers (_hm : Growing m) {x : ℤ} (hx : x+1 ∉ m) (y : ℤ) :
    Adj (timers m x y).1 (timers m (x+1) y).1 ∧
    Adj (timers m x y).2 (timers m (x+1) y).2 ∧
    ((timers m x y).1 = 1 ↔ (timers m (x+1) (y+1)).1 = 1) ∧
    (x ∉ m → ((timers m x y).2 = 1 ↔ (timers m (x+1) (y+1)).2 = 1)) := by
  have hp : Has m (x+1) ↔ Has m x := by
    constructor
    · rintro ⟨i,hi,hi'⟩
      exact ⟨i,hi,by have : i ≠ x+1 := fun he => hx (he ▸ hi); omega⟩
    · rintro ⟨i,hi,hi'⟩
      exact ⟨i,hi,by omega⟩
  have hf : Future m (x+1) ↔ Future m x := by
    constructor
    · rintro ⟨i,hi,hi'⟩
      exact ⟨i,hi,by omega⟩
    · rintro ⟨i,hi,hi'⟩
      exact ⟨i,hi,by have : i ≠ x+1 := fun he => hx (he ▸ hi); omega⟩
  by_cases hw : Has m x ∧ Future m x
  · obtain ⟨⟨i,j⟩,h⟩ := windowExists hw.1 hw.2
    have hi : i ≤ x := h.2.1
    have hj : x+1 < j := by
      have hne : j ≠ x+1 := fun he => hx (he ▸ (h.1.2).1)
      have : x < j := h.2.2
      omega
    have h' : Window m (x+1) (i,j) := ⟨h.1,by dsimp; omega,hj⟩
    rw [timersAt h,timersAt h',timersAt h']
    simp only [show x+1-i = x-i+1 by omega,show x-i+1-1 = x-i-1+1 by omega]
    refine ⟨tickAdj _ _ _,tickAdj _ _ _,tickMove _ _ _ (by omega) (by omega),?_⟩
    intro hn
    have e : i ≠ x := fun he => hn (he ▸ h.1.1)
    exact tickMove _ _ _ (by omega) (by omega)
  have hw' : ¬ (Has m (x+1) ∧ Future m (x+1)) := by rw [hp,hf]; exact hw
  simp only [timers,dif_neg (noWindow hw),dif_neg (noWindow hw'),hp]
  split_ifs <;> simp [Adj]

theorem syncTimers (hm : Growing m) {x : ℤ} (hx : x+1 ∈ m)
    (hp : ∃ i ∈ m, i < x+1) (hf : Future m (x+1)) (y : ℤ) :
    (timers m x y).1 = 1 ↔ (timers m (x+2) y).2 = 1 := by
  obtain ⟨i,hi⟩ := gapBefore hx hp
  obtain ⟨j,hj⟩ := gapAfter hx hf
  have d := hm.1 i _ hi
  have e := hm.1 _ j hj
  have u := hm.2 _ _ _ hi hj
  rw [timersAt (show Window m x (i,x+1) from ⟨hi,by dsimp; omega,by dsimp; omega⟩),
    timersAt (show Window m (x+2) (x+1,j) from ⟨hj,by dsimp; omega,by dsimp; omega⟩)]
  simp only [tickEq,show j-(x+1)-1 = x+1-i by omega,show x+2-(x+1)-1 = 0 by omega]
  have a := Int.emod_nonneg y (show x+1-i ≠ 0 by omega)
  have b := Int.emod_lt_of_pos y (show 0 < x+1-i by omega)
  rw [Int.add_emod,Int.emod_eq_of_lt (by omega : 0 ≤ (1:ℤ)) (by omega : 1 < x+1-i)]
  by_cases h : y % (x+1-i) + 1 < x+1-i
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  rw [show y % (x+1-i) + 1 = x+1-i by omega,Int.emod_self]
  omega

theorem validTiling (hm : Growing m) : Valid (tiling m) := by
  intro x y
  simp only [Rules,mark,prev,more,left,right,tiling,decide_eq_true_eq,decide_eq_false_iff_not]
  refine ⟨True.intro,fun hx => ⟨?_, startTimers hm hx y⟩,fun hx => endTimers hm hx y,
    fun hn => nextTimers hm hn y, ?_, ?_, fun hx hp hf => syncTimers hm hx hp hf y⟩
  · intro hn
    have g : Gap m x (x+1) := ⟨hx,hn,by omega,fun _ _ h h' => by omega⟩
    have := hm.1 _ _ g
    omega
  · constructor
    · rintro ⟨i,hi,hi'⟩
      rcases eq_or_lt_of_le (show i ≤ x by omega) with eq|lt
      · exact Or.inr (eq ▸ hi)
      · exact Or.inl ⟨i,hi,lt⟩
    · rintro (⟨i,hi,hi'⟩|hx)
      · exact ⟨i,hi,by omega⟩
      · exact ⟨x,hx,by omega⟩
  · constructor
    · rintro ⟨i,hi,hi'⟩
      rcases eq_or_lt_of_le (show x+1 ≤ i by omega) with eq|lt
      · exact Or.inr (eq.symm ▸ hi)
      · exact Or.inl ⟨i,hi,lt⟩
    · rintro (⟨i,hi,hi'⟩|hx)
      · exact ⟨i,hi,by omega⟩
      · exact ⟨x+1,hx,by omega⟩

theorem soficStripes : Sofic stripes := by
  refine ⟨Tile,inferInstance,{x | Valid x},⟨?_,?_⟩⟩
  · refine ⟨fun x => Rules (x (0,0)) (x (1,0)) (x (0,1)) (x (1,1)) (x (2,0)),⟨
      {(0,0),(1,0),(0,1),(1,1),(2,0)},fun x y h => ?_⟩,fun x => ?_⟩
    · dsimp only
      rw [h (0,0) (by simp),h (1,0) (by simp),h (0,1) (by simp),h (1,1) (by simp),h (2,0) (by simp)]
    · constructor
      · rintro h ⟨i,y⟩
        simpa [shift,Prod.mk_add_mk] using h i y
      · intro h i y
        simpa [shift,Prod.mk_add_mk] using h (i,y)
  · refine ⟨fun x => mark (x 0),⟨{0},fun x y h => congrArg mark (h 0 (by simp))⟩,?_⟩
    ext z
    constructor
    · rintro ⟨m,hm,hz⟩
      refine ⟨tiling m,validTiling hm,funext fun p => ?_⟩
      exact Bool.eq_iff_iff.mpr (by simp [shift,tiling,mark,hz])
    · rintro ⟨x,hx,rfl⟩
      exact ⟨columns x,Valid.growing hx,fun p => by simp only [shift,add_zero]; exact hx.vert _ _⟩

def pos : ℕ → ℤ
  | 0 => 0
  | n+1 => pos n + n + 2

theorem posMono : StrictMono pos := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pos]
  omega

theorem posGap (n : ℕ) : Gap (range pos) (pos n) (pos (n+1)) := by
  refine ⟨mem_range_self _,mem_range_self _,posMono (by omega),?_⟩
  rintro _ ⟨k,rfl⟩ h h'
  have := posMono.lt_iff_lt.mp h
  have := posMono.lt_iff_lt.mp h'
  omega

theorem gapIndex {i j : ℕ} (h : Gap (range pos) (pos i) (pos j)) : j = i+1 := by
  have ht := posMono.lt_iff_lt.mp (h.2.2).1
  by_contra ne
  exact (h.2.2).2 _ (mem_range_self (i+1)) (posMono (by omega)) (posMono (by omega))

theorem posGrowing : Growing (range pos) := by
  constructor
  · rintro _ _ ⟨⟨i,rfl⟩,⟨j,rfl⟩,ht,h⟩
    have := gapIndex (show Gap (range pos) (pos i) (pos j) from ⟨mem_range_self _,
      mem_range_self _,ht,h⟩)
    subst j
    rw [pos]
    omega
  · intro a b c h h'
    obtain ⟨i,rfl⟩ := h.1
    obtain ⟨j,rfl⟩ := h.2.1
    obtain ⟨k,rfl⟩ := h'.2.1
    rw [gapIndex h',gapIndex h,pos,pos]
    omega

noncomputable def stripesPoint : Config Bool :=
  fun p => decide (p.1 ∈ range pos)

theorem pointMem : stripesPoint ∈ stripes :=
  ⟨range pos,posGrowing,fun p => by simp [stripesPoint]⟩

/-- The compactness argument here is adapted from the directional recurrence
proof by @faddat for arxiv-1809.03717. We only need a periodic point of a
nonempty countable compact invariant set. -/
theorem periodic {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (f : T → T) (hf : Continuous f) (S : Set T) (hs : IsClosed S)
    (hne : S.Nonempty) (hc : S.Countable) (hi : MapsTo f S S) :
    ∃ a ∈ S, ∃ n : ℕ, 0 < n ∧ f^[n] a = a := by
  let Fam : Set (Set T) := {U | U.Nonempty ∧ IsClosed U ∧ MapsTo f U U}
  obtain ⟨M, hMS, hmin⟩ := zorn_superset_nonempty Fam (by
    intro c hcF hchain hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · haveI : Nonempty c := hcne.to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_
        (fun s hs => (hcF hs).1) (fun s hs => (hcF hs).2.1.isCompact)
        (fun s hs => (hcF hs).2.1)
      intro a ha b hb
      rcases eq_or_ne a b with rfl|ne
      · exact ⟨a,ha,subset_rfl,subset_rfl⟩
      rcases hchain ha hb ne with h|h
      · exact ⟨a,ha,subset_rfl,h⟩
      · exact ⟨b,hb,h,subset_rfl⟩
    · exact isClosed_sInter fun s h => (hcF h).2.1
    · intro a ha
      exact mem_sInter.2 fun s h => (hcF h).2.2 (ha s h)) S ⟨hne,hs,hi⟩
  obtain ⟨hm,hmcl,hmi⟩ := hmin.1
  haveI : CompactSpace M := isCompact_iff_compactSpace.mp hmcl.isCompact
  haveI : Nonempty M := hm.to_subtype
  haveI : Countable M := (hc.mono hMS).to_subtype
  obtain ⟨m,hm'⟩ := nonempty_interior_of_iUnion_of_closed (f := fun m : M => ({m} : Set M))
    (fun _ => isClosed_singleton) (by ext q; simp)
  obtain ⟨q,hq⟩ := hm'
  have hq' : q ∈ ({m} : Set M) := interior_subset hq
  rw [mem_singleton_iff] at hq'
  subst hq'
  have hopen : IsOpen ({q} : Set M) := by
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (singleton_subset_iff.2 hq)
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.1 hopen
  have hp : q.val ∈ U := by
    change q ∈ Subtype.val ⁻¹' U
    rw [hpre]
    rfl
  let O := range fun n : ℕ => f^[n] (f q.val)
  have sub : closure O ⊆ M := closure_minimal (by
    rintro _ ⟨n,rfl⟩
    exact hmi.iterate n (hmi q.property)) hmcl
  have inv : MapsTo f (closure O) (closure O) := by
    intro z hz
    have hz' := image_closure_subset_closure_image hf (mem_image_of_mem f hz)
    refine closure_mono ?_ hz'
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n+1,by simp only [Function.iterate_succ_apply']⟩
  have hsub : M ⊆ closure O := hmin.2 ⟨⟨f q.val,subset_closure ⟨0,rfl⟩⟩,isClosed_closure,inv⟩ sub
  have hqo := hsub q.property
  obtain ⟨_,hw,⟨k,rfl⟩⟩ := mem_closure_iff.1 hqo U hU hp
  refine ⟨q.val,hMS q.property,k+1,Nat.succ_pos _,?_⟩
  rw [Function.iterate_succ_apply]
  have he : (⟨f^[k] (f q.val),hmi.iterate k (hmi q.property)⟩ : M) ∈ Subtype.val ⁻¹' U := hw
  rw [hpre] at he
  exact congrArg Subtype.val he

variable {A B : Type} {P : Config A → Prop} {out : Config A → Bool}

theorem localContinuous [TopologicalSpace A] [DiscreteTopology A] (f : Config A → B)
    (hf : Local f) (p : Cell) (b : B) :
    IsClosed {z | f (shift p z) = b} := by
  obtain ⟨K,hK⟩ := hf
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let D := ⋂ q ∈ K, {x : Config A | x (p+q) = z (p+q)}
  refine ⟨D,?_,?_,by simp [D]⟩
  · intro w hw he
    have h : f (shift p w) = f (shift p z) :=
      hK _ _ fun q hq => (Set.mem_iInter₂.mp hw) q hq
    exact hz (h.symm.trans he)
  · refine isOpen_biInter_finset fun q _ => ?_
    change IsOpen ((fun x : Config A => x (p+q)) ⁻¹' ({z (p+q)} : Set A))
    exact IsOpen.preimage (continuous_apply (p+q)) (isOpen_discrete _)

theorem periodicLift [Finite A] (X : Set (Config A)) (hc : X.Countable)
    (hX : ∀ z, z ∈ X ↔ ∀ p, P (shift p z)) (hP : Local P)
    (hf : Local out) (hx : ∃ z ∈ X, (fun p => out (shift p z)) = stripesPoint) :
    ∃ z ∈ X, (fun p => out (shift p z)) = stripesPoint ∧
      ∃ n : ℕ, 0 < n ∧ ∀ i j : ℤ, z (i,j+n) = z (i,j) := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : CompactSpace A := Finite.compactSpace
  let S := X ∩ {z | ∀ p, out (shift p z) = stripesPoint p}
  have ne : S.Nonempty := by
    obtain ⟨z,hz,he⟩ := hx
    exact ⟨z,hz,congrFun he⟩
  have closed : IsClosed S := by
    have h : X = ⋂ p, {z | P (shift p z) = True} := by
      ext z
      simp [hX]
    have k : {z | ∀ p, out (shift p z) = stripesPoint p} =
        ⋂ p, {z | out (shift p z) = stripesPoint p} := by ext; simp
    unfold S
    rw [h,k]
    exact (isClosed_iInter fun p => localContinuous _ hP p _).inter
      (isClosed_iInter fun p => localContinuous _ hf p _)
  let v : Cell := (0,1)
  have cont : Continuous (shift v : Config A → Config A) :=
    continuous_pi fun p => continuous_apply (v+p)
  have inv : MapsTo (shift v) S S := by
    rintro z ⟨hz,he⟩
    have h : ∀ p, shift p (shift v z) = shift (v+p) z :=
      fun p => funext fun q => congrArg z (add_assoc v p q).symm
    refine ⟨(hX _).mpr (fun p => ?_),fun p => ?_⟩
    · rw [h]; exact (hX _).mp hz (v+p)
    · rw [h,he (v+p)]
      simp [stripesPoint,v]
  obtain ⟨z,⟨hz,he⟩,n,hn,hper⟩ :=
    periodic (shift v) cont S closed ne (hc.mono inter_subset_left) inv
  refine ⟨z,hz,funext he,n,hn,fun i j => ?_⟩
  have it : ∀ k : ℕ, ∀ i j : ℤ, (shift v)^[k] z (i,j) = z (i,j+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      rw [iterate_succ_apply']
      simp only [shift,v,Prod.mk_add_mk,zero_add,ih,Nat.cast_succ]
      congr 2
      omega
  rw [← it, hper]

def Same (z : Config A) (r i j : ℤ) : Prop :=
  ∀ u v : ℤ, -r ≤ u → u ≤ r → z (i+u,v) = z (j+u,v)

theorem sameTriple [Finite A] (z : Config A) (r : ℤ) (hr : 0 ≤ r)
    (n : ℕ) (hn : 0 < n) (hv : ∀ i j : ℤ, z (i,j+n) = z (i,j)) :
    ∃ a b c : ℕ, r < a ∧ a < b ∧ b < c ∧
      Same z r (pos a) (pos b) ∧ Same z r (pos a) (pos c) := by
  let F := fun t : ℕ => fun p : Set.Icc (-r) r × Fin n => z (pos t+p.1.val, p.2.val)
  obtain ⟨w,hw⟩ := Finite.exists_infinite_fiber F
  have above (m : ℕ) : ∃ t : ℕ, m < t ∧ F t = w := by
    by_contra he
    have hfin : (F ⁻¹' {w}).Finite := by
      apply (Set.finite_Iio (m+1)).subset
      intro t ht
      change t < m+1
      by_contra hn'
      exact he ⟨t,by omega,ht⟩
    exact (Set.infinite_coe_iff.mp hw) hfin
  obtain ⟨a,ha,ea⟩ := above r.toNat
  obtain ⟨b,hb,eb⟩ := above a
  obtain ⟨c,hc,ec⟩ := above b
  have hmod (i v : ℤ) : z (i,v) = z (i,v % n) := by
    have add (j : ℤ) (k : ℕ) : z (i,j+↑k*n) = z (i,j) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hv,ih]
    have eq (k : ℤ) : z (i,v%n+k*n) = z (i,v%n) := by
      by_cases hk : 0 ≤ k
      · simpa [Int.toNat_of_nonneg hk] using add (v%n) k.toNat
      have e := add (v%n+k*n) (-k).toNat
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k),neg_mul,add_neg_cancel_right] at e
      exact e.symm
    simpa [Int.emod_add_ediv_mul] using eq (v/n)
  have same (i j : ℕ) (he : F i = F j) : Same z r (pos i) (pos j) := by
    intro u v hu hu'
    have g := Int.emod_nonneg v (show (n : ℤ) ≠ 0 by omega)
    have l := Int.emod_lt_of_pos v (show 0 < (n:ℤ) by omega)
    rw [hmod _ v,hmod _ v]
    have h := congrFun he (⟨u,hu,hu'⟩,⟨(v%n).toNat,by omega⟩)
    simpa [F,Int.toNat_of_nonneg g] using h
  exact ⟨a,b,c,by omega,hb,hc,same a b (ea.trans eb.symm),same a c (ea.trans ec.symm)⟩

/-- Two loops of lengths d and e have matching boundary windows. Read them
in either order, using one bit per block of length d+e. -/
def offset (d e : ℤ) (b : Bool) (u : ℤ) :=
  if b then (if u < e then d+u else u-e) else u

def addr (i d e : ℤ) (s : ℤ → Bool) (t : ℤ) :=
  i + offset d e (s (t/(d+e))) (t%(d+e))

theorem address (i d e : ℤ) (s : ℤ → Bool) (t k u : ℤ) (h : t = k*(d+e)+u)
    (hu : 0 ≤ u) (hu' : u < d+e) :
    addr i d e s t = i + offset d e (s k) u := by
  have hp : 0 < d+e := by omega
  unfold addr
  rw [h,add_comm (k*(d+e)) u,Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hu hu',
    zero_add,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hu hu']

theorem blockMatch (z : Config A) (i d e r : ℤ) (hd : r < d) (he : r < e)
    (h0 : 0 ≤ r) (h1 : Same z r i (i+d)) (h2 : Same z r i (i+(d+e)))
    (s : ℤ → Bool) (t u y : ℤ) (hu : -r ≤ u) (hu' : u ≤ r) :
    z (addr i d e s (t+u),y) = z (addr i d e s t + u,y) := by
  let k := t/(d+e)
  let m := t%(d+e)
  have hm : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm' : m < d+e := Int.emod_lt_of_pos _ (by omega)
  have ht : t = k*(d+e)+m := by
    dsimp [k,m]
    rw [add_comm,mul_comm,Int.emod_add_mul_ediv]
  rw [address i d e s t k m ht hm hm']
  have near (v : ℤ) (h : -r ≤ v) (h' : v ≤ r) :
      z (i+v,y) = z (i+d+v,y) ∧ z (i+v,y) = z (i+d+e+v,y) := by
    refine ⟨h1 _ _ h h',?_⟩
    rw [add_assoc i d e]
    exact h2 _ _ h h'
  by_cases lo : m+u < 0
  · rw [address i d e s (t+u) (k-1) (m+u+(d+e)) (by rw [ht,sub_mul]; ring)
      (by omega) (by omega)]
    have q := near (m+u) (by omega) (by omega)
    unfold offset
    split_ifs
    all_goals first | omega | (congr 2 <;> omega) |
      (convert q.1.symm using 3 <;> omega) | (convert q.2.symm using 3 <;> omega) |
      (convert q.2.symm.trans q.1 using 3 <;> omega)
  by_cases hi : m+u ≥ d+e
  · rw [address i d e s (t+u) (k+1) (m+u-(d+e)) (by rw [ht,add_mul]; ring)
      (by omega) (by omega)]
    have q := near (m+u-(d+e)) (by omega) (by omega)
    unfold offset
    split_ifs
    all_goals first | omega | (congr 2 <;> omega) |
      (convert q.1 using 3 <;> omega) | (convert q.2 using 3 <;> omega) |
      (convert q.1.symm.trans q.2 using 3 <;> omega)
  rw [address i d e s (t+u) k (m+u) (by omega) (by omega) (by omega)]
  unfold offset
  split_ifs <;> try congr 2 <;> omega
  all_goals
    have q := near (m+u-e) (by omega) (by omega)
    first | convert q.2 using 3 <;> omega | convert q.2.symm using 3 <;> omega

theorem noCover [Finite A] (X : Set (Config A)) (hc : X.Countable)
    (hX : ∀ z, z ∈ X ↔ ∀ p, P (shift p z)) (hP : Local P)
    (hf : Local out) (hx : ∃ z ∈ X, (fun p => out (shift p z)) = stripesPoint) : False := by
  obtain ⟨z,hz,hy,n,hn,hv⟩ := periodicLift X hc hX hP hf hx
  obtain ⟨K,hK⟩ := hP
  obtain ⟨L,hL⟩ := hf
  let r : ℤ := ((K ∪ L).sup fun p => p.1.natAbs : ℕ)
  have hr : 0 ≤ r := by unfold r; omega
  have hr' : ∀ p ∈ K ∪ L, -r ≤ p.1 ∧ p.1 ≤ r := by
    intro p hp
    have h : p.1.natAbs ≤ (K ∪ L).sup fun p => p.1.natAbs := Finset.le_sup (f := fun p : Cell => p.1.natAbs) hp
    unfold r
    omega
  obtain ⟨a,b,c,ha,hb,hc',h1,h2⟩ := sameTriple z r hr n hn hv
  let i := pos a
  let d := pos b - pos a
  let e := pos c - pos b
  have hd : r < d := by
    have v := posMono.monotone (show a+1 ≤ b by omega)
    rw [pos] at v
    unfold d
    omega
  have he : r < e := by
    have v := posMono.monotone (show b+1 ≤ c by omega)
    rw [pos] at v
    unfold e
    omega
  have f1 : Same z r i (i+d) := by
    rw [show i+d = pos b by unfold i d; omega]
    exact h1
  have f2 : Same z r i (i+(d+e)) := by
    rw [show i+(d+e) = pos c by unfold i d e; omega]
    exact h2
  let build := fun s : ℤ → Bool => fun p : Cell => z (addr i d e s p.1,p.2)
  have same (s : ℤ → Bool) (p q : Cell) (hq : q ∈ K ∪ L) :
      shift p (build s) q = shift (addr i d e s p.1,p.2) z q := by
    have h := hr' q hq
    exact blockMatch z i d e r hd he hr f1 f2 s p.1 q.1 (p.2+q.2) h.1 h.2
  have mem (s : ℤ → Bool) : build s ∈ X := by
    apply (hX _).mpr
    intro p
    rw [hK _ _ (fun q hq => same s p q (Finset.mem_union_left _ hq))]
    exact (hX _).mp hz _
  have read (s : ℤ → Bool) (k : ℤ) :
      out (shift (k*(d+e)+(a:ℤ)+2,0) (build s)) = !(s k) := by
    let t := k*(d+e)+(a:ℤ)+2
    rw [hL _ _ (fun q hq => same s (t,0) q (Finset.mem_union_right _ hq))]
    have hbig : (a:ℤ)+2 ≤ d := by
      have v := posMono.monotone (show a+1 ≤ b by omega)
      rw [pos] at v
      unfold d
      omega
    have hbig' : (a:ℤ)+2 < e := by
      have v := posMono.monotone (show b+1 ≤ c by omega)
      rw [pos] at v
      unfold e
      omega
    have haddr := address i d e s t k (a+2) (by unfold t; omega) (by omega) (by omega)
    have hw := congrFun hy (addr i d e s t,0)
    rw [hw,haddr]
    cases hbit : s k
    · have u : i + (a:ℤ)+2 = pos (a+1) := by rw [pos]
      simp [offset,stripesPoint,← add_assoc,u]
    · have u : i + (d + ((a:ℤ)+2)) = pos b + (a:ℤ)+2 := by unfold i d; omega
      have v : pos b + (a:ℤ)+2 ∉ range pos := by
        have g := posGap b
        apply fun hp => (g.2.2).2 _ hp (by omega) (by rw [pos]; omega)
      simp [offset,hbig',u,stripesPoint,v]
  let inj : (ℤ → Bool) → X := fun s => ⟨build s,mem s⟩
  have hinj : Injective inj := by
    intro s t h
    have eq := congrArg Subtype.val h
    funext k
    have u := read s k
    rw [show build s = build t from eq,read t k] at u
    simpa using u.symm
  haveI : Countable X := hc.to_subtype
  haveI : Countable (ℤ → Bool) := hinj.countable
  obtain ⟨g,hg⟩ := countable_iff_exists_surjective.mp (show Countable (ℤ → Bool) from inferInstance)
  obtain ⟨m,hm⟩ := hg (fun j => !(g j.toNat j))
  have bad := congrFun hm (m : ℤ)
  simp at bad

end OMA.P_arxiv_1809_03717_c2

open OMA.P_arxiv_1809_03717_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717_c2.main := by
  refine ⟨countStripes,soficStripes,?_⟩
  rintro ⟨A,fin,X,hc,⟨P,hP,hX⟩,f,hf,he⟩
  have h := pointMem
  rw [he] at h
  exact noCover X hc hX hP hf h
