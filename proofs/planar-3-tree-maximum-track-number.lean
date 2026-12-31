import OMAStatements.S_planar_3_tree_maximum_track_number

namespace PlanarWitness

open OMA.S_planar_3_tree_maximum_track_number
open Stacking

variable {E : List (Sym2 ℕ)} {k : ℕ}

lemma flipEdge {a b : ℕ} (h : s(a, b) ∈ E) : s(b, a) ∈ E := by
  rwa [Sym2.eq_swap]

/-- 两条边在轨道间传递严格次序，前提是终点不同。 -/
lemma transfer (L : TrackLayout E k) {a b c d : ℕ}
    (e : s(a, c) ∈ E) (f : s(b, d) ∈ E) (ab : L.col a = L.col b)
    (cd : L.col c = L.col d) (ne : c ≠ d) (lt : L.pos a < L.pos b) :
    L.pos c < L.pos d :=
  lt_of_le_of_ne (L.mono e f ab cd lt) (L.inj.ne ne)

def reverseOrder (L : TrackLayout E k) : TrackLayout E k :=
  { L with
    pos := -L.pos
    inj := neg_injective.comp L.inj
    mono := fun e f h g a => neg_le_neg (L.mono f e h.symm g.symm (neg_lt_neg_iff.mp a)) }

/-- 共同邻点两侧都有同轨顶点时，该共同邻点的轨道被排除。 -/
lemma blocked (L : TrackLayout E k) {i j l a x : ℕ}
    (ei : s(i, a) ∈ E) (el : s(l, a) ∈ E) (ej : s(j, x) ∈ E)
    (ci : L.col i = L.col j) (cl : L.col j = L.col l)
    (pi : L.pos i < L.pos j) (pl : L.pos j < L.pos l) (hne : x ≠ a) :
    L.col x ≠ L.col a := by
  intro h
  exact hne (L.inj (le_antisymm (L.mono ej el cl h pl) (L.mono ei ej ci h.symm pi)))


/-- 两对同轨顶点强制另外两个顶点按相反的次序排列。 -/
lemma opposite (L : TrackLayout E k) {a b c d x y : ℕ}
    (e : s(a, x) ∈ E) (f : s(b, y) ∈ E) (g : s(c, y) ∈ E) (h : s(d, x) ∈ E)
    (ab : L.col a = L.col b) (cd : L.col c = L.col d)
    (p : L.pos a < L.pos b) (q : L.pos c < L.pos d) (ne : x ≠ y) :
    L.col x ≠ L.col y := by
  intro r
  exact ne (L.inj (le_antisymm (L.mono e f ab r p) (L.mono g h cd r.symm q)))

/- Pupyrev 的 12 顶点外平面图（Improved Bounds for Track Numbers of
   Planar Graphs, Fig. 4a）。中心三角形的每条边带有一个三角形链。
   三个扇区轮换命名，所以只需按额外轨道上 z 的个数分四类。 -/
structure Sector where
  a : ℕ
  z : ℕ
  y : ℕ
  x : ℕ

variable {P : ℕ → Prop} {A B C : Sector} {d : Fin k}

/-- 从顶点 A.a 到 B.a 的一侧，以及后面用到的顶点区分条件。 -/
structure Side (E : List (Sym2 ℕ)) (P : ℕ → Prop) (A B C : Sector) : Prop where
  ab : s(A.a, B.a) ∈ E
  za : s(A.z, A.a) ∈ E
  zb : s(A.z, B.a) ∈ E
  ya : s(A.y, A.a) ∈ E
  yz : s(A.y, A.z) ∈ E
  xz : s(A.x, A.z) ∈ E
  xy : s(A.x, A.y) ∈ E
  pa : P A.a
  pz : P A.z
  py : P A.y
  px : P A.x
  zc : A.z ≠ C.a
  zz : A.z ≠ B.z
  yb : A.y ≠ B.a
  yc : A.y ≠ C.a
  yzPrev : A.y ≠ C.z
  yzNext : A.y ≠ B.z
  xa : A.x ≠ A.a
  xc : A.x ≠ C.a

def Palette (f : ℕ → Fin k) (P : ℕ → Prop) (A B C : Sector) (d : Fin k) : Prop :=
  ∀ v, P v → f v = f A.a ∨ f v = f B.a ∨ f v = f C.a ∨ f v = d

lemma Palette.rotate {f : ℕ → Fin k} (h : Palette f P A B C d) :
    Palette f P B C A d := fun v hv => by
  rcases h v hv with e | e | e | e <;> simp [e]

lemma zOptions (L : TrackLayout E k) (U : Side E P A B C)
    (h : Palette L.col P A B C d) : L.col A.z = L.col C.a ∨ L.col A.z = d :=
  ((h _ U.pz).resolve_left (L.proper U.za)).resolve_left (L.proper U.zb)

/-- 没有 z 在第四轨道时，三条边依次传递次序，最后次序反转。 -/
lemma noneOrdered (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (i : L.col A.z = L.col C.a) (j : L.col B.z = L.col A.a)
    (l : L.col C.z = L.col B.a) (p : L.pos B.a < L.pos C.z) : False := by
  have q := transfer L (flipEdge U.zb) W.za l.symm i U.zc p
  exact (opposite L (flipEdge V.za) W.zb U.za (flipEdge V.zb)
    l.symm i p q V.zc) j

lemma noneFourth (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (i : L.col A.z = L.col C.a) (j : L.col B.z = L.col A.a)
    (l : L.col C.z = L.col B.a) : False := by
  rcases lt_or_gt_of_ne (L.inj.ne W.zc) with p | p
  · exact noneOrdered (reverseOrder L) U V W i j l (neg_lt_neg p)
  · exact noneOrdered L U V W i j l p

/-- 三个 z 同轨，且 B.z 居中。 -/
lemma allOrdered (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = d) (l : L.col C.z = d)
    (p : L.pos A.z < L.pos B.z) (q : L.pos B.z < L.pos C.z) : False := by
  have ij := i.trans j.symm
  have jl := j.trans l.symm
  have yc := (((h _ V.py).resolve_left (blocked L U.za W.zb (flipEdge V.yz) ij jl p q
    V.yc)).resolve_left (L.proper V.ya)).resolve_right fun e => L.proper V.yz (e.trans j.symm)
  have r := transfer L (flipEdge V.yz) W.za jl yc V.yb q
  rcases h _ V.px with e | e | e | e
  · exact blocked L U.za W.zb (flipEdge V.xz) ij jl p q V.xc e
  · exact opposite L U.zb (flipEdge V.xz) (flipEdge V.xy) (flipEdge V.ab)
      ij yc p r V.xa.symm e.symm
  · exact L.proper V.xy (e.trans yc.symm)
  · exact L.proper V.xz (e.trans j.symm)


lemma orderThree {a b c : ℤ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    (a < b ∧ b < c) ∨ (c < b ∧ b < a) ∨ (b < c ∧ c < a) ∨
    (a < c ∧ c < b) ∨ (c < a ∧ a < b) ∨ (b < a ∧ a < c) := by omega

lemma allFourth (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = d) (l : L.col C.z = d) : False := by
  rcases orderThree (L.inj.ne U.zz) (L.inj.ne V.zz) (L.inj.ne W.zz) with
    ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact allOrdered L U V W h i j l p q
  · exact allOrdered (reverseOrder L) U V W h i j l (neg_lt_neg q) (neg_lt_neg p)
  · exact allOrdered L V W U h.rotate j l i p q
  · exact allOrdered (reverseOrder L) V W U h.rotate j l i (neg_lt_neg q) (neg_lt_neg p)
  · exact allOrdered L W U V h.rotate.rotate l i j p q
  · exact allOrdered (reverseOrder L) W U V h.rotate.rotate l i j (neg_lt_neg q) (neg_lt_neg p)

/-- 一个或两个 z 在第四轨道时的共同情形。u 和 v 是同轨且有序的支点。 -/
lemma mixed (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (l : L.col C.z = L.col B.a) (p : L.pos C.z < L.pos B.a)
    {u v : ℕ} (uy : s(u, A.y) ∈ E) (vb : s(v, B.a) ∈ E) (vc : s(v, C.a) ∈ E)
    (uv : L.col u = L.col v) (q : L.pos u < L.pos v) : False := by
  have cy := (h _ W.py).imp_right fun g => (g.resolve_left fun e =>
    L.proper W.yz (e.trans l.symm)).resolve_left (L.proper W.ya)
  rcases h _ U.py with e | e | e | e
  · exact L.proper U.ya e
  · have r := transfer L uy vb uv e U.yb q
    rcases lt_or_gt_of_ne (L.inj.ne U.yzPrev) with t | t
    · rcases cy with g | g
      · exact blocked L U.ya (flipEdge U.ab) (flipEdge W.yz)
          (e.trans l.symm) l t p W.yb g
      · exact blocked L U.yz (flipEdge U.zb) (flipEdge W.yz)
          (e.trans l.symm) l t p W.yzNext (g.trans i.symm)
    · rcases h _ U.px with g | g | g | g
      · exact blocked L W.zb (flipEdge U.ab) (flipEdge U.xy)
          (l.trans e.symm) e t r U.xa g
      · exact L.proper U.xy (g.trans e.symm)
      · exact blocked L W.za V.ab (flipEdge U.xy) (l.trans e.symm) e t r U.xc g
      · exact L.proper U.xz (g.trans i.symm)
  · have r := transfer L uy vc uv e U.yc q
    rcases cy with g | g
    · exact opposite L (flipEdge W.yz) (flipEdge U.ab) U.ya (flipEdge W.ya)
        l e p r W.yb g
    · exact opposite L (flipEdge W.yz) (flipEdge U.zb) U.yz (flipEdge W.ya)
        l e p r W.yzNext (g.trans i.symm)
  · exact L.proper U.yz (e.trans i.symm)

lemma oneOrdered (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = L.col A.a) (l : L.col C.z = L.col B.a)
    (p : L.pos C.z < L.pos B.a) : False := by
  have q := transfer L W.zb (flipEdge V.za) l j.symm V.zc.symm p
  exact mixed L U V W h i l p (flipEdge U.ya) V.za V.zb j.symm q

lemma oneFourth (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = L.col A.a) (l : L.col C.z = L.col B.a) :
    False := by
  rcases lt_or_gt_of_ne (L.inj.ne W.zc) with p | p
  · exact oneOrdered L U V W h i j l p
  · exact oneOrdered (reverseOrder L) U V W h i j l (neg_lt_neg p)

lemma twoOrdered (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = d) (l : L.col C.z = L.col B.a)
    (p : L.pos A.z < L.pos B.z) : False := by
  have ij := i.trans j.symm
  rcases lt_or_gt_of_ne (L.inj.ne W.zc) with q | q
  · exact mixed L U V W h i l q (flipEdge U.yz) V.za V.zb ij p
  have yc := (((h _ V.py).resolve_left fun e => opposite L U.za (flipEdge V.yz) (flipEdge V.ya)
    W.zb ij l.symm p q V.yc.symm e.symm).resolve_left (L.proper V.ya)).resolve_right
    fun e => L.proper V.yz (e.trans j.symm)
  have r := transfer L (flipEdge V.ya) W.za l.symm yc V.yb q
  rcases h _ V.px with e | e | e | e
  · exact opposite L U.za (flipEdge V.xz) (flipEdge V.xy) W.ab ij yc p r V.xc.symm e.symm
  · exact opposite L U.zb (flipEdge V.xz) (flipEdge V.xy) (flipEdge V.ab)
      ij yc p r V.xa.symm e.symm
  · exact L.proper V.xy (e.trans yc.symm)
  · exact L.proper V.xz (e.trans j.symm)

lemma twoFourth (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d)
    (i : L.col A.z = d) (j : L.col B.z = d) (l : L.col C.z = L.col B.a) : False := by
  rcases lt_or_gt_of_ne (L.inj.ne U.zz) with p | p
  · exact twoOrdered L U V W h i j l p
  · exact twoOrdered (reverseOrder L) U V W h i j l (neg_lt_neg p)

lemma needFive (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (h : Palette L.col P A B C d) : False := by
  rcases zOptions L U h with i | i <;>
    rcases zOptions L V h.rotate with j | j <;>
    rcases zOptions L W h.rotate.rotate with l | l
  · exact noneFourth L U V W i j l
  · exact oneFourth L W U V h.rotate.rotate l i j
  · exact oneFourth L V W U h.rotate j l i
  · exact twoFourth L V W U h.rotate j l i
  · exact oneFourth L U V W h i j l
  · exact twoFourth L W U V h.rotate.rotate l i j
  · exact twoFourth L U V W h i j l
  · exact allFourth L U V W h i j l


/-- 三个中心顶点的颜色不同。若只剩四种颜色，则还能再用一种。 -/
lemma cannotFit (L : TrackLayout E k)
    (U : Side E P A B C) (V : Side E P B C A) (W : Side E P C A B)
    (S : Finset (Fin k)) (four : S.card = 4) (useS : ∀ x, P x → L.col x ∈ S) : False := by
  let R : Finset (Fin k) := {L.col A.a, L.col B.a, L.col C.a}
  have sub : R ⊆ S := by
    simp [R, Finset.insert_subset_iff, useS _ U.pa, useS _ V.pa, useS _ W.pa]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (S \ R).card = 1 by
    rw [Finset.card_sdiff_of_subset sub, four, Finset.card_triple_eq_three_iff.mpr
      ⟨L.proper U.ab, (L.proper W.ab).symm, L.proper V.ab⟩])
  refine needFive L U V W (d := d) fun x hx => ?_
  have m := Finset.ext_iff.mp hd (L.col x)
  simp [R, useS x hx] at m
  tauto

/-- 顶点 w 的邻域中包含上述三个扇区，且其顶点都不在固定边 01 上。 -/
def HasCopy (E : List (Sym2 ℕ)) (w : ℕ) : Prop :=
  ∃ (P : ℕ → Prop) (A B C : Sector),
    Side E P A B C ∧ Side E P B C A ∧ Side E P C A B ∧
    ∀ x, P x → s(w, x) ∈ E ∧ x ≠ 0 ∧ x ≠ 1

/-- Dujmović–Pór–Wood 的下界构造。11 个公共邻点落在 5 条轨道上，故必有同轨三点；
取中间的一个，它的副本不能使用该轨道，亦不能使用固定边的两条轨道。 -/
lemma noSeven (L : TrackLayout E 7) (f : Fin 11 → ℕ) (hf : Function.Injective f)
    (e : s(0, 1) ∈ E) (u : ∀ i, s(f i, 0) ∈ E) (v : ∀ i, s(f i, 1) ∈ E)
    (copies : ∀ i, HasCopy E (f i)) : False := by
  let Q := fun j => ∃ i, L.col (f i) = L.col (f j) ∧ L.pos (f i) < L.pos (f j)
  have key : ∀ j l, L.col (f j) = L.col (f l) → (Q l → Q j) → L.pos (f j) < L.pos (f l) →
      False := by
    intro j l g m q
    obtain ⟨i, h, p⟩ := m ⟨j, g, q⟩
    obtain ⟨P,A,B,C,U,V,W,links⟩ := copies j
    apply cannotFit L U V W {L.col (f j), L.col 0, L.col 1}ᶜ
    · rw [Finset.card_compl, Finset.card_triple_eq_three_iff.mpr
        ⟨L.proper (u j), L.proper (v j), L.proper e⟩]
      rfl
    · intro x hx
      obtain ⟨ex, x0, x1⟩ := links x hx
      simp [blocked L (u i) (u l) ex h g p q x0, blocked L (v i) (v l) ex h g p q x1,
        (L.proper ex).symm]
  have le := Fintype.card_le_of_injective (β := ({L.col 0, L.col 1}ᶜ : Finset (Fin 7)) × Prop)
    (fun j => (⟨L.col (f j), by simp [L.proper (u j), L.proper (v j)]⟩, Q j)) fun a b c => by
      obtain ⟨c, d⟩ := Prod.mk.inj c
      replace c := congrArg Subtype.val c
      by_contra n
      rcases lt_or_gt_of_ne ((L.inj.comp hf).ne n) with r | r
      exacts [key a b c d.mpr r, key b a c.symm d.mp r]
  rw [Fintype.card_prod, Fintype.card_coe, Finset.card_compl, Finset.card_pair (L.proper e)] at le
  simp at le


/- 把这些副本实际放进不同的面，保证整个见证图是平面 3-tree。 -/
lemma parts {a b c n : ℕ} {l m r : Stacking}
    (h : (split l m r).inside a b c n ⊆ E) :
    s(n, a) ∈ E ∧ s(n, b) ∈ E ∧ s(n, c) ∈ E ∧
    l.inside n b c (n+1) ⊆ E ∧ m.inside a n c (n+1+l.count) ⊆ E ∧
    r.inside a b n (n+1+l.count+m.count) ⊆ E := by
  simpa [Stacking.inside, and_assoc] using h

/-- 保留第一个面顶点 w，只在仍含 w 的两个子面继续插入。 -/
def fan (m r : Stacking) : Stacking := split .empty m r

lemma fanParts {w b c n : ℕ} {m r : Stacking} (h : (fan m r).inside w b c n ⊆ E) :
    s(n, w) ∈ E ∧ s(n, b) ∈ E ∧ s(n, c) ∈ E ∧
    m.inside w n c (n+1) ⊆ E ∧ r.inside w b n (n+1+m.count) ⊆ E := by
  simpa [fan, Stacking.inside, Stacking.count, and_assoc] using h

def arm : Stacking := fan (fan .empty (fan .empty .empty)) .empty

/-- 在 w 所在的面中，按 y₁,x₁,z₁,a,b,c,z₂,y₂,x₂,z₃,y₃,x₃ 的次序插入。 -/
def patch : Stacking :=
  let center := fan arm arm
  let first := fan (fan .empty center) .empty
  fan (fan .empty (fan .empty first)) .empty

lemma patchCopy {w b c : ℕ} (hw : 1 < w) (h : patch.inside w b c (w+1) ⊆ E) :
    HasCopy E w := by
  obtain ⟨u1, _, _, t2, _⟩ := fanParts h
  obtain ⟨u2, x1y, _, _, t3⟩ := fanParts t2
  obtain ⟨u3, z1y, z1x, _, t4⟩ := fanParts t3
  obtain ⟨u4, ay, az1, t5, _⟩ := fanParts t4
  obtain ⟨u5, ba, bz1, _, t6⟩ := fanParts t5
  obtain ⟨u6, ca, cb, t7, t10⟩ := fanParts t6
  obtain ⟨u7, z2c, z2b, t8, _⟩ := fanParts t7
  obtain ⟨u8, y2z, y2b, _, t9⟩ := fanParts t8
  obtain ⟨u9, x2z, x2y, _, _⟩ := fanParts t9
  obtain ⟨u10, z3a, z3c, t11, _⟩ := fanParts t10
  obtain ⟨u11, y3z, y3c, _, t12⟩ := fanParts t11
  obtain ⟨u12, x3z, x3y, _, _⟩ := fanParts t12
  let P := fun x => s(x, w) ∈ E ∧ w < x
  let A : Sector := ⟨w+4, w+3, w+1, w+2⟩
  let B : Sector := ⟨w+5, w+7, w+8, w+9⟩
  let C : Sector := ⟨w+6, w+10, w+11, w+12⟩
  refine ⟨P,A,B,C,?_,?_,?_,?_⟩
  · refine ⟨flipEdge ba, flipEdge az1, flipEdge bz1, flipEdge ay, flipEdge z1y,
      flipEdge z1x, x1y, ⟨u4,?_⟩, ⟨u3,?_⟩, ⟨u1,?_⟩, ⟨u2,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [A,B,C] <;> omega
  · refine ⟨flipEdge cb, z2b, z2c, y2b, y2z, x2z, x2y,
      ⟨u5,?_⟩, ⟨u7,?_⟩, ⟨u8,?_⟩, ⟨u9,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [A,B,C] <;> omega
  · refine ⟨ca, z3c, z3a, y3c, y3z, x3z, x3y,
      ⟨u6,?_⟩, ⟨u10,?_⟩, ⟨u11,?_⟩, ⟨u12,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [A,B,C] <;> omega
  · rintro x ⟨hx, lt⟩
    exact ⟨flipEdge hx, by omega, by omega⟩

/-- 沿固定边 01 推进。每一步在一个侧面放置 12 个点，
另一个侧面留空，沿仍含 01 的子面继续。 -/
def spine : ℕ → Stacking
  | 0 => .empty
  | n+1 => split patch .empty (spine n)

lemma spineCopies {n w c : ℕ} (hw : 1 < w) (h : (spine n).inside 0 1 c w ⊆ E) :
    ∀ j : ℕ, j < n → s(w+13*j, 0) ∈ E ∧ s(w+13*j, 1) ∈ E ∧ HasCopy E (w+13*j) := by
  induction n generalizing w c with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [spine] at h
    obtain ⟨u,v,_,left,_,right⟩ := parts h
    rintro (_ | j) hj
    · exact ⟨u,v,patchCopy hw left⟩
    · have more := ih (w := w+13) (c := w) (by omega) right j (by omega)
      rw [show w + 13 * (j+1) = w+13 + 13*j by omega]
      exact more

lemma witness : ¬ Nonempty (TrackLayout (spine 11).edges 7) := by
  rintro ⟨L⟩
  have h := spineCopies (E := (spine 11).edges) (n := 11) (w := 3) (c := 2) (by decide)
    (List.subset_append_right _ _)
  exact noSeven L (fun i => 3 + 13 * i) (fun i j e => by ext; dsimp at e; omega)
    (by simp [Stacking.edges]) (fun i => (h i i.2).1) (fun i => (h i i.2).2.1)
    (fun i => (h i i.2).2.2)

end PlanarWitness

theorem OMA.solution : type_of% @OMA.S_planar_3_tree_maximum_track_number.main :=
  ⟨PlanarWitness.spine 11, PlanarWitness.witness⟩
