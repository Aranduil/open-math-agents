import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a363381.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a363381.R2.H2.R1.H2.R1.H2.R1
-- Credit: @PythonProgrammer77

-- Source: https://oeis.org/A363381
-- The two signs of a membership change have complementary bounds.
namespace YoungOffset
open OMA.S_oeis_a363381
def spin (x : Cell) : Cell := (-x.2,x.1)
def mirror (u x : Cell) : Cell := -x-u-u
def within (h : ℤ) (x : Cell) : Prop := (-h ≤ x.1 ∧ x.1 ≤ h) ∧ (-h ≤ x.2 ∧ x.2 ≤ h)
def room (h : ℤ) (u x : Cell) : Prop :=
  within h (spin x-u) ∧ within h (spin (mirror u x)-u)
def opposite (h : ℤ) (u x : Cell) : Prop :=
  within h (spin x+u) ∧ within h (spin (mirror u x)+u)

set_option maxHeartbeats 1200000 in
lemma plusSide (h : ℤ) (u x : Cell) (hx : room h u x)
    (hy : opposite h u (spin x) ∨ opposite h u (-x) ∨ opposite h u (-spin x)) :
    (h < 2*u.1 → 0 ≤ u.2 → 0 < x.1+u.1) ∧
    (2*u.1 < -h → u.2 ≤ 0 → x.1+u.1 < 0) ∧
    (h < 2*u.2 → u.1 ≤ 0 → 0 < x.2+u.2) ∧
    (2*u.2 < -h → 0 ≤ u.1 → x.2+u.2 < 0) := by
  simp only [room, opposite, within, spin, mirror, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hx hy
  rcases hy with hy|hy|hy <;> omega

set_option maxHeartbeats 1200000 in
lemma minusSide (h : ℤ) (u x : Cell) (hx : opposite h u x)
    (hy : room h u (spin x) ∨ room h u (-x) ∨ room h u (-spin x)) :
    (h < 2*u.1 → u.2 ≤ 0 → 0 < x.1+u.1) ∧
    (2*u.1 < -h → 0 ≤ u.2 → x.1+u.1 < 0) ∧
    (h < 2*u.2 → 0 ≤ u.1 → 0 < x.2+u.2) ∧
    (2*u.2 < -h → u.1 ≤ 0 → x.2+u.2 < 0) := by
  simp only [room, opposite, within, spin, mirror, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hx hy
  rcases hy with hy|hy|hy <;> omega

lemma spin_spin (x : Cell) : spin (spin x) = -x := by
  rfl

lemma spin_neg (x : Cell) : spin (-x) = -spin x := by
  rfl

def plus (S : Finset Cell) (x : Cell) : Prop := x ∈ S ∧ spin x ∉ S
def minus (S : Finset Cell) (x : Cell) : Prop := x ∉ S ∧ spin x ∈ S

/-- A change of membership along a rotation orbit must be accompanied
by a change in the opposite direction. -/
lemma findMinus {S : Finset Cell} {x : Cell} (hx : plus S x) :
    minus S (spin x) ∨ minus S (-x) ∨ minus S (-spin x) := by
  by_cases a : -x ∈ S
  · exact Or.inl ⟨hx.2, by rw [spin_spin]; exact a⟩
  by_cases b : -spin x ∈ S
  · exact Or.inr (Or.inl ⟨a, by rw [spin_neg]; exact b⟩)
  exact Or.inr (Or.inr ⟨b, by rw [spin_neg, spin_spin, neg_neg]; exact hx.1⟩)

lemma findPlus {S : Finset Cell} {x : Cell} (hx : minus S x) :
    plus S (spin x) ∨ plus S (-x) ∨ plus S (-spin x) := by
  by_cases a : -x ∈ S
  · by_cases b : -spin x ∈ S
    · exact Or.inr (Or.inr ⟨b, by rw [spin_neg, spin_spin, neg_neg]; exact hx.1⟩)
    exact Or.inr (Or.inl ⟨a, by rw [spin_neg]; exact b⟩)
  exact Or.inl ⟨hx.2, by rw [spin_spin]; exact a⟩

/- Central symmetry reflects each type of mismatch into the same type.
The two side inequalities then rule out every large displacement. -/
set_option maxHeartbeats 1500000 in
lemma invariant (S : Finset Cell) (u : Cell) (h : ℤ)
    (large : h < 2*|u.1| ∨ h < 2*|u.2|)
    (fp : ∀ x, plus S x → plus S (mirror u x))
    (fm : ∀ x, minus S x → minus S (mirror u x))
    (bp : ∀ x, plus S x → room h u x)
    (bm : ∀ x, minus S x → opposite h u x) :
    ∀ x ∈ S, spin x ∈ S := by
  have pos (x : Cell) (hx : plus S x) := plusSide h u x (bp x hx)
    ((findMinus hx).imp (bm _) (Or.imp (bm _) (bm _)))
  have neg (x : Cell) (hx : minus S x) := minusSide h u x (bm x hx)
    ((findPlus hx).imp (bp _) (Or.imp (bp _) (bp _)))
  intro x hx
  by_contra hq
  have hp : plus S x := ⟨hx,hq⟩
  have ex : ∃ y, minus S y := by
    rcases findMinus hp with hy|hy|hy <;> exact ⟨_,hy⟩
  obtain ⟨y,hy⟩ := ex
  have ha := pos x hp
  have hb := pos _ (fp x hp)
  have hc := neg y hy
  have hd := neg _ (fm y hy)
  simp only [mirror, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at hb hd
  have orient (a : ℤ) (g : h < 2*|a|) : h < 2*a ∨ 2*a < -h := by
    rcases le_total 0 a with r|r
    · rw [abs_of_nonneg r] at g
      exact Or.inl g
    · rw [abs_of_nonpos r] at g
      omega
  rcases (large.imp (orient _) (orient _)) with (g|g)|(g|g)
  · rcases le_total 0 u.2 with e|e
    · have := ha.1 g e
      have := hb.1 g e
      omega
    · have := hc.1 g e
      have := hd.1 g e
      omega
  · rcases le_total u.2 0 with e|e
    · have := ha.2.1 g e
      have := hb.2.1 g e
      omega
    · have := hc.2.1 g e
      have := hd.2.1 g e
      omega
  · rcases le_total u.1 0 with e|e
    · have := ha.2.2.1 g e
      have := hb.2.2.1 g e
      omega
    · have := hc.2.2.1 g e
      have := hd.2.2.1 g e
      omega
  · rcases le_total 0 u.1 with e|e
    · have := ha.2.2.2 g e
      have := hb.2.2.2 g e
      omega
    · have := hc.2.2.2 g e
      have := hd.2.2.2 g e
      omega

end YoungOffset

open OMA.S_oeis_a363381 YoungOffset
theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro S u h _ hbig
  let L := S.image (fun z => z+u)
  let R := (S.image spin).image (fun z => z-u)
  change Disjoint L R → (∀ z∈L∪R, -z∈L∪R) →
    (∀ z∈L, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    (∀ z∈R, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    S.image (fun z => -z) = S.image spin
  intro hd hc hl hr
  have ml (x : Cell) : x+u ∈ L ↔ x ∈ S := by
    simp [L]
  have mr (x : Cell) : -(x+u) ∈ R ↔ spin x ∈ S := by
    constructor
    · intro hh
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hh
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      have he' : spin z = -x := by
        apply add_right_cancel (b := -u)
        simpa only [sub_eq_add_neg, neg_add] using he
      have he'' := congrArg spin he'
      rw [spin_spin, spin_neg, neg_inj] at he''
      exact he'' ▸ hz
    · intro hx
      exact Finset.mem_image.mpr ⟨spin (spin x), Finset.mem_image.mpr ⟨spin x,hx,rfl⟩,
        by rw [spin_spin, sub_eq_add_neg, neg_add]⟩
  have mir (x : Cell) : mirror u x + u = -(x+u) := by
    unfold mirror
    rw [sub_add_cancel, sub_eq_add_neg, neg_add]
  have fp (x : Cell) (hx : plus S x) : plus S (mirror u x) := by
    have hlx := (ml x).mpr hx.1
    have ht := hc _ (Finset.mem_union_left R hlx)
    constructor
    · apply (ml _).mp
      rw [mir]
      exact (Finset.mem_union.mp ht).resolve_right (fun hrx => hx.2 ((mr x).mp hrx))
    · intro he
      have hg := (mr _).mpr he
      rw [mir, neg_neg] at hg
      exact Finset.disjoint_left.mp hd hlx hg
  have fm (x : Cell) (hx : minus S x) : minus S (mirror u x) := by
    have hrx := (mr x).mpr hx.2
    have ht := hc _ (Finset.mem_union_right L hrx)
    rw [neg_neg] at ht
    constructor
    · intro he
      have hg := (ml _).mpr he
      rw [mir] at hg
      exact Finset.disjoint_left.mp hd hg hrx
    · apply (mr _).mp
      rw [mir, neg_neg]
      exact (Finset.mem_union.mp ht).resolve_left (fun hlx => hx.1 ((ml x).mp hlx))
  have bl (x : Cell) (hx : x ∈ S) : within h (x+u) := by
    have hs := hl _ ((ml x).mpr hx)
    exact ⟨abs_le.mp hs.1, abs_le.mp hs.2⟩
  have br (x : Cell) (hx : x ∈ S) : within h (spin x-u) := by
    have hs := hr _ (Finset.mem_image.mpr ⟨spin x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩)
    exact ⟨abs_le.mp hs.1, abs_le.mp hs.2⟩
  have large : (h:ℤ) < 2*|u.1| ∨ (h:ℤ) < 2*|u.2| := by omega
  have rot := invariant S u h large fp fm
    (fun x hx => ⟨br x hx.1, br _ (fp x hx).1⟩)
    (fun x hx => ⟨bl _ hx.2, bl _ (fm x hx).2⟩)
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨spin x, rot x hx, spin_spin x⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hs := rot _ (rot _ (rot x hx))
    rw [spin_spin] at hs
    exact Finset.mem_image.mpr ⟨-spin x,hs,neg_neg _⟩
