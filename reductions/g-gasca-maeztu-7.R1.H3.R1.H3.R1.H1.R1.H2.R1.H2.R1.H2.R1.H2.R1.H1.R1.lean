import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Six short differences in two overlapping sets

Scale by the nonzero harmonic constant. Each label x then gives a pair
p + q = p q = x. Choose the positive entry at most two. It determines
the label uniquely. Every positive label is at least four.

There must be a positive label. Otherwise an anchored matching has only
descending arrows off the anchor. Two arrows cannot cross the same cut,
since the row and column sets have six common elements. Hence a copy of
the largest label is forced whenever the anchor avoids both endpoints.
Choosing an anchor avoiding two copies violates distinctness.

Write U for the union, and take x to be the largest absolute label.
Three occurrences of x leave at most five residues modulo x, since
a maximum representative cannot start an x-step. If at most four
residues occur, the six small differences exhaust their six pairs.
A singleton residue is then impossible. Any shift out of it must always
use the same pair of residues, and can occur at most twice. Every point
does start a rich shift, reversing directions for column-only points.

There must therefore be four classes of size two if the upper bound
of four holds. A label of order greater than two would need three
distinct starting points in a single class. So every label would be
a multiple of x/2, leaving just four nonzero possibilities in [-x,x].
Hence U has eight points, exactly five residues and three x-steps.

The remaining cases split by the number of positive labels.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset
open scoped Classical

/-- At most two positive labels. -/
def H1 : Prop :=
  ∀ A B S C : Finset ℝ, (A ∪ B).card = 8 → A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card) →
    (C.filter fun x => 0 < x).card ≤ 2 →
    (∃ x ∈ C, 0 < x) →
    (∑ x ∈ C, x) = (∑ b ∈ B, b) - (∑ a ∈ A, a) →
    (∀ x ∈ C, 0 < x → 4 ≤ x) →
    6 ≤ (((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2).card →
    (∃ c ∈ C, (∀ y ∈ C, |y| ≤ |c|) ∧ 4 ≤ |c| ∧
      ((A ∪ B).image fun z : ℝ => (z : AddCircle |c|)).card = 5 ∧
      ((A ∪ B).filter fun a => a + |c| ∈ A ∪ B).card = 3) → False

/-- At least three positive labels. -/
def H2 : Prop :=
  ∀ A B S C : Finset ℝ, (A ∪ B).card = 8 → A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card) →
    3 ≤ (C.filter fun x => 0 < x).card →
    (∑ x ∈ C, x) = (∑ b ∈ B, b) - (∑ a ∈ A, a) →
    (∀ x ∈ C, 0 < x → 4 ≤ x) →
    6 ≤ (((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2).card →
    (∃ c ∈ C, (∀ y ∈ C, |y| ≤ |c|) ∧ 4 ≤ |c| ∧
      ((A ∪ B).image fun z : ℝ => (z : AddCircle |c|)).card = 5 ∧
      ((A ∪ B).filter fun a => a + |c| ∈ A ∪ B).card = 3) → False

namespace Audit
noncomputable section


/-- A harmonic pair at level one gives a positive small difference. -/
theorem choose_small {x p q : ℝ} (hx : x ≠ 0) (hs : p + q = x) (hp : p * q = x) :
    ∃ r : ℝ, (r = p ∨ r = q) ∧ 0 < r ∧ r ≤ 2 ∧ (r - 1) * x = r ^ 2 := by
  have first : (p - 1) * x = p ^ 2 := by linear_combination -p * hs + hp
  have second : (q - 1) * x = q ^ 2 := by linear_combination -q * hs + hp
  have both : (0 < p ∧ p ≤ 2) ∨ (0 < q ∧ q ≤ 2) := by
    by_contra! bad
    obtain ⟨b,c⟩ := bad
    rcases le_or_gt p 0 with b'|b'
    · rcases le_or_gt q 0 with c'|c'
      · exact hx (by nlinarith [mul_nonneg_of_nonpos_of_nonpos b' c'])
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg b' (show 0 ≤ q-1 by linarith [c c'])]
    · rcases le_or_gt q 0 with c'|c'
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg c' (show 0 ≤ p-1 by linarith [b b'])]
      · nlinarith [mul_pos (show 0 < p - 2 by linarith [b b']) (show 0 < q - 2 by linarith [c c']),
          b b', c c']
  rcases both with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨p, Or.inl rfl, a,b,first⟩
  · exact ⟨q, Or.inr rfl, a,b,second⟩

theorem large_label {x p q : ℝ} (hx : 0 < x) (hs : p + q = x) (hp : p * q = x) :
    4 ≤ x := by
  apply (mul_le_mul_iff_left₀ hx).mp
  nlinarith [sq_nonneg (p-q), congrArg (fun a : ℝ => a^2) hs]

theorem small_many {A B C : Finset ℝ} (h0 : 0 ∉ C)
    (pairs : ∀ x ∈ C, ∃ p q : ℝ, (∃ a ∈ A, a + p ∈ B) ∧ (∃ a ∈ A, a + q ∈ B) ∧
        p + q = x ∧ p * q = x) :
    C.card ≤ ((((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card ∧ (∀ x ∈ C, 0 < x → 4 ≤ x) := by
  refine ⟨?_, ?_⟩
  · have step : ∀ x ∈ C, ∃ r ∈ (((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2), (r - 1) * x = r^2 := by
      intro x hx
      obtain ⟨p,q,⟨a,ha,b⟩,⟨c,hc,d⟩,s,h⟩ := pairs x hx
      obtain ⟨r,e,f,g,i⟩ := choose_small (fun eq => h0 (eq ▸ hx)) s h
      refine ⟨r,mem_filter.mpr ⟨?_,f,g⟩,i⟩
      rcases e with rfl|rfl
      · exact mem_image.mpr ⟨(a+r,a),mem_product.mpr ⟨b,ha⟩,by dsimp; ring⟩
      · exact mem_image.mpr ⟨(c+r,c),mem_product.mpr ⟨d,hc⟩,by dsimp; ring⟩
    choose! r hr he using step
    have inj : Set.InjOn r ↑C := by
      intro x hx y hy eq
      have ex := he x hx
      have ey := he y hy
      rw [← eq] at ey
      apply mul_left_cancel₀ (show r x - 1 ≠ 0 by
        intro e
        have : r x = 1 := by linarith
        rw [this] at ex
        norm_num at ex)
      exact ex.trans ey.symm
    exact (card_image_iff.mpr inj).symm.trans_le (card_le_card (image_subset_iff.mpr hr))
  intro x hx xp
  obtain ⟨p,q,_,_,s,h⟩ := pairs x hx
  exact large_label xp s h

/-- The six realised shifts and the anchor account for every row. -/
theorem full_shifts {A C : Finset ℝ} {s : ℝ} {w : ℝ → ℝ}
    (na : A.card = 7) (nc : C.card = 6) (nz : 0 ∉ C)
    (hs : s ∈ A) (ws : w s = s)
    (cover : C ⊆ A.image fun a => w a - a) :
    Set.InjOn (fun a => w a - a) ↑A ∧
    ∀ a ∈ A, a ≠ s → w a - a ∈ C := by
  let f (a : ℝ) := w a - a
  have sub : insert 0 C ⊆ A.image f := by
    apply insert_subset
    · exact mem_image.mpr ⟨s,hs,by simp [f,ws]⟩
    · exact cover
  have card : (insert 0 C).card = A.card := by rw [card_insert_of_notMem nz,nc,na]
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans card.ge)
  have inj : Set.InjOn f ↑A := card_image_iff.mp (eq ▸ card)
  refine ⟨inj,?_⟩
  intro a ha ne
  have mem : f a ∈ insert 0 C := eq.symm ▸ mem_image_of_mem f ha
  rcases mem_insert.mp mem with h|h
  · exact (ne (inj ha hs (by simpa [f,ws] using h))).elim
  · exact h

/-- In a descending matching with six common rows, two arrows cannot cross the same cut. -/
theorem forced {A B S : Finset ℝ} {s x a : ℝ} {w : ℝ → ℝ}
    (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6) (sub : S ⊆ A ∩ B)
    (wb : A.image w = B) (neg : x < 0) (ws : w s = s)
    (bound : ∀ u ∈ A, u ≠ s → w u - u ≤ x)
    (ha : a ∈ A) (hb : a+x ∈ B) (ne : a ≠ s) (ne' : a+x ≠ s) :
    w a - a = x := by
  obtain ⟨c,hc,h⟩ := mem_image.mp (show a+x ∈ A.image w by rw [wb]; exact hb)
  have cs : c ≠ s := fun e => ne' (h.symm.trans (by rw [e,ws]))
  have ac : a ≤ c := by linarith [bound c hc cs]
  rcases ac.eq_or_lt with eq|lt
  · rw [eq]
    linarith
  let U := S.filter fun z => z < a
  let T := B.filter fun z => z < a
  let K := insert c (insert a U)
  have sk : K ⊆ A := by
    refine insert_subset hc (insert_subset ha ?_)
    intro z hz
    exact (mem_inter.mp (sub (mem_filter.mp hz).1)).1
  have kw : K.image w ⊆ T := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨wb ▸ mem_image_of_mem w (sk hr),?_⟩
    rcases mem_insert.mp hr with e|hr
    · rw [e,h]
      linarith
    rcases mem_insert.mp hr with e|hr
    · rw [e]
      linarith [bound a ha ne]
    have l := (mem_filter.mp hr).2
    by_cases e : r = s
    · rw [e,ws]
      exact e ▸ l
    linarith [bound r (sk (mem_insert_of_mem (mem_insert_of_mem hr))) e]
  have bc : S ⊆ B := fun z hz => (mem_inter.mp (sub hz)).2
  have count : T.card ≤ U.card + 1 := by
    have sub' : T ⊆ U ∪ (B \ S) := by
      intro r hr
      obtain ⟨b,l⟩ := mem_filter.mp hr
      by_cases e : r ∈ S
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨e,l⟩))
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨b,e⟩))
    have q := (card_le_card sub').trans (card_union_le _ _)
    rw [card_sdiff_of_subset bc,nb,ns] at q
    exact q
  have inj : Set.InjOn w ↑A := card_image_iff.mp (by rw [wb,nb,na])
  have lo := card_le_card kw
  rw [card_image_iff.mpr (inj.mono (show (↑K : Set ℝ) ⊆ ↑A from sk))] at lo
  have ca : c ∉ insert a U := by simp [U,lt.ne',not_lt.mpr lt.le]
  have au : a ∉ U := by simp [U]
  dsimp [K] at lo
  rw [card_insert_of_notMem ca,card_insert_of_notMem au] at lo
  omega


theorem positive_shift {A B S C : Finset ℝ}
    (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6) (sub : S ⊆ A ∩ B)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card)
    (cover : ∀ s ∈ S, ∃ w : ℝ → ℝ, A.image w = B ∧ w s = s ∧
      C ⊆ A.image fun a => w a - a) : ∃ x ∈ C, 0 < x := by
  have cn : C.Nonempty := card_pos.mp (by omega)
  let x := C.max' cn
  have hx : x ∈ C := max'_mem C cn
  refine ⟨x,hx,?_⟩
  by_contra! n
  have neg : x < 0 := n.lt_of_ne (fun e => nz (e ▸ hx))
  let R := A.filter fun a => a + x ∈ B
  have r : 1 < R.card := lt_of_lt_of_le (by decide : 1 < 3) (rich x hx)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp r
  obtain ⟨aA,ax⟩ := mem_filter.mp ha
  obtain ⟨bA,bx⟩ := mem_filter.mp hb
  let F : Finset ℝ := {a,b,a+x,b+x}
  have fc : F.card ≤ 4 := by
    have l := card_insert_le a ({b,a+x,b+x} : Finset ℝ)
    have m := card_insert_le b ({a+x,b+x} : Finset ℝ)
    have k := card_insert_le (a+x) ({b+x} : Finset ℝ)
    rw [card_singleton] at k
    dsimp [F]
    omega
  obtain ⟨s,hs,out⟩ := not_subset.mp (show ¬ S ⊆ F from fun h => by
    have := card_le_card h
    omega)
  simp only [F,mem_insert,mem_singleton,not_or] at out
  obtain ⟨w,wb,ws,wc⟩ := cover s hs
  obtain ⟨inj,mem⟩ := full_shifts na nc nz (mem_inter.mp (sub hs)).1 ws wc
  have bound : ∀ u ∈ A, u ≠ s → w u - u ≤ x :=
    fun u hu he => le_max' _ _ (mem u hu he)
  have f := forced na nb ns sub wb neg ws bound aA ax (Ne.symm out.1) (Ne.symm out.2.2.1)
  have g := forced na nb ns sub wb neg ws bound bA bx (Ne.symm out.2.1) (Ne.symm out.2.2.2)
  exact ne (inj aA bA (f.trans g.symm))

theorem label_sum {A B S C : Finset ℝ}
    (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6) (sub : S ⊆ A ∩ B)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (cover : ∀ s ∈ S, ∃ w : ℝ → ℝ, A.image w = B ∧ w s = s ∧
      C ⊆ A.image fun a => w a - a) : (∑ x ∈ C, x) = (∑ b ∈ B, b) - ∑ a ∈ A, a := by
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨w,wb,ws,wc⟩ := cover s hs
  let f (a : ℝ) := w a - a
  have sa := (mem_inter.mp (sub hs)).1
  have inj : Set.InjOn f ↑A := (full_shifts na nc nz sa ws wc).1
  have winj : Set.InjOn w ↑A := card_image_iff.mp (by rw [wb,nb,na])
  have eq : insert 0 C = A.image f := by
    refine eq_of_subset_of_card_le (insert_subset ?_ wc) (card_image_le.trans ?_)
    · exact mem_image.mpr ⟨s,sa,by simp [f,ws]⟩
    · rw [na,card_insert_of_notMem nz,nc]
  have id : (∑ x ∈ insert 0 C, x) = ∑ x ∈ C, x := by rw [sum_insert nz,zero_add]
  rw [← id, eq, sum_image inj, ← wb, sum_image winj]
  dsimp only [f]
  rw [sum_sub_distrib]

section
variable {A : Finset ℝ} {x : ℝ}



theorem short_unique (xl : 4 ≤ x) {d e : ℝ}
    (d0 : 0 < d) (d2 : d ≤ 2) (e0 : 0 < e) (e2 : e ≤ 2)
    (h : (fun z : ℝ => (z : AddCircle x)) d = (fun z : ℝ => (z : AddCircle x)) e ∨ (fun z : ℝ => (z : AddCircle x)) d = -(fun z : ℝ => (z : AddCircle x)) e) : d = e := by
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have eq {a b : ℝ} (ha : 0 < a) (ax : a ≤ x) (hb : 0 < b) (bx : b ≤ x)
      (t : (fun z : ℝ => (z : AddCircle x)) a = (fun z : ℝ => (z : AddCircle x)) b) : a = b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := a) (y := b) ⟨ha,by linarith⟩ ⟨hb,by linarith⟩).mp t
  rcases h with h|h
  · exact eq d0 (by linarith) e0 (by linarith) h
  have t : (fun z : ℝ => (z : AddCircle x)) (d+e) = (fun z : ℝ => (z : AddCircle x)) x := by
    change (fun z : ℝ => (z : AddCircle x)) d + (fun z : ℝ => (z : AddCircle x)) e = (x : AddCircle x)
    rw [h,neg_add_cancel,AddCircle.coe_period]
  have : d+e = x := eq (by linarith) (by linarith) (by linarith) le_rfl t
  linarith

theorem pairing {G : Type} [AddCommGroup G] [DecidableEq G] {a b c d : G}
    (ne : a ≠ b) (h : ({a,b} : Finset G) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have m : a ∈ ({c,d} : Finset G) := by rw [← h]; simp
  have n : b ∈ ({c,d} : Finset G) := by rw [← h]; simp
  simp only [mem_insert,mem_singleton] at m n
  grind

theorem classify (xl : 4 ≤ x) (limit : (A.image ((fun z : ℝ => (z : AddCircle x)))).card ≤ 4)
    (many : 6 ≤ ((((A ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card) :
    (A.image ((fun z : ℝ => (z : AddCircle x)))).card = 4 ∧
    ∀ a ∈ A.image ((fun z : ℝ => (z : AddCircle x))), ∀ b ∈ A.image ((fun z : ℝ => (z : AddCircle x))),
      ∀ c ∈ A.image ((fun z : ℝ => (z : AddCircle x))), ∀ d ∈ A.image ((fun z : ℝ => (z : AddCircle x))),
      b - a = d - c → b - a ≠ 0 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let R := A.image ((fun z : ℝ => (z : AddCircle x)))
  let D := (((A ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)
  have rn : R.card ≤ 4 := limit
  have pick : ∀ d ∈ D, ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ b-a = (fun z : ℝ => (z : AddCircle x)) d := by
    intro d hd
    obtain ⟨m,d0,d2⟩ := mem_filter.mp hd
    obtain ⟨⟨b,a⟩,ab,rfl⟩ := mem_image.mp m
    obtain ⟨hb,ha⟩ := mem_product.mp ab
    refine ⟨(fun z : ℝ => (z : AddCircle x)) a,mem_image_of_mem _ ha,(fun z : ℝ => (z : AddCircle x)) b,mem_image_of_mem _ hb,?_,rfl⟩
    intro eq
    have ev : (fun z : ℝ => (z : AddCircle x)) (b-a) = (fun z : ℝ => (z : AddCircle x)) ((b-a)+(b-a)) := by
      change (fun z : ℝ => (z : AddCircle x)) b - (fun z : ℝ => (z : AddCircle x)) a = (fun z : ℝ => (z : AddCircle x)) b - (fun z : ℝ => (z : AddCircle x)) a + ((fun z : ℝ => (z : AddCircle x)) b - (fun z : ℝ => (z : AddCircle x)) a)
      rw [eq,sub_self,add_zero]
    let _ : Fact (0 < x) := ⟨by linarith⟩
    change 0 < b-a at d0
    change b-a ≤ 2 at d2
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := b-a) (y := b-a+(b-a)) ⟨d0,by linarith⟩ ⟨by linarith,by linarith⟩).mp ev
    linarith
  choose! s hs t ht ne val using pick
  let f (d : ℝ) : Finset (AddCircle x) := {s d,t d}
  have inj : Set.InjOn f ↑D := by
    intro d hd e he h
    obtain ⟨_,p,q⟩ := mem_filter.mp (show d ∈ D from hd)
    obtain ⟨_,r,u⟩ := mem_filter.mp (show e ∈ D from he)
    apply short_unique xl p q r u
    rw [← val d hd,← val e he]
    rcases pairing (c := s e) (d := t e) (ne d hd) h with ⟨a,b⟩|⟨a,b⟩
    · left; rw [a,b]
    right; rw [a,b,neg_sub]
  have sub : D.image f ⊆ R.powersetCard 2 := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨insert_subset (hs d hd) (singleton_subset_iff.mpr (ht d hd)),
      card_pair (ne d hd)⟩
  have bound := card_le_card sub
  rw [card_image_iff.mpr inj,card_powersetCard] at bound
  change 6 ≤ D.card at many
  have count : R.card = 4 := by
    by_contra h
    have l := Nat.choose_le_choose 2 (show R.card ≤ 3 by omega)
    have t : Nat.choose 3 2 = 3 := by decide
    omega
  have eq : D.image f = R.powersetCard 2 := by
    apply eq_of_subset_of_card_le sub
    rw [card_powersetCard,count,card_image_iff.mpr inj]
    exact many
  have info {a b : AddCircle x} (ha : a ∈ R) (hb : b ∈ R) (h : b - a ≠ 0) :
      ∃ z ∈ D, f z = {a,b} ∧ (b-a = (fun z : ℝ => (z : AddCircle x)) z ∨ b-a = -(fun z : ℝ => (z : AddCircle x)) z) := by
    have neq : a ≠ b := by intro e; apply h; rw [e,sub_self]
    have m : ({a,b} : Finset (AddCircle x)) ∈ R.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair neq⟩
    rw [← eq] at m
    obtain ⟨z,hz,ez⟩ := mem_image.mp m
    refine ⟨z,hz,ez,?_⟩
    rw [← val z hz]
    rcases pairing (c := a) (d := b) (ne z hz) ez with ⟨p,q⟩|⟨p,q⟩
    · left; rw [p,q]
    right; rw [p,q,neg_sub]
  refine ⟨count,?_⟩
  intro a ha b hb c hc d hd h e
  obtain ⟨z,hz,ez,pz⟩ := info ha hb e
  obtain ⟨w,hw,ew,pw⟩ := info hc hd (by rw [← h]; exact e)
  obtain ⟨_,z0,z2⟩ := mem_filter.mp hz
  obtain ⟨_,w0,w2⟩ := mem_filter.mp hw
  have zw := short_unique xl z0 z2 w0 w2 (by
    rw [h] at pz
    rcases pz with p|p <;> rcases pw with q|q <;> rw [p] at q
    · exact Or.inl q
    · exact Or.inr q
    · exact Or.inr (by rw [← q,neg_neg])
    · exact Or.inl (neg_inj.mp q))
  have pair : ({a,b} : Finset (AddCircle x)) = {c,d} := by rw [← ez,← ew,zw]
  exact pairing (show a ≠ b by intro t; apply e; rw [t,sub_self]) pair

theorem half_values {x y : ℝ} (xp : 0 < x) (yn : y ≠ 0) (hy : |y| ≤ x)
    (h : (fun z : ℝ => (z : AddCircle x)) y = -(fun z : ℝ => (z : AddCircle x)) y) : y ∈ ({x,-x,x/2,-x/2} : Finset ℝ) := by
  have e : ((↑(y+y) : AddCircle x)) = 0 := eq_neg_iff_add_eq_zero.mp h
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := x)).mp e
  rw [zsmul_eq_mul] at hk
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  have kl : (-2 : ℤ) ≤ k := by
    have q : (-2 : ℝ) ≤ k := (mul_le_mul_iff_left₀ xp).mp (by linarith)
    exact_mod_cast q
  have kh : k ≤ (2 : ℤ) := by
    have q : (k : ℝ) ≤ 2 := (mul_le_mul_iff_left₀ xp).mp (by linarith)
    exact_mod_cast q
  simp only [mem_insert,mem_singleton]
  interval_cases k <;> norm_num at hk
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact (yn (by linarith)).elim
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inl (by linarith)

/-- The residue count cannot be four on eight or fewer points if each
point starts a shift with at least three occurrences. -/
theorem five_residues {C : Finset ℝ}
    (n : A.card ≤ 8) (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ A).card)
    (live : ∀ a ∈ A, ∃ y : ℝ, y ≠ 0 ∧ a+y ∈ A ∧
      3 ≤ (A.filter fun z => z+y ∈ A).card)
    (xl : 4 ≤ x) (bound : ∀ y ∈ C, |y| ≤ x) (many : 6 ≤ ((((A ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card) :
    5 ≤ (A.image ((fun z : ℝ => (z : AddCircle x)))).card := by
  by_contra! bad
  have low : (A.image ((fun z : ℝ => (z : AddCircle x)))).card ≤ 4 := by omega
  obtain ⟨cnt,unique⟩ := classify xl low many
  let R := A.image ((fun z : ℝ => (z : AddCircle x)))
  let B := fun t => A.filter fun z => (fun z : ℝ => (z : AddCircle x)) z = t
  have shift (a y : ℝ) : (fun z : ℝ => (z : AddCircle x)) (a+y) - (fun z : ℝ => (z : AddCircle x)) a = (fun z : ℝ => (z : AddCircle x)) y := by
    change (fun z : ℝ => (z : AddCircle x)) a + (fun z : ℝ => (z : AddCircle x)) y - (fun z : ℝ => (z : AddCircle x)) a = (fun z : ℝ => (z : AddCircle x)) y
    abel
  have twos : ∀ t ∈ R, 2 ≤ (B t).card := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    by_contra! one
    have only (z : ℝ) (hz : z ∈ A) (e : (fun z : ℝ => (z : AddCircle x)) z = (fun z : ℝ => (z : AddCircle x)) a) : z = a := by
      by_contra ne
      have sub : ({z,a} : Finset ℝ) ⊆ B ((fun z : ℝ => (z : AddCircle x)) a) :=
        insert_subset (mem_filter.mpr ⟨hz,e⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,rfl⟩))
      have q := card_le_card sub
      rw [card_pair ne] at q
      exact (not_le_of_gt one) q
    obtain ⟨y,yn,ay,yr⟩ := live a ha
    have ne : (fun z : ℝ => (z : AddCircle x)) (a+y) - (fun z : ℝ => (z : AddCircle x)) a ≠ 0 := by
      intro eq
      have h := only _ ay (sub_eq_zero.mp eq)
      exact yn (by linarith)
    have two : (A.filter fun z => z+y ∈ A) ⊆ ({a,a-y} : Finset ℝ) := by
      intro z hz
      obtain ⟨za,zy⟩ := mem_filter.mp hz
      have pair := unique _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ ay)
        _ (mem_image_of_mem _ za) _ (mem_image_of_mem _ zy)
        ((shift a y).trans (shift z y).symm) ne
      rcases pair with ⟨h,_⟩|⟨h,_⟩
      · exact mem_insert.mpr (Or.inl (only _ za h.symm))
      have q := only _ zy h.symm
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by linarith)))
    have h := (card_le_card two).trans card_le_two
    omega
  have all : ∀ y ∈ C, (fun z : ℝ => (z : AddCircle x)) y = -(fun z : ℝ => (z : AddCircle x)) y := by
    intro y hy
    by_contra ne
    let K := A.filter fun z => z+y ∈ A
    have kr : 3 ≤ K.card := rich y hy
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨za,zy⟩ := mem_filter.mp ha
    have non : (fun z : ℝ => (z : AddCircle x)) (a+y) - (fun z : ℝ => (z : AddCircle x)) a ≠ 0 := by
      rw [shift]
      intro e
      apply ne
      rw [e,neg_zero]
    have sub : K ⊆ B ((fun z : ℝ => (z : AddCircle x)) a) := by
      intro z hz
      obtain ⟨p,q⟩ := mem_filter.mp hz
      have pair := unique _ (mem_image_of_mem _ za) _ (mem_image_of_mem _ zy)
        _ (mem_image_of_mem _ p) _ (mem_image_of_mem _ q)
        ((shift a y).trans (shift z y).symm) non
      refine mem_filter.mpr ⟨p,?_⟩
      rcases pair with h|⟨h,k⟩
      · exact h.1.symm
      apply (ne ?_).elim
      calc
        (fun z : ℝ => (z : AddCircle x)) y = (fun z : ℝ => (z : AddCircle x)) (a+y) - (fun z : ℝ => (z : AddCircle x)) a := (shift _ _).symm
        _ = (fun z : ℝ => (z : AddCircle x)) z - (fun z : ℝ => (z : AddCircle x)) (z+y) := congrArg₂ (· - ·) k h
        _ = -((fun z : ℝ => (z : AddCircle x)) (z+y) - (fun z : ℝ => (z : AddCircle x)) z) := (neg_sub _ _).symm
        _ = -(fun z : ℝ => (z : AddCircle x)) y := by rw [shift]
    have big : 2 < (B ((fun z : ℝ => (z : AddCircle x)) a)).card := lt_of_lt_of_le (by decide : 2 < 3)
      (kr.trans (card_le_card sub))
    have q := sum_lt_sum twos ⟨(fun z : ℝ => (z : AddCircle x)) a,mem_image_of_mem _ za,big⟩
    have part : A.card = ∑ t ∈ R, (B t).card :=
      card_eq_sum_card_fiberwise (show Set.MapsTo ((fun z : ℝ => (z : AddCircle x))) ↑A ↑R from fun _ h => mem_image_of_mem _ h)
    change R.card = 4 at cnt
    rw [← part,sum_const,smul_eq_mul,cnt] at q
    omega
  have sub : C ⊆ ({x,-x,x/2,-x/2} : Finset ℝ) := fun y hy =>
    half_values (by linarith) (fun e => nz (e ▸ hy)) (bound y hy) (all y hy)
  have q := (card_le_card sub).trans card_le_four
  omega
end

section
theorem top_bound {U : Finset ℝ} {x : ℝ} (xp : 0 < x) :
    (U.image ((fun z : ℝ => (z : AddCircle x)))).card + (U.filter fun a => a+x ∈ U).card ≤ U.card := by
  let K := U.filter fun a => a+x ∈ U
  have sub : U.image ((fun z : ℝ => (z : AddCircle x))) ⊆ (U \ K).image ((fun z : ℝ => (z : AddCircle x))) := by
    intro t ht
    obtain ⟨a,ha,e⟩ := mem_image.mp ht
    let R := U.filter fun b => (fun z : ℝ => (z : AddCircle x)) b = t
    have ne : R.Nonempty := ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
    let b := R.max' ne
    have hb : b ∈ R := max'_mem R ne
    obtain ⟨bU,be⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨bU,?_⟩,be⟩
    intro h
    have step : b+x ∈ R := mem_filter.mpr ⟨(mem_filter.mp h).2,
      (show (fun z : ℝ => (z : AddCircle x)) (b+x) = (fun z : ℝ => (z : AddCircle x)) b from AddCircle.coe_add_period _ _).trans be⟩
    have le : b+x ≤ b := le_max' R (b+x) step
    linarith
  have q := (card_le_card sub).trans card_image_le
  have ks : K ⊆ U := filter_subset _ _
  have count := card_le_card ks
  rw [card_sdiff_of_subset ks] at q
  change (U.image ((fun z : ℝ => (z : AddCircle x)))).card + K.card ≤ U.card
  omega

theorem max_profile {A B S C : Finset ℝ}
    (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6) (sub : S ⊆ A ∩ B)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ x ∈ C, 3 ≤ (A.filter fun a => a+x ∈ B).card)
    (cover : ∀ s ∈ S, ∃ w : ℝ → ℝ, A.image w = B ∧ w s = s ∧
      C ⊆ A.image fun a => w a - a)
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ ((((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card) :
    (A ∪ B).card = 8 ∧ ∃ c ∈ C, (∀ y ∈ C, |y| ≤ |c|) ∧ 4 ≤ |c| ∧
      ((A ∪ B).image ((fun z : ℝ => (z : AddCircle |c|)))).card = 5 ∧
      ((A ∪ B).filter fun a => a + |c| ∈ A ∪ B).card = 3 := by
  let U := A ∪ B
  have count := card_union_add_card_inter A B
  have inter := card_le_card sub
  have n : U.card ≤ 8 := by dsimp [U]; omega
  have largeU : 6 ≤ ((((U ×ˢ U).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card := by
    refine many.trans (card_le_card ?_)
    intro d hd
    obtain ⟨p,q⟩ := mem_filter.mp hd
    obtain ⟨⟨b,a⟩,ab,rfl⟩ := mem_image.mp p
    obtain ⟨hb,ha⟩ := mem_product.mp ab
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(b,a),mem_product.mpr
      ⟨mem_union_right _ hb,mem_union_left _ ha⟩,rfl⟩,q⟩
  have richU : ∀ y ∈ C, 3 ≤ (U.filter fun a => a+y ∈ U).card := by
    intro y hy
    refine (rich y hy).trans (card_le_card ?_)
    intro a ha
    obtain ⟨p,q⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_union_left _ p,mem_union_right _ q⟩
  have flip : ∀ y ∈ C, 3 ≤ (U.filter fun a => a+(-y) ∈ U).card := by
    intro y hy
    apply (richU y hy).trans
    apply card_le_card_of_injOn (fun a => a+y)
    · intro a ha
      obtain ⟨p,q⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨q,by change a+y + -y ∈ U; rw [add_neg_cancel_right]; exact p⟩
    intro a _ b _ h
    exact add_right_cancel h
  have live : ∀ a ∈ U, ∃ y : ℝ, y ≠ 0 ∧ a+y ∈ U ∧
      3 ≤ (U.filter fun z => z+y ∈ U).card := by
    intro a ha
    obtain ⟨s,hs,h⟩ := not_subset.mp (show ¬ S ⊆ {a} from fun e => by
      have q := card_le_card e
      rw [card_singleton] at q
      omega)
    have ne : a ≠ s := fun e => h (mem_singleton.mpr e.symm)
    obtain ⟨w,wb,ws,wc⟩ := cover s hs
    have tr := (full_shifts na nc nz (mem_inter.mp (sub hs)).1 ws wc).2
    rcases mem_union.mp ha with p|p
    · have y := tr a p ne
      refine ⟨w a-a,fun e => nz (e ▸ y),?_,richU _ y⟩
      rw [show a+(w a-a) = w a by ring]
      exact mem_union_right _ (wb ▸ mem_image_of_mem _ p)
    obtain ⟨b,hb,eq⟩ := mem_image.mp (show a ∈ A.image w by rw [wb];exact p)
    have bs : b ≠ s := fun e => ne (eq.symm.trans (by rw [e,ws]))
    have y := tr b hb bs
    rw [eq] at y
    refine ⟨-(a-b),neg_ne_zero.mpr (fun e => nz (e ▸ y)),?_,flip _ y⟩
    rw [show a + -(a-b) = b by ring]
    exact mem_union_left _ hb
  obtain ⟨p,hp,pp⟩ := positive_shift na nb ns sub nc nz rich cover
  let T := C.image fun z => |z|
  have nt : T.Nonempty := ⟨|p|,mem_image_of_mem _ hp⟩
  obtain ⟨c,hc,eq⟩ := mem_image.mp (show T.max' nt ∈ T from max'_mem T nt)
  change |c| = T.max' nt at eq
  have top (y : ℝ) (hy : y ∈ C) : |y| ≤ |c| :=
    (le_max' T |y| (mem_image_of_mem _ hy)).trans eq.ge
  have xl := (large p hp pp).trans ((le_abs_self p).trans (top p hp))
  have lo := five_residues n nc nz richU live xl top largeU
  have hi := top_bound (U := U) (x := |c|) (by linarith)
  have hits : 3 ≤ (U.filter fun a => a + |c| ∈ U).card := by
    rcases le_or_gt 0 c with e|e
    · rw [abs_of_nonneg e]
      exact richU _ hc
    rw [abs_of_neg e]
    exact flip _ hc
  refine ⟨?_,c,hc,top,xl,?_,?_⟩
  · change U.card = 8
    omega
  · change (U.image ((fun z : ℝ => (z : AddCircle |c|)))).card = 5
    omega
  · change (U.filter fun a => a + |c| ∈ U).card = 3
    omega
end

theorem reduce_H1 (h : ∀ A B S C : Finset ℝ, A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card) →
    (∀ s ∈ S, ∃ w : ℝ → ℝ, A.image w = B ∧ w s = s ∧
      C ⊆ A.image fun a => w a - a) →
    (∀ x ∈ C, 0 < x → 4 ≤ x) → 6 ≤ ((((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2)).card → False) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A B S C na nb ns sub nc nz rich cover H hn pairs
  let u : ℝ → ℝ := fun x => x / H
  have inj : Function.Injective u := fun _ _ e => (div_left_inj' hn).mp e
  have card (T : Finset ℝ) : (T.image u).card = T.card := card_image_of_injective T inj
  have iv (x : ℝ) : u x * H = x := div_mul_cancel₀ x hn
  have z : 0 ∉ C.image u := by
    intro mem
    obtain ⟨x,hx,e⟩ := mem_image.mp mem
    have eq := iv x
    rw [e,zero_mul] at eq
    exact nz (eq.symm ▸ hx)
  have norm : ∀ x ∈ C.image u, ∃ p q : ℝ, (∃ a ∈ A.image u, a+p ∈ B.image u) ∧
      (∃ a ∈ A.image u, a+q ∈ B.image u) ∧ p+q = x ∧ p*q = x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q,⟨a,ha,hb⟩,⟨b,hc,hd⟩,hs,hp⟩ := pairs y hy
    refine ⟨u p,u q,⟨u a,mem_image_of_mem _ ha,mem_image.mpr ⟨a+p,hb,add_div _ _ _⟩⟩,
      ⟨u b,mem_image_of_mem _ hc,mem_image.mpr ⟨b+q,hd,add_div _ _ _⟩⟩,?_,?_⟩
    · rw [← hs]
      exact (add_div _ _ _).symm
    · dsimp [u]
      field_simp
      nlinarith
  obtain ⟨many,large⟩ := small_many z norm
  rw [card,nc] at many
  refine h (A.image u) (B.image u) (S.image u) (C.image u)
    ((card A).trans na) ((card B).trans nb) ((card S).trans ns) ?_
    ((card C).trans nc) z ?_ ?_ large many
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_inter.mp (sub hs)
    exact mem_inter.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply (rich y hy).trans
    rw [← card (A.filter fun a => a+y ∈ B)]
    apply card_le_card
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,c⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ b,mem_image.mpr ⟨a+y,c,add_div _ _ _⟩⟩
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨w,wb,ws,wc⟩ := cover s hs
  refine ⟨fun a => u (w (a*H)),?_,by change u (w (u s*H)) = u s; rw [iv,ws],?_⟩
  · rw [image_image,← wb,image_image]
    exact image_congr (fun a _ => by simp only [Function.comp_apply,iv])
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (wc ht)
  exact mem_image.mpr ⟨u a,mem_image_of_mem _ ha,by change u (w (u a*H)) - u a = u (w a - a); rw [iv]; exact (sub_div _ _ _).symm⟩

end
end Audit

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h k
  apply Audit.reduce_H1
  intro A B S C na nb ns sub nc nz rich cover large many
  have pos := Audit.positive_shift na nb ns sub nc nz rich cover
  obtain ⟨eq,profile⟩ := Audit.max_profile na nb ns sub nc nz rich cover large many
  have sum := Audit.label_sum na nb ns sub nc nz cover
  by_cases bound : (C.filter fun x => 0 < x).card ≤ 2
  · exact h A B S C eq na nb ns sub nc nz rich bound pos sum large many profile
  exact k A B S C eq na nb ns sub nc nz rich (by omega) sum large many profile

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
