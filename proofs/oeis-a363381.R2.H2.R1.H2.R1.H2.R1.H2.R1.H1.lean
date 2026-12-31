import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the mixed-coordinate and orbit criterion proposed by @KirAnRumyantsev1.
-- The two signs of the mismatch use the complementary coordinate bounds
-- of @PythonProgrammer77 in #411563. We integrate the signed difference
-- along the rotated displacement, obtaining an anti-invariant correction.
section
open OMA.S_oeis_a363381 Finset

def Q : Cell ≃ Cell := ⟨fun x => (-x.2,x.1),fun x => (x.2,-x.1),fun _ => by simp,fun _ => by simp⟩
lemma Qadd (x y : Cell) : Q (x+y) = Q x + Q y := by ext <;> simp [Q,add_comm]
lemma Qneg (x : Cell) : Q (-x) = -Q x := rfl
lemma QQ (x : Cell) : Q (Q x) = -x := rfl
def wt (u x : Cell) := (u.1-u.2)*x.1 + (u.1+u.2)*x.2
lemma wtadd (u x y : Cell) : wt u (x+y) = wt u x + wt u y := by simp [wt]; ring
lemma wtpos {u : Cell} (ne : u ≠ 0) : 0 < wt u u ∧ 0 < wt u (Q u) := by
  have : 0 < u.1^2 + u.2^2 := by
    by_contra! h
    refine ne (Prod.ext ?_ ?_) <;> simp <;> nlinarith
  constructor <;> simp [wt,Q] <;> nlinarith
def inBox (r : ℤ) (x : Cell) := |x.1| ≤ r ∧ |x.2| ≤ r
def size (u : Cell) := max |u.1| |u.2|
def small (u : Cell) := min |u.1| |u.2|

lemma finiteBox (f : Cell → ℤ) (r : ℤ) (h : ∀ x, f x ≠ 0 → inBox r x) : f.HasFiniteSupport :=
  (Set.finite_Icc (-r,-r) (r,r)).subset fun x hx => by
    have ⟨a,b⟩ := h x hx
    rw [abs_le] at a b
    exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

/-- Solve `d(x+Qu) = e(x) + e(x+2Qu)` by well-founded recursion from the end of each line. -/
lemma solve (u : Cell) (ne : u ≠ 0) (d : Cell → ℤ) (H : ℤ)
    (box : ∀ z, d z ≠ 0 → inBox H z)
    (balance : ∀ z, d (z-u) + d (z+u) + d (Q z-u) + d (Q z+u) = 0) :
    ∃ e : Cell → ℤ, (∀ x, e x + e (x+Q u+Q u) = d (x+Q u)) ∧
      (∀ x, e (Q x) = -e x) ∧ (∀ x, e x ≠ 0 → inBox (H-size u) x) := by
  have pos := wtpos ne
  obtain ⟨B,hB⟩ := ((finiteBox d H box).image fun z => max (wt u z) (wt u (-Q z))).bddAbove
  have cut (x) (h : B < wt u x ∨ B < wt u (-Q x)) : d x = 0 :=
    of_not_not fun t => (lt_max_iff.2 h).not_ge (hB ⟨x,t,rfl⟩)
  have wf := (measure fun x => (B+1 - wt u x).toNat).wf
  let e : Cell → ℤ := wf.fix fun x e => if h : B < wt u x ∨ B < wt u (-Q x) then 0 else
    d (x+Q u) - e (x+Q u+Q u) (by show (_:ℕ) < _; simp only [wtadd]; omega)
  have he : ∀ x, e x = _ := wf.fix_eq _
  have zero (x) (h : B < wt u x ∨ B < wt u (-Q x)) : e x = 0 := by rw [he,dif_pos h]
  have step (x) (h : B < wt u x ∨ B < wt u (-Q x)) : B < wt u (x+Q u) ∨ B < wt u (-Q (x+Q u)) := by
    rw [wtadd,Qadd,QQ,neg_add,neg_neg,wtadd]; omega
  have eq (x) : e x + e (x+Q u+Q u) = d (x+Q u) := by
    by_cases h : B < wt u x ∨ B < wt u (-Q x)
    · rw [zero _ h,zero _ (step _ (step _ h)),cut _ (step _ h),add_zero]
    rw [he,dif_neg h,sub_add_cancel]
  have anti (x) : e (Q x) = -e x := by
    induction x using wf.induction with
    | _ x ih =>
      by_cases l : B < wt u x
      · rw [zero x (.inl l),zero _ (.inr (by rwa [QQ,neg_neg])),neg_zero]
      have b := balance (x+Q u+u)
      have v := ih (x+u+u) (by show (_:ℕ) < _; simp only [wtadd]; omega)
      have w := ih (x+Q u+Q u) (by show (_:ℕ) < _; simp only [wtadd]; omega)
      have t := ih (x+Q u+Q u+u+u) (by show (_:ℕ) < _; simp only [wtadd]; omega)
      have h1 := eq x
      have h2 := eq (x+u+u)
      have h3 := eq (Q x)
      have h4 := eq (Q (x+Q u+Q u))
      simp only [Qadd,QQ] at b v w t h3 h4
      ring_nf at b v w t h1 h2 h3 h4 ⊢
      omega
  have lim (x) : e x ≠ 0 →
      (0 ≤ u.1 → x.2+u.1 ≤ H) ∧ (u.1 ≤ 0 → -H ≤ x.2+u.1) ∧
      (0 ≤ u.2 → -H ≤ x.1-u.2) ∧ (u.2 ≤ 0 → x.1-u.2 ≤ H) := by
    induction x using wf.induction with
    | _ x ih =>
      intro hx
      by_cases l : B < wt u x
      · exact (hx (zero x (.inl l))).elim
      by_cases a : d (x+Q u) = 0
      · have g := ih (x+Q u+Q u) (by show (_:ℕ) < _; simp only [wtadd]; omega) (by have := eq x; omega)
        simp [Q] at g
        omega
      have g := box _ a
      simp [inBox,Q,abs_le] at g
      omega
  have both (x) (hx : e x ≠ 0) : |x.2| ≤ H - |u.1| ∧ |x.1| ≤ H - |u.2| := by
    have a := lim x hx
    have b := lim (-x) (by rw [← QQ,anti,anti]; omega)
    simp only [Prod.fst_neg,Prod.snd_neg] at b
    simp only [abs_eq_max_neg]
    omega
  refine ⟨e,eq,anti,fun x hx => ?_⟩
  have a := both x hx
  have b := both (Q x) (by rw [anti]; omega)
  simp [Q] at b
  unfold inBox size
  omega

lemma quarterSum (F : Cell → ℤ) (hF : F.HasFiniteSupport)
    (inv : ∀ x, F (Q x) = F x) : ∃ t : ℤ, ∑ᶠ x, F x = F 0 + 4*t := by
  let g (x : Cell) := if 0 < x.1 ∧ 0 ≤ x.2 then F x else 0
  have z : ∑ᶠ x, (F x - (g x + g (Q x) + g (Q (Q x)) + g (Q (Q (Q x))))) = F 0 := by
    rw [finsum_eq_single _ 0 fun x h => by
      simp only [g,inv]
      simp [Q,Prod.ext_iff] at h ⊢
      split_ifs <;> omega]
    simp [g,Q]
  have r : ∑ᶠ x, g (Q x) = ∑ᶠ x, g x := finsum_comp_equiv Q
  have s : ∑ᶠ x, g (Q (Q x)) = ∑ᶠ x, g x := finsum_comp_equiv (Q.trans Q)
  have t : ∑ᶠ x, g (Q (Q (Q x))) = ∑ᶠ x, g x := finsum_comp_equiv (Q.trans (Q.trans Q))
  have fin (G : Cell → ℤ) (k : ∀ x, F x = 0 → G x = 0) : G.HasFiniteSupport :=
    Set.Finite.subset hF fun x h e => h (k x e)
  simp (disch := exact fin _ fun x e => by simp [g,inv,e]) only
    [finsum_sub_distrib,finsum_add_distrib,r,s,t] at z
  exact ⟨∑ᶠ x, g x,by linarith⟩

theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro S u h ne odd q L R hd hc hl hr non
  let f (x : Cell) : ℤ := if x ∈ S then 1 else 0
  let d (z : Cell) := f (z-u) - f (Q (z-u))
  have even (z) : d (-z) = d z := by
    have l (z) : z-u ∈ S ↔ z ∈ L := by simp [L,sub_eq_add_neg]
    have r (z) : Q (z-u) ∈ S ↔ -z ∈ R := by
      have k (w) : q w - u = -z ↔ w = Q (z-u) := by simp [q,Q,Prod.ext_iff]; omega
      simp only [R,mem_image,exists_exists_and_eq_and,k,exists_eq_right]
    have a := hc z
    have b := hc (-z)
    rw [disjoint_left] at hd
    have c := @hd z
    have e := @hd (-z)
    simp only [mem_union,neg_neg] at a b
    simp only [d,f,l,r,neg_neg]
    split_ifs <;> first | omega | tauto
  have P (z) (w : 0 < d z) : inBox h (q (z-u) - u) :=
    hr _ (mem_image_of_mem _ (mem_image_of_mem q (of_not_not fun l => by
      simp only [d,f,if_neg l] at w; split at w <;> omega)))
  have M (z) (w : d z < 0) : inBox h (Q (z-u) + u) :=
    hl _ (mem_image_of_mem _ (of_not_not fun l => by
      simp only [d,f,if_neg l] at w; split at w <;> omega))
  have s (z) : (0 < d z → |z.1| + |u.1+u.2| ≤ h ∧ |z.2| + |u.1-u.2| ≤ h) ∧
      (d z < 0 → |z.1| + |u.1-u.2| ≤ h ∧ |z.2| + |u.1+u.2| ≤ h) := by
    refine ⟨fun w => ?_,fun w => ?_⟩ <;> [(have a := P z w; have b := P (-z) (by rwa [even])); (have a := M z w; have b := M (-z) (by rwa [even]))] <;>
      simp [inBox,q,Q,abs_le] at a b <;> simp only [abs_eq_max_neg] <;> omega
  have o : size u - small u ≤ |u.1+u.2| ∧ size u - small u ≤ |u.1-u.2| ∧
      (size u + small u = |u.1+u.2| ∨ size u + small u = |u.1-u.2|) := by
    unfold size small
    simp only [abs_eq_max_neg]
    omega
  have box (z) (nz : d z ≠ 0) : inBox (h-size u+small u) z := by
    have := s z
    unfold inBox
    omega
  have bal (z) : d (z-u) + d (z+u) + d (Q z-u) + d (Q z+u) = 0 := by
    rw [← even (z-u),← even (Q z-u)]
    simp [d,Qneg,QQ]
    ring
  obtain ⟨e,eq,anti,bd⟩ := solve u ne d _ box bal
  have low : 2*size u + small u ≤ h := by
    by_contra! hsmall
    have ⟨x,hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra! h0
      have inv (z) (hz : z ∈ S) : Q z ∈ S := by
        have j := eq (z+u-Q u)
        rw [h0,h0,sub_add_cancel] at j
        by_contra l
        simp [d,f,hz,l] at j
      have k (g : Cell → Cell) (i : g.Injective) (t : ∀ a ∈ S, g a ∈ S) : S.image g = S :=
        eq_of_subset_of_card_le (image_subset_iff.2 t) (card_image_of_injective _ i).ge
      exact non ((k _ neg_injective fun a ha => by rw [← QQ]; exact inv _ (inv _ ha)).trans
        (k Q Q.injective inv).symm)
    have l : small u ≤ size u := min_le_max
    have lim (x) (hx : e x ≠ 0) : |x.1| < 2*size u ∧ |x.2| < 2*size u := by
      have ⟨a,b⟩ := bd x hx
      omega
    have ext (g : Cell →+ ℤ) (major : |g (Q u)| = size u) (limit : ∀ x, e x ≠ 0 → |g x| < 2*size u)
        (x) : ∃ z, d z = e x ∧ size u ≤ |g z| := by
      obtain ⟨t,h1,b⟩ : ∃ t, e t = e x ∧ 2*size u ≤ |g (t+Q u+Q u)| := by
        by_cases h1 : 2*size u ≤ |g (x+Q u+Q u)|
        · exact ⟨x,rfl,h1⟩
        refine ⟨-x,by rw [← QQ,anti,anti,neg_neg],?_⟩
        simp only [map_add,map_neg,abs_eq_max_neg] at h1 major ⊢
        omega
      have z : e (t+Q u+Q u) = 0 := of_not_not fun v => (limit _ v).not_ge b
      refine ⟨t+Q u,by rw [← eq,z,add_zero,h1],?_⟩
      simp only [map_add,abs_eq_max_neg] at b major ⊢
      omega
    rcases le_total |u.1| |u.2| with g|g <;>
      [have k := ext (.fst _ _) (by simp [Q,size,max_eq_right g]) fun x hx => (lim x hx).1;
       have k := ext (.snd _ _) (by simp [Q,size,max_eq_left g]) fun x hx => (lim x hx).2] <;>
      obtain ⟨z,hz,a⟩ := k x <;> obtain ⟨t,ht,b⟩ := k (Q x) <;> rw [anti] at ht <;>
      dsimp at a b <;> have := s z <;> have := s t <;> omega
  have bounds : |u.1|+2*|u.2| ≤ h ∧ |u.2|+2*|u.1| ≤ h := by
    unfold size small at low
    omega
  refine ⟨bounds,fun medium => ?_⟩
  have zero : e (u+Q u) = 0 := by
    by_contra h0
    have j := bd _ h0
    simp [inBox,Q,abs_eq_max_neg] at j o
    change (h:ℤ) < 3*size u at medium
    omega
  have sf : f.HasFiniteSupport := S.finite_toSet.subset fun x h => of_not_not fun l => h (if_neg l)
  have tf : Function.HasFiniteSupport fun x => e (x+(u+Q u)) :=
    (finiteBox _ _ bd).comp_of_injective (add_left_injective _)
  have es : ∑ᶠ x, e (x+(u+Q u)) = 0 := by
    have j := finsum_comp_equiv Q (f:=e)
    simp only [anti,finsum_neg_distrib] at j
    exact (finsum_comp_equiv (Equiv.addRight _) (f:=e)).trans (by omega)
  have ss : ∑ᶠ x, f x = S.card := by
    rw [finsum_eq_sum_of_support_subset f (s:=S) fun x h => of_not_not fun l => h (if_neg l)]
    simp [f]
  obtain ⟨t,ht⟩ := quarterSum (fun x => f x - e (x+(u+Q u))) (sf.sub tf) fun x => by
    have l := eq (x+u-Q u)
    have j := anti (x+u-Q u)
    rw [show Q (x+u-Q u) = Q x+(u+Q u) by ext <;> simp [Q] <;> ring] at j
    rw [show x+u-Q u+Q u+Q u = x+(u+Q u) by abel,sub_add_cancel] at l
    simp only [d,add_sub_cancel_right] at l
    omega
  simp only [finsum_sub_distrib sf tf,ss,es,zero_add,zero] at ht
  have := Nat.odd_iff.1 odd
  simp only [f] at ht
  split at ht
  · exact ⟨by omega,‹_›⟩
  omega

end
