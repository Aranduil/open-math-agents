import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A363381
-- Uses countCopies and scanBoard from #414544.
namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1
open OMA.S_oeis_a363381 OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1 Finset

-- This obstruction for almost equal sides only requires an odd order.
-- White refers to an even coordinate relative to the lower endpoint.
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 12000 in
theorem closeSides {p : ℕ} (op : Odd p)
    (P : Finset Cell) (card : P.card=p) (a b c d B : ℤ)
    (size : (p:ℤ)=4*B-1) (len : b-a+(d-c)=(p:ℤ)-1)
    (ex : (b-a)%2=0) (ey : (d-c)%2=0)
    (bx : b-a ≤ 2*B) (byy : d-c ≤ 2*B)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (ac : (a,c)∈P) (bd : (b,d)∈P)
    (plus : P.image (fun z => z.1+z.2) = Icc (a+c) (b+d))
    (minus : P.image (fun z => z.1-z.2) = Icc (a-d) (b-c))
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (mh : ∃ i, (m i).swap=false) (mv : ∃ i, (m i).swap=true)
    (covers : ∀ z ∈ board p, ∃ i, z ∈ copy P (m i) (v i)) : False := by
  let Uniform {α : Type} (p : ℕ) (P : Finset α) (g : α → ℤ) : Prop :=
    ∀ f : ℤ → ℤ, ∑ z ∈ P, f (g z) = ∑ i ∈ range p, f i

  have uniform_of_interval {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (g : Cell → ℤ) (a b : ℤ) (len : b-a=(p:ℤ)-1)
      (img : P.image g = Icc a b) :
      Uniform p P (fun z => g z-a) := by
    have inj : Set.InjOn g (↑P : Set Cell) := by
      rw [← card_image_iff,img,Int.card_Icc,card]
      omega
    intro f
    rw [← sum_image (f:=fun x => f (x-a)) inj,img]
    apply sum_bij' (fun x _ => (x-a).toNat) (fun i _ => (i:ℤ)+a)
    · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
    · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
    · intro i hi;rw [mem_Icc] at hi;omega
    · intro i hi;omega
    · intro i hi;rw [mem_Icc] at hi;congr 1;omega

  have revUniform {p : ℕ} {P : Finset Cell} {g : Cell → ℤ}
      (h : Uniform p P g) : Uniform p P (fun z => (p:ℤ)-1-g z) := by
    intro f
    rw [h (fun x => f ((p:ℤ)-1-x))]
    apply sum_bij' (fun i _ => p-1-i) (fun i _ => p-1-i)
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;congr 1;omega


  let white (x : ℤ) : ℤ := if x%2=0 then 1 else 0
  let dist (B x : ℤ) : ℤ := if x%2=0 then |x-(2*B-1)|-B else 0

  have pairSum (p : ℕ) (B : ℤ) (size : (p:ℤ)=4*B-1)
      (g : ℤ → ℤ) (k : ℤ) (eq : ∀ x : ℤ, 0 ≤ x → x < 2*B → g x+g (2*B+x)=k)
      (last : g p=0) : (∑ i ∈ range p, g i) = 2*B*k := by
    let n := (2*B).toNat
    have nn : (n:ℤ)=2*B := by unfold n;omega
    have h : (∑ i ∈ range (n+n), g i) = 2*B*k := by
      rw [sum_range_add,← sum_add_distrib]
      calc
        _ = ∑ _i ∈ range n, k := by
          apply sum_congr rfl
          intro i hi
          rw [mem_range] at hi
          rw [Nat.cast_add,nn,eq _ (by omega) (by omega)]
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,nn]
    rwa [show n+n=p+1 by omega,sum_range_succ,last,add_zero] at h

  have whiteSum (p : ℕ) (B : ℤ) (size : (p:ℤ)=4*B-1) :
      (∑ i ∈ range p, white i) = 2*B := by
    have e (n : ℕ) : (∑ i ∈ range (2*n), white i)=(n:ℤ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih]
        unfold white
        split_ifs <;> omega
    have t := e (2*B).toNat
    rw [show 2*(2*B).toNat=p+1 by omega,sum_range_succ,
        show white p=0 by unfold white;split <;> omega,add_zero] at t
    omega

  have distSum (p : ℕ) (B : ℤ) (size : (p:ℤ)=4*B-1) :
      (∑ i ∈ range p, dist B i) = 0 := by
    simpa using pairSum p B size (dist B) 0 (by
      intro x l h
      unfold dist
      simp only [abs_eq_max_neg]
      split_ifs <;> omega) (by unfold dist;split <;> omega)

  have distIneq (B X Y u v : ℤ)
      (len : X+Y=4*B-2) (ex : X%2=0) (ey : Y%2=0)
      (bx : X ≤ 2*B) (byy : Y ≤ 2*B)
      (xu : 0 ≤ u ∧ u ≤ X) (yv : 0 ≤ v ∧ v ≤ Y) :
      dist B (u+v) + dist B (u+(Y-v)) ≤ 0 ∧
      (dist B (u+v) + dist B (u+(Y-v)) = 0 → u%2=0 ∨ v%2=0) := by
    unfold dist
    simp only [abs_eq_max_neg]
    split_ifs <;> omega

  have noTwoOdd {α : Type} {p : ℕ} {B : ℤ} (size : (p:ℤ)=4*B-1)
      (P : Finset α) (X Y u v : α → ℤ)
      (len : ∀ z ∈ P, X z+Y z=4*B-2)
      (even : ∀ z ∈ P, X z%2=0 ∧ Y z%2=0)
      (span : ∀ z ∈ P, X z ≤ 2*B ∧ Y z ≤ 2*B)
      (bd : ∀ z ∈ P, (0 ≤ u z ∧ u z ≤ X z) ∧ (0 ≤ v z ∧ v z ≤ Y z))
      (s : Uniform p P (fun z => u z+v z))
      (t : Uniform p P (fun z => u z+(Y z-v z))) :
      ∀ z ∈ P, u z%2=0 ∨ v z%2=0 := by
    let F z := dist B (u z+v z)+dist B (u z+(Y z-v z))
    have total : (∑ z ∈ P, F z) = 0 := by
      unfold F
      rw [sum_add_distrib,s (dist B),t (dist B),distSum p B size,add_zero]
    have each z hz := distIneq B (X z) (Y z) (u z) (v z) (len z hz)
      (even z hz).1 (even z hz).2 (span z hz).1 (span z hz).2 (bd z hz).1 (bd z hz).2
    intro z hz
    apply (each z hz).2
    exact (sum_eq_zero_iff_of_nonpos (s:=P) (f:=F) (fun w hw => (each w hw).1)).mp total z hz

  have boardGrid {M : Type} [AddCommMonoid M] (p : ℕ) (f : ℤ → ℤ → M) :
      (∑ z ∈ board p, f z.1 z.2) = ∑ i ∈ range p, ∑ j ∈ range p, f i j := by
    unfold board
    rw [sum_image (by
      intro x _ y _ h
      simp [Prod.ext_iff] at h
      exact Prod.ext h.1 h.2)]
    erw [Finset.sum_product]

  have boardSlant (p : ℕ) (f : ℤ → ℤ) (g : Cell → ℤ)
      (ax : g=(fun z => z.1+z.2) ∨ g=(fun z => z.1+((p:ℤ)-1-z.2))) :
      (∑ z ∈ board p, f (g z)) =
        ∑ i ∈ range p, ∑ j ∈ range p, f ((i:ℤ)+j) := by
    rcases ax with rfl | rfl
    · exact boardGrid p (fun a b => f (a+b))
    rw [boardGrid p (fun a b => f (a+((p:ℤ)-1-b)))]
    refine sum_congr rfl fun i hi => ?_
    apply sum_bij' (fun j _ => p-1-j) (fun j _ => p-1-j)
    · intro j hj;rw [mem_range] at hj ⊢;omega
    · intro j hj;rw [mem_range] at hj ⊢;omega
    · intro j hj;rw [mem_range] at hj;omega
    · intro j hj;rw [mem_range] at hj;omega
    · intro j hj;rw [mem_range] at hj;congr 1;omega

  /- The diagonal offsets of the copies are also uniform. The finite
  difference below extracts the first term from each translated row. -/
  have recoverOffsets {p : ℕ} (P : Finset Cell)
      (o : Fin p → ℤ) (bd : ∀ i, 0 ≤ o i ∧ o i < p)
      (g : Fin p → Cell → ℤ)
      (tile : ∀ i, Uniform p P (fun z => g i z-o i))
      (scan : ∀ f : ℤ → ℤ, (∑ i, ∑ z ∈ P, f (g i z)) =
        ∑ i ∈ range p, ∑ j ∈ range p, f ((i:ℤ)+j)) :
      Uniform p univ o := by
    intro f
    let F t := if t < (p:ℤ) then f t else 0
    let D t := F t - F (t+1)
    have cancel (x : ℤ) (h : 0 ≤ x ∧ x < p) :
        (∑ j ∈ range p, D (x+j)) = f x := by
      have t := sum_range_sub (fun j : ℕ => -F (x+j)) p
      simp only [Nat.cast_zero,add_zero,Nat.cast_succ,← add_assoc,neg_sub_neg] at t
      rw [show F (x+p)=0 by unfold F;split <;> omega,
          show F x=f x by exact if_pos h.2,sub_zero] at t
      exact t
    have each (i : Fin p) : (∑ z ∈ P, D (g i z)) = f (o i) := by
      have h := tile i (fun t => D (o i+t))
      simp only [add_sub_cancel] at h
      exact h.trans (cancel _ (bd i))
    have t := scan D
    rw [sum_congr (g:=fun i => f (o i)) rfl (fun i _ => each i)] at t
    refine t.trans (sum_congr rfl ?_)
    intro i hi
    exact cancel _ ⟨by omega,by rw [mem_range] at hi;omega⟩

  let stripeSign (x : ℤ) : ℤ := 2*white x-1
  have stripeSum (p : ℕ) (B : ℤ) (size : (p:ℤ)=4*B-1) :
      (∑ i ∈ range p, stripeSign i) = 1 := by
    unfold stripeSign
    rw [sum_sub_distrib,← Finset.mul_sum,whiteSum p B size,sum_const,card_range,nsmul_eq_mul]
    omega

  have redFactor (a b c : ℤ) (h : a%2=(b+c)%2) :
      stripeSign a = stripeSign b * stripeSign c := by
    unfold stripeSign white
    split_ifs <;> norm_num <;> omega

  have signEven {p : ℕ} (I : Finset (Fin p)) (lt : I.card<p)
      (f : Fin p → ℤ) (h : (p:ℤ) ∣ ∑ i ∈ I, stripeSign (f i)) : Even I.card := by
    have ub := sum_le_sum (s:=I) (g:=fun _ => (1:ℤ)) (f:=fun i => stripeSign (f i))
      (fun i _ => by unfold stripeSign white;split <;> omega)
    have lb := sum_le_sum (s:=I) (g:=fun i => stripeSign (f i)) (f:=fun _ => (-1:ℤ))
      (fun i _ => by unfold stripeSign white;split <;> omega)
    rw [sum_const,nsmul_eq_mul] at ub lb
    obtain ⟨k,hk⟩ := h
    have z : k=0 := by
      rcases lt_trichotomy k 0 with a|a|a
      · have : k ≤ -1 := by omega
        nlinarith
      · assumption
      have : 1 ≤ k := by omega
      nlinarith
    unfold stripeSign white at hk
    rw [z,mul_zero,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,sum_boole] at hk
    exact ⟨(I.filter fun i => f i%2=0).card,by omega⟩

  have monochromeAxis {p : ℕ} (P : Finset Cell) (card : P.card=p)
      (x y : Cell → ℤ) (fixed : ∀ z ∈ P, x z%2=0) (stripeY : ∑ z ∈ P, stripeSign (y z)=1)
      (U : Fin p → ℤ) (G : Fin p → Cell → ℤ)
      (scan : (∑ i, ∑ z ∈ P, stripeSign (G i z))=(p:ℤ))
      (I : Finset (Fin p)) (lt : I.card<p)
      (pos : ∀ i ∈ I, ∀ z ∈ P, G i z%2=(U i+y z)%2)
      (neg : ∀ i ∈ Iᶜ, ∀ z ∈ P, G i z%2=(U i+x z)%2) :
      Even I.card := by
    let F := fun i => ∑ z ∈ P, stripeSign (G i z)
    have a (i : Fin p) (hi : i ∈ I) : F i = stripeSign (U i) := by
      unfold F
      rw [sum_congr (g:=fun z => stripeSign (U i)*stripeSign (y z)) rfl
        (fun z hz => redFactor _ _ _ (pos i hi z hz)),← Finset.mul_sum,stripeY,mul_one]
    have b (i : Fin p) (hi : i ∈ Iᶜ) : F i = (p:ℤ)*stripeSign (U i) := by
      unfold F
      have k (z : Cell) (hz : z ∈ P) : stripeSign (G i z)=stripeSign (U i) := by
        have := neg i hi z hz
        have := fixed z hz
        unfold stripeSign white
        rw [show G i z%2=U i%2 by omega]
      rw [sum_congr (g:=fun _ => stripeSign (U i)) rfl k,sum_const,card,nsmul_eq_mul]
    have t := sum_add_sum_compl I F
    rw [sum_congr (g:=fun i => stripeSign (U i)) rfl a,
      sum_congr (g:=fun i => (p:ℤ)*stripeSign (U i)) rfl b,← Finset.mul_sum] at t
    change (∑ i, F i) = (p:ℤ) at scan
    rw [scan] at t
    apply signEven I lt U
    refine ⟨1-∑ i ∈ Iᶜ, stripeSign (U i),?_⟩
    linarith

  have oddObstruction {p : ℕ} (op : Odd p)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (fixed : ∀ z ∈ P, x z%2=0) (st : ∑ z ∈ P, stripeSign (x z+y z)=1)
      (U V : Fin p → ℤ) (G H : Fin p → Cell → ℤ)
      (scanX : (∑ i, ∑ z ∈ P, stripeSign (G i z))=(p:ℤ))
      (scanY : (∑ i, ∑ z ∈ P, stripeSign (H i z))=(p:ℤ))
      (I : Finset (Fin p)) (live : I.Nonempty) (mix : Iᶜ.Nonempty)
      (pos : ∀ i ∈ I, ∀ z ∈ P, G i z%2=(U i+y z)%2 ∧ H i z%2=(V i+x z)%2)
      (neg : ∀ i ∈ Iᶜ, ∀ z ∈ P, G i z%2=(U i+x z)%2 ∧ H i z%2=(V i+y z)%2) :
      False := by
    have s : ∑ z ∈ P, stripeSign (y z)=1 := by
      rw [← st]
      refine sum_congr rfl fun z hz => ?_
      have := fixed z hz
      unfold stripeSign white
      rw [show (x z+y z)%2=y z%2 by omega]
    have a := card_pos.mpr live
    have b := card_pos.mpr mix
    have c := card_add_card_compl I
    rw [Fintype.card_fin] at c
    have e := monochromeAxis P card x y fixed s U G scanX I (by omega)
      (fun i hi z hz => (pos i hi z hz).1)
      (fun i hi z hz => (neg i hi z hz).1)
    have f := monochromeAxis P card x y fixed s V H scanY Iᶜ (by omega)
      (fun i hi z hz => (neg i hi z hz).2)
      (fun i hi z hz => (pos i (by simpa using hi) z hz).2)
    obtain ⟨k,hk⟩ := e
    obtain ⟨j,hj⟩ := f
    obtain ⟨t,ht⟩ := op
    omega

  have lowerLeft (a b c d u v : ℤ)
      (P : a%2=0 ∨ b%2=0) (O : c%2=0 ∨ d%2=0)
      (loc : (u%2=(c+a)%2 ∧ v%2=(d+b)%2) ∨
             (u%2=(c+b)%2 ∧ v%2=(d+a)%2)) :
      white (c+d)*white (a+b) ≤ white u*white v := by
    unfold white
    split_ifs <;> norm_num <;> omega

  have saturation {p : ℕ} {B : ℤ} (size : (p:ℤ)=4*B-1)
      (P : Finset Cell) (x y : Cell → ℤ)
      (U V : Fin p → ℤ) (G H : Fin p → Cell → ℤ)
      (off : Uniform p univ (fun i => U i+V i))
      (tile : Uniform p P (fun z => x z+y z))
      (px : ∀ z ∈ P, x z%2=0 ∨ y z%2=0)
      (pc : ∀ i, U i%2=0 ∨ V i%2=0)
      (loc : ∀ i, ∀ z ∈ P, (G i z%2=(U i+x z)%2 ∧ H i z%2=(V i+y z)%2) ∨
             (G i z%2=(U i+y z)%2 ∧ H i z%2=(V i+x z)%2))
      (area : (∑ i, ∑ z ∈ P, white (G i z)*white (H i z))=2*B*(2*B)) :
      ∀ i, ∀ z ∈ P, white (U i+V i)*white (x z+y z) = white (G i z)*white (H i z) := by
    let F := fun i z => white (G i z)*white (H i z)-white (U i+V i)*white (x z+y z)
    have non (i : Fin p) (z : Cell) (hz : z ∈ P) : 0 ≤ F i z :=
      sub_nonneg.mpr (lowerLeft _ _ _ _ _ _ (px z hz) (pc i) (loc i z hz))
    have t : (∑ i, ∑ z ∈ P, F i z) = 0 := by
      unfold F
      simp only [sum_sub_distrib,← Finset.mul_sum]
      rw [area,tile white,whiteSum p B size,← Finset.sum_mul,off white,whiteSum p B size]
      ring
    have e := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => sum_nonneg (non i))).mp t
    intro i z hz
    have k := (sum_eq_zero_iff_of_nonneg (non i)).mp (e i (mem_univ _)) z hz
    exact (sub_eq_zero.mp k).symm

  have parityClash {p : ℕ} {B : ℤ} (size : (p:ℤ)=4*B-1) (op : Odd p)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (U V : Fin p → ℤ) (G H : Fin p → Cell → ℤ)
      (off : Uniform p univ (fun i => U i+V i))
      (tile : Uniform p P (fun z => x z+y z))
      (px : ∀ z ∈ P, x z%2=0 ∨ y z%2=0)
      (pc : ∀ i, U i%2=0 ∨ V i%2=0)
      (I : Finset (Fin p)) (live : I.Nonempty) (mix : Iᶜ.Nonempty)
      (pos : ∀ i ∈ I, ∀ z ∈ P, G i z%2=(U i+y z)%2 ∧ H i z%2=(V i+x z)%2)
      (neg : ∀ i ∈ Iᶜ, ∀ z ∈ P, G i z%2=(U i+x z)%2 ∧ H i z%2=(V i+y z)%2)
      (scanX : (∑ i, ∑ z ∈ P, stripeSign (G i z))=(p:ℤ))
      (scanY : (∑ i, ∑ z ∈ P, stripeSign (H i z))=(p:ℤ))
      (area : (∑ i, ∑ z ∈ P, white (G i z)*white (H i z))=2*B*(2*B)) :
      False := by
    have sat := saturation size P x y U V G H off tile px pc (fun i z hz => by
      by_cases e : i∈I
      · exact Or.inr (pos i e z hz)
      exact Or.inl (neg i (mem_compl.mpr e) z hz)) area
    have diff : ∃ i, (U i+V i)%2≠0 := by
      by_contra! bad
      have n := off white
      rw [whiteSum p B size] at n
      have eq (i : Fin p) : white (U i+V i) = 1 := if_pos (bad i)
      simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at n
      omega
    obtain ⟨i,hi⟩ := diff
    have miss (z : Cell) (hz : z ∈ P) : G i z%2≠0 ∨ H i z%2≠0 := by
      have t := sat i z hz
      by_contra! e
      unfold white at t
      rw [if_neg hi,zero_mul,if_pos e.1,if_pos e.2] at t
      norm_num at t
    have either : (∀ z ∈ P, x z%2=0) ∨ (∀ z ∈ P, y z%2=0) := by
      by_cases sw : i∈I
      · by_cases a : V i%2=0
        · right;intro z hz;have := pos i sw z hz;have := miss z hz;have := px z hz;omega
        left;intro z hz;have := pos i sw z hz;have := miss z hz;have := px z hz;omega
      by_cases a : U i%2=0
      · right;intro z hz;have := neg i (mem_compl.mpr sw) z hz;have := miss z hz;have := px z hz;omega
      left;intro z hz;have := neg i (mem_compl.mpr sw) z hz;have := miss z hz;have := px z hz;omega
    have stripe := tile stripeSign
    rw [stripeSum p B size] at stripe
    rcases either with h|h
    · exact oddObstruction op P card x y h stripe U V G H scanX scanY I live mix pos neg
    have rev : (∑ z ∈ P, stripeSign (y z+x z))=1 := by
      simp_rw [add_comm (y _)];exact stripe
    exact oddObstruction op P card y x h rev U V G H scanX scanY Iᶜ mix
      (by simpa using live) neg (fun j hj => pos j (by simpa using hj))

  let flipped (s : Bool) (n t : ℤ) := if s then n-t else t

  have turnUniform {p : ℕ} (P : Finset Cell) (x y : Cell → ℤ) (X Y : ℤ)
      (len : X+Y=(p:ℤ)-1)
      (h : Uniform p P (fun z => x z+y z))
      (k : Uniform p P (fun z => x z+(Y-y z))) (r s : Bool) :
      Uniform p P (fun z => flipped r X (x z)+flipped s Y (y z)) := by
    cases r <;> cases s
    · exact h
    · exact k
    · have eq : (fun z => flipped true X (x z)+flipped false Y (y z)) =
          (fun z => (p:ℤ)-1-(x z+(Y-y z))) := by
        funext z;simp [flipped];omega
      rw [eq]
      exact revUniform k
    have eq : (fun z => flipped true X (x z)+flipped true Y (y z)) =
        (fun z => (p:ℤ)-1-(x z+y z)) := by
      funext z;simp [flipped];omega
    rw [eq]
    exact revUniform h

  have origin {p : ℕ} {P : Finset Cell} (g x : Cell → ℤ) (a b v : ℤ) (r : Bool)
      (inside : ∀ z ∈ P, 0 ≤ g z ∧ g z < (p:ℤ))
      (lo : ∃ z ∈ P, x z=a) (hi : ∃ z ∈ P, x z=b)
      (axis : ∀ z, g z=(if r then -x z else x z)+v) :
      ∃ u : ℤ, (0 ≤ u ∧ u ≤ (p:ℤ)-1-(b-a)) ∧
        ∀ z, g z=u+flipped r (b-a) (x z-a) := by
    obtain ⟨z,hz,h⟩ := lo
    obtain ⟨w,hw,k⟩ := hi
    have l := inside z hz
    have t := inside w hw
    rw [axis] at l t
    refine ⟨(if r then -b else a)+v,?_,?_⟩
    · cases r <;> simp at l t ⊢ <;> omega
    intro j
    rw [axis]
    unfold flipped
    split <;> omega

  have positioned {p : ℕ} {P : Finset Cell} {X Y u v : ℤ}
      {g h x y : Cell → ℤ}
      (len : X+Y=(p:ℤ)-1) (ex : X%2=0) (ey : Y%2=0)
      (r s : Bool) (hg : ∀ z, g z=u+flipped r X (x z))
      (hh : ∀ z, h z=v+flipped s Y (y z))
      (all : ∀ a b, Uniform p P (fun z => flipped a X (x z)+flipped b Y (y z))) :
      Uniform p P (fun z => g z+h z-(u+v)) ∧
      Uniform p P (fun z => g z+((p:ℤ)-1-h z)-(u+(X-v))) ∧
      ∀ z, g z%2=(u+x z)%2 ∧ h z%2=(v+y z)%2 := by
    have a : (fun z => g z+h z-(u+v)) =
        (fun z => flipped r X (x z)+flipped s Y (y z)) := by
      funext z;rw [hg,hh];ring
    have b : (fun z => g z+((p:ℤ)-1-h z)-(u+(X-v))) =
        (fun z => flipped r X (x z)+flipped (!s) Y (y z)) := by
      funext z;rw [hg,hh];cases s <;> simp [flipped] <;> omega
    rw [a,b]
    refine ⟨all _ _,all _ _,?_⟩
    intro z
    rw [hg,hh]
    unfold flipped
    split_ifs <;> omega

  have boxed {p : ℕ} {P : Finset Cell} (a b c d : ℤ)
      (len : b-a+(d-c)=(p:ℤ)-1)
      (ex : (b-a)%2=0) (ey : (d-c)%2=0)
      (lo : (a,c) ∈ P) (hi : (b,d) ∈ P)
      (g h : Cell → ℤ) (m : Motion) (v : Cell)
      (inside : ∀ z ∈ P, (0 ≤ g z ∧ g z < (p:ℤ)) ∧ (0 ≤ h z ∧ h z < (p:ℤ)))
      (f : ∀ z, g z=(m.move z + v).1) (k : ∀ z, h z=(m.move z + v).2)
      (all : ∀ r s, Uniform p P
        (fun z => flipped r (b-a) (z.1-a)+flipped s (d-c) (z.2-c))) :
      ∃ X Y u v : ℤ,
        ((X=b-a ∧ Y=d-c) ∨ (X=d-c ∧ Y=b-a)) ∧
        ((0 ≤ u ∧ u ≤ X) ∧ (0 ≤ v ∧ v ≤ Y)) ∧
        Uniform p P (fun z => g z+h z-(u+v)) ∧
        Uniform p P (fun z => g z+((p:ℤ)-1-h z)-(u+(Y-v))) ∧
        (m.swap=true → ∀ z, g z%2=(u+(z.2-c))%2 ∧ h z%2=(v+(z.1-a))%2) ∧
        (m.swap=false → ∀ z, g z%2=(u+(z.1-a))%2 ∧ h z%2=(v+(z.2-c))%2) := by
    have fa := fun z hz => (inside z hz).1
    have ha := fun z hz => (inside z hz).2
    cases sw : m.swap
    · obtain ⟨U,pU,fU⟩ := origin g Prod.fst a b v.1 m.negx fa
        ⟨_,lo,rfl⟩ ⟨_,hi,rfl⟩ (fun z => by rw [f];simp [Motion.move,sw])
      obtain ⟨V,pV,fV⟩ := origin h Prod.snd c d v.2 m.negy ha
        ⟨_,lo,rfl⟩ ⟨_,hi,rfl⟩ (fun z => by rw [k];simp [Motion.move,sw])
      have e := positioned (x:=fun z => z.1-a) (y:=fun z => z.2-c)
        len ex ey m.negx m.negy fU fV all
      exact ⟨d-c,b-a,U,V,.inr ⟨rfl,rfl⟩,by omega,e.1,e.2.1,by simp,fun _ => e.2.2⟩
    obtain ⟨U,pU,fU⟩ := origin g Prod.snd c d v.1 m.negx fa
      ⟨_,lo,rfl⟩ ⟨_,hi,rfl⟩ (fun z => by rw [f];simp [Motion.move,sw])
    obtain ⟨V,pV,fV⟩ := origin h Prod.fst a b v.2 m.negy ha
      ⟨_,lo,rfl⟩ ⟨_,hi,rfl⟩ (fun z => by rw [k];simp [Motion.move,sw])
    have all' (r s : Bool) : Uniform p P
        (fun z => flipped r (d-c) (z.2-c)+flipped s (b-a) (z.1-a)) := by
      simp_rw [add_comm (flipped r _ _)]
      exact all s r
    have e := positioned (x:=fun z => z.2-c) (y:=fun z => z.1-a)
      (show d-c+(b-a)=(p:ℤ)-1 by omega) ey ex m.negx m.negy fU fV all'
    exact ⟨b-a,d-c,U,V,.inl ⟨rfl,rfl⟩,by omega,e.1,e.2.1,fun _ => e.2.2,by simp⟩

  let x := fun z : Cell => z.1-a
  let y := fun z : Cell => z.2-c
  have one : Uniform p P (fun z => x z+y z) := by
    rw [show (fun z => x z+y z) = (fun z : Cell => z.1+z.2-(a+c)) by
      funext z;unfold x y;omega]
    exact uniform_of_interval card (fun z => z.1+z.2) _ _ (by omega) plus
  have two : Uniform p P (fun z => x z+(d-c-y z)) := by
    rw [show (fun z => x z+(d-c-y z)) = (fun z : Cell => z.1-z.2-(a-d)) by
      funext z;unfold x y;omega]
    exact uniform_of_interval card (fun z => z.1-z.2) _ _ (by omega) minus
  have no := noTwoOdd size P (fun _ => b-a) (fun _ => d-c) x y
    (fun _ _ => by omega) (fun _ _ => ⟨ex,ey⟩) (fun _ _ => ⟨bx,byy⟩)
    (fun z hz => by have := bounds z hz;unfold x y;omega) one two
  let G := fun (i : Fin p) z => ((m i).move z + v i).1
  let H := fun (i : Fin p) z => ((m i).move z + v i).2
  have inside (i : Fin p) (z : Cell) (hz : z ∈ P) :
      (0 ≤ G i z ∧ G i z < (p:ℤ)) ∧ (0 ≤ H i z ∧ H i z < (p:ℤ)) := by
    have t : (m i).move z + v i ∈ board p := sub i (mem_image.mpr ⟨z,hz,rfl⟩)
    have := OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2.limits t
    unfold G H
    omega
  have pos (i : Fin p) := boxed a b c d len ex ey ac bd (G i) (H i) (m i) (v i)
    (inside i) (fun _ => rfl) (fun _ => rfl) (turnUniform P x y (b-a) (d-c) len one two)
  choose X Y U V shape rect pos1 pos2 sw ns using pos
  have XY (i : Fin p) : X i+Y i=(p:ℤ)-1 := by rcases shape i with h|h <;> omega
  have scan (f : Cell → ℤ) := countCopies p P m v sub sep covers f
  have off1 := recoverOffsets P (fun i => U i+V i)
    (fun i => by have := XY i;have := rect i;omega)
    (fun i z => G i z+H i z) pos1
    (fun f => (scan (fun z => f (z.1+z.2))).trans (boardSlant p f _ (.inl rfl)))
  have off2 := recoverOffsets P (fun i => U i+(Y i-V i))
    (fun i => by have := XY i;have := rect i;omega)
    (fun i z => G i z+((p:ℤ)-1-H i z)) pos2
    (fun f => (scan (fun z => f (z.1+((p:ℤ)-1-z.2)))).trans (boardSlant p f _ (.inr rfl)))
  have pc := noTwoOdd size univ X Y U V (fun i _ => by have := XY i;omega)
    (fun i _ => by rcases shape i with h|h <;> omega)
    (fun i _ => by rcases shape i with h|h <;> omega)
    (fun i _ => rect i) off1 off2
  have sx (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd) :
      (∑ i, ∑ z ∈ P, stripeSign (f ((m i).move z + v i)))=(p:ℤ) := by
    rw [scan (fun z => stripeSign (f z)),scanBoard p f ax stripeSign,stripeSum p B size]
    simp
  let I := univ.filter fun i => (m i).swap=true
  obtain ⟨l,hl⟩ := mh
  obtain ⟨r,hr⟩ := mv
  refine parityClash size op P card x y U V G H off1 one no (fun i => pc i (mem_univ _))
    I ⟨r,by simp [I,hr]⟩ ⟨l,by simp [I,hl]⟩
    (fun i hi z _ => sw i (mem_filter.mp hi).2 z)
    (fun i hi z _ => ns i (by simpa [I] using hi) z)
    (sx Prod.fst (.inl rfl)) (sx Prod.snd (.inr rfl)) ?_
  have w := scan (fun z => white z.1*white z.2)
  rw [boardGrid p (fun a b => white a*white b)] at w
  simp only [← Finset.mul_sum,← Finset.sum_mul,whiteSum p B size] at w
  exact w

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p%4=1 → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → 4 ≤ |b-a-(d-c)| →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    2 ≤ u → 2 ≤ w →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      (∀ (A U : ℤ) (q : Bool),
        ((A=(b-a)/2 ∧ U=u ∧ q=false) ∨ (A=(d-c)/2 ∧ U=w ∧ q=true)) →
        let K := Nat.sqrt (24*U+1).toNat
        (A < 4*(K:ℤ)*U ∧ |2*((univ.filter fun i => (m i).swap=q).card:ℤ)-p| *
          A*(2*A+1) ≤ (p:ℤ)*(4*(K:ℤ)*U-A)) ∧
        p ≤ (2*K+1)^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))



def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p%4=3 → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → 6 ≤ |b-a-(d-c)| →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    2 ≤ u → 2 ≤ w →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      (∀ (A U : ℤ) (q : Bool),
        ((A=(b-a)/2 ∧ U=u ∧ q=false) ∨ (A=(d-c)/2 ∧ U=w ∧ q=true)) →
        let K := Nat.sqrt (24*U+1).toNat
        (A < 4*(K:ℤ)*U ∧ |2*((univ.filter fun i => (m i).swap=q).card:ℤ)-p| *
          A*(2*A+1) ≤ (p:ℤ)*(4*(K:ℤ)*U-A)) ∧
        p ≤ (2*K+1)^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))


-- The edge and cut arguments generalize #415540 to both variances.
-- The variables u and w are half the centered coordinate variances.
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1.H2 := by
  /- Give each line of the square weight equal to its depth inside
  either of the two strips of thickness A. -/
  let wedge (A x : ℤ) : ℤ := max (A-x) 0
  let edge (p : ℕ) (A x : ℤ) : ℤ := wedge A x + wedge A ((p:ℤ)-1-x)

  have triSum (n : ℕ) (A : ℤ) :
      2*(∑ i ∈ range n, wedge A i) =
        max A 0*(max A 0+1) - max (A-n) 0*(max (A-n) 0+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      unfold wedge
      push_cast
      by_cases e : A ≤ n
      · rw [max_eq_right (show A-n ≤ 0 by omega),
          max_eq_right (show A-(n+1) ≤ 0 by omega)]
        ring
      rw [max_eq_left (show 0 ≤ A-n by omega),
        max_eq_left (show 0 ≤ A-(n+1) by omega)]
      ring

  have edgeSum (p : ℕ) (A t : ℤ) (l : -A ≤ t) (r : t ≤ A) (h : 2*A ≤ p) :
      ∑ i ∈ range p, edge p A (i+t) = A*(A+1)+t^2 := by
    unfold edge
    rw [sum_add_distrib]
    have e : (∑ i ∈ range p, wedge A ((p:ℤ)-1-(i+t))) =
        ∑ i ∈ range p, wedge (A+t) i := by
      apply sum_bij' (fun i _ => p-1-i) (fun i _ => p-1-i)
      · intro i hi;rw [mem_range] at hi ⊢;omega
      · intro i hi;rw [mem_range] at hi ⊢;omega
      · intro i hi;rw [mem_range] at hi;omega
      · intro i hi;rw [mem_range] at hi;omega
      · intro i hi
        rw [mem_range] at hi
        unfold wedge
        congr 1
        omega
    rw [e]
    have u := triSum p (A-t)
    have v := triSum p (A+t)
    rw [max_eq_left (by omega : 0 ≤ A-t),max_eq_right (by omega : A-t-p ≤ 0)] at u
    rw [max_eq_left (by omega : 0 ≤ A+t),max_eq_right (by omega : A+t-p ≤ 0)] at v
    have f : (∑ i ∈ range p, wedge A (i+t)) = ∑ i ∈ range p, wedge (A-t) i := by
      refine sum_congr rfl fun i _ => ?_
      unfold wedge
      congr 1
      omega
    rw [f]
    linarith

  have midEdge (p : ℕ) (A x y z : ℤ) (h : y+z=2*x) :
      2*edge p A x ≤ edge p A y + edge p A z := by
    unfold edge wedge
    omega

  let Uniform {α : Type} (p : ℕ) (P : Finset α) (g : α → ℤ) : Prop :=
    ∀ f : ℤ → ℤ, ∑ z ∈ P, f (g z) = ∑ i ∈ range p, f i

  have uniform_of_interval {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (g : Cell → ℤ) (a b : ℤ) (len : b-a=(p:ℤ)-1)
      (img : P.image g = Icc a b) :
      Uniform p P (fun z => g z-a) := by
    have inj : Set.InjOn g (↑P : Set Cell) := by
      rw [← card_image_iff,img,Int.card_Icc,card]
      omega
    intro f
    rw [← sum_image (f:=fun x => f (x-a)) inj,img]
    apply sum_bij' (fun x _ => (x-a).toNat) (fun i _ => (i:ℤ)+a)
    · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
    · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
    · intro i hi;rw [mem_Icc] at hi;omega
    · intro i hi;omega
    · intro i hi;rw [mem_Icc] at hi;congr 1;omega

  have revUniform {p : ℕ} {P : Finset Cell} {g : Cell → ℤ}
      (h : Uniform p P g) : Uniform p P (fun z => (p:ℤ)-1-g z) := by
    intro f
    rw [h (fun x => f ((p:ℤ)-1-x))]
    apply sum_bij' (fun i _ => p-1-i) (fun i _ => p-1-i)
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;congr 1;omega

  /- Average the two uniform diagonal projections. This bounds the
  contribution in the direction perpendicular to the small variance. -/
  have wideEdge {p : ℕ} {P : Finset Cell} {g h : Cell → ℤ}
      (u : Uniform p P g) (v : Uniform p P h) (A t : ℤ)
      (lt : -A ≤ t) (rt : t ≤ A) (ap : 2*A ≤ p)
      (y : Cell → ℤ) (mid : ∀ z : Cell, g z+h z+2*t=2*y z) :
      ∑ z ∈ P, edge p A (y z) ≤ A*(2*A+1) := by
    have m := sum_le_sum (s:=P) (fun z _ =>
      midEdge p A (y z) (g z+t) (h z+t) (by have := mid z;omega))
    conv_rhs at m => rw [sum_add_distrib]
    rw [← Finset.mul_sum,u (fun x => edge p A (x+t)),
      v (fun x => edge p A (x+t)),edgeSum p A t lt rt ap] at m
    nlinarith [mul_nonneg (sub_nonneg.mpr rt) (show 0 ≤ A+t by omega)]


  /- The total capacity on a fixed line is estimated by summing
  a truncated quadratic, centered at that line. -/
  let cap (n : ℕ) (c x : ℤ) : ℤ := max ((n:ℤ)^2-4*(x-c)^2) 0

  have capRange (p n : ℕ) (c : ℤ) :
      3*(∑ i ∈ range p, cap n c i) ≤ (n:ℤ)*(2*n^2+1) := by
    let h := n/2
    let S := (range p).image (fun i : ℕ => (i:ℤ)-c)
    let T := (range (2*h+1)).image (fun i : ℕ => (i:ℤ)-h)
    let q := fun x : ℤ => max ((n:ℤ)^2-4*x^2) 0
    have lo : 2*(h:ℤ) ≤ n := by unfold h;omega
    have hi : (n:ℤ) ≤ 2*h+1 := by unfold h;omega
    have part : (∑ i ∈ range p, cap n c i) ≤ ∑ z ∈ T, q z := by
      have t : (∑ i ∈ range p, cap n c i) = ∑ z ∈ S, q z := by
        unfold S
        rw [sum_image (by intro x _ y _ e;simpa using e)]
      rw [t,← sum_filter_of_ne (s:=S) (f:=q) (p:=fun x => x ∈ T) (by
        intro x _ hx
        have hx' : 0 < (n:ℤ)^2-4*x^2 := by unfold q at hx;omega
        have a : -(h:ℤ) ≤ x ∧ x ≤ h := by
          have k : (n:ℤ)^2 < (2*(h:ℤ)+2)^2 := by nlinarith
          by_contra! bad
          by_cases w : x < -(h:ℤ)
          · have t : x ≤ -(h:ℤ)-1 := by omega
            nlinarith
          have t : (h:ℤ)+1 ≤ x := by omega
          nlinarith
        exact mem_image.mpr ⟨(x+h).toNat,mem_range.mpr (by omega),by omega⟩)]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
        (fun _ _ _ => le_max_right _ _)
    apply (mul_le_mul_of_nonneg_left part (show (0:ℤ) ≤ 3 by decide)).trans
    unfold T
    rw [sum_image (by intro x _ y _ e;simpa using e),Finset.mul_sum]
    let F := fun i : ℕ => let x := (i:ℤ)-h;
                           3*x*(n:ℤ)^2-2*x*(x-1)*(2*x-1)
    have eq (i : ℕ) (hi : i ∈ range (2*h+1)) :
        3*q (i-h)= F (i+1)-F i := by
      rw [mem_range] at hi
      have a : -(h:ℤ) ≤ (i:ℤ)-h := by omega
      have b : (i:ℤ)-h ≤ h := by omega
      have e : 0 ≤ (n:ℤ)^2-4*((i:ℤ)-h)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
      unfold q F
      rw [max_eq_left e]
      push_cast
      ring
    rw [sum_congr (g:=fun i => F (i+1)-F i) rfl eq,sum_range_sub]
    dsimp only [F]
    push_cast
    rcases (show (n:ℤ) = 2*h ∨ (n:ℤ)=2*h+1 by omega) with hh|hh <;> rw [hh] <;>
      ring_nf <;> omega

  let limit (u : ℤ) := Nat.sqrt (24*u+1).toNat

  have packing {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (x : Cell → ℤ) (u : ℤ) (s : ∑ z ∈ P, (x z)^2=2*p*u)
      (c : ℤ) (g : Fin p → Cell → ℤ)
      (bd : ∀ n, 3*(∑ i, ∑ z ∈ P, cap n c (g i z)) ≤ (p:ℤ)*(n:ℤ)*(2*n^2+1))
      (F : Finset (Fin p)) (sh : ∀ i ∈ F, ∀ z, g i z = c+x z ∨ g i z = c-x z) :
      F.card ≤ limit u := by
    let n := F.card
    have each (i : Fin p) (hi : i ∈ F) :
        (p:ℤ)*(n^2-8*u) ≤ ∑ z ∈ P, cap n c (g i z) := by
      have e : (∑ z ∈ P, ((n:ℤ)^2-4*(x z)^2)) ≤ ∑ z ∈ P, cap n c (g i z) := by
        refine sum_le_sum fun z _ => ?_
        have q : (g i z-c)^2=(x z)^2 := by
          rcases sh i hi z with e|e <;> rw [e] <;> ring
        unfold cap;rw [q];exact le_max_left _ _
      rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul,← Finset.mul_sum,s] at e
      linarith
    have a := sum_le_sum each
    have b : (∑ i ∈ F, ∑ z ∈ P, cap n c (g i z)) ≤ ∑ i, ∑ z ∈ P, cap n c (g i z) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sum_nonneg fun z _ => le_max_right _ _
    rw [sum_const,nsmul_eq_mul] at a
    have v := (mul_le_mul_of_nonneg_left (a.trans b) (show (0:ℤ) ≤ 3 by decide)).trans (bd n)
    change n ≤ limit u
    by_cases zero : n=0
    · omega
    have pn : n ≤ p := by simpa [n] using card_le_univ F
    have pos : 0 < (p:ℤ)*n := by
      have : 0<p := by omega
      positivity
    have eq : (n:ℤ)^2 ≤ 24*u+1 := by
      apply le_of_mul_le_mul_left _ pos
      change 3*((n:ℤ)*(p*(n^2-8*u))) ≤ _ at v
      linarith
    unfold limit
    rw [Nat.le_sqrt]
    have k : ((n*n:ℕ):ℤ) ≤ 24*u+1 := by push_cast;linarith
    omega

  have oppositeCap (p : ℕ) (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd)
      (g : Fin p → Cell → ℤ) (P : Finset Cell)
      (scan : ∀ v : ℤ → ℤ, (∑ i, ∑ z ∈ P, v (g i z)) =
          ∑ z ∈ board p, v (f z)) (c : ℤ) (n : ℕ) :
      3*(∑ i, ∑ z ∈ P, cap n c (g i z)) ≤ (p:ℤ)*(n:ℤ)*(2*n^2+1) := by
    rw [scan (cap n c),scanBoard p f ax (cap n c),nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (capRange p n c) (by omega : (0:ℤ) ≤ p)]
  /- The estimate at center distance zero uses the zero mean. For the
  remaining distances the sign can be chosen separately for each copy.
  All these estimates together cost precisely one second moment. -/
  let cost (d : ℕ) (x : ℤ) : ℤ :=
    2*wedge |x| d - if d=0 then |x| else 0

  have costNN (d : ℕ) (x : ℤ) : 0 ≤ cost d x := by
    unfold cost wedge
    have := abs_nonneg x
    split <;> omega

  have costSum (p : ℕ) (x : ℤ) (h : |x| ≤ p) :
      ∑ d ∈ range p, cost d x = x^2 := by
    have n := abs_nonneg x
    have t := triSum p |x|
    rw [max_eq_left n,max_eq_right (by omega : |x|-p ≤ 0)] at t
    by_cases z : p=0
    · have : x=0 := abs_eq_zero.mp (by omega)
      simp [this,z]
    unfold cost
    rw [sum_sub_distrib,← Finset.mul_sum,t,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    nlinarith [sq_abs x]

  have costBudget (p : ℕ) (u : ℤ) (P : Finset Cell) (x : Cell → ℤ)
      (s : ∑ z ∈ P, (x z)^2=2*p*u) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ)) :
      (∑ d ∈ range p, ∑ z ∈ P, cost d (x z)) = 2*p*u := by
    rw [sum_comm,← s]
    exact sum_congr rfl fun z hz => costSum p (x z) (h z hz)

  have costTile {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (d : ℕ)
      (g : Cell → ℤ)
      (sh : (∀ z, g z = A+d+x z) ∨ (∀ z, g z = A+d-x z)) :
      2*(∑ z ∈ P, wedge A (g z)) ≤ ∑ z ∈ P, cost d (x z) := by
    rw [Finset.mul_sum]
    by_cases dd : d=0
    · subst d
      rcases sh with sh|sh
      · have t : (∑ z ∈ P, (2*wedge A (g z) + x z)) ≤ ∑ z ∈ P, cost 0 (x z) := by
          refine sum_le_sum fun z _ => ?_
          rw [sh]
          simp only [cost,wedge,if_true,Nat.cast_zero,abs_eq_max_neg]
          omega
        rwa [sum_add_distrib,zero,add_zero] at t
      · have t : (∑ z ∈ P, (2*wedge A (g z) - x z)) ≤ ∑ z ∈ P, cost 0 (x z) := by
          refine sum_le_sum fun z _ => ?_
          rw [sh]
          simp only [cost,wedge,if_true,Nat.cast_zero,abs_eq_max_neg]
          omega
        rwa [sum_sub_distrib,zero,sub_zero] at t
    refine sum_le_sum fun z _ => ?_
    simp only [cost,if_neg dd,wedge,abs_eq_max_neg]
    rcases sh with sh|sh <;> rw [sh] <;> omega
  have shortSum {p : ℕ} {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (hA : 0 ≤ A)
      (u : ℤ) (card : P.card=p)
      (s : ∑ z ∈ P, (x z)^2=2*p*u) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ))
      (g : Fin p → Cell → ℤ)
      (bd : ∀ c n, 3*(∑ i, ∑ z ∈ P, cap n c (g i z)) ≤ (p:ℤ)*(n:ℤ)*(2*n^2+1))
      (I : Finset (Fin p)) (cent : ∀ i ∈ I, ∃ c : ℤ, A ≤ c ∧ c < p ∧
        ((∀ z, g i z = c+x z) ∨ (∀ z, g i z = c-x z))) :
      (∑ i ∈ I, ∑ z ∈ P, wedge A (g i z)) ≤ (limit u:ℤ)*p*u := by
    choose! c lo hi sign using cent
    let D (i : Fin p) := (c i-A).toNat
    have maps (i : Fin p) (hi' : i ∈ I) : D i ∈ range p := by
      have := hi i hi'
      have := lo i hi'
      unfold D
      rw [mem_range]
      omega
    let F (d : ℕ) := I.filter fun i => D i=d
    have shifts (d : ℕ) (i : Fin p) (hi' : i ∈ F d) :
        (∀ z, g i z = A+d+x z) ∨ (∀ z, g i z = A+d-x z) := by
      obtain ⟨mem,he⟩ := mem_filter.mp hi'
      have := lo i mem
      unfold D at he
      rw [show A+d=c i by omega]
      exact sign i mem
    have small (d : ℕ) : (F d).card ≤ limit u := by
      apply packing card x u s (A+d) g (bd _) (F d)
      intro i hi' z
      exact (shifts d i hi').imp (· z) (· z)
    have block (d : ℕ) : 2*(∑ i ∈ F d, ∑ z ∈ P, wedge A (g i z)) ≤
        (limit u:ℤ)*∑ z ∈ P, cost d (x z) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i ∈ F d, ∑ z ∈ P, cost d (x z) :=
          sum_le_sum fun i hi' => costTile zero A d (g i) (shifts d i hi')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast small d)
            (sum_nonneg fun z _ => costNN _ _)
    have e := sum_le_sum (s:=range p) fun d _ => block d
    rw [← Finset.mul_sum,← Finset.mul_sum,costBudget p u P x s h] at e
    unfold F at e
    rw [sum_fiberwise_of_maps_to maps] at e
    linarith

  let Snug (p : ℕ) (A : ℤ) (x f : Cell → ℤ) : Prop :=
    ∃ c : ℤ, A ≤ c ∧ c+A < p ∧ ((∀ z, f z = c+x z) ∨ (∀ z, f z = c-x z))

  have reverseSnug {p : ℕ} {A : ℤ} {x f : Cell → ℤ} (h : Snug p A x f) :
      Snug p A x (fun z => (p:ℤ)-1-f z) := by
    obtain ⟨c,lo,hi,y⟩ := h
    refine ⟨(p:ℤ)-1-c,by omega,by omega,?_⟩
    rcases y with y|y
    · right;intro z;simp only [y];omega
    · left;intro z;simp only [y];omega

  have axisBound {p : ℕ} {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (hA : 0 ≤ A) (ap : 2*A ≤ p)
      (u : ℤ) (card : P.card=p)
      (s : ∑ z ∈ P, (x z)^2=2*p*u) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ))
      (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd) (g : Fin p → Cell → ℤ)
      (scan : ∀ u : ℤ → ℤ, (∑ i, ∑ z ∈ P, u (g i z)) =
          ∑ z ∈ board p, u (f z))
      (I : Finset (Fin p)) (sh : ∀ i ∈ I, Snug p A x (g i))
      (wide : ∀ i ∈ Iᶜ, (∑ z ∈ P, edge p A (g i z)) ≤ A*(2*A+1)) :
      (p:ℤ)*A*(A+1) ≤ 2*(limit u:ℤ)*p*u+((Iᶜ.card:ℕ):ℤ)*A*(2*A+1) := by
    have e := shortSum zero A hA u card s h g (oppositeCap p f ax g P scan) I (by
      intro i hi
      obtain ⟨c,l,r,v⟩ := sh i hi
      exact ⟨c,l,by omega,v⟩)
    have bb (c : ℤ) (n : ℕ) : 3*(∑ i, ∑ z ∈ P, cap n c ((p:ℤ)-1-g i z)) ≤ (p:ℤ)*(n:ℤ)*(2*n^2+1) := by
      have b := oppositeCap p f ax g P scan ((p:ℤ)-1-c) n
      have eq (a : ℤ) : cap n c ((p:ℤ)-1-a) = cap n ((p:ℤ)-1-c) a := by
        unfold cap
        rw [show (p:ℤ)-1-a-c = -(a-(p-1-c)) by omega,neg_sq]
      simp_rw [eq]
      exact b
    have e' := shortSum zero A hA u card s h (fun i z => (p:ℤ)-1-g i z) bb I (by
      intro i hi
      obtain ⟨c,l,r,v⟩ := reverseSnug (sh i hi)
      exact ⟨c,l,by omega,v⟩)
    have t : (∑ i ∈ I, ∑ z ∈ P, edge p A (g i z)) ≤ 2*(limit u:ℤ)*p*u := by
      simp only [edge,sum_add_distrib]
      linarith
    have w := sum_le_sum wide
    rw [sum_const,nsmul_eq_mul] at w
    have all := sum_add_sum_compl I (fun i => ∑ z ∈ P, edge p A (g i z))
    rw [scan (edge p A),scanBoard p f ax (edge p A),nsmul_eq_mul] at all
    have b := edgeSum p A 0 (by omega) hA ap
    simp only [add_zero,zero_pow (by decide : 2≠0)] at b
    rw [b] at all
    linarith

  have longBound {p : ℕ} {P : Finset Cell} {A B : ℤ} {x y g : Cell → ℤ}
      (len : 2*(A+B)=(p:ℤ)-1) (b : 0 ≤ B)
      (plus : Uniform p P (fun z => A+B+y z+x z))
      (minus : Uniform p P (fun z => A+B+y z-x z))
      (sg : Snug p B y g) :
      (∑ z ∈ P, edge p A (g z)) ≤ A*(2*A+1) := by
    obtain ⟨c,lo,hi,v⟩ := sg
    rcases v with e|e
    · apply wideEdge plus minus A (c-(A+B)) (by omega) (by omega) (by omega)
      intro z
      rw [e]
      omega
    · apply wideEdge (revUniform plus) (revUniform minus) A (c-(A+B))
        (by omega) (by omega) (by omega)
      intro z
      rw [e]
      omega

  have snugOfEndpoints {p : ℕ} {P : Finset Cell} (A : ℤ) (x g : Cell → ℤ)
      (inside : ∀ z ∈ P, 0 ≤ g z ∧ g z < (p:ℤ))
      (lo : ∃ z ∈ P, x z = -A) (hi : ∃ z ∈ P, x z = A)
      (sh : ∃ c : ℤ, (∀ z, g z = c+x z) ∨ (∀ z, g z = c-x z)) :
      Snug p A x g := by
    obtain ⟨c,sign⟩ := sh
    obtain ⟨z,hz,l⟩ := lo
    obtain ⟨w,hw,r⟩ := hi
    have k := inside z hz
    have u := inside w hw
    have v : A ≤ c ∧ c+A < p := by
      rcases sign with e|e <;> rw [e] at k u <;> omega
    exact ⟨c,v.1,v.2,sign⟩

  have centerShift {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (f : Cell → ℤ) (a b : ℤ) (e : Even (b-a))
      (cen : 2*(∑ z ∈ P, f z)=p*(a+b)) :
      ∑ z ∈ P, (f z-(a+b)/2) = 0 := by
    obtain ⟨j,hj⟩ := e
    have g : 2*((a+b)/2)=a+b := by omega
    rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul]
    linarith [congrArg (fun t : ℤ => (p:ℤ)*t) g]

  let Balance (p : ℕ) (A u : ℤ) (I : Finset (Fin p)) : Prop :=
    A < 4*(limit u:ℤ)*u ∧ |2*(I.card:ℤ)-p| * A*(2*A+1) ≤ (p:ℤ)*(4*(limit u:ℤ)*u-A)

  have balanceOfAxes {p : ℕ} (op : Odd p) (A u : ℤ) (a : 2 ≤ A)
      (I : Finset (Fin p))
      (e : (p:ℤ)*A*(A+1) ≤ 2*(limit u:ℤ)*p*u+((Iᶜ.card:ℕ):ℤ)*A*(2*A+1))
      (f : (p:ℤ)*A*(A+1) ≤ 2*(limit u:ℤ)*p*u+(I.card:ℤ)*A*(2*A+1)) :
      Balance p A u I := by
    have all := card_add_card_compl I
    rw [Fintype.card_fin] at all
    have v : ((Iᶜ.card:ℕ):ℤ)=(p:ℤ)-I.card := by omega
    rw [v] at e
    have gap : |2*(I.card:ℤ)-p| * A*(2*A+1) ≤ (p:ℤ)*(4*(limit u:ℤ)*u-A) := by
      rw [abs_eq_max_neg]
      rcases le_total (2*(I.card:ℤ)-p) (-(2*(I.card:ℤ)-p)) with h|h
      · rw [max_eq_right h];linarith
      · rw [max_eq_left h];linarith
    refine ⟨?_,gap⟩
    obtain ⟨r,hr⟩ := op
    have n : (2*(I.card:ℤ)-p) ≠ 0 := by omega
    by_contra! h
    have pos : 0 < |2*(I.card:ℤ)-p| * A*(2*A+1) := by
      have := abs_pos.mpr n
      positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (by omega : (0:ℤ) ≤ p) (by omega : 4*(limit u:ℤ)*u-A ≤ 0))) (pos.trans_le gap)

  /- Prefix counts at cuts through the board. -/
  let hit (r z : ℤ) : ℤ := if z < r then 1 else 0

  have hitBound (p : ℕ) (r : ℤ) :
      min r p ≤ ∑ i ∈ range p, hit r i ∧ ∑ i ∈ range p, hit r i ≤ max r 0 := by
    have eq : ((range p).filter fun i : ℕ => (i:ℤ)<r) = range (min p r.toNat) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    unfold hit
    rw [sum_boole,eq,card_range]
    omega

  let reflectValue (e : Bool) (a : ℤ) := if e then -a else a
  let level {p : ℕ} (r : Fin p) : ℤ := (r.val:ℤ)

  let longCount {p : ℕ} (P : Finset Cell) (y : Cell → ℤ) (L : ℤ) (r : Fin p)
      (b : Bool) (d : ℤ) :=
    (∑ z ∈ P, hit (level r) (L+d+reflectValue b (y z))) - level r

  have longRange {p : ℕ} (P : Finset Cell) (y x : Cell → ℤ) (A L : ℤ)
      (len : 2*L=(p:ℤ)-1) (U : Uniform p P (fun z => L+y z+x z))
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (r : Fin p) (b : Bool) (d : ℤ) (bd : d ∈ Icc (-A) A) :
      longCount P y L r b d ∈ Icc (-(2*A)) (2*A) := by
    let H := fun z => if b then (p:ℤ)-1-(L+y z+x z) else L+y z+x z
    have uni : Uniform p P H := by
      cases b
      · exact U
      · exact revUniform U
    obtain ⟨low,high⟩ := mem_Icc.mp bd
    have bn (z : Cell) (iz : z ∈ P) :
        H z-2*A ≤ L+d+reflectValue b (y z) ∧ L+d+reflectValue b (y z) ≤ H z+2*A := by
      have := abs_le.mp (xb z iz)
      cases b <;> simp only [H,reflectValue,if_true,Bool.false_eq_true,if_false] <;> omega
    let G := fun z => L+d+reflectValue b (y z)
    have le : (∑ z ∈ P, hit (level r-2*A) (H z)) ≤ ∑ z ∈ P, hit (level r) (G z) := by
      apply sum_le_sum
      intro z hz
      have := bn z hz
      unfold hit G
      split_ifs <;> omega
    have ge : (∑ z ∈ P, hit (level r) (G z)) ≤ ∑ z ∈ P, hit (level r+2*A) (H z) := by
      apply sum_le_sum
      intro z hz
      have := bn z hz
      unfold hit G
      split_ifs <;> omega
    rw [uni] at le ge
    have lo := (hitBound p (level r-2*A)).1.trans le
    have hi := ge.trans (hitBound p (level r+2*A)).2
    have lt : 0 ≤ level r ∧ level r < (p:ℤ) := by unfold level;omega
    rw [mem_Icc]
    change -(2*A) ≤ (∑ z ∈ P, hit (level r) (G z))-level r ∧
      (∑ z ∈ P, hit (level r) (G z))-level r ≤ 2*A
    omega

  let shortCount {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool)
      (r : Fin p) (x : ℤ) : ℤ := ∑ i ∈ I, hit (level r) (c i+reflectValue (e i) x)

  let jump {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool)
      (r : Fin p) (x : ℤ) : ℤ := shortCount I c e r (x+1) - shortCount I c e r x

  have jump_range {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool) (K : ℕ)
      (bounded : ∀ t, (I.filter fun i => c i=t).card ≤ K) (r : Fin p) (x : ℤ) :
      jump I c e r x ∈ Icc (-(K:ℤ)) K := by
    let f := fun i => hit (level r) (c i+reflectValue (e i) (x+1)) -
      hit (level r) (c i+reflectValue (e i) x)
    have up : (∑ i ∈ I, f i) ≤ ∑ i ∈ I, if c i=level r+x then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro i _
      unfold f hit reflectValue
      split_ifs <;> omega
    have lo : (∑ i ∈ I, -f i) ≤ ∑ i ∈ I, if c i=level r-x-1 then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro i _
      unfold f hit reflectValue
      split_ifs <;> omega
    rw [sum_boole] at up lo
    rw [sum_neg_distrib] at lo
    rw [mem_Icc]
    unfold jump shortCount
    rw [← sum_sub_distrib]
    change -(K:ℤ) ≤ (∑ i ∈ I, f i) ∧ (∑ i ∈ I, f i) ≤ (K:ℤ)
    have := bounded (level r+x)
    have := bounded (level r-x-1)
    omega

  let CutData (K : ℕ) (A : ℤ) :=
    (↥(Icc (-A) (A-1)) → ↥(Icc (-(K:ℤ)) K)) ×
    (Bool → ↥(Icc (-A) A) → ↥(Icc (-(2*A)) (2*A)))

  let cutBound (K : ℕ) (A : ℤ) : ℕ := (2*K+1)^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2

  have cutSize (K : ℕ) (A : ℤ) :
      Fintype.card (CutData K A) = cutBound K A := by
    simp only [CutData,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Int.card_Icc,Fintype.card_bool,cutBound]
    rw [show A-1+1- -A=2*A by ring,show A+1- -A=2*A+1 by ring,
        show 2*A+1- -(2*A)=4*A+1 by ring]
    rw [show ((K:ℤ)+1- -(K:ℤ)).toNat=2*K+1 by omega]

  have constantGap (A : ℤ) (f g : ℤ → ℤ)
      (e : ∀ j ∈ Icc (-A) (A-1), f (j+1)-f j=g (j+1)-g j) (x : ℤ) (h : |x| ≤ A) :
      f x - g x = f (-A) - g (-A) := by
    have t (i : ℕ) (hi : -A+i ≤ A) :
        f (-A+i)-g (-A+i) = f (-A)-g (-A) := by
      induction i with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc] at hi ⊢
        have u := e (-A+n) (mem_Icc.mpr ⟨by omega,by omega⟩)
        have := ih (by omega)
        omega
    have b := abs_le.mp h
    have v := t (x+A).toNat (by omega)
    rwa [show -A+((x+A).toNat:ℤ)=x by omega] at v

  have primeStep {p q : ℕ} (hp : p.Prime) (l : 0<q) (u : q<p)
      (r t : Fin p) (h : (p:ℤ) ∣ (q:ℤ)*(level r-level t)) : r=t := by
    have no : ¬p ∣ q := fun d => u.not_ge (Nat.le_of_dvd l d)
    have key (a b : Fin p) (ab : b.val ≤ a.val)
        (e : (p:ℤ) ∣ (q:ℤ)*(level a-level b)) : a=b := by
      unfold level at e
      rw [← Nat.cast_sub ab,← Nat.cast_mul,Int.natCast_dvd_natCast,hp.dvd_mul] at e
      have d := e.resolve_left no
      apply Fin.ext
      by_contra n
      have := Nat.le_of_dvd (show 0 < a.val-b.val by omega) d
      omega
    rcases le_total t.val r.val with h'|h'
    · exact key r t h' h
    exact (key t r h' (by rw [← neg_sub,mul_neg];exact dvd_neg.mpr h)).symm

  have cutsDistinct {p : ℕ} (K : ℕ) (hp : p.Prime) (A L : ℤ) (len : 2*L=(p:ℤ)-1)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (U : Uniform p P (fun z => L+y z+x z))
      (I : Finset (Fin p)) (live : 0 < Iᶜ.card) (mix : Iᶜ.card < p)
      (g : Fin p → Cell → ℤ)
      (scan : ∀ r : Fin p, (p:ℤ) ∣ ∑ i, ∑ z ∈ P, hit (level r) (g i z))
      (c : Fin p → ℤ) (e : Fin p → Bool) (d : Fin p → ℤ) (b : Fin p → Bool)
      (bounded : ∀ t, (I.filter fun i => c i=t).card ≤ K)
      (sh : ∀ i ∈ I, ∀ z, g i z=c i+reflectValue (e i) (x z))
      (lo : ∀ i ∈ Iᶜ, ∀ z, g i z=L+d i+reflectValue (b i) (y z))
      (bd : ∀ i ∈ Iᶜ, d i ∈ Icc (-A) A) :
      p ≤ cutBound K A := by
    let encode (r : Fin p) : CutData K A :=
      (fun k => ⟨jump I c e r k, jump_range I c e K bounded r k⟩,
       fun flag k => ⟨longCount P y L r flag k,longRange P y x A L len U xb r flag k k.2⟩)
    have inj : Function.Injective encode := by
      intro r t same
      have du (j : ℤ) (hj : j ∈ Icc (-A) (A-1)) :
          jump I c e r j = jump I c e t j :=
        congrArg (fun u : CutData K A => (u.1 ⟨j,hj⟩).val) same
      have dv (flag : Bool) (j : ℤ) (hj : j ∈ Icc (-A) A) :
          longCount P y L r flag j = longCount P y L t flag j :=
        congrArg (fun u : CutData K A => (u.2 flag ⟨j,hj⟩).val) same
      let F := fun (i : Fin p) (z : Cell) => hit (level r) (g i z)-hit (level t) (g i z)
      let K := shortCount I c e r (-A)-shortCount I c e t (-A)
      have u (z : Cell) (hz : z ∈ P) : ∑ i ∈ I, F i z = K := by
        calc
          _ = shortCount I c e r (x z)-shortCount I c e t (x z) := by
            unfold shortCount
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun i hi => ?_
            unfold F;rw [sh i hi]
          _ = K := constantGap A _ _ du _ (xb z hz)
      have v (i : Fin p) (hi : i ∈ Iᶜ) : ∑ z ∈ P, F i z = level r-level t := by
        have a := dv (b i) (d i) (bd i hi)
        unfold longCount at a
        unfold F
        simp_rw [lo i hi]
        rw [sum_sub_distrib]
        omega
      have su : (∑ i ∈ I, ∑ z ∈ P, F i z) = (p:ℤ)*K := by
        rw [sum_comm,sum_congr (g:=fun _ => K) rfl u,sum_const,card,nsmul_eq_mul]
      have sv : (∑ i ∈ Iᶜ, ∑ z ∈ P, F i z) = (Iᶜ.card:ℤ)*(level r-level t) := by
        rw [sum_congr (g:=fun _ => level r-level t) rfl v,sum_const,nsmul_eq_mul]
      have total : (p:ℤ) ∣ ∑ i, ∑ z ∈ P, F i z := by
        simp only [F,sum_sub_distrib]
        exact dvd_sub (scan r) (scan t)
      rw [← sum_add_sum_compl I,su,sv] at total
      apply primeStep hp live mix
      exact (dvd_add_right (dvd_mul_right (p:ℤ) K)).mp total
    have t := Fintype.card_le_of_injective encode inj
    rwa [Fintype.card_fin,cutSize] at t

  have unpackSnug {p : ℕ} {A : ℤ} {x f : Cell → ℤ} (sg : Snug p A x f) :
      ∃ (c : ℤ) (e : Bool), A ≤ c ∧ c+A < p ∧ ∀ z, f z=c+reflectValue e (x z) := by
    obtain ⟨c,l,r,t⟩ := sg
    rcases t with t|t
    · exact ⟨c,false,l,r,t⟩
    exact ⟨c,true,l,r,fun z => by rw [t];simp [reflectValue,sub_eq_add_neg]⟩

  have primeBound {p : ℕ} (u : ℤ) (hp : p.Prime) (A B : ℤ) (len : 2*(A+B)=(p:ℤ)-1)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (s : ∑ z ∈ P, (x z)^2=2*p*u)
      (U : Uniform p P (fun z => A+B+y z+x z))
      (I : Finset (Fin p)) (hI : I.Nonempty) (hJ : Iᶜ.Nonempty)
      (g : Fin p → Cell → ℤ)
      (scan : ∀ u : ℤ → ℤ, (∑ i, ∑ z ∈ P, u (g i z)) =
          ∑ z ∈ board p, u z.1)
      (sh : ∀ i ∈ I, Snug p A x (g i))
      (lg : ∀ i ∈ Iᶜ, Snug p B y (g i)) :
      p ≤ cutBound (limit u) A := by
    have cardI := card_pos.mpr hI
    have tot := card_add_card_compl I
    rw [Fintype.card_fin] at tot
    have small (i : Fin p) (hi : i ∈ I) := unpackSnug (sh i hi)
    have big (i : Fin p) (hi : i ∈ Iᶜ) := unpackSnug (lg i hi)
    choose! c e cl cr cs using small
    choose! t b tl tr ts using big
    have bounded (j : ℤ) : (I.filter fun i => c i=j).card ≤ limit u := by
      apply packing card x u s j g (oppositeCap p _ (.inl rfl) g P scan j)
      intro i hi z
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      rw [cs i mem,eq]
      cases e i <;> simp [reflectValue,sub_eq_add_neg]
    have dvd (r : Fin p) : (p:ℤ) ∣ ∑ i, ∑ z ∈ P, hit (level r) (g i z) := by
      rw [scan (hit (level r)),scanBoard p Prod.fst (.inl rfl) (hit (level r)),nsmul_eq_mul]
      exact dvd_mul_right _ _
    exact cutsDistinct (limit u) hp A (A+B) len P card x y xb U I (card_pos.mpr hJ)
      (by omega) g dvd c e (fun i => t i-(A+B)) b bounded cs
      (fun i hi z => by rw [ts i hi];ring)
      (fun i hi => by have := tl i hi;have := tr i hi;rw [mem_Icc];omega)

  let Limits (p : ℕ) (A u : ℤ) (I : Finset (Fin p)) : Prop :=
    Balance p A u I ∧ p ≤ cutBound (limit u) A

  have varianceBound {p : ℕ} {P : Finset Cell} (u : ℤ) (op : Odd p) (hp : p.Prime)
      (card : P.card=p) (A B : ℤ) (a : 2 ≤ A) (b : 0 ≤ B)
      (len : 2*(A+B)=(p:ℤ)-1) (x y : Cell → ℤ)
      (zero : ∑ z ∈ P, x z=0) (s : ∑ z ∈ P, (x z)^2=2*p*u)
      (h : ∀ z ∈ P, |x z| ≤ A)
      (xl : ∃ z ∈ P, x z = -A) (xh : ∃ z ∈ P, x z = A)
      (yl : ∃ z ∈ P, y z = -B) (yh : ∃ z ∈ P, y z = B)
      (plus : Uniform p P (fun z => A+B+y z+x z))
      (minus : Uniform p P (fun z => A+B+y z-x z))
      (m : Fin p → Motion) (v : Fin p → Cell)
      (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
      (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
      (covers : ∀ z ∈ board p, ∃ i, z ∈ copy P (m i) (v i))
      (I : Finset (Fin p)) (hi : I.Nonempty) (hj : Iᶜ.Nonempty)
      (placed : ∀ i, ∀ f : Cell → ℤ, ∀ g : Cell → ℤ,
        ((i ∈ I ∧ f=Prod.fst ∧ g=x) ∨ (i ∉ I ∧ f=Prod.snd ∧ g=x) ∨
         (i ∈ I ∧ f=Prod.snd ∧ g=y) ∨ (i ∉ I ∧ f=Prod.fst ∧ g=y)) →
        ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z)) :
      Limits p A u I := by
    let M := fun (i : Fin p) z => (m i).move z + v i
    have inside (i : Fin p) (z : Cell) (hz : z ∈ P) :
        0 ≤ (M i z).1 ∧ (M i z).1 < (p:ℤ) ∧ 0 ≤ (M i z).2 ∧ (M i z).2 < (p:ℤ) := by
      have t : M i z ∈ board p := sub i (mem_image.mpr ⟨z,hz,rfl⟩)
      have := OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2.limits t
      omega
    have pb := primeBound u hp A B len P card x y h s plus I hi hj (fun i z => (M i z).1)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.1))
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) xl xh
        (placed i Prod.fst x (.inl ⟨hi,rfl,rfl⟩)))
      (fun i hi => snugOfEndpoints B y _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) yl yh
        (placed i Prod.fst y (.inr (.inr (.inr ⟨mem_compl.mp hi,rfl,rfl⟩)))))
    refine ⟨?_,pb⟩
    have wider : ∀ z ∈ P, |x z| ≤ (p:ℤ) := fun z hz => (h z hz).trans (by omega)
    have e := axisBound zero A (by omega) (by omega) u card s wider
      Prod.fst (.inl rfl) (fun i z => (M i z).1)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.1)) I
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) xl xh
        (placed i Prod.fst x (.inl ⟨hi,rfl,rfl⟩)))
      (fun i hi => longBound len b plus minus (snugOfEndpoints B y _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) yl yh
        (placed i Prod.fst y (.inr (.inr (.inr ⟨mem_compl.mp hi,rfl,rfl⟩))))))
    have f := axisBound zero A (by omega) (by omega) u card s wider
      Prod.snd (.inr rfl) (fun i z => (M i z).2)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.2)) Iᶜ
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => (inside i z hz).2.2) xl xh
        (placed i Prod.snd x (.inr (.inl ⟨mem_compl.mp hi,rfl,rfl⟩))))
      (fun i hi => longBound len b plus minus (snugOfEndpoints B y _
        (fun z hz => (inside i z hz).2.2) yl yh
        (placed i Prod.snd y (.inr (.inr (.inl ⟨by simpa using hi,rfl,rfl⟩))))))
    rw [compl_compl] at f
    exact balanceOfAxes op A u a I e f

  let along {p : ℕ} (m : Fin p → Motion) (b : Bool) : Finset (Fin p) :=
    univ.filter fun i => (m i).swap = b

  have oriented (t s : ℤ) (b : Bool) (f : Cell → ℤ) :
      ∃ c : ℤ, (∀ z, (if b then -f z else f z)+t=c+(f z-s)) ∨
               (∀ z, (if b then -f z else f z)+t=c-(f z-s)) := by
    cases b
    · exact ⟨t+s,Or.inl fun z => by simp;ring⟩
    · exact ⟨t-s,Or.inr fun z => by simp;ring⟩

  have placed0 {p : ℕ} (m : Fin p → Motion) (v : Fin p → Cell) (s t : ℤ)
      (i : Fin p) (f g : Cell → ℤ)
      (h : (i ∈ along m false ∧ f=Prod.fst ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∉ along m false ∧ f=Prod.snd ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∈ along m false ∧ f=Prod.snd ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∉ along m false ∧ f=Prod.fst ∧ g=(fun z : Cell => z.2-t))) :
      ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z) := by
    simp [along] at h
    rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · simp [Motion.move,e]
      simpa using oriented (v i).1 s (m i).negx Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).2 s (m i).negy Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).2 t (m i).negy Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).1 t (m i).negx Prod.snd

  have placed1 {p : ℕ} (m : Fin p → Motion) (v : Fin p → Cell) (s t : ℤ)
      (i : Fin p) (f g : Cell → ℤ)
      (h : (i ∈ along m true ∧ f=Prod.fst ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∉ along m true ∧ f=Prod.snd ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∈ along m true ∧ f=Prod.snd ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∉ along m true ∧ f=Prod.fst ∧ g=(fun z : Cell => z.1-s))) :
      ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z) := by
    simp [along] at h
    rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · simp [Motion.move,e]
      simpa using oriented (v i).1 t (m i).negx Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).2 t (m i).negy Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).2 s (m i).negy Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).1 s (m i).negx Prod.fst

  have orientationBound {p : ℕ} {P : Finset Cell} (op : Odd p) (hp : p.Prime)
      (card : P.card=p) (a b c d : ℤ) (e : Even (b-a)) (f : Even (d-c))
      (len : b-a+(d-c)=(p:ℤ)-1)
      (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
      (ac : (a,c)∈P) (bd : (b,d)∈P)
      (cx : 2*(∑ z ∈ P, z.1)=p*(a+b)) (cy : 2*(∑ z ∈ P, z.2)=p*(c+d))
      (plus : P.image (fun z => z.1+z.2) = Icc (a+c) (b+d))
      (minus : P.image (fun z => z.1-z.2) = Icc (a-d) (b-c))
      (lx : 4 ≤ b-a) (ly : 4 ≤ d-c)
      (u w : ℤ)
      (ex : (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u)
      (ey : (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w)
      (m : Fin p → Motion) (v : Fin p → Cell)
      (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
      (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
      (mh : ∃ i, (m i).swap=false) (mv : ∃ i, (m i).swap=true)
      (covers : ∀ z ∈ board p, ∃ i, z ∈ copy P (m i) (v i)) :
      Limits p ((b-a)/2) u (along m false) ∧
      Limits p ((d-c)/2) w (along m true) := by
    let X : Cell → ℤ := fun z => z.1-(a+b)/2
    let Y : Cell → ℤ := fun z => z.2-(c+d)/2
    let A := (b-a)/2
    let B := (d-c)/2
    have e' : b-a=2*A := by obtain ⟨k,hk⟩ := e;unfold A;omega
    have f' : d-c=2*B := by obtain ⟨k,hk⟩ := f;unfold B;omega
    have xp : Uniform p P (fun z => A+B+Y z+X z) := by
      have eq : (fun z => A+B+Y z+X z) = (fun z : Cell => z.1+z.2-(a+c)) := by
        funext z;unfold X Y;omega
      rw [eq]
      exact uniform_of_interval card (fun z => z.1+z.2) _ _ (by omega) plus
    have ym : Uniform p P (fun z => B+A+X z-Y z) := by
      have eq : (fun z => B+A+X z-Y z) = (fun z : Cell => z.1-z.2-(a-d)) := by
        funext z;unfold X Y;omega
      rw [eq]
      exact uniform_of_interval card (fun z => z.1-z.2) _ _ (by omega) minus
    have xlo : ∃ z ∈ P, X z = -A := ⟨_,ac,by dsimp [X];omega⟩
    have xhi : ∃ z ∈ P, X z = A := ⟨_,bd,by dsimp [X];omega⟩
    have ylo : ∃ z ∈ P, Y z = -B := ⟨_,ac,by dsimp [Y];omega⟩
    have yhi : ∃ z ∈ P, Y z = B := ⟨_,bd,by dsimp [Y];omega⟩
    obtain ⟨i,hi⟩ := mh
    obtain ⟨j,hj⟩ := mv
    have ff : (along m false).Nonempty := ⟨i,by simp [along,hi]⟩
    have tt : (along m true).Nonempty := ⟨j,by simp [along,hj]⟩
    have nf : (along m false)ᶜ.Nonempty := ⟨j,by simp [along,hj]⟩
    have nt : (along m true)ᶜ.Nonempty := ⟨i,by simp [along,hi]⟩
    constructor
    · have xm : Uniform p P (fun z => A+B+Y z-X z) := by
        have eq : (fun z => A+B+Y z-X z) = (fun z => (p:ℤ)-1-(B+A+X z-Y z)) := by
          funext z;omega
        rw [eq]
        exact revUniform ym
      apply varianceBound u op hp card A B (by omega) (by omega) (by omega) X Y
        (centerShift card Prod.fst _ _ e cx) ex _ xlo xhi ylo yhi xp xm m v sub sep covers _ ff nf
        (placed0 m v ((a+b)/2) ((c+d)/2))
      intro z hz
      have := bounds z hz
      unfold X
      rw [abs_le];omega
    · have yp : Uniform p P (fun z => B+A+X z+Y z) := by
        have eq : (fun z => B+A+X z+Y z) = (fun z => A+B+Y z+X z) := by funext z;omega
        rwa [eq]
      apply varianceBound w op hp card B A (by omega) (by omega) (by omega) Y X
        (centerShift card Prod.snd _ _ f cy) ey _ ylo yhi xlo xhi yp ym m v sub sep covers _ tt nt
        (placed1 m v ((a+b)/2) ((c+d)/2))
      intro z hz
      have := bounds z hz
      unfold Y
      rw [abs_le];omega


  intro h1 h2 p hp op P card subP a b c d ab cd e f len asym bd ac ad bc dd
    cx cy plus minus lx ly u w hu hw ux wy ex ey trace uu ww m v sub sep corners mh mv covers
  have z := orientationBound op hp card a b c d e f len bd ac dd cx cy plus minus lx ly
    u w ex ey m v sub sep mh mv covers
  have key (A U : ℤ) (q : Bool)
      (h : (A=(b-a)/2 ∧ U=u ∧ q=false) ∨ (A=(d-c)/2 ∧ U=w ∧ q=true)) :
      Limits p A U (along m q) := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact z.1
    exact z.2
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := f
  by_cases r : p%4=1
  · have gap : 4 ≤ |b-a-(d-c)| := by rw [abs_eq_max_neg];omega
    exact h1 p hp op r P card subP a b c d ab cd ⟨i,hi⟩ ⟨j,hj⟩ len gap bd ac ad bc dd
      cx cy plus minus lx ly u w hu hw ux wy ex ey trace uu ww m v sub sep corners mh mv key covers
  have mod : p%4=3 := by omega
  by_cases gap : 6 ≤ |b-a-(d-c)|
  · exact h2 p hp op mod P card subP a b c d ab cd ⟨i,hi⟩ ⟨j,hj⟩ len gap bd ac ad bc dd
      cx cy plus minus lx ly u w hu hw ux wy ex ey trace uu ww m v sub sep corners mh mv key covers
  rw [abs_eq_max_neg] at gap
  exact closeSides op P card a b c d (((p:ℤ)+1)/4) (by omega) len
    (by omega) (by omega) (by omega) (by omega) bd ac dd plus minus m v sub sep mh mv covers

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1
