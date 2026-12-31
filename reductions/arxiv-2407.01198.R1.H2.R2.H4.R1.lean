import OMAReductions.R_arxiv_2407_01198_R1_H2_R2

/-!
A degree bound for arbitrary finite abelian groups in terms of the group
order divided by the exponent. The conclusion holds even at minimum
degree equal to the order when this ratio exceeds 2^20.
-/
namespace OMA.R_arxiv_2407_01198_R1_H2_R2_H4_R1
open OMA.R_arxiv_2407_01198_R1_H2_R2 OMA.S_arxiv_2407_01198 SimpleGraph
open Finset
namespace Cofactor
variable {A : Type} [AddCommGroup A] [Fintype A]

lemma half {J H : AddSubgroup A} (jh : J < H) : 2*Nat.card J ≤ Nat.card H := by
  have lt : Nat.card J < Nat.card H := by
    change Nat.card (J : Set A) < Nat.card (H : Set A)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr jh)
  obtain ⟨m,h⟩ := AddSubgroup.card_dvd_of_le jh.le
  have t : 2 ≤ m := by
    by_contra! z
    interval_cases m <;> simp at h <;> omega
  rw [h,mul_comm]
  exact Nat.mul_le_mul_left _ t

omit [Fintype A] in
lemma setsize (H : AddSubgroup A) [Fintype (H : Set A)] :
    (H : Set A).toFinset.card = Nat.card H := by
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
  rfl

lemma first (J : AddSubgroup A) (g x : A) (e : ℕ) (ep : 0 < e) (ex : e • g = 0)
    (hx : x ∈ J ⊔ AddSubgroup.zmultiples g) :
    ∃ i : ℕ, x-i • g ∈ J ∧ i ≤ e ∧ i+Nat.card J ≤ Nat.card ↥(J ⊔ AddSubgroup.zmultiples g) := by
  classical
  let K := J ⊔ AddSubgroup.zmultiples g
  have jk : J ≤ K := le_sup_left
  have gk : g ∈ K := (show AddSubgroup.zmultiples g ≤ K from le_sup_right)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩)
  have exi : ∃ i : ℕ, x-i • g ∈ J := by
    obtain ⟨y,yj,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    have np : 0 ≤ n % (e : ℤ) := Int.emod_nonneg _ (by omega)
    have eq : ((n % (e : ℤ)).toNat) • g = n • g := by
      rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg np]
      conv => rhs; rw [← Int.emod_add_mul_ediv n e,add_smul,mul_comm (e : ℤ),mul_smul,
        Nat.cast_smul_eq_nsmul,ex,smul_zero,add_zero]
    exact ⟨_,by rw [eq,add_sub_cancel_right]; exact yj⟩
  let i := Nat.find exi
  have hi : x-i • g ∈ J := Nat.find_spec exi
  have small : ∀ j : ℕ, 0 < j → j ≤ i → j • g ∉ J := by
    intro j jp ji h
    have b : x-(i-j) • g ∈ J := by
      have eq := J.add_mem hi h
      rw [show x-i • g+j • g = x-(i-j) • g by
        have u : (i-j) • g+j • g = i • g := by rw [← add_smul,Nat.sub_add_cancel ji]
        rw [← u]; abel] at eq
      exact eq
    have : i ≤ i-j := Nat.find_min' exi b
    omega
  refine ⟨i,hi,le_of_not_gt (fun h => small e ep h.le (ex.symm ▸ J.zero_mem)),?_⟩
  let S := (J : Set A).toFinset
  let W := (K : Set A).toFinset
  have sw : S ⊆ W := fun x h => by simpa [W] using jk (show x ∈ J by simpa [S] using h)
  have lb : (Icc 1 i).card ≤ (W \ S).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n • g)
    · intro n hn
      obtain ⟨lo,hi'⟩ := mem_Icc.mp hn
      exact mem_sdiff.mpr ⟨by simpa [W] using K.nsmul_mem gk n,by simpa [S] using small n lo hi'⟩
    · intro a ha b hb eq
      have lt : ∀ c d : ℕ, c < d → d ≤ i → c • g ≠ d • g := by
        intro c d h le he
        apply small (d-c) (by omega) (by omega)
        have u : (d-c) • g + c • g = d • g := by rw [← add_smul,Nat.sub_add_cancel h.le]
        rw [he] at u
        rw [add_right_cancel (u.trans (zero_add _).symm)]
        exact J.zero_mem
      exact le_antisymm (le_of_not_gt (fun h => lt b a h (mem_Icc.mp ha).2 eq.symm))
        (le_of_not_gt (fun h => lt a b h (mem_Icc.mp hb).2 eq))
  rw [Nat.card_Icc,card_sdiff_of_subset sw] at lb
  change i + Nat.card J ≤ Nat.card K
  have := card_le_card sw
  simp only [S,W,setsize] at lb this
  omega

lemma diameter (H : AddSubgroup A) (e : ℕ) (ep : 0 < e) (ex : ∀ x : A, e • x = 0)
    (f : A → ℕ) (zero : f 0 = 0) (sub : ∀ a b, f (a+b) ≤ f a + f b)
    (d : ℕ) (span : ∀ J < H, ∃ g ∈ H, g ∉ J ∧ f g ≤ d) :
    ∀ r : ℕ, Nat.card H ≤ e*2^r → ∀ x ∈ H, f x ≤ (r+1)*e*d := by
  classical
  let good := fun J : AddSubgroup A => J ≤ H ∧ ∀ x ∈ J, f x ≤ Nat.card J*d ∧
    ∀ r : ℕ, Nat.card J ≤ e*2^r → f x ≤ (r+1)*e*d
  have start : (univ.filter good).Nonempty :=
    ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot_le,by simp [zero]⟩⟩
  obtain ⟨J,mj,mx⟩ := exists_max_image _ (fun J : AddSubgroup A => Nat.card J) start
  obtain ⟨jh,bound⟩ := (mem_filter.mp mj).2
  by_cases eq : J = H
  · subst J
    exact fun r h x hx => (bound x hx).2 r h
  obtain ⟨g,gh,gn,small⟩ := span J (lt_of_le_of_ne jh eq)
  let K := J ⊔ AddSubgroup.zmultiples g
  have jk : J < K := lt_of_le_of_ne le_sup_left (fun he => gn (he.symm ▸
    (show g ∈ K from (show AddSubgroup.zmultiples g ≤ K from le_sup_right)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩))))
  have j2 := half jk
  have kg : good K := by
    refine ⟨sup_le jh (AddSubgroup.zmultiples_le.mpr gh),?_⟩
    intro x hx
    obtain ⟨i,hj,ie,ik⟩ := first J g x e ep (ex g) hx
    have le : f (i • g) ≤ i*d := by
      clear hj ik ie
      induction i with
      | zero => simp [zero]
      | succ i ih =>
        rw [succ_nsmul,Nat.succ_mul]
        exact (sub _ _).trans (Nat.add_le_add ih small)
    have h := sub (i • g) (x-i • g)
    rw [add_sub_cancel] at h
    have full : f x ≤ Nat.card K*d := by
      have t := Nat.mul_le_mul_right d ik
      rw [add_mul] at t
      exact h.trans ((Nat.add_le_add le (bound _ hj).1).trans t)
    refine ⟨full,?_⟩
    rintro (_|r) hr
    · simp only [pow_zero,mul_one] at hr
      simpa using full.trans (Nat.mul_le_mul_right d hr)
    rw [pow_succ,← mul_assoc] at hr
    have q := (bound _ hj).2 r (by omega)
    rw [Nat.succ_mul,add_mul]
    exact h.trans ((Nat.add_le_add (le.trans (Nat.mul_le_mul_right _ ie)) q).trans
      (by rw [add_comm]))
  have le := mx K (mem_filter.mpr ⟨mem_univ _,kg⟩)
  have pos : 0 < Nat.card J := Nat.card_pos
  omega

variable [DecidableEq A]
lemma growth (H : AddSubgroup A) (e r : ℕ) (ep : 0 < e) (ex : ∀ x : A, e • x = 0)
    (size : Nat.card H ≤ e*2^r) (T : Finset A) (sub : ∀ x ∈ T, x ∈ H)
    (P : A → Prop) (span : ∀ J < H, ∃ g ∈ H, g ∉ J ∧ P g) (non : 0 < T.card)
    (lt : T.card < Nat.card H) :
    ∃ g ∈ H, P g ∧ ∃ d : ℕ, 0 < d ∧ (T ∪ T.image (fun x => x+g)).card = T.card+d ∧
      min T.card (Nat.card H-T.card) ≤ (2*(r+1)*e)*d := by
  classical
  let f := fun g : A => (T.filter (fun x => x+g ∉ T)).card
  have sum : ∀ a b, f (a+b) ≤ f a + f b := by
    intro a b
    have h : T.filter (fun x => x+(a+b) ∉ T) ⊆ T.filter (fun x => x+a ∉ T) ∪
        (T.filter (fun x => x+b ∉ T)).image (fun x => x-a) := by
      intro x hx
      obtain ⟨xt,n⟩ := mem_filter.mp hx
      by_cases ha : x+a ∈ T
      · exact mem_union_right _ (mem_image.mpr ⟨x+a,mem_filter.mpr ⟨ha,by rwa [add_assoc]⟩,
          add_sub_cancel_right _ _⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨xt,ha⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  have nt : (univ.filter (fun g => g ∈ H ∧ P g)).Nonempty := by
    have bot : ⊥ < H := lt_of_le_of_ne bot_le (by
      intro h
      rw [← h,AddSubgroup.card_bot] at lt
      omega)
    obtain ⟨g,hg,_,hp⟩ := span _ bot
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,hg,hp⟩⟩
  obtain ⟨g,hg,m⟩ := exists_max_image _ f nt
  have bd := diameter H e ep ex f (by simp [f]) sum (f g) (by
    intro J jh
    obtain ⟨x,hx,xn,xp⟩ := span J jh
    exact ⟨x,hx,xn,m x (mem_filter.mpr ⟨mem_univ _,hx,xp⟩)⟩) r size
  let S := (H : Set A).toFinset
  have ts : T ⊆ S := fun x hx => by simpa [S] using sub x hx
  have avg : T.card*(Nat.card H-T.card) ≤ Nat.card H*((r+1)*e*f g) := by
    let pieces := fun h : A => (T.filter (fun x => x+h ∉ T)).image (fun x => (x,x+h))
    have s : T ×ˢ (S \ T) ⊆ S.biUnion pieces := by
      rintro ⟨x,y⟩ h
      obtain ⟨xt,yt⟩ := mem_product.mp h
      obtain ⟨ys,yn⟩ := mem_sdiff.mp yt
      have yh : y ∈ H := by simpa [S] using ys
      refine mem_biUnion.mpr ⟨y-x,by simpa [S] using H.sub_mem yh (sub x xt),?_⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xt,by simpa using yn⟩,by simp⟩
    have l := (card_le_card s).trans card_biUnion_le
    have k : ∑ h ∈ S, (pieces h).card ≤ ∑ _h ∈ S, (r+1)*e*f g :=
      sum_le_sum (fun h hh => card_image_le.trans (bd h (by simpa [S] using hh)))
    have u := l.trans k
    rw [card_product,card_sdiff_of_subset ts,sum_const,smul_eq_mul,show S.card = Nat.card H from setsize H] at u
    exact u
  have pos : 0 < Nat.card H := Nat.card_pos
  have l : min T.card (Nat.card H-T.card) ≤ (2*(r+1)*e)*f g := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ 2 * (T.card*(Nat.card H-T.card)) := by
        rcases le_total T.card (Nat.card H-T.card) with h|h
        · rw [min_eq_left h,mul_comm T.card,← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        · rw [min_eq_right h,← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (Nat.mul_le_mul_left 2 avg).trans (by apply le_of_eq; ring)
  obtain ⟨gh,gp⟩ := (mem_filter.mp hg).2
  refine ⟨g,gh,gp,f g,?_,?_,l⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at l
    omega
  · let V := T.filter (fun x => x+g ∉ T)
    have eq : T ∪ T.image (fun x => x+g) = T ∪ V.image (fun x => x+g) := by
      ext x
      simp [V]
      grind
    have d : Disjoint T (V.image (fun x => x+g)) := by
      apply Finset.disjoint_left.mpr
      intro x hx h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hy).2 hx
    rw [eq,card_union_of_disjoint d,card_image_of_injective _ (add_left_injective g)]

lemma phase (m e r b N : ℕ) (bp : 0 < b) (cap : m ≤ e*2^r) (C : ℕ → ℕ → Prop)
    (proper : ∀ t n, C t n → 0 < t ∧ t < m)
    (step : ∀ t n, C t n → N+7 ≤ n → ∃ d, 0 < d ∧ min t (m-t) ≤ b*d ∧ C (t+d) (n-7))
    (n : ℕ) (bud : N+7*(2*e+2*r*b) ≤ n) : ¬ C 1 n := by
  intro bad
  have march (z k w u t a : ℕ) (up : 0 < u) (cost : ∀ i d, t ≤ i → i < z → 0 < d →
      min i (m-i) ≤ b*d → w ≤ u*d)
      (can : u*z ≤ u*t+k*w) (run : C t a) (time : N+7*k ≤ a) :
      ∃ j c, C j c ∧ t ≤ j ∧ z ≤ j ∧ a ≤ c+7*k := by
    induction k generalizing t a with
    | zero =>
      simp only [zero_mul,add_zero] at can
      exact ⟨t,a,run,le_rfl,Nat.le_of_mul_le_mul_left can (by omega),by omega⟩
    | succ k ih =>
      by_cases done : z ≤ t
      · exact ⟨t,a,run,le_rfl,done,by omega⟩
      obtain ⟨d,p,l,h⟩ := step t a run (by omega)
      have c := cost t d le_rfl (by omega) p l
      rw [Nat.succ_mul] at can
      obtain ⟨j,c',rj,tj,le,tim⟩ := ih (t+d) (a-7) (fun i d ti => cost i d (by omega))
        (by rw [mul_add]; omega) h (by omega)
      exact ⟨j,c',rj,by omega,le,by omega⟩
  have both (i s t a : ℕ) (size : m ≤ s*2^i) (start : s ≤ t) (ca : C t a)
      (time : N+7*(2*i*b) ≤ a) : ∃ j c, C j c ∧ t ≤ j ∧ m ≤ j+s ∧ a ≤ c+7*(2*i*b) := by
    induction i generalizing t s a with
    | zero =>
      simp only [pow_zero,mul_one] at size
      exact ⟨t,a,ca,le_rfl,by omega,by omega⟩
    | succ i ih =>
      rw [pow_succ] at size
      rw [Nat.mul_succ,add_mul] at time ⊢
      have advance : ∀ t a, C t a → s ≤ t → N+7*b ≤ a →
          ∀ z, z ≤ t+s → z+s ≤ m → ∃ j c, C j c ∧ t ≤ j ∧ z ≤ j ∧ a ≤ c+7*b := by
        intro l n' cl sl tm z zl zm
        refine march z b s b l n' bp ?_ ?_ cl tm
        · exact fun x d lx xz _ h => le_trans (by omega : s ≤ min x (m-x)) h
        · rw [← mul_add]
          exact Nat.mul_le_mul_left b zl
      by_cases done : m ≤ t+s
      · exact ⟨t,a,ca,le_rfl,done,by omega⟩
      obtain ⟨j,c,cj,tj,z,tim⟩ := advance _ _ ca start (by omega) (min (2*s) (m-s))
        (by omega) (by omega)
      by_cases done : m ≤ j+s
      · exact ⟨j,c,cj,tj,done,by omega⟩
      obtain ⟨l,d,cl,jl,ml,td⟩ := ih (2*s) j c (by convert size using 1; ring)
        (by omega) cj (by omega)
      by_cases done : m ≤ l+s
      · exact ⟨l,d,cl,by omega,done,by omega⟩
      obtain ⟨x,y,h,lx,le,ty⟩ := advance _ _ cl (by
        have := proper _ _ cj
        have := proper _ _ cl
        omega) (by omega) (m-s) (by omega) (by omega)
      exact ⟨x,y,h,by omega,by omega,by omega⟩
  obtain ⟨j,c,cj,_,ej,tc⟩ := march e e 1 1 1 n (by decide) (by intros; omega) (by omega) bad (by omega)
  obtain ⟨l,d,cl,jl,ml,td⟩ := both r e j c cap ej cj (by omega)
  obtain ⟨x,y,h,_,mx,_⟩ := march m e 1 1 l d (by decide) (by intros; omega) (by omega) cl (by omega)
  exact (proper x y h).2.not_ge mx

lemma allgame (e : ℕ) (ep : 0 < e) (ex : ∀ x : A, e • x = 0)
    (B : AddSubgroup A → Finset A → ℕ → Prop)
    (move : ∀ (H : AddSubgroup A) (T : Finset A) (n : ℕ), B H T n →
    (∃ r ∈ H, r ∉ T) ∧ (7 ≤ n →
      (∃ J < H, B J {0} (n-3)) ∨
      ∀ J < H, ∃ g ∈ H, g ∉ J ∧ B H (T ∪ T.image (fun r => r+g)) (n-7)))
    (q n : ℕ) (order : Fintype.card A ≤ e*2^q)
    (budget : 14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e ≤ n) : ¬ B ⊤ {0} n := by
  classical
  have proper : ∀ H : AddSubgroup A, ∀ T : Finset A, (∀ x ∈ T, x ∈ H) →
      ∀ n, B H T n → T.card < Nat.card H := by
    intro H T sub n b
    obtain ⟨r,hr,nr⟩ := (move H T n b).1
    rw [← setsize H]
    exact card_lt_card ⟨fun x hx => by simpa using sub x hx,fun h => nr (h (by simpa))⟩
  have extend : ∀ H : AddSubgroup A, ∀ T : Finset A, (∀ x ∈ T, x ∈ H) →
      ∀ g ∈ H, ∀ x ∈ T ∪ T.image (fun r => r+g), x ∈ H := by
    intro H T sub g gh x hx
    rcases mem_union.mp hx with h|h
    · exact sub _ h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact H.add_mem (sub _ hr) gh
  let Z := fun i => 14*e+7*i*(2*e+1)+10*i*(i+1)*(i+2)*e
  suffices aux : ∀ i : ℕ, ∀ H : AddSubgroup A, Nat.card H ≤ e*2^i →
      ∀ n, Z i ≤ n → ¬ B H {0} n by
    exact aux q ⊤ (by rw [AddSubgroup.card_top,Nat.card_eq_fintype_card]; exact order) n budget
  intro i
  induction i with
  | zero =>
    intro H hh a time
    rw [pow_zero,mul_one] at hh
    have base : ∀ u : ℕ, ∀ K : AddSubgroup A, Nat.card K ≤ e → ∀ T : Finset A, 0 < T.card →
        (∀ x ∈ T, x ∈ K) → 14*Nat.card K ≤ u+7*T.card → ¬ B K T u := by
      intro u
      induction u using Nat.strong_induction_on with
      | h u ih =>
        intro K ke T pos sub le b
        have small := proper K T sub u b
        rcases (move K T u b).2 (by omega) with ⟨J,jk,bj⟩|add
        · have := half jk
          exact ih (u-3) (by omega) J (by omega) {0} (by simp) (by simp)
            (by rw [card_singleton]; omega) bj
        have kl : Nat.card K ≤ e*2^0 := by simpa using ke
        obtain ⟨g,gh,gp,d,dp,de,_⟩ := growth K e 0 ep ex kl T sub
          (fun g => B K (T ∪ T.image (fun x => x+g)) (u-7)) add pos small
        exact ih (u-7) (by omega) K ke _ (by rw [de]; omega) (extend K T sub g gh)
          (by rw [de]; omega) gp
    exact base a H hh {0} (by simp) (by simp) (by simp [Z] at time; omega)
  | succ i ih =>
    intro H size a time bad
    let C := fun (t u : ℕ) => ∃ T : Finset A, t = T.card ∧ 0 < t ∧ (∀ x ∈ T, x ∈ H) ∧ B H T u
    refine phase (Nat.card H) e (i+1) (2*(i+1+1)*e) (Z i) (by positivity) size C ?_ ?_
      a ?_ ⟨{0},by simp,by decide,by simp,bad⟩
    · rintro t u ⟨T,rfl,p,sub,b⟩
      exact ⟨p,proper _ _ sub _ b⟩
    · rintro t u ⟨T,rfl,p,sub,b⟩ enough
      rcases (move H T u b).2 (by omega) with ⟨J,jh,bj⟩|add
      · rw [pow_succ,← mul_assoc] at size
        have := half jh
        exact (ih J (by omega) _ (by omega) bj).elim
      obtain ⟨g,gh,gp,d,dp,de,l⟩ := growth H e (i+1) ep ex size T sub
        (fun g => B H (T ∪ T.image (fun x => x+g)) (u-7)) add p (proper _ _ sub _ b)
      exact ⟨d,dp,l,_,de.symm,by omega,extend H T sub g gh,gp⟩
    · apply le_trans _ time
      dsimp [Z]
      exact Nat.le_of_sub_eq_zero (by
        apply Nat.sub_eq_zero_of_le
        ring_nf
        omega)

lemma numeric (e k : ℕ) (ep : 0 < e) :
    let q := 21+k
    2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2) ≤ e*2^(20+k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  induction k with
  | zero => dsimp; ring_nf; omega
  | succ k ih =>
    dsimp at ih ⊢
    rw [← Nat.add_assoc 20 k 1,pow_succ,← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf
    omega

lemma cutoff (e m : ℕ) (ep : 0 < e) (large : e*1048576 < m) :
    ∃ q : ℕ, m ≤ e*2^q ∧
      2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2) ≤ m := by
  have hi : ∃ k : ℕ, m ≤ e*2^(21+k) := by
    refine ⟨m,(Nat.lt_two_pow_self (n := m)).le.trans ?_⟩
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 21+m)).trans
      (Nat.le_mul_of_pos_left _ ep)
  let k := Nat.find hi
  refine ⟨21+k,Nat.find_spec hi,(numeric e k ep).trans ?_⟩
  by_cases z : k = 0
  · rw [z]
    exact large.le
  have h := Nat.find_min hi (show k-1 < Nat.find hi from Nat.sub_lt (by omega) (by decide))
  rw [show 21+(k-1) = 20+k by omega] at h
  omega

end Cofactor

/-- For every finite abelian group killed by a positive e, the graph
degree below suffices if the order is at most e times 2^q. -/
lemma ratio_forces {A V : Type} [AddCommGroup A] [Fintype A] [DecidableEq V] [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (wv : V → A) (we : Sym2 V → A)
    {q e : ℕ} (ep : 0 < e) (ex : ∀ x : A, e • x = 0)
    (size : Fintype.card A ≤ e*2^q)
    (deg : 2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2) ≤ G.minDegree) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0 := by
  classical
  exact graph_forces G wv we _ deg (fun B move => Cofactor.allgame e ep ex B move q _ size le_rfl)

lemma mixed {A V : Type} [AddCommGroup A] [Fintype A] [DecidableEq V] [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (wv : V → A) (we : Sym2 V → A)
    {e : ℕ} (ep : 0 < e) (ex : ∀ x : A, e • x = 0) (large : e*1048576 < Fintype.card A)
    (deg : Fintype.card A ≤ G.minDegree) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0 := by
  obtain ⟨q,size,le⟩ := Cofactor.cutoff e _ ep large
  exact ratio_forces G wv we ep ex size (le.trans deg)

/-- Remaining groups of prime power order. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime → ¬ IsAddCyclic A →
    Fintype.card A + 1 ≤ G.minDegree → G.minDegree + 2 ≤ 2 * Fintype.card A →
    (∀ p q : ℕ, p.Prime → 2 ≤ q → Fintype.card A = p^q → (∀ x : A, p • x = 0) →
      Fintype.card A ≤ 27889) →
    (∀ p q e : ℕ, p.Prime → Fintype.card A = p^q → (∀ x : A, (p^e) • x = 0) →
      G.minDegree + 32*q < 28*(p^e-1)*q*(q+1)+76) →
    (∀ e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*1048576) →
    (∀ q e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*2^q →
      G.minDegree < 2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2)) →
    (∃ p q : ℕ, p.Prime ∧ Fintype.card A = p^q) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

/-- Remaining groups of mixed order. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime → ¬ IsAddCyclic A →
    Fintype.card A + 1 ≤ G.minDegree → G.minDegree + 2 ≤ 2 * Fintype.card A →
    (∀ p q : ℕ, p.Prime → 2 ≤ q → Fintype.card A = p^q → (∀ x : A, p • x = 0) →
      Fintype.card A ≤ 27889) →
    (∀ p q e : ℕ, p.Prime → Fintype.card A = p^q → (∀ x : A, (p^e) • x = 0) →
      G.minDegree + 32*q < 28*(p^e-1)*q*(q+1)+76) →
    (∀ e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*1048576) →
    (∀ q e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*2^q →
      G.minDegree < 2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2)) →
    ¬ (∃ p q : ℕ, p.Prime ∧ Fintype.card A = p^q) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

theorem main : H1 → H2 → OMA.R_arxiv_2407_01198_R1_H2_R2.H4 := by
  intro power other A _ _ n G _ wv we conn k comp nc lo hi elem prev
  have := conn.nonempty
  by_contra no
  have limit : ∀ e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*1048576 :=
    fun _ ep ex => le_of_not_gt (fun h => no (mixed G wv we ep ex h (by omega)))
  have bound : ∀ q e : ℕ, 0 < e → (∀ x : A, e • x = 0) → Fintype.card A ≤ e*2^q →
      G.minDegree < 2*(4*((14*e+7*q*(2*e+1)+10*q*(q+1)*(q+2)*e)+5)+2) :=
    fun _ _ ep ex h => lt_of_not_ge (fun d => no (ratio_forces G wv we ep ex h d))
  apply no
  by_cases h : ∃ p q : ℕ, p.Prime ∧ Fintype.card A = p^q
  · exact power A n G wv we conn k comp nc lo hi elem prev limit bound h
  exact other A n G wv we conn k comp nc lo hi elem prev limit bound h

end OMA.R_arxiv_2407_01198_R1_H2_R2_H4_R1
