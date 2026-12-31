import OMAStatements.S_oeis_a135908

open Finset Equiv PowerSeries OMA.S_oeis_a135908

private def f : ℕ → ℕ
  | 0 | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n+5 => 3*f (n+2)

private lemma tri (n) : 3*f n ≤ f (n+3) := by
  match n with
  | 0 | 1 => decide
  | k+2 => exact le_rfl

private lemma boundF (n x k : ℕ) (e : x+k=n) (hk : 0<k) : k*f x ≤ f n := by
  induction n using Nat.strong_induction_on generalizing x k with
  | h n ih =>
    by_cases u : 5 ≤ x
    · obtain ⟨y,rfl⟩ : ∃ y,x=y+5 := ⟨x-5,by omega⟩
      rw [f,mul_left_comm]
      have a := ih (n-3) (by omega) (y+2) k (by omega) hk
      exact (Nat.mul_le_mul_left 3 a).trans (by simpa [Nat.sub_add_cancel (show 3 ≤ n by omega)] using tri (n-3))
    by_cases v : 5 ≤ k
    · have a := ih (n-3) (by omega) x (k-3) (by omega) (by omega)
      calc
        _ ≤ 3*(k-3)*f x := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 3*f (n-3) := by rw [mul_assoc];exact Nat.mul_le_mul_left 3 a
        _ ≤ _ := by simpa [Nat.sub_add_cancel (show 3 ≤ n by omega)] using tri (n-3)
    subst n
    interval_cases k <;> interval_cases x <;> decide

private abbrev P (n) := Perm (Fin n)
private abbrev ab {n} (S : Finset (P n)) := ∀ p ∈ S,∀ q ∈ S,Commute p q

-- In one fiber of evaluation at x, divide by a representative. Commutation
-- forces all these quotients to fix the entire set of images of x.
private lemma upper {n} (K : Finset (Fin n)) (S : Finset (P n)) (h : ab S)
    (fixes : ∀ p ∈ S,∀ i,i ∉ K → p i=i) : #S ≤ f #K := by
  induction K using Finset.strongInductionOn generalizing S with
  | _ K ih =>
    obtain rfl|⟨x,hx⟩ := K.eq_empty_or_nonempty
    · apply card_le_one.mpr
      intro p hp q hq
      ext i
      rw [fixes p hp i (by simp),fixes q hq i (by simp)]
    obtain rfl|hs := S.eq_empty_or_nonempty
    · simp
    let T := S.image (fun p => p x)
    have ht : T ⊆ K := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      by_contra hv
      exact hv ((p.injective (fixes p hp (p x) hv).symm) ▸ hx)
    have hn : T.Nonempty := hs.image _
    rw [card_eq_sum_card_image (fun p => p x) S]
    refine (sum_le_sum (g:=fun _ => f #(K \ T)) ?_).trans ?_
    · intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      rw [← card_image_of_injective _ (show Function.Injective (fun p : P n => g⁻¹*p)
        from fun _ _ e => mul_left_cancel e)]
      apply ih _ (sdiff_ssubset ht hn)
      · intro u hu v hv
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
        replace hp := (mem_filter.mp hp).1
        replace hq := (mem_filter.mp hq).1
        exact ((Commute.refl g⁻¹).mul_right (h g hg q hq).inv_left).mul_left
          ((h p hp g hg).inv_right.mul_right (h p hp q hq))
      · intro u hu i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        rw [Perm.mul_apply,Perm.inv_eq_iff_eq]
        by_cases hi' : i ∈ K
        · obtain ⟨q,hq,rfl⟩ := mem_image.mp (show i ∈ T from by simpa [hi'] using hi)
          have c (v) (hv : v ∈ S) : v (q x) = q (v x) :=
            congrArg (fun w : P n => w x) (h v hv q hq).eq
          rw [c p hp,c g hg,he]
        rw [fixes p hp _ hi',fixes g hg _ hi']
    · rw [sum_const,smul_eq_mul,card_sdiff_of_subset ht]
      exact boundF _ _ _ (Nat.sub_add_cancel (card_le_card ht)) (card_pos.mpr hn)

private lemma lower (n) : ∃ S : Finset (P n), ab S ∧ #S=f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 5 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
      obtain ⟨A,a,hA⟩ := ih 3 (by omega)
      obtain ⟨B,b,hB⟩ := ih (k+2) (by omega)
      let e := finSumFinEquiv.trans (finCongr (show 3+(k+2)=k+5 by omega))
      let g := e.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin 3) (Fin (k+2)))
      refine ⟨(A ×ˢ B).image g,?_,?_⟩
      · intro p hp q hq
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
        obtain ⟨ax,bx⟩ := mem_product.mp hx
        obtain ⟨ay,by'⟩ := mem_product.mp hy
        exact (show Commute x y from Prod.ext (a _ ax _ ay).eq (b _ bx _ by').eq).map g
      rw [card_image_of_injective _ (show Function.Injective g from e.permCongrHom.injective.comp Perm.sumCongrHom_injective),
        card_product,hA,hB]
      rfl
    by_cases hz : n=0
    · subst n
      exact ⟨{1},by simp [ab],rfl⟩
    have : NeZero n := ⟨hz⟩
    refine ⟨univ.image (fun i : Fin n => Equiv.addLeft i),?_,?_⟩
    · intro p hp q hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      apply Perm.ext
      intro i
      exact add_left_comm _ _ _
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    · interval_cases n <;> first | contradiction | rfl
    intro i j h
    simpa using congrArg (fun v : P n => v 0) h

private lemma value (n) : a n = if n ≤ 2 then 0 else f n-1 := by
  classical
  unfold a
  split_ifs with hn
  · have c : ∀ p q : P n,p*q=q*p := by interval_cases n <;> decide +kernel
    rw [sup_eq_zero]
    intro S hS
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨q,hq⟩ := (mem_filter.mp hS).2.1 p hp
    exact hq (c _ _)
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro S hS
    obtain ⟨u,v⟩ := (mem_filter.mp hS).2
    have h1 : 1 ∉ S := by simpa using u 1
    have h : ab (insert 1 S) := by
      simp only [ab,forall_mem_insert,Commute,SemiconjBy,one_mul,mul_one,true_and]
      exact ⟨by simp,v⟩
    have b := upper univ _ h (by simp)
    rw [card_insert_of_notMem h1,card_univ,Fintype.card_fin] at b
    omega
  obtain ⟨S,hS,v⟩ := lower n
  refine le_trans (b:=#(S.erase 1)) (by rw [← v];exact pred_card_le_card_erase)
    (le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,?_,?_⟩))
  · intro p hp
    obtain ⟨hp,_⟩ := mem_erase.mp hp
    obtain ⟨x,hx⟩ : ∃ i,p i ≠ i := by
      by_contra! ht
      exact hp (Perm.ext ht)
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x,p x} : Finset _) < #(univ : Finset (Fin n)) from by
        have := card_insert_le x {p x}
        rw [card_univ,Fintype.card_fin]
        simp only [card_singleton] at this
        omega)
    simp only [mem_insert,mem_singleton,not_or] at hk
    refine ⟨swap (p x) k,fun e => ?_⟩
    have d := congrArg (fun v : P n => v x) e
    change p (swap (p x) k x) = swap (p x) k (p x) at d
    rw [swap_apply_of_ne_of_ne hx.symm (Ne.symm hk.1),swap_apply_left] at d
    exact hk.2 d.symm
  · exact fun p hp q hq => (hS p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)).eq

private lemma fpos (n) : 1 ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k+5 =>
      rw [f]
      have := ih (k+2) (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a135908.main := by
  have recA (n) (h : 7<n) : (a n : ℤ) = a (n-1)+3*a (n-3)-3*a (n-4) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp (disch:=omega) [value,Nat.add_sub_assoc]
    have := fpos (k+4)
    have := fpos (k+5)
    rw [show f (k+8)=3*f (k+5) from rfl,show f (k+7)=3*f (k+4) from rfl]
    omega
  refine ⟨recA,?_⟩
  ring_nf
  ext n
  simp only [map_sub,map_add,← map_ofNat C,coeff_mul_C,coeff_X_pow,coeff_mul_X_pow',coeff_mk]
  by_cases h : n ≤ 7
  · interval_cases n <;> norm_num [value,f]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
  have t := recA (k+8) (by omega)
  simp (disch:=omega) [Nat.add_sub_assoc] at t ⊢
  linear_combination t
