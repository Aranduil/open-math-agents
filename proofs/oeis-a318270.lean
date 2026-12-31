import OMAStatements.S_oeis_a318270

open OMA.S_oeis_a318270 Finset Equiv PowerSeries

private abbrev Vtx (n) := Fin 2 × Fin n
variable {n : ℕ}
private abbrev pairs (t : Finset (Vtx n)) :=
  (univ : Finset (Perm (Vtx n))).filter fun f => ∀ v,f (f v)=v ∧ (f v=v ↔ v ∉ t)

private lemma cutSum {M : Type*} [AddCommMonoid M] {t : Finset (Vtx n)} {v w}
    (hv : v ∈ t) (hw : w ∈ t) (d : w ≠ v) (F : Perm (Vtx n) → M) :
    ∑ f ∈ (pairs t).filter (fun f => f v=w),F f =
      ∑ g ∈ pairs ((t.erase v).erase w),F (g * swap v w) := by
  apply sum_nbij' (fun f => f * swap v w) (fun g => g * swap v w)
  · intro f hf
    simp only [pairs,mem_filter,mem_univ,true_and] at hf ⊢
    obtain ⟨h,e⟩ := hf
    have u : f w=v := e ▸ (h v).1
    intro x
    simp only [Perm.mul_apply,mem_erase,swap_apply_def]
    have := h x
    grind
  · intro g hg
    simp only [pairs,mem_filter,mem_univ,true_and] at hg ⊢
    have a := (hg v).2.mpr (by simp)
    have b := (hg w).2.mpr (by simp)
    refine ⟨fun x => ?_,by simp [b]⟩
    have := hg x
    simp only [Perm.mul_apply,mem_erase,swap_apply_def] at this ⊢
    grind
  all_goals intro f _;simp [mul_assoc]

private def D : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | m+2 => (m+1)*D m

private lemma cntPairs (t : Finset (Vtx n)) : #(pairs t)=D #t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    obtain rfl|⟨v,hv⟩ := t.eq_empty_or_nonempty
    · have e : pairs (∅ : Finset (Vtx n))={1} := by
        ext f
        simp [pairs,Perm.ext_iff]
        grind
      rw [e]
      rfl
    have m : ∀ f ∈ pairs t,f v ∈ t.erase v := by
      intro f hf
      have h := (mem_filter.mp hf).2
      simp only [mem_erase]
      have := h v
      have := h (f v)
      grind
    rw [card_eq_sum_card_fiberwise (s:=pairs t) (f:=fun f : Perm (Vtx n) => f v) (t:=t.erase v) m]
    calc
      _ = ∑ _ ∈ t.erase v,D (#t-2) := by
        refine sum_congr rfl fun w hw => ?_
        obtain ⟨d,hw'⟩ := mem_erase.mp hw
        rw [card_eq_sum_ones,cutSum hv hw' d,← card_eq_sum_ones,
          ih _ ((erase_subset w _).trans_ssubset (erase_ssubset hv)),
          card_erase_of_mem hw,card_erase_of_mem hv,Nat.sub_sub]
      _ = _ := by
        rw [sum_const,smul_eq_mul,card_erase_of_mem hv]
        have : 0 < #t := card_pos.mpr ⟨v,hv⟩
        match e : #t with
        | 0 => omega
        | 1 => simp [D]
        | k+2 => rfl

-- Expose the partners of the vertices in s. Each partner outside the
-- active ladder, or across a non-edge, contributes X.
private noncomputable def labelV (s : Finset (Vtx n)) (f : Perm (Vtx n)) (v : Vtx n) : ℤ⟦X⟧ :=
  if f v ∈ s ∧ ladderAdj v (f v) then 1 else X

private noncomputable def wt (s : Finset (Vtx n)) (f : Perm (Vtx n)) :=
  ∏ v ∈ s,labelV s f v

private noncomputable def W (t s : Finset (Vtx n)) := ∑ f ∈ pairs t,wt s f

private lemma splitV {s t : Finset (Vtx n)} (hs : s ⊆ t) {v} (hv : v ∈ s)
    {f} (hf : f ∈ pairs t) :
    wt s f = X*wt (s.erase v) f +
      if f v ∈ s ∧ ladderAdj v (f v) then
        (1-X^2)*wt ((s.erase v).erase (f v)) f else 0 := by
  have h := (mem_filter.mp hf).2
  have a := (h v).1
  have b := (h v).2.not.mpr (not_not.mpr (hs hv))
  have symmV : ladderAdj (f v) v ↔ ladderAdj v (f v) := by unfold ladderAdj;grind
  unfold wt
  rw [← mul_prod_erase s _ hv]
  by_cases u : f v ∈ s
  · have w := mem_erase.mpr ⟨b,u⟩
    let r := (s.erase v).erase (f v)
    have e (z) (hz : z=s ∨ z=s.erase v) : ∏ x ∈ r,labelV z f x = ∏ x ∈ r,labelV r f x := by
      apply prod_congr rfl
      intro x hx
      have := (h x).1
      simp only [r,mem_erase] at hx
      have d : f x ≠ v := by grind
      have c : f x ≠ f v := by grind
      rcases hz with rfl|rfl <;> simp [r,labelV,d,c]
    rw [← mul_prod_erase _ (labelV s f) w,← mul_prod_erase _ (labelV (s.erase v) f) w,
      e s (.inl rfl),e _ (.inr rfl)]
    by_cases adj : ladderAdj v (f v) <;>
      simp [labelV,a,u,symmV,adj,hv,r]
    ring
  have e : ∏ x ∈ s.erase v,labelV s f x = ∏ x ∈ s.erase v,labelV (s.erase v) f x := by
    refine prod_congr rfl fun x hx => ?_
    have := (h x).1
    have := (mem_erase.mp hx).2
    have d : f x ≠ v := by grind
    simp [labelV,d]
  rw [e]
  simp [labelV,u]

private lemma wstep {s t : Finset (Vtx n)} (hs : s ⊆ t) {v} (hv : v ∈ s) :
    W t s = X * W t (s.erase v) + (1-X^2) *
      ∑ w ∈ s.filter (ladderAdj v),W ((t.erase v).erase w) ((s.erase v).erase w) := by
  unfold W
  have e (w) (hw : w ∈ s.filter (ladderAdj v)) :
      (∑ g ∈ pairs ((t.erase v).erase w),wt ((s.erase v).erase w) g) =
      ∑ f ∈ pairs t,if f v=w then wt ((s.erase v).erase w) f else 0 := by
    obtain ⟨u,h⟩ := mem_filter.mp hw
    have d : w ≠ v := by rintro rfl; simp [ladderAdj] at h
    rw [← sum_filter,cutSum (hs hv) (hs u) d]
    refine sum_congr rfl fun g _ => prod_congr rfl fun x hx => ?_
    obtain ⟨a,hx⟩ := mem_erase.mp hx
    simp only [labelV,Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp hx).1 a]
  rw [sum_congr rfl e,sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f hf
  simp [splitV hs hv hf,mul_ite]

-- First index counts vertices outside s still to be paired, second index
-- extracts the coefficient marking the number of endpoints off edges.
private abbrev R := ℕ → ℕ → ℤ
private def pushV (A B : R) : R := fun j e =>
  (if 1 ≤ e then A (j+1) (e-1) else 0) + B j e - if 2 ≤ e then B j (e-2) else 0

private def goodV (s : Finset (Vtx n)) (A : R) := ∀ t,s ⊆ t → ∀ j,#t = #s+j →
  ∀ e,coeff e (W t s) = A j e

private lemma stepV {s : Finset (Vtx n)} {v} {A B : R} (hv : v ∈ s)
    (h : goodV (s.erase v) A)
    (g : ∀ (P : Vtx n → ℤ) j e,
      (∀ w ∈ s.filter (ladderAdj v),∀ U,goodV ((s.erase v).erase w) U → P w=U j e) →
       ∑ w ∈ s.filter (ladderAdj v),P w=B j e) : goodV s (pushV A B) := by
  intro t hs j he e
  have a := h t ((erase_subset _ _).trans hs) (j+1)
    (by rw [card_erase_of_mem hv];have := card_pos.mpr ⟨v,hv⟩;omega)
  have b (k) : coeff k (∑ w ∈ s.filter (ladderAdj v),
      W ((t.erase v).erase w) ((s.erase v).erase w)) = B j k := by
    rw [map_sum]
    apply g
    intro w hw U hu
    obtain ⟨m,l⟩ := mem_filter.mp hw
    have d : w ≠ v := by rintro rfl;simp [ladderAdj] at l
    have r := erase_subset_erase v hs
    have u := mem_erase.mpr ⟨d,m⟩
    refine hu _ (erase_subset_erase w r) _ ?_ k
    have := card_pos.mpr ⟨w,u⟩
    rw [card_erase_of_mem (r u),card_erase_of_mem u,card_erase_of_mem (hs hv),
      card_erase_of_mem hv]
    rw [card_erase_of_mem hv] at this
    omega
  rw [wstep hs hv,sub_mul,one_mul,map_add,map_sub,coeff_X_pow_mul',
    ← pow_one (X : ℤ⟦X⟧),coeff_X_pow_mul']
  simp only [b,a,pushV,add_sub_assoc]

private abbrev Row := ℕ → R
private def advance (u : Row) : Row
  | 0 => pushV (pushV (u 0) (u 1)) (u 0 + u 2)
  | 1 => pushV (u 0) (u 1)
  | _+2 => pushV (pushV (u 0) (u 1)) (u 0)
private def V : ℕ → Row
  | 0 => fun i j e => if i=0 ∧ e=0 then D j else 0
  | k+1 => advance (V k)

private def lad (r : Fin 2) (a b : ℕ) : Finset (Vtx n) :=
  univ.filter fun x => x.2.val < if x.1=r then a else b
private abbrev tip (r : Fin 2) (a : ℕ) (h : a<n) : Vtx n := (r,⟨a,h⟩)

private lemma tipmem (r a b) (h : a<n) : tip r a h ∈ lad r (a+1) b := by
  simp [tip,lad]
private lemma trimL (r a b) (h : a<n) :
    (lad r (a+1) b).erase (tip r a h) = lad r a b := by
  ext ⟨x,y⟩
  simp [tip,lad,Fin.ext_iff]
  split <;> omega

private lemma revL (r a b) : lad (n:=n) r a b = lad (r+1) b a := by
  ext ⟨x,y⟩
  fin_cases r <;> fin_cases x <;> simp [lad]

private def prevL (r : Fin 2) (a : ℕ) (h : a<n) : Finset (Vtx n) :=
  if k : 0 < a then {tip r (a-1) (by omega)} else ∅
private lemma adjL (r a b) (h : a<n) :
    (lad r (a+1) b).filter (ladderAdj (tip r a h)) =
      (if a < b then insert (tip (r+1) a h) (prevL r a h) else prevL r a h) := by
  ext ⟨x,y⟩
  have q (i : Fin 2) : i = r+1 ↔ i ≠ r := by fin_cases r <;> fin_cases i <;> decide
  simp only [prevL,lad,mem_filter,mem_univ,true_and,tip,ladderAdj]
  split_ifs <;> simp only [mem_insert,mem_singleton,Prod.mk.injEq,notMem_empty,or_false,q]
  all_goals simp only [iff_false,ne_eq,Fin.ext_iff] at *;omega

private lemma baseL (n) (r) : goodV (lad (n:=n) r 0 0) (V 0 0) := by
  have h : lad (n:=n) r 0 0=∅ := by simp [lad]
  rw [h]
  intro t _ j he e
  simp only [card_empty,zero_add] at he
  simp [W,wt,cntPairs,he,V]
  rw [← map_natCast (C : ℤ →+* ℤ⟦X⟧),coeff_C]

private lemma shapes (k : ℕ) :
    (k ≤ n → ∀ r,goodV (lad (n:=n) r k k) (V k 0)) ∧
    (∀ a,k=a+1 → k ≤ n → ∀ r,goodV (lad (n:=n) r k a) (V k 1)) ∧
    (∀ a,k=a+1 → k < n → ∀ r,goodV (lad (n:=n) r (k+1) a) (V k 2)) := by
  induction k with
  | zero => exact ⟨fun _ => baseL n,by simp,by simp⟩
  | succ k ih =>
    have tail (hk : k<n) (r) : goodV (lad (n:=n) r (k+1) k) (V (k+1) 1) := by
      apply stepV (tipmem r k k hk) (A:=V k 0) (B:=V k 1)
      · rw [trimL]
        exact ih.1 (by omega) r
      intro P j e h
      rw [adjL,if_neg (by omega)] at h ⊢
      cases k with
      | zero => simp [prevL,V]
      | succ a =>
        simp only [prevL,dif_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel,sum_singleton] at h ⊢
        apply h _ (mem_singleton_self _)
        rw [trimL,trimL,revL]
        exact ih.2.1 _ rfl (by omega) _
    refine ⟨?_,fun a e hk => by cases e;exact tail hk,?_⟩
    · intro hk r
      apply stepV (tipmem r k (k+1) hk) (A:=V (k+1) 1) (B:=V k 0 + V k 2)
      · rw [trimL,revL]
        exact tail hk _
      intro P j e h
      rw [adjL,if_pos (by omega)] at h ⊢
      have u : tip (r+1) k hk ∉ prevL r k hk := by
        unfold prevL
        split <;> simp [tip]
      rw [sum_insert u,Pi.add_apply,Pi.add_apply]
      congr 1
      · apply h _ (mem_insert_self _ _)
        rw [trimL,revL,trimL]
        exact ih.1 (by omega) _
      cases k with
      | zero => simp [prevL,V]
      | succ a =>
        simp only [prevL,dif_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel,sum_singleton] at h ⊢
        apply h _ (mem_insert_of_mem (mem_singleton_self _))
        rw [trimL,trimL,revL]
        exact ih.2.2 _ rfl hk _
    · rintro a e hk r
      cases e
      apply stepV (tipmem r (k+1) k hk) (A:=V (k+1) 1) (B:=V k 0)
      · rw [trimL]
        exact tail (by omega) _
      intro P j e h
      rw [adjL,if_neg (by omega)] at h ⊢
      simp only [prevL,dif_pos (Nat.zero_lt_succ _),Nat.add_sub_cancel,sum_singleton] at h ⊢
      apply h _ (mem_singleton_self _)
      rw [trimL,trimL]
      exact ih.1 (by omega) _

private lemma totalV (n e : ℕ) : V n 0 0 e =
    (#{f ∈ pairs (univ : Finset (Vtx n)) | #{v | ¬ladderAdj v (f v)} = e}:ℤ) := by
  have h := (shapes (n:=n) n).1 le_rfl 0
  have z : lad (n:=n) 0 n n = univ := by ext x;simp [lad]
  rw [z] at h
  rw [← h univ le_rfl 0 (by simp) e]
  simp only [W,wt,labelV,map_sum,mem_univ,true_and,prod_ite,prod_const_one,prod_const,
    one_mul,coeff_X_pow]
  simp [eq_comm]

private lemma countV (n) : (a n:ℤ) = V n 0 0 10 := by
  rw [totalV,a,pairs,filter_filter]
  congr 2
  apply filter_congr
  intro f _
  have h := card_filter_add_card_filter_not (s:=univ) (fun v => ladderAdj v (f v))
  simp at h
  simp
  omega

private def qc (i : ℕ) : ℤ := [1, -11, 49, -105, 75, 123, -278, 82, 250, -210, -90, 150, 5, -55, 5, 11, -1, -1].getD i 0
private def pc (i : ℕ) : ℤ := [0, 0, 0, 0, 0, 186, 1620, 5502, 9636, 10020, 6612, 3012, 888, 228, 20, 6, 0].getD i 0

private def Y (m : ℕ) : Row := fun s j e =>
  ∑ i ∈ range 18, qc i * V (m+17-i) s j e

private lemma advanceY (m s j e) : Y (m+1) s j e = advance (Y m) s j e := by
  have h : Y (m+1) s j e =
      ∑ i ∈ range 18,qc i * advance (V (m+17-i)) s j e := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show m+1+17-i=m+17-i+1 by omega,V]
  rw [h]
  rcases s with _|_|s <;>
    simp [advance,pushV,Y,mul_add,mul_sub,mul_ite,sum_add_distrib,sum_sub_distrib,
      sum_ite_irrel]

set_option maxHeartbeats 2000000 in
private lemma nullY (m s j e) (hs : s≤2) (h : j+e ≤ 10) : Y m s j e = 0 := by
  induction m generalizing s j e with
  | zero =>
    have z : ∀ s < 3,∀ j < 11,∀ e < 11,j+e ≤ 10 → Y 0 s j e = 0 := by decide +kernel
    exact z _ (by omega) _ (by omega) _ (by omega) h
  | succ m ih =>
    rw [advanceY]
    rcases s with _|_|s <;> simp only [advance,pushV,Pi.add_apply] <;> split_ifs <;>
      simp (disch:=omega) [ih]

set_option maxHeartbeats 2000000 in
private lemma residualV (n) :
    ∑ i ∈ range 18,qc i * (if i ≤ n then V (n-i) 0 0 10 else 0) =
      if n ∈ range 17 then pc n else 0 := by
  split
  · have z : ∀ n < 17,∑ i ∈ range 18,qc i * (if i ≤ n then V (n-i) 0 0 10 else 0) =
        pc n := by decide +kernel
    exact z n (mem_range.mp ‹_›)
  rename_i h
  simp only [mem_range] at h
  obtain ⟨m,rfl⟩ : ∃ m,n=m+17 := ⟨n-17,by omega⟩
  rw [← nullY m 0 0 10 (by decide) (by decide)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [if_pos (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a318270.main := by
  suffices (PowerSeries.mk fun n => (a n:ℚ)) *
      (∑ i ∈ range 18,(qc i : ℚ⟦X⟧)*X^i) =
      ∑ i ∈ range 17,(pc i : ℚ⟦X⟧)*X^i by
    convert this using 2 <;>
      simp only [sum_range_succ,sum_range_zero,qc,pc,List.getD_cons_succ,List.getD_cons_zero] <;>
      push_cast <;> ring
  have h (n) : (a n:ℚ) = (V n 0 0 10:ℚ) := by rw [← countV];simp
  ext n
  conv_rhs =>
    simp only [map_sum,← map_intCast (C (R:=ℚ)),coeff_C_mul,coeff_X_pow,mul_ite,mul_one,
      mul_zero,sum_ite_eq]
  simp only [mul_sum,map_sum,← map_intCast (C (R:=ℚ)),mul_left_comm (PowerSeries.mk _),
    coeff_C_mul,coeff_mul_X_pow',coeff_mk,h,mul_ite,mul_zero]
  have e := congrArg (Int.cast (R:=ℚ)) (residualV n)
  push_cast at e
  simpa [mul_ite] using e
