import OMAReductions.R_mo_161287_R3_H1_R1_H1_R1

open Function Equiv Equiv.Perm Finset Relation
open Nat (card)

namespace OMA.R_mo_161287_R3_H1_R1_H1_R1_H4_R1

private theorem per_pos_of_finite {D : Type} [Finite D] (f : Perm D) (z : D) : 0 < minimalPeriod f z := by
  have h : 0 < orderOf f := (isOfFinOrder_of_finite f).orderOf_pos
  refine minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts h ?_)
  change (⇑f)^[orderOf f] z = z
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

private theorem mp_iter {D : Type} [Finite D] (f : Perm D) (z : D) (r : ℕ) : minimalPeriod f ((⇑f)^[r] z) = minimalPeriod f z :=
  minimalPeriod_apply_iterate (mk_mem_periodicPts (per_pos_of_finite f z) (isPeriodicPt_minimalPeriod f z)) r

private theorem iter_mod {D : Type} [Finite D] (f : Perm D) (z : D) (k : ℕ) :
    (⇑f)^[k] z = (⇑f)^[k % minimalPeriod f z] z :=
  Function.iterate_mod_minimalPeriod_eq.symm

private theorem sum_rot {D : Type} [Finite D] (f : Perm D) (o : D → ℤ) (z : D) (n r : ℕ)
    (hn : minimalPeriod f z = n) (hn0 : 0 < n) :
    ∑ i ∈ range n, o ((⇑f)^[i] ((⇑f)^[r] z)) = ∑ i ∈ range n, o ((⇑f)^[i] z) := by
  refine Finset.sum_nbij (fun i => (i + r) % n) ?_ ?_ ?_ ?_
  · intro i _; exact mem_range.mpr (Nat.mod_lt _ hn0)
  · intro a ha b hb h
    simp only [mem_coe, mem_range] at ha hb
    have h1 : a ≡ b [MOD n] := Nat.ModEq.add_right_cancel' r h
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1
  · intro j hj
    simp only [mem_coe, mem_range] at hj
    refine ⟨(j + (n - r % n)) % n, mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hn0)), ?_⟩
    dsimp only
    rw [Nat.mod_add_mod]
    have h1 := Nat.div_add_mod r n
    have h2 := Nat.mod_lt r hn0
    have h3 : j + (n - r % n) + r = j + (1 + r / n) * n := by rw [Nat.add_mul, one_mul, mul_comm (r / n) n]; omega
    rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · intro i _
    rw [← Function.iterate_add_apply, iter_mod f z (i + r), hn]

private theorem sc_lt {D : Type} (e f : Perm D) (m : ℕ) (z : D) :
    ∑ i ∈ range m, 5 ^ (m - 1 - i) * min (minimalPeriod f (e ((⇑f)^[i] z)) - 5) 4 < 5 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h1 : ∑ i ∈ range m, 5 ^ (m - i) * min (minimalPeriod f (e ((⇑f)^[i] z)) - 5) 4 =
        5 * ∑ i ∈ range m, 5 ^ (m - 1 - i) * min (minimalPeriod f (e ((⇑f)^[i] z)) - 5) 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := mem_range.mp hi
      rw [← mul_assoc, ← pow_succ', show m - 1 - i + 1 = m - i by omega]
    rw [h1, pow_succ']
    have h4 : min (minimalPeriod f (e ((⇑f)^[m] z)) - 5) 4 ≤ 4 := Nat.min_le_right _ _
    omega


open Classical in
def H1 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=9→(∀ r<9,W 9 ((⇑f)^[r] z)≤W 9 z)→0≤W 6 z→W 6 z<7751→10*(6-(9:ℤ))+∑ i∈range 9,o ((⇑f)^[i] z)≤0

open Classical in
def H2 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=9→(∀ r<9,W 9 ((⇑f)^[r] z)≤W 9 z)→7751≤W 6 z→W 6 z<15625→10*(6-(9:ℤ))+∑ i∈range 9,o ((⇑f)^[i] z)≤0

open Classical in
def H3 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=10→(∀ r<10,W 10 ((⇑f)^[r] z)≤W 10 z)→0≤W 6 z→W 6 z<7002→10*(6-(10:ℤ))+∑ i∈range 10,o ((⇑f)^[i] z)≤0

open Classical in
def H4 : Prop :=
 let C:=fun {D:Type}(g:Perm D)=>card (Quotient (SameCycle.setoid g))
 let O:=fun (D:Type)(e v f:Perm D)=>let M:Setoid D:=⟨EqvGen (fun x y=>y=e x∨y=v x∨y=f x),EqvGen.is_equivalence _⟩;v*f*e=1∧card D+2*card (Quotient M)=C e+C v+C f∧∀ x,¬f.SameCycle x (e x)
 let P:=fun {D:Type}(e:Perm D)=>∀ x,e (e x)=x∧e x≠x
 let K:=fun {D:Type}(e f:Perm D)=>∃ k:D→Fin 4,(∀ x,k (e x)≠k x)∧∀ x,k (f x)=k x
 ∀ (D:Type)[Fintype D](e v f:Perm D),(O D e v f∧P e∧(∀ x,v (v (v x))=x)∧(∀ x,¬f.SameCycle x (v x))∧¬K e f∧(∀ x,5 ≤ minimalPeriod f x)∧∀ (T:Type)[Finite T](a b c:Perm T),O T a b c→P a→C c<C f→K a c)→
 let mp:=minimalPeriod f;let L:=[85,86,92,102,108,119,124,136,140];let A:=[1,2,3,4,6,7,12,13,14,17,18,19,22,27,32,42]
 let rg:=fun (i:ℕ)(w:D)=>let v:=L.getD i 0;let t:=min (mp w) 12;v / 16 ≤ t ∧ t ≤ v % 16
 let F:=fun (s:ℤ)(m n:ℕ)(w:D)=>((List.range m).foldl (fun (a:Prop×List D×ℕ) _=>let b:=a.2.2 % 256;let p:=A.getD (b / 16) 0;let u:=e ((f^(s*(p % 5:ℕ))) (a.2.1.getD (p / 5) w));(a.1∧rg (b % 16) u,a.2.1++[u],a.2.2 / 256)) (rg (n / 16 % 16) w∧rg (n / 256 % 16) (e w),[w,e w],n / 4096)).1
 let g:=fun (s:ℤ)(m n:ℕ)(y:D)=>(if F s m n (e y) then (1:ℤ) else 0)-if F s m n y then 1 else 0
 let o:=fun y=>((List.range 35).foldl (fun (a:ℤ×ℕ) i=>let m:=a.2 % 16;(a.1+g 1 m a.2 y+if i<32 then g (-1) m a.2 y else 0,a.2 / (4096*256^m))) (0,0xd424a0c090104000678a0c09010400065690104000654d030206093104603578d424a4c090104000678d0a0931040006763020c01040006762090104000675f4e0a0639116450355830236090134603557d0b0a39010450065733206093104600557a09045006543023601044035563020601144035563020931043036563023a05093134004858c0a0509340045563620c390104003657302390134003656302396104003656c0104003654c06090134000856c09413400065594104000654906141653604165281735063436357150634063480716343434706143433706140433604141240611200)).1
 let W:=fun (k:ℕ)(z:D)=>∑ i∈range k,5^(k-1-i)*min (mp (e ((⇑f)^[i] z))-5) 4
 ∀ z,mp z=10→(∀ r<10,W 10 ((⇑f)^[r] z)≤W 10 z)→7002≤W 6 z→W 6 z<15625→10*(6-(10:ℤ))+∑ i∈range 10,o ((⇑f)^[i] z)≤0

open Classical in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_161287_R3_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 D inst e v f hcrit mp L A rg F g o z hz
  let W := fun (k : ℕ) (w : D) => ∑ i ∈ range k, 5 ^ (k - 1 - i) * min (minimalPeriod f (e ((⇑f)^[i] w)) - 5) 4
  rcases hz with hz9 | hz10
  · obtain ⟨r0, _, hmax⟩ := Finset.exists_max_image (range 9) (fun r => W 9 ((⇑f)^[r] z)) ⟨0, mem_range.mpr (by decide)⟩
    set z' := (⇑f)^[r0] z
    have hz' : mp z' = 9 := by change minimalPeriod f z' = 9; rw [mp_iter]; exact hz9
    have hcan : ∀ r < 9, W 9 ((⇑f)^[r] z') ≤ W 9 z' := by
      intro r hr
      have hrot : (⇑f)^[r] z' = (⇑f)^[(r + r0) % 9] z := by
        simp only [z', ← Function.iterate_add_apply]; rw [iter_mod f z (r + r0)]; change (⇑f)^[(r + r0) % mp z] z = _; rw [hz9]
      rw [hrot]; exact hmax ((r + r0) % 9) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hlt : W 6 z' < 15625 := sc_lt e f 6 z'
    have hsum : ∑ i ∈ range (mp z), o ((⇑f)^[i] z) = ∑ i ∈ range 9, o ((⇑f)^[i] z') := by
      rw [hz9]; exact (sum_rot f o z 9 r0 hz9 (by decide)).symm
    change 10 * (6 - (mp z : ℤ)) + ∑ i ∈ range (mp z), o ((⇑f)^[i] z) ≤ 0
    rw [hsum, hz9]
    by_cases c1 : W 6 z' < 7751
    · exact h1 D e v f hcrit z' hz' hcan (Nat.zero_le _) c1
    · exact h2 D e v f hcrit z' hz' hcan (Nat.le_of_not_lt c1) hlt
  · obtain ⟨r0, _, hmax⟩ := Finset.exists_max_image (range 10) (fun r => W 10 ((⇑f)^[r] z)) ⟨0, mem_range.mpr (by decide)⟩
    set z' := (⇑f)^[r0] z
    have hz' : mp z' = 10 := by change minimalPeriod f z' = 10; rw [mp_iter]; exact hz10
    have hcan : ∀ r < 10, W 10 ((⇑f)^[r] z') ≤ W 10 z' := by
      intro r hr
      have hrot : (⇑f)^[r] z' = (⇑f)^[(r + r0) % 10] z := by
        simp only [z', ← Function.iterate_add_apply]; rw [iter_mod f z (r + r0)]; change (⇑f)^[(r + r0) % mp z] z = _; rw [hz10]
      rw [hrot]; exact hmax ((r + r0) % 10) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hlt : W 6 z' < 15625 := sc_lt e f 6 z'
    have hsum : ∑ i ∈ range (mp z), o ((⇑f)^[i] z) = ∑ i ∈ range 10, o ((⇑f)^[i] z') := by
      rw [hz10]; exact (sum_rot f o z 10 r0 hz10 (by decide)).symm
    change 10 * (6 - (mp z : ℤ)) + ∑ i ∈ range (mp z), o ((⇑f)^[i] z) ≤ 0
    rw [hsum, hz10]
    by_cases c1 : W 6 z' < 7002
    · exact h3 D e v f hcrit z' hz' hcan (Nat.zero_le _) c1
    · exact h4 D e v f hcrit z' hz' hcan (Nat.le_of_not_lt c1) hlt

end OMA.R_mo_161287_R3_H1_R1_H1_R1_H4_R1
