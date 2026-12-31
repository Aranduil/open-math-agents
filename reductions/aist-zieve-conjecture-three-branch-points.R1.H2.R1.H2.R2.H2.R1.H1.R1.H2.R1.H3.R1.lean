import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

-- Higher-Genus Zieve H2.R1.H3.R1 (Unconditional All-d All-h >= 2 Proof of a.count 2 <= h)
-- Credit: @pokemonlover1234
--
-- Lossless 2-way reduction of H2.R1.H3 (h >= 2, r3(a) = 1, r3(b) >= 2, r3(c) >= 2)
-- banking the sharp all-d all-h >= 2 genus-dependent regime a.count 2 <= h (~53.6% of H3)
-- via a pure HasAllFaceYZ engine (zero edge/two-edge induction), splitting only h < a.count 2
-- into H1 (2 in b or 2 in c) and H2 (2 not in b and 2 not in c), preserving not-DoubleTree verbatim.
-- Proof engine:
-- 1. Pure HasAllFaceYZ operators: lift_handle_2 (automatic PumpableY), FREE_H2_T4_66, FREE_T4_5,
-- FREE_SY33, FREE_H22_33, FREE_H22_33_same, permSum_glue_xy, and permSum_conj_z_glue (plus D_m).
-- 2. Single-Cycle (k <= 2h) universal base and h = 1 (k <= 2) universal base from Fin 4..18 atoms.
-- 3. Loop-free 12-case strong induction on d (Case 0 lift_handle_2, Case 1 constant via 6 conj_z_glue
-- atoms, Case 2 FREE_H2_T4_66, Case 3/12a discrete IVT val=3, Cases 4-12 explicit face gluing).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_eq_zero card_erase_of_mem card_pos card_replicate card_singleton cons_add cons_erase cons_ne_zero cons_swap count_add count_cons_self count_eq_zero count_filter count_pos count_replicate exists_cons_of_mem exists_mem_of_ne_zero filter_cons_of_pos gcd_dvd induction_on le_sum_of_mem mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_mem_erase mem_replicate notMem_zero pair_comm replicate_add replicate_one replicate_succ singleton_add sum_add sum_cons sum_replicate sum_zero)
open Finset (card_bij card_image_of_injective card_product card_univ eq_univ_of_card mem_filter mem_image mem_singleton mem_union mem_univ)
open Subgroup (closure_induction closure_le pow_mem subset_closure zpow_mem)
open Set (mem_insert_iff mem_singleton_iff)
open Perm (mul_apply)
private noncomputable def _G {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x=>p.SameCycle a x)
private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):ℕ :=
 (_G p a).card
private lemma _q {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α}:x ∈ _G p a↔p.SameCycle a x:=by
 classical
 simp [_G]
private lemma _bH {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _G p a :=
 _q.mpr (SameCycle.refl p a)
private lemma _c1 {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:p.SameCycle a b):_G p a=_G p b:=by
 ext x
 simp only [_q];exact ⟨fun hx=>h.symm.trans hx,fun hx=>h.trans hx⟩
private lemma _bG {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:¬ p.SameCycle a b):Disjoint (_G p a) (_G p b):=by rw [Finset.disjoint_left];intro x ha hb;exact h ((_q.mp ha).trans (_q.mp hb).symm)
private lemma _as {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a=a):_G p a={a}:=by
 ext x
 simp only [_q,mem_singleton];exact ⟨fun hx=>(hx.eq_of_left h).symm,fun hx=>hx ▸ SameCycle.refl p a⟩
private lemma _aw {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a≠ a):_G p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_q,mem_support_cycleOf_iff];exact ⟨fun hx=>⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩=>hx⟩
private lemma _d0 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0< oL p a :=
 Finset.card_pos.mpr ⟨a,_bH p a⟩
private lemma _S {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):oL p a=1↔p a=a:=by
 classical
 constructor
 . intro h1
   by_contra hne
   have b:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2<=(p.cycleOf a).support.card:=b.two_le_card_support;rw [← _aw hne] at h2;change 2<= oL p a at h2;omega
 . intro h;simp [oL,_as h]
private lemma _aN {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by simp [oL,_aw h]
private lemma _h {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by simp [oL,_c1 h]
private lemma _cL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):oL p⁻¹ a=oL p a:=by
 have b:_G p⁻¹ a=_G p a:=by
   ext x
   simp only [_q]
   exact ⟨fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,b]
private lemma _aV {d:ℕ} (p:Perm (Fin d)):p.cycleType.sum<= d:=by rw [sum_cycleType];simpa using Finset.card_le_univ p.support
private lemma _p {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x
private lemma _X {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x
private lemma _n {α : Type*} {p:Perm α} {a b : α} {k:ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩
private lemma _O {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩⟩
private lemma _w {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (j:¬ p.SameCycle a b):∀ x : α,(swap a b*p).SameCycle a x↔p.SameCycle a x\/p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b*p
 have d:∀ u : α,∀ n:ℕ,(∀ k< n,(p ^ k) u≠ p⁻¹ a/\(p ^ k) u≠ p⁻¹ b) ->
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero=>intro _;rfl
   | succ n ih =>
     intro hr;have o:(q ^ n) u=(p ^ n) u:=ih (fun k hk=>hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',mul_apply,mul_apply,o]
     have r:p ((p ^ n) u)≠ a:=by intro h;have:=congrArg (fun z=>p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have s:p ((p ^ n) u)≠ b:=by intro h;have:=congrArg (fun z=>p⁻¹ z) h;rw [_X p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne r s
 have l:∀ y,p.SameCycle a y-> q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have e:∃ n:ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find e;have hn:(p ^ n) a=y:=Nat.find_spec e
   have hr:∀ k< n,(p ^ k) a≠ p⁻¹ a/\(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     . intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',mul_apply,h,_p p]
       have f:n - (k+1)< n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by rw [← mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min e f h2
     . intro h;apply j
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',mul_apply,h,_p p]
       exact _n h1
   exact _n (by rw [d a n hr,hn])
 have g:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩;have h1:q.SameCycle a (p⁻¹ a):=l (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by change swap a b (p (p⁻¹ a))=b;rw [_p p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have t:∀ y,p.SameCycle b y-> q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have e:∃ n:ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find e;have hn:(p ^ n) b=y:=Nat.find_spec e
   have hr:∀ k< n,(p ^ k) b≠ p⁻¹ a/\(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     . intro h;apply j
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',mul_apply,h,_p p]
       exact (_n h1).symm
     . intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',mul_apply,h,_p p]
       have f:n - (k+1)< n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by rw [← mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min e f h2
   exact _n (by rw [d b n hr,hn])
 have c:∀ u,(p.SameCycle a u\/p.SameCycle b u) ->
     (p.SameCycle a (q u)\/p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))\/p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   . rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   . by_cases h2:p u=b
     . rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     . rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha|hb
       . exact Or.inl (sameCycle_apply_right.mpr ha)
       . exact Or.inr (sameCycle_apply_right.mpr hb)
 have i:∀ n:ℕ,p.SameCycle a ((q ^ n) a)\/p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero=>exact Or.inl (SameCycle.refl p a)
   | succ n ih=>rw [pow_succ',mul_apply];exact c _ ih
 intro x;constructor
 . intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact i n
 . intro hx;rcases hx with ha|hb
   . exact l x ha
   . exact g.trans (t x hb)
private lemma _ai {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x y : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):(swap a b*p).SameCycle x y↔p.SameCycle x y:=by
 have d:∀ z,p.SameCycle x z->(swap a b*p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   . intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   . intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have c:∀ k:ℕ,((swap a b*p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero=>rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',mul_apply,mul_apply,ih];exact d _ (_n rfl)
 constructor
 . intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [c n] at hn;exact _n hn
 . intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _n (by rw [c n,hn])
private lemma _i {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):∀ x : α,(p*swap a b).SameCycle a x↔p.SameCycle a x\/p.SameCycle b x:=by
 intro x
 have c:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [c]
 have h1:(p*(swap a b*p)*p⁻¹).SameCycle a x ↔
     (swap a b*p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   . rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z=>p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   . rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b*p) ^ k) (p⁻¹ a))=x;rw [hk,_p p]
 rw [h1]
 have e:(swap a b*p).SameCycle a (p⁻¹ a) :=
   (_w p d (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b*p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b*p).SameCycle a (p⁻¹ x) :=
   ⟨fun h=>e.trans h,fun h=>e.symm.trans h⟩
 rw [h2,_w p d (p⁻¹ x)];simp [sameCycle_symm_apply_right]
private lemma _M {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x y : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):(p*swap a b).SameCycle x y↔p.SameCycle x y:=by
 have c:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [c]
 have h1:(p*(swap a b*p)*p⁻¹).SameCycle x y ↔
     (swap a b*p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   . rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z=>p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   . rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b*p) ^ k) (p⁻¹ x))=y;rw [hk,_p p]
 rw [h1];have d:¬ p.SameCycle a (p⁻¹ x):=fun h=>ha (sameCycle_symm_apply_right.mp h);have e:¬ p.SameCycle b (p⁻¹ x):=fun h=>hb (sameCycle_symm_apply_right.mp h);rw [_ai p d e]
 exact ⟨fun h=>by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h=>sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩
private lemma _az {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):oL (swap a b*p) a=oL p a+oL p b:=by
 have c:_G (swap a b*p) a=_G p a ∪ _G p b:=by
   ext x
   simp only [_q,mem_union];exact _w p d x
 simp only [oL,c,Finset.card_union_of_disjoint (_bG d)]
private lemma _W {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):oL (p*swap a b) a=oL p a+oL p b:=by
 have c:_G (p*swap a b) a=_G p a ∪ _G p b:=by
   ext x
   simp only [_q,mem_union];exact _i p d x
 simp only [oL,c,Finset.card_union_of_disjoint (_bG d)]
private lemma _bq {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):oL (swap a b*p) x=oL p x:=by
 have c:_G (swap a b*p) x=_G p x:=by
   ext y
   simp only [_q];exact _ai p ha hb
 simp [oL,c]
private lemma _a4 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):oL (p*swap a b) x=oL p x:=by
 have c:_G (p*swap a b) x=_G p x:=by
   ext y
   simp only [_q];exact _M p ha hb
 simp [oL,c]
private def _t {m:ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i=>(p i).succ)
 invFun:=Fin.cases 0 (fun i=>(p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i=>by simp)
 right_inv:=Fin.cases rfl (fun i=>by simp)
private lemma _Q {m:ℕ} (p:Perm (Fin m)):_t p 0=0:=rfl
private lemma _H {m:ℕ} (p:Perm (Fin m)) (i:Fin m) :
 _t p i.succ=(p i).succ:=rfl
private lemma _da {m:ℕ} (p:Perm (Fin m)):(_t p)⁻¹ = _t p⁻¹ := rfl
private lemma _cz {m:ℕ}:_t (1:Perm (Fin m))=1:=by ext x;exact Fin.cases rfl (fun _=>rfl) x
private lemma _bA {m:ℕ} (p q:Perm (Fin m)):_t (p*q)=_t p*_t q:=by ext x;exact Fin.cases rfl (fun _=>rfl) x
private lemma _d8 {m:ℕ} (p:Perm (Fin m)) (k:ℕ):_t (p ^ k)=(_t p) ^ k:=by
 induction k with
 | zero=>exact _cz
 | succ k ih=>rw [pow_succ,pow_succ,_bA,ih]
private lemma _x {m:ℕ} (p:Perm (Fin m)) (i j:Fin m):(_t p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 . intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _d8,_H] at hk;exact _n (Fin.succ_injective _ hk)
 . intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _n (by rw [← _d8,_H,hk])
private lemma _m {m:ℕ} (p:Perm (Fin m)) (i:Fin m):¬ (_t p).SameCycle i.succ 0:=by intro h;have:=h.symm.eq_of_left (_Q p);exact Fin.succ_ne_zero i this.symm
private lemma _bI {m:ℕ} (p:Perm (Fin m)) (a b:Fin m):(_t p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have d:(_t p)⁻¹ = _t p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   . rw [Perm.inv_eq_iff_eq];simp [_Q]
   . rw [Perm.inv_eq_iff_eq];simp [_H]
 have c:∀ n : ℤ,(_t p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply,ih,
       _H,zpow_add,zpow_one,mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply,ih,
       d,_H,zpow_add,zpow_neg_one,mul_apply]
 constructor
 . rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [c] at hk;exact Fin.succ_injective _ hk
 . rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [c,hk]
private lemma _a3 {m:ℕ} (p:Perm (Fin m)):oL (_t p) 0=1 :=
 (_S (_t p) 0).mpr (_Q p)
private lemma _z {m:ℕ} (p:Perm (Fin m)) (i:Fin m):oL (_t p) i.succ=oL p i:=by
 have a:_G (_t p) i.succ=(_G p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   . simp [_q,_m]
   . simp only [_q,mem_image,_x,Fin.succ_inj];exact ⟨fun h=>⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩=>hkj ▸ hk⟩
 simp only [oL,a,card_image_of_injective _ (Fin.succ_injective m)]
private lemma _cT {m:ℕ} (p:Perm (Fin m)):(_t p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠0} :=
   { toFun:=fun i=>⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x=>x.1.pred x.2
     left_inv:=fun i=>Fin.pred_succ i
     right_inv:=fun x=>Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_t p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   . rw [_Q]
     symm;exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   . rw [_H]
     symm;exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]
private lemma _v {m:ℕ} (p:Perm (Fin m)) (u a b:Fin m):(_t p*swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_t p*t
 have s:q 0=(p u).succ:=by simp [q,t,_H]
 have w:q u.succ=0:=by simp [q,t,_Q]
 have f:∀ i:Fin m,i≠ u-> q i.succ=(p i).succ:=by intro i hi;have x:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne x (Fin.succ_ne_zero i),_H]
 have e:∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   . rw [hi];refine ⟨(2:ℕ),?_⟩;rw [zpow_natCast,sq,mul_apply,w,s]
   . exact ⟨1,by simp [f i hi]⟩
 constructor
 . intro h
   by_contra x
   have y:∀ v:Fin (m+1),
       (v=0-> p.SameCycle a u) ->
       (∀ i:Fin m,v=i.succ-> p.SameCycle a i) ->
       (q v=0-> p.SameCycle a u)/\(∀ j:Fin m,q v=j.succ-> p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     . intro h0 _;have a1:p.SameCycle a u:=h0 rfl;rw [s]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [← Fin.succ_injective _ hj];exact a1.trans ⟨1,rfl⟩⟩
     . intro _ hs;have l:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       . rw [hi,w];exact ⟨fun _=>hi ▸ l,fun j hj=>absurd hj.symm (Fin.succ_ne_zero j)⟩
       . rw [f i hi]
         exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
           fun j hj=>by rw [← Fin.succ_injective _ hj];exact l.trans ⟨1,rfl⟩⟩
   have c:∀ v:Fin (m+1),
       (v=0-> p.SameCycle a u) ->
       (∀ i:Fin m,v=i.succ-> p.SameCycle a i) ->
       (q⁻¹ v=0-> p.SameCycle a u)/\(∀ j:Fin m,q⁻¹ v=j.succ-> p.SameCycle a j):=by
     have g:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact w.symm
     have d:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact s.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     . intro h0 _;rw [g]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     . intro _ hs;have l:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       . subst hi;rw [d]
         exact ⟨fun _=>l.trans ⟨-1,by simp⟩,fun j hj=>absurd hj.symm (Fin.succ_ne_zero j)⟩
       . have z:p⁻¹ i≠ u:=fun heq=>hi (by rw [← heq];simp)
         have o:q⁻¹ i.succ=(p⁻¹ i).succ:=by rw [Perm.inv_eq_iff_eq];rw [f (p⁻¹ i) z];simp
         rw [o]
         exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
           fun j hj=>by rw [← Fin.succ_injective _ hj];exact l.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have r:∀ n : ℤ,
       ((q ^ n) a.succ=0-> p.SameCycle a u) /\
       (∀ j:Fin m,(q ^ n) a.succ=j.succ-> p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply];exact y _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply];exact c _ ih.1 ih.2
   exact x ((r k).2 b hk)
 . rintro ⟨k,hk⟩
   have a0:∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero=>simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply];exact ih.trans (e ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply];have hs:=e (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_p] at hs;exact ih.trans hs.symm
   have:=a0 k
   rwa [hk] at this
private lemma _Y {m:ℕ} (p:Perm (Fin m)) (u a b:Fin m):(swap u.succ (0:Fin (m+1))*_t p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have c:(swap u.succ (0:Fin (m+1))*_t p)⁻¹ = _t p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv];congr 1
 rw [← _O,c,_v,_O]
private def _g {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)
private lemma _aJ {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (i:Fin d₁):_g p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by simp [_g]
private lemma _a9 {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (j:Fin d₂):_g p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by simp [_g]
private lemma _cj {d₁ d₂:ℕ}:_g (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_g]
private lemma _bl {d₁ d₂:ℕ} (p₁ q₁:Perm (Fin d₁)) (p₂ q₂:Perm (Fin d₂)):_g (p₁*q₁) (p₂*q₂)=_g p₁ p₂*_g q₁ q₂:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_g]
private lemma _bB {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) :
   (_g p₁ p₂)⁻¹ = _g p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bl,mul_inv_cancel,mul_inv_cancel,_cj])).symm
private lemma _by {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (k : ℤ) (i:Fin d₁):(_g p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero=>simp
 | succ n ih =>
   rw [zpow_add,zpow_one,mul_apply,_aJ,ih,zpow_add,zpow_one,mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,mul_apply,
     _bB,_aJ,ih,zpow_add,zpow_neg_one,mul_apply]
private lemma _bZ {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (k : ℤ) (j:Fin d₂):(_g p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero=>simp
 | succ n ih =>
   rw [zpow_add,zpow_one,mul_apply,_a9,ih,zpow_add,zpow_one,mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,mul_apply,
     _bB,_a9,ih,zpow_add,zpow_neg_one,mul_apply]
private lemma _s {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a b:Fin d₁):(_g p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p₁.SameCycle a b:=by
 constructor
 . rintro ⟨k,hk⟩
   rw [_by] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 . rintro ⟨k,rfl⟩
   exact ⟨k,_by p₁ p₂ k a⟩
private lemma _I {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a b:Fin d₂):(_g p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b))↔p₂.SameCycle a b:=by
 constructor
 . rintro ⟨k,hk⟩
   rw [_bZ] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 . rintro ⟨k,rfl⟩
   exact ⟨k,_bZ p₁ p₂ k a⟩
private lemma _A {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a:Fin d₁) (b:Fin d₂):¬ (_g p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_by] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this
private lemma _ab {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a:Fin d₁):oL (_g p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_G (_g p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_G p₁ a).image (fun i=>finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image,_s];constructor
     . intro hi;exact ⟨i,hi,rfl⟩
     . rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_q,mem_image];constructor
     . intro b;exact absurd b (_A p₁ p₂ a j)
     . rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,card_image_of_injective];intro i j c;exact Sum.inl.inj (finSumFinEquiv.injective c)
private lemma _ag {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (b:Fin d₂):oL (_g p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_G (_g p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_G p₂ b).image (fun j=>finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image];constructor
     . intro a;exact absurd a.symm (_A p₁ p₂ i b)
     . rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_q,mem_image,_I];constructor
     . intro hj;exact ⟨j,hj,rfl⟩
     . rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,card_image_of_injective];intro i j c;exact Sum.inr.inj (finSumFinEquiv.injective c)
private lemma _bo {α β : Type*} [DecidableEq β] (s:Multiset α) (f : α -> β) (k : β):(s.map f).count k=(s.filter (fun a=>f a=k)).card:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
   by_cases h:f a=k
   . simp [h,ih]
   . simp [h,Ne.symm h,ih]
private lemma _bY {s:Multiset ℕ} {g:ℕ} (_hg:0< g) (b:∀ x ∈ s,g ∣ x):(s.map (· / g)).map (g * ·)=s/\(s.map (· / g)).sum*g=s.sum:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
   have ha:g ∣ a:=b a (mem_cons_self _ _);have ht:=ih (fun x hx=>b x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   . simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   . simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]
private lemma _ar {s:Multiset ℕ} (hs:s≠0):∃ x ∈ s,∀ y ∈ s,x<= y:=by
 induction s using induction_on with
 | empty=>exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   . subst ht;exact ⟨a,by simp,fun y hy=>by simp at hy;omega⟩
   . rcases ih ht with ⟨m,hm,b⟩
     by_cases d:a<= m
     . refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
       . exact le_rfl
       . exact le_trans d (b y c)
     . refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
       . omega
       . exact b y c
private lemma _ad {s:Multiset ℕ} (hs:s≠0):∃ x ∈ s,∀ y ∈ s,y<= x:=by
 induction s using induction_on with
 | empty=>exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   . subst ht;exact ⟨a,by simp,fun y hy=>by simp at hy;omega⟩
   . rcases ih ht with ⟨m,hm,b⟩
     by_cases d:m<= a
     . refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
       . exact le_rfl
       . exact le_trans (b y c) d
     . refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
       . omega
       . exact b y c
private lemma _k {s:Multiset ℕ} {m:ℕ} (h:∀ x ∈ s,m<= x):s.card*m<= s.sum:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx=>h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega
private lemma _aL {s:Multiset ℕ} (hs:s≠0) (a:∀ x ∈ s,0< x):0< s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have b:s.gcd=0:=by omega
 have c:x=0:=by have:=gcd_dvd hx;rw [b] at this;exact zero_dvd_iff.mp this
 exact (a x hx).ne' c
private lemma _aU {d:ℕ} {b c:Multiset ℕ} {x:ℕ} (hb2:2<= b.card) (hc2:2<= c.card) (e:b.sum=d) (g:c.sum=d) (hle:b.card+c.card - 1<= d) (i:∀ y ∈ b,x<= y) (j:∀ y ∈ c,x<= y):x<= d+2 - (b.card+c.card):=by
 have h1:b.card*x<= d:=e ▸ _k i;have h2:c.card*x<= d:=g ▸ _k j
 have h3:(b.card+c.card)*x<=2*d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have k:4<= u:=by omega
 have l:1<= f:=by omega
 have h:d=u+f - 2:=by omega
 by_contra hgt
 have m:f+1<= x:=by omega
 have hmul:u*(f+1)<= u*x:=Nat.mul_le_mul_left u m
 have a:u*(f+1)+4<=2*u+2*f:=by omega
 zify at k l a
 nlinarith
private lemma _ay {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)
private lemma _an {s:Multiset ℕ} {a:ℕ} (h:a ∈ s):s≠0:=by rintro rfl;simp at h
private lemma _j (s:Multiset ℕ) (a:ℕ):s+{a}=a::ₘs:=by rw [add_comm];rfl
private lemma _cS {s:Multiset ℕ} {a b:ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a):a ∈ s.erase b:=by
 by_cases c:a=b
 . subst c;exact hb
 . exact (mem_erase_of_ne c).mpr ha
private lemma _aS {g x:ℕ} (hx:0< x) (hdvd:g ∣ x):g<= x :=
 Nat.le_of_dvd hx hdvd
private lemma _a0 {m:Multiset ℕ} {v k:ℕ} (hk:k<= m.count v):∃ r:Multiset ℕ,m=Multiset.replicate k v+r:=by
 induction k generalizing m with
 | zero=>exact ⟨m,by simp⟩
 | succ k ih =>
   have a:v ∈ m:=count_pos.mp (by omega)
   have b:k<=(m.erase v).count v:=by rw [Multiset.count_erase_self];omega
   rcases ih b with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [replicate_succ,cons_add,← hr,cons_erase a]
private lemma _al {m:Multiset ℕ} (h2:2 ∈ m) {u:ℕ} (hu:u ∈ m) (a:Odd u):m.gcd=1:=by
 have b:m.gcd ∣ 2:=gcd_dvd h2;have d:m.gcd ∣ u:=gcd_dvd hu;have hle2:m.gcd<=2:=Nat.le_of_dvd (by decide) b
 have hne0:m.gcd≠0:=by intro h0;rw [h0] at b;exact absurd (zero_dvd_iff.mp b) (by decide)
 have hne2:m.gcd≠2:=by intro c;rw [c] at d;rcases a with ⟨t,rfl⟩;rcases d with ⟨r,hr⟩;omega
 omega
private lemma _ci {α : Type*} (a : α) (l:List α) :
 ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl
private lemma _l {m:Multiset ℕ} {k:ℕ}
   (h:∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h
private lemma _c9 {m:Multiset ℕ} (a:∀ x ∈ m,0< x) (b:∀ x ∈ m,x<=3):m.card=m.count 1+m.count 2+m.count 3/\m.sum=m.count 1+2*m.count 2+3*m.count 3:=by
 induction m using induction_on with
 | empty=>simp
 | cons x s ih =>
   have d:0< x:=a x (mem_cons_self _ _);have hxle:x<=3:=b x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy=>a y (mem_cons_of_mem hy))
     (fun y hy=>b y (mem_cons_of_mem hy))
   have c:x=1\/x=2\/x=3:=by omega
   rcases c with rfl|rfl|rfl <;>
     simp <;> omega
private lemma _ba {m:Multiset ℕ} (b:∀ x ∈ m,0< x) (a:∀ x ∈ m,x<=2):m.card=m.count 1+m.count 2/\m.sum=m.count 1+2*m.count 2:=by
 have ⟨hc,hs⟩:=_c9 b (fun x hx=>le_trans (a x hx) (by omega))
 have hc3:m.count 3=0:=count_eq_zero.mpr (fun h=>by have:=a 3 h;omega)
 omega
private lemma _b5 {m:Multiset ℕ} (a:∀ x ∈ m,2<= x) (b:∀ x ∈ m,x<=4):m.card=m.count 2+m.count 3+m.count 4/\m.sum=2*m.count 2+3*m.count 3+4*m.count 4:=by
 induction m using induction_on with
 | empty=>simp
 | cons x s ih =>
   have hxge:2<= x:=a x (mem_cons_self _ _);have hxle:x<=4:=b x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy=>a y (mem_cons_of_mem hy))
     (fun y hy=>b y (mem_cons_of_mem hy))
   have c:x=2\/x=3\/x=4:=by omega
   rcases c with rfl|rfl|rfl <;>
     simp <;> omega
private lemma _bp {L:List ℕ} {a:ℕ} (h:∀ x ∈ L,x<= a):L.sum<= L.length*a:=by
 induction L with
 | nil=>simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega
private lemma _c7 (P:ℕ -> Prop) [DecidablePred P] {lo hi:ℕ} (hlo:lo<= hi) (a:P hi):∃ k,lo<= k/\k<= hi/\P k/\(lo< k->¬ P (k - 1)):=by
 induction hi with
 | zero=>exact ⟨0,by omega,le_rfl,a,by omega⟩
 | succ m ih =>
   by_cases b:lo<= m
   . by_cases hm:P m
     . rcases ih b hm with ⟨k,h1,h2,h3,h4⟩
       exact ⟨k,h1,by omega,h3,h4⟩
     . exact ⟨m+1,by omega,le_rfl,a,fun _=>by simpa using hm⟩
   . exact ⟨m+1,by omega,le_rfl,a,by omega⟩
private lemma _cl (n k x:ℕ) (hk:k<= n):Multiset.replicate n x=Multiset.replicate k x+Multiset.replicate (n - k) x:=by rw [← replicate_add,Nat.add_sub_of_le hk]
private lemma _aZ {d:ℕ} (p q:Perm (Fin d)):fullCycleType (q*p*q⁻¹)=fullCycleType p:=by simp [fullCycleType]
private lemma _R {d:ℕ} (p:Perm (Fin d)):fullCycleType p⁻¹ = fullCycleType p:=by simp [fullCycleType]
private lemma _F {d:ℕ} {x y z:Perm (Fin d)} (a:x*y*z=1):Transitive x y z↔∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   . rw [closure_le];intro u hu;simp only [mem_insert_iff,mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl
     . have hx:u=(y*z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using a)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     . exact subset_closure (by simp)
     . exact subset_closure (by simp)
   . exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl|rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [b]
private lemma _bs {d:ℕ} {x y z:Perm (Fin d)} (a:x*y*z=1):Transitive x y z↔∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   . rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with hg|hg|hg
     . rw [hg];exact subset_closure (by simp)
     . rw [hg];exact subset_closure (by simp)
     . rw [hg];have hz:z=(x*y)⁻¹ := eq_inv_of_mul_eq_one_right a;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   . exact Subgroup.closure_mono (by
       intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,b]
private lemma _cy {d:ℕ} {a b c:Multiset ℕ} (h:∃ x y z:Perm (Fin d), fullCycleType x=a/\fullCycleType y=b/\fullCycleType z=c/\x*y*z=1/\Transitive x y z):∃ x y z:Perm (Fin d), fullCycleType x=a/\fullCycleType y=c/\fullCycleType z=b/\x*y*z=1/\Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,f,k⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_R,hx],by rw [_R,hz],
   by rw [_R,hy],?_,?_⟩
 . have h1:y*z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using f)
   have h2:z⁻¹ * y⁻¹ = x:=by have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 . intro i j;rcases k i j with ⟨g,hg,l⟩;refine ⟨g,?_,l⟩
   have e:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [mem_insert_iff,mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl
     . simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     . simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
     . simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact e hg
private lemma _a7 {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (o:¬ p.SameCycle a b):fullCycleType (swap a b*p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b*p;have ae:a≠ b:=fun h=>o (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p*ca⁻¹ * cb⁻¹
 have s:∀ x,p.SameCycle a x-> ca⁻¹ x=p⁻¹ x:=by intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_p p]
 have c:∀ x,¬ p.SameCycle a x-> ca⁻¹ x=x:=by intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have t:∀ x,p.SameCycle b x-> cb⁻¹ x=p⁻¹ x:=by intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_p p]
 have e:∀ x,¬ p.SameCycle b x-> cb⁻¹ x=x:=by intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have f:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   . right;exact cycleOf_apply_of_not_sameCycle (fun h=>o (hx.trans h.symm))
   . left;exact cycleOf_apply_of_not_sameCycle hx
 have a0:∀ x,p.SameCycle a x-> r x=x:=by intro x hx;have af:¬ p.SameCycle b x:=fun h=>o (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [e x af,s x hx,_p p]
 have a1:∀ x,p.SameCycle b x-> r x=x:=by intro x hx;have ag:¬ p.SameCycle a x:=fun h=>o (h.trans hx.symm);have a7:¬ p.SameCycle a (p⁻¹ x):=fun h=>ag (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [t x hx,c (p⁻¹ x) a7,_p p]
 have g:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   . exact Or.inl (a0 x hx)
   . exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have i:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   . exact Or.inl (a1 x hx)
   . exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have a3:p=ca*cb*r:=by
   have h1:ca*cb=cb*ca:=f.commute;have h2:r*ca=ca*r:=g.commute;have h3:r*cb=cb*r:=i.commute;have h4:ca*cb⁻¹ = cb⁻¹ * ca:=f.inv_right.commute
   calc p=p*(ca⁻¹ * ca)*(cb⁻¹ * cb):=by simp
     _=(p*ca⁻¹ * cb⁻¹)*cb*ca:=by
       calc p*(ca⁻¹ * ca)*(cb⁻¹ * cb)
         = p*ca⁻¹ * (ca*cb⁻¹)*cb:=by simp [mul_assoc]
         _=p*ca⁻¹ * (cb⁻¹ * ca)*cb:=by rw [h4]
         _=(p*ca⁻¹ * cb⁻¹)*(ca*cb):=by simp [mul_assoc]
         _=(p*ca⁻¹ * cb⁻¹)*(cb*ca):=by rw [h1]
         _=(p*ca⁻¹ * cb⁻¹)*cb*ca:=by simp [mul_assoc]
     _=r*cb*ca:=rfl
     _=cb*r*ca:=by rw [h3]
     _=cb*(r*ca):=by rw [mul_assoc]
     _=cb*(ca*r):=by rw [h2]
     _=(cb*ca)*r:=by rw [← mul_assoc]
     _=(ca*cb)*r:=by rw [h1]
 have a2:_G q a=_G p a ∪ _G p b:=by
   ext x
   simp only [_q,mem_union];exact _w p o x
 have l:q a≠ a:=by intro h;have a8:q.SameCycle a b:=(_w p o b).mpr (Or.inr (SameCycle.refl p b));exact ae (a8.eq_of_left h)
 have v:qa.IsCycle:=isCycle_cycleOf q l
 have m:qa.support.card=oL p a+oL p b:=by
   rw [← _aw l,a2, Finset.card_union_of_disjoint (_bG o)];rfl
 have j:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x\/p.SameCycle b x
   . rcases hx with ha|hb
     . exact Or.inr (a0 x ha)
     . exact Or.inr (a1 x hb)
   . left;exact cycleOf_apply_of_not_sameCycle (fun h=>hx ((_w p o x).mp h))
 have a4:q=qa*r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x\/p.SameCycle b x
   . have a9:r x=x:=by rcases hx with ha|hb;exact a0 x ha;exact a1 x hb
     have aa:q.SameCycle a x:=(_w p o x).mpr hx;change q x=qa (r x);rw [a9,aa.cycleOf_apply]
   . push Not at hx
     have a9:r x=p x:=by change p (ca⁻¹ (cb⁻¹ x))=p x;rw [e x hx.2,c x hx.1]
     have ah:¬ q.SameCycle a (p x):=fun h=>by
       rcases (_w p o (p x)).mp h with h1|h2
       . exact hx.1 (sameCycle_apply_right.mp h1)
       . exact hx.2 (sameCycle_apply_right.mp h2)
     have a5:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle ah
     have aa:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       . intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       . intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [a9,a5,aa]
 have w:q.cycleType={oL p a+oL p b}+r.cycleType:=by rw [a4,j.cycleType_mul,v.cycleType,m]
 have y:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by have k:(ca*cb).Disjoint r:=g.symm.mul_left i.symm;rw [a3,k.cycleType_mul,f.cycleType_mul]
 have z:∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} /\
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   . have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_S p u).mpr hu;simp [hu,h1,h2]
   . have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aN hu;simp [hu,h1.cycleType,h2]
 have ac:=z a;have ad:=z b;have hqle:=_aV q;have hple:=_aV p
 have n:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [w];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by rw [y];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=ac.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=ad.2;omega
 have ab:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← n,replicate_add,replicate_add];congr 1;congr 1
   . split_ifs <;> simp
   . split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [ab,w,y];have a6:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [a6,← ac.1,← ad.1];simp only [ca,cb];abel
private lemma _E {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (c:¬ p.SameCycle a b):fullCycleType (p*swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [h,_aZ];exact _a7 p c
private lemma _B {m:ℕ} {p:Perm (Fin m)} (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0< m:=Fin.pos u
 by_cases l:m=1
 . subst l;have i:p u=u:=Subsingleton.elim _ _;exact (_S p u).mpr i
 . have h2:2<= m:=by omega
   have g:p.cycleType={m}:=by
     have h1:∀ k ∈ p.cycleType,2<= k:=fun k hk=>two_le_of_mem_cycleType hk
     have a:p.cycleType<= fullCycleType p:=by simp [fullCycleType]
     rw [hp] at a;rcases Multiset.le_singleton.mp a with h0|d
     . exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have b:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,sum_zero,Nat.sub_zero, card_replicate] at b;omega
     . exact d
   have c:p.support.card=m:=by rw [← sum_cycleType,g];simp
   have h:p.support=Finset.univ:=eq_univ_of_card _ (by simpa using c);have j:p u≠ u:=mem_support.mp (h ▸ mem_univ u)
   have e:p.IsCycle:=by rw [← Equiv.Perm.card_cycleType_eq_one,g];simp
   have f:_G p u=Finset.univ:=by
     ext x
     simp only [_q,mem_univ,iff_true];exact e.sameCycle j (mem_support.mp (h ▸ mem_univ x))
   simp [oL,f]
private lemma _aj {m:ℕ} (p:Perm (Fin m)) (u:Fin m) {k:ℕ} {rest:Multiset ℕ} (h:fullCycleType p=oL p u::ₘk::ₘrest):∃ v:Fin m,¬ p.SameCycle u v/\oL p v=k:=by
 classical
 by_cases a4:k=1
 . subst a4
   have o:(fullCycleType p).count 1=(Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by
     have w:p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1=>by have:=two_le_of_mem_cycleType h1;omega)
     have e:(Finset.univ.filter (fun x:Fin m=>p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have l:(Finset.univ.filter (fun x:Fin m=>p x=x))=p.supportᶜ := by ext x;simp [mem_support]
       rw [l,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,w,e]
   by_cases hpu:p u=u
   . have a3:oL p u=1:=(_S p u).mpr hpu
     have n:1< (Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by rw [← o,h,a3];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne n u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc=>hvu (hsc.eq_of_left hpu).symm,(_S p v).mpr hv_mem⟩
   . have q:0< (Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by
       rw [← o,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp q;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc=>hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_S p v).mpr hv_mem⟩
 . have y:0< k:=by
     have r:k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at r;rcases r with a5|⟨_,rfl⟩
     . have:=two_le_of_mem_cycleType a5;omega
     . omega
   have a1:2<= k:=by omega
   have b:∀ x,2<= x->(fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have z:(Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm=>by
         have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,z]
   have d:p.cycleType=p.cycleFactorsFinset.val.map (fun c=>c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases s:oL p u=k
   . have hpu:p u≠ u:=fun h1=>by have:=(_S p u).mpr h1;omega
     have n:2<= p.cycleType.count k:=by rw [← b k a1,h,s];simp
     rw [d,Multiset.count_map] at n
     have g:1< (p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card:=by
       have hfeq:(p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card =
           (Multiset.filter (fun a:Perm (Fin m)=>k=a.support.card) p.cycleFactorsFinset.val).card:=by
         change (Multiset.filter (fun c:Perm (Fin m)=>c.support.card=k) p.cycleFactorsFinset.val).card=_
         congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne g (p.cycleOf u);simp only [mem_filter] at hc_mem;obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0< c.support.card)
     have t:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have a0:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp;rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     . intro hsc
       exact hne_c (by rw [← t,hsc.cycleOf_eq])
     . rw [_aN a0,t,hc_mem.2]
   . have q:1<= p.cycleType.count k:=by
       rw [← b k a1,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have f:k ∈ p.cycleType:=count_pos.mp (by omega)
     rw [d,mem_map] at f;rcases f with ⟨c,hc_mem,i⟩;have j:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0< c.support.card)
     have t:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c j v).mpr hv_supp).symm
     have a0:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp;rwa [(mem_cycleFactorsFinset_iff.mp j).2 v hv_supp] at h1
     have a2:oL p v=k:=by rw [_aN a0,t,i]
     exact ⟨v,fun hsc=>s (by rw [_h hsc,a2]),a2⟩
private lemma _V {m:ℕ} (p:Perm (Fin m)):fullCycleType (_t p)=fullCycleType p+{1}:=by
 have hle:=_aV p;simp only [fullCycleType,_cT]
 have a:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [a,replicate_add,replicate_one,add_assoc]
private lemma _a2 {d:ℕ} (p:Perm (Fin d)) (m:ℕ):m*(fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d=>oL p u=m)).card:=by
 classical
 rcases m with _|_|m'
 . rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_d0 p u).ne'
 . change 1*(fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d=>oL p u=1)).card
   have f:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h=>by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,f,Perm.sum_cycleType]
   have b:Finset.univ.filter (fun u:Fin d=>oL p u=1)=Finset.univ \ p.support:=by ext u;simp [_S,Perm.mem_support]
   rw [b,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 . set k:=m'+2
   have f:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card:=by
     have g:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,g,↓reduceIte,add_zero];rw [Perm.cycleType_def,_bo];rfl
   rw [f];let S:=p.cycleFactorsFinset.filter (fun c=>c.support.card=k)
   have i:Finset.univ.filter (fun u:Fin d=>oL p u=k)=S.biUnion (fun c=>c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     . intro ho
       have a:p u≠ u:=fun hfix=>by rw [(_S p u).mpr hfix] at ho;omega
       have j:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
       refine ⟨p.cycleOf u,⟨j,?_⟩,?_⟩
       . rw [← _aN a];exact ho
       . rw [Perm.mem_support,Perm.cycleOf_apply_self];exact a
     . rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have l:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have a:p u≠ u:=by rw [← l];exact Perm.mem_support.mp hu_in
       have e:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0|h0
         . rw [Perm.cycleOf_apply_self] at h0;exact a h0
         . exact Perm.mem_support.mp hu_in h0
       rw [_aN a,e,hc_card]
   rw [i,Finset.card_biUnion]
   . calc k*S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc=>(mem_filter.mp hc).2.symm)
   . intro c1 n c2 o hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp n).1 (mem_filter.mp o).1 hne;exact hd.disjoint_support
private lemma _f {d m:ℕ} {p:Perm (Fin d)} (hm:m ∈ fullCycleType p):∃ u:Fin d,oL p u=m:=by
 classical
 have c:0< (fullCycleType p).count m:=count_pos.mpr hm
 have a:0< m:=by
   by_contra h0
   have e:m=0:=by omega
   subst e;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h|⟨_,h⟩
   . have:=p.two_le_of_mem_cycleType h;omega
   . omega
 have b:0< (Finset.univ.filter (fun u:Fin d=>oL p u=m)).card:=by rw [← _a2];exact Nat.mul_pos a c
 rcases Finset.card_pos.mp b with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩
private lemma _ao {d:ℕ} (p:Perm (Fin d)) (u:Fin d):oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_a2 p (oL p u)
 have b:u ∈ Finset.univ.filter (fun v:Fin d=>oL p v=oL p u):=by simp
 have a:0< (Finset.univ.filter (fun v:Fin d=>oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,b⟩
 rw [← h1] at a;exact Nat.pos_of_mul_pos_left a
private lemma _N {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)):fullCycleType (_g p₁ p₂)=fullCycleType p₁ + fullCycleType p₂:=by
 classical
 ext m
 by_cases hm:m=0
 . subst hm
   have h0:∀ {d:ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem=>by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with n|⟨_,h1⟩
       . have:=two_le_of_mem_cycleType n;omega
       . omega)
   rw [count_add,h0,h0,h0]
 . have c:0< m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left c;rw [count_add,mul_add,_a2,_a2,_a2]
   have e:(Finset.univ.filter (fun x:Fin (d₁ + d₂)=>oL (_g p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁=>oL p₁ i=m)).image (fun i=>finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂=>oL p₂ j=m)).image (fun j=>finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union, mem_image,_ab];constructor
       . intro hi;left;exact ⟨i,hi,rfl⟩
       . rintro (⟨k,hk,hkeq⟩|⟨k,_,hkeq⟩)
         . have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         . exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union, mem_image,_ag];constructor
       . intro hj;right;exact ⟨j,hj,rfl⟩
       . rintro (⟨k,_,hkeq⟩|⟨k,hk,hkeq⟩)
         . exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         . have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have f:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁=>oL p₁ i=m)).image (fun i=>finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂=>oL p₂ j=m)).image (fun j=>finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x g l;rcases mem_image.mp g with ⟨i,_,rfl⟩;rcases mem_image.mp l with ⟨j,_,o⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective o)
   rw [e,Finset.card_union_of_disjoint f, card_image_of_injective _ (fun a b h=>Sum.inl.inj (finSumFinEquiv.injective h)), card_image_of_injective _ (fun a b h=>Sum.inr.inj (finSumFinEquiv.injective h))]
private lemma _bx {d₁ d₂:ℕ}
   {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
   (c:x₁*y₁*z₁=1) (d:x₂*y₂*z₂=1)
   (u₁:Fin d₁) (u₂:Fin d₂) :
   let i₁:=finSumFinEquiv (Sum.inl u₁);let i₂:=finSumFinEquiv (Sum.inr u₂);let j₁:=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂:=finSumFinEquiv (Sum.inr (y₂ u₂))
   (_g x₁ x₂*swap j₁ j₂)*(_g y₁ y₂*swap i₁ i₂)*_g z₁ z₂=1:=by
 intro i₁ i₂ j₁ j₂
 have j:swap j₁ j₂*_g y₁ y₂=_g y₁ y₂*swap i₁ i₂:=by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [mul_apply,_aJ]
     by_cases ha:a=u₁
     . subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂:=swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂:=swap_apply_left j₁ j₂;rw [h1,h2];exact (_a9 y₁ y₂ u₂).symm
     . have e:finSumFinEquiv (Sum.inl a)≠ i₁:=fun h=>ha (Sum.inl.inj (finSumFinEquiv.injective h));have f:finSumFinEquiv (Sum.inl a)≠ i₂:=fun h=>Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have g:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁:=fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have i:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂:=fun h=>Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne e f,swap_apply_of_ne_of_ne g i,_aJ]
   | inr b =>
     simp only [mul_apply,_a9]
     by_cases hb:b=u₂
     . subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁:=swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁:=swap_apply_right j₁ j₂;rw [h1,h2];exact (_aJ y₁ y₂ u₁).symm
     . have e:finSumFinEquiv (Sum.inr b)≠ i₁:=fun h=>Sum.inr_ne_inl (finSumFinEquiv.injective h);have f:finSumFinEquiv (Sum.inr b)≠ i₂:=fun h=>hb (Sum.inr.inj (finSumFinEquiv.injective h));have g:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁:=fun h=>Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have i:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂:=fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne e f,swap_apply_of_ne_of_ne g i,_a9]
 calc (_g x₁ x₂*swap j₁ j₂)*(_g y₁ y₂*swap i₁ i₂)*_g z₁ z₂
     = _g x₁ x₂*(swap j₁ j₂*_g y₁ y₂)*swap i₁ i₂*_g z₁ z₂:=by group
   _=_g x₁ x₂*(_g y₁ y₂*swap i₁ i₂)*swap i₁ i₂*_g z₁ z₂:=by rw [j]
   _=_g x₁ x₂*_g y₁ y₂*(swap i₁ i₂*swap i₁ i₂)*_g z₁ z₂:=by group
   _=_g x₁ x₂*_g y₁ y₂*_g z₁ z₂:=by rw [swap_mul_self,mul_one]
   _=_g (x₁*y₁*z₁) (x₂*y₂*z₂):=by rw [_bl,_bl]
   _=1:=by rw [c,d,_cj]
private lemma _bk {d₁ d₂:ℕ}
   {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
   (h:x₁*y₁*z₁=1) (i:x₂*y₂*z₂=1)
   (r:Transitive x₁ y₁ z₁) (s:Transitive x₂ y₂ z₂)
   (u₁:Fin d₁) (u₂:Fin d₂) :
   let i₁:=finSumFinEquiv (Sum.inl u₁);let i₂:=finSumFinEquiv (Sum.inr u₂);let j₁:=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂:=finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_g x₁ x₂*swap j₁ j₂) (_g y₁ y₂*swap i₁ i₂) (_g z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have w:=_bx h i u₁ u₂;rw [_F w];set y':=_g y₁ y₂*swap i₁ i₂;set z':=_g z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))));have j:y' ∈ G:=subset_closure (by simp);have l:z' ∈ G:=subset_closure (by simp);have o:¬ (_g y₁ y₂).SameCycle i₁ i₂:=_A y₁ y₂ u₁ u₂
 have m:∀ a b:Fin (d₁ + d₂),(_g y₁ y₂).SameCycle a b->∃ g ∈ G,g a=b:=by
   intro a b a4
   have a8:y'.SameCycle a b:=by
     by_cases a2:(_g y₁ y₂).SameCycle i₁ a
     . have a9:(_g y₁ y₂).SameCycle i₁ b:=a2.trans a4;have h1:=(_i (_g y₁ y₂) o a).mpr (Or.inl a2);have h2:=(_i (_g y₁ y₂) o b).mpr (Or.inl a9);exact h1.symm.trans h2
     . by_cases a3:(_g y₁ y₂).SameCycle i₂ a
       . have aa:(_g y₁ y₂).SameCycle i₂ b:=a3.trans a4;have h1:=(_i (_g y₁ y₂) o a).mpr (Or.inr a3);have h2:=(_i (_g y₁ y₂) o b).mpr (Or.inr aa);exact h1.symm.trans h2
       . exact (_M (_g y₁ y₂) a2 a3).mpr a4
   rcases a8 with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G j k,hk⟩
 have c:∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_F h).mp r a b;rcases h1 with ⟨g₁,z,rfl⟩
   induction z using closure_induction generalizing a with
   | mem x hx =>
     simp only [mem_insert_iff,mem_singleton_iff] at hx;rcases hx with a5|a6
     . rw [a5];exact m _ _ ((_s y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     . rw [a6];exact ⟨z',l,_aJ z₁ z₂ a⟩
   | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,t,e⟩;rcases ih1 (x₂ a) with ⟨g1,u,f⟩
     exact ⟨g1*g2,Subgroup.mul_mem G u t,by rw [mul_apply,e,f];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,a0⟩;rw [_p] at a0;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a0.symm⟩
 have d:∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_F i).mp s a b;rcases h2 with ⟨g₂,a1,rfl⟩
   induction a1 using closure_induction generalizing a with
   | mem x hx =>
     simp only [mem_insert_iff,mem_singleton_iff] at hx;rcases hx with a5|a6
     . rw [a5];exact m _ _ ((_I y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     . rw [a6];exact ⟨z',l,_a9 z₁ z₂ a⟩
   | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,t,e⟩;rcases ih1 (x₂ a) with ⟨g1,u,f⟩
     exact ⟨g1*g2,Subgroup.mul_mem G u t,by rw [mul_apply,e,f];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,a0⟩;rw [_p] at a0;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a0.symm⟩
 have n:∃ g ∈ G,g i₁=finSumFinEquiv (Sum.inr (y₂ u₂)):=by refine ⟨y',j,?_⟩;change _g y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a9]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b=>exact c a b
   | inr b =>
     rcases c a u₁ with ⟨g1,u,f⟩;rcases n with ⟨gb,a7,v⟩;rcases d (y₂ u₂) b with ⟨g2,t,e⟩
     exact ⟨g2*gb*g1,Subgroup.mul_mem G (Subgroup.mul_mem G t a7) u,by
       rw [mul_apply,mul_apply,f,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         v,e]⟩
 | inr a =>
   cases sq with
   | inr b=>exact d a b
   | inl b =>
     rcases d a (y₂ u₂) with ⟨g1,u,f⟩;rcases n with ⟨gb,a7,v⟩;rcases c u₁ b with ⟨g2,t,e⟩
     have y:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr v.symm
     exact ⟨g2*gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G t (Subgroup.inv_mem G a7)) u,by
       rw [mul_apply,mul_apply,f,y,
         show i₁=finSumFinEquiv (Sum.inl u₁) from rfl,e]⟩
private lemma _d9 {m:ℕ} {x y z:Perm (Fin m)} (r:x*y*z=1)
   (aa:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_t x*ty;let y':=_t y*t;let z':=_t z
   x'*y'*z'=1/\Transitive x' y' z' /\
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} /\
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} /\
   fullCycleType z'=fullCycleType z+{1} /\
   oL y' 0=oL y u+1/\oL z' 0=1/\y'.SameCycle u.succ 0 /\
   (∀ e:Fin m,¬ y.SameCycle u e-> oL y' e.succ=oL y e/\¬ y'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,y.SameCycle u e-> oL y' e.succ=oL y e+1/\y'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,oL z' e.succ=oL z e/\(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have c:_t y*t=ty*_t y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   . simp [t,ty,_Q,_H]
   . by_cases hi:i=u
     . subst hi;simp [t,ty,_Q,_H]
     . have a2:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);have a3:(y i).succ≠(y u).succ:=fun h=>hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_H,swap_apply_of_ne_of_ne a2 (Fin.succ_ne_zero i), swap_apply_of_ne_of_ne a3 (Fin.succ_ne_zero (y i))]
 have w:x'*y'*z'=1:=by
   calc x'*y'*z'=_t x*ty*(_t y*t)*_t z:=rfl
     _=_t x*ty*(ty*_t y)*_t z:=by rw [c]
     _=_t x*(ty*ty)*_t y*_t z:=by group
     _=_t x*_t y*_t z:=by simp [ty]
     _=_t (x*y*z):=by rw [← _bA,← _bA]
     _=1:=by rw [r,_cz]
 have a4:Transitive x' y' z':=by
   rw [_F w];have n:=(_F r).mp aa;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))));have a1:y' ∈ G:=subset_closure (by simp);have ab:z' ∈ G:=subset_closure (by simp)
   have ac:y' 0=(y u).succ:=by simp [y',t,_H]
   have l:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)/\(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',ab,rfl⟩⟩
     by_cases a8:a=u
     . subst a8
       exact ⟨y'*y',G.mul_mem a1 a1,by simp [y',t,_Q,_H]⟩
     . have a5:a.succ≠ u.succ:=fun h=>a8 (Fin.succ_injective _ h)
       exact ⟨y',a1,by simp [y',t,swap_apply_of_ne_of_ne a5 (Fin.succ_ne_zero a),_H]⟩
   have a0:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a6
     induction a6 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       . exact (l a).1
       . exact (l a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,aj,h2⟩;rcases ih1 (f2 a) with ⟨g1,ak,h1⟩
       exact ⟨g1*g2,G.mul_mem ak aj,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases n (y u) i with ⟨g0,a6,a7⟩;rcases a0 g0 a6 (y u) with ⟨g,hg,al⟩
     exact ⟨g*y',G.mul_mem hg a1,by simp [ac,al,a7]⟩
   intro i j
   have ad:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have ae:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases ad with ⟨gi,a7,hi⟩;rcases ae with ⟨gj,am,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem am (G.inv_mem a7),by simp [← hi,hj]⟩
 have af:¬ (_t x).SameCycle (y u).succ 0:=_m x (y u);have q:¬ (_t y).SameCycle u.succ 0:=_m y u
 have ag:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by have h:=_E (_t x) af;rw [_V,_z,_a3] at h;have d:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [d] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have ah:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by have h:=_E (_t y) q;rw [_V,_z,_a3] at h;have d:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [d] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have ai:fullCycleType z'=fullCycleType z+{1}:=_V z
 have k:y'.SameCycle u.succ 0 :=
   (_i (_t y) q 0).mpr (Or.inr (SameCycle.refl _ 0))
 have o:oL y' 0=oL y u+1:=by rw [← _h k,_W (_t y) q,_z,_a3]
 have p:oL z' 0=1:=_a3 z;refine ⟨w,a4,ag,ah,ai,o,p,k,?_,?_,?_⟩
 . intro e a5
   have h1:¬ (_t y).SameCycle u.succ e.succ:=fun h =>
     a5 ((_x y u e).mp h)
   have h2:¬ (_t y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m y e h.symm
   refine ⟨by rw [_a4 (_t y) h1 h2,_z],fun hsc => ?_⟩
   rcases (_i (_t y) q e.succ).mp hsc with ha|hb
   . exact h1 ha
   . exact h2 hb
 . intro e a9;have h1:(_t y).SameCycle u.succ e.succ:=(_x y u e).mpr a9
   have hsc:y'.SameCycle u.succ e.succ :=
     (_i (_t y) q e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_W (_t y) q,_z,_a3, _h a9]
 . intro e;exact ⟨_z z e,fun f=>_x z e f⟩
private lemma _ch {m:ℕ} {x y z:Perm (Fin m)} (r:x*y*z=1)
   (aa:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_t x*ty;let y':=_t y;let z':=t*_t z
   x'*y'*z'=1/\Transitive x' y' z' /\
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} /\
   fullCycleType y'=fullCycleType y+{1} /\
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} /\
   oL y' 0=1/\oL z' 0=oL z u+1/\z'.SameCycle u.succ 0 /\
   (∀ e:Fin m,¬ z.SameCycle u e-> oL z' e.succ=oL z e/\¬ z'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,z.SameCycle u e-> oL z' e.succ=oL z e+1/\z'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,oL y' e.succ=oL y e/\(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have c:ty*_t y=_t y*t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   . simp [t,ty,_Q,_H]
   . by_cases hi:i=u
     . subst hi;simp [t,ty,_Q,_H]
     . have a2:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);have a3:(y i).succ≠(y u).succ:=fun h=>hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_H,swap_apply_of_ne_of_ne a2 (Fin.succ_ne_zero i), swap_apply_of_ne_of_ne a3 (Fin.succ_ne_zero (y i))]
 have w:x'*y'*z'=1:=by
   calc x'*y'*z'=_t x*(ty*_t y)*(t*_t z):=by simp [x',y',z',mul_assoc]
     _=_t x*(_t y*t)*(t*_t z):=by rw [c]
     _=_t x*_t y*(t*t)*_t z:=by group
     _=_t x*_t y*_t z:=by simp [t]
     _=_t (x*y*z):=by rw [← _bA,← _bA]
     _=1:=by rw [r,_cz]
 have a4:Transitive x' y' z':=by
   rw [_F w];have n:=(_F r).mp aa;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))));have ab:y' ∈ G:=subset_closure (by simp);have a1:z' ∈ G:=subset_closure (by simp)
   have ac:z' 0=u.succ:=by simp [z',t,_Q]
   have l:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)/\(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',ab,rfl⟩,?_⟩
     by_cases a8:z a=u
     . exact ⟨z'*z',G.mul_mem a1 a1,by simp [z',t,_H,_Q,a8]⟩
     . have a5:(z a).succ≠ u.succ:=fun h=>a8 (Fin.succ_injective _ h)
       exact ⟨z',a1,by simp [z',t,_H,swap_apply_of_ne_of_ne a5 (Fin.succ_ne_zero (z a))]⟩
   have a0:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a6
     induction a6 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       . exact (l a).1
       . exact (l a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,aj,h2⟩;rcases ih1 (f2 a) with ⟨g1,ak,h1⟩
       exact ⟨g1*g2,G.mul_mem ak aj,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases n u i with ⟨g0,a6,a7⟩;rcases a0 g0 a6 u with ⟨g,hg,al⟩
     exact ⟨g*z',G.mul_mem hg a1,by simp [ac,al,a7]⟩
   intro i j
   have ad:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have ae:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases ad with ⟨gi,a7,hi⟩;rcases ae with ⟨gj,am,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem am (G.inv_mem a7),by simp [← hi,hj]⟩
 have af:¬ (_t x).SameCycle (y u).succ 0:=_m x (y u);have q:¬ (_t z).SameCycle u.succ 0:=_m z u
 have ag:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by have h:=_E (_t x) af;rw [_V,_z,_a3] at h;have d:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [d] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have ah:fullCycleType y'=fullCycleType y+{1}:=_V y
 have ai:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by have h:=_a7 (_t z) q;rw [_V,_z,_a3] at h;have d:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [d] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have k:z'.SameCycle u.succ 0 :=
   (_w (_t z) q 0).mpr (Or.inr (SameCycle.refl _ 0))
 have o:oL y' 0=1:=_a3 y
 have p:oL z' 0=oL z u+1:=by rw [← _h k,_az (_t z) q,_z,_a3]
 refine ⟨w,a4,ag,ah,ai,o,p,k,?_,?_,?_⟩
 . intro e a5
   have h1:¬ (_t z).SameCycle u.succ e.succ:=fun h =>
     a5 ((_x z u e).mp h)
   have h2:¬ (_t z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m z e h.symm
   refine ⟨by rw [_bq (_t z) h1 h2,_z],fun hsc => ?_⟩
   rcases (_w (_t z) q e.succ).mp hsc with ha|hb
   . exact h1 ha
   . exact h2 hb
 . intro e a9;have h1:(_t z).SameCycle u.succ e.succ:=(_x z u e).mpr a9
   have hsc:z'.SameCycle u.succ e.succ :=
     (_w (_t z) q e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_az (_t z) q,_z,_a3, _h a9]
 . intro e;exact ⟨_z y e,fun f=>_x y e f⟩
private lemma _cC {m:ℕ} {x y z:Perm (Fin m)} (n:x*y*z=1)
   (a7:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t*_t x*t;let y':=t*_t y;let z':=_t z*t
   x'*y'*z'=1/\Transitive x' y' z' /\
   fullCycleType x'=fullCycleType x+{1} /\
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} /\
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} /\
   (∀ e:Fin m,¬ y.SameCycle u e-> oL y' e.succ=oL y e/\¬ y'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,y.SameCycle u e-> oL y' e.succ=oL y e+1/\y'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,¬ z.SameCycle u e-> oL z' e.succ=oL z e/\¬ z'.SameCycle u.succ e.succ) /\
   (∀ e:Fin m,z.SameCycle u e-> oL z' e.succ=oL z e+1/\z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have o:x'*y'*z'=1:=by
   calc x'*y'*z'=t*_t x*(t*t)*_t y*_t z*t:=by simp only [x',y',z',mul_assoc]
     _=t*(_t x*_t y*_t z)*t:=by simp [t,mul_assoc]
     _=t*_t (x*y*z)*t:=by rw [← _bA,← _bA]
     _=1:=by rw [n,_cz,mul_one];simp [t]
 have a1:Transitive x' y' z':=by
   rw [_F o];have k:=(_F n).mp a7;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))));have v:y' ∈ G:=subset_closure (by simp);have a2:z' ∈ G:=subset_closure (by simp)
   have a8:y' 0=u.succ:=by simp [y',t,_Q]
   have d:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)/\(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     . by_cases a5:y a=u
       . exact ⟨y'*y',G.mul_mem v v,by simp [y',t,_H,_Q,a5]⟩
       . have l:(y a).succ≠ u.succ:=fun h=>a5 (Fin.succ_injective _ h)
         exact ⟨y',v,by simp [y',t,_H,swap_apply_of_ne_of_ne l (Fin.succ_ne_zero (y a))]⟩
     . by_cases a6:a=u
       . subst a6
         exact ⟨z'*z',G.mul_mem a2 a2,by simp [z',t,_Q,_H]⟩
       . have l:a.succ≠ u.succ:=fun h=>a6 (Fin.succ_injective _ h)
         exact ⟨z',a2,by simp [z',t,swap_apply_of_ne_of_ne l (Fin.succ_ne_zero a),_H]⟩
   have p:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a3
     induction a3 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       . exact (d a).1
       . exact (d a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,ae,h2⟩;rcases ih1 (f2 a) with ⟨g1,af,h1⟩
       exact ⟨g1*g2,G.mul_mem af ae,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_X g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases k u i with ⟨g0,a3,a4⟩;rcases p g0 a3 u with ⟨g,hg,ag⟩
     exact ⟨g*y',G.mul_mem hg v,by simp [a8,ag,a4]⟩
   intro i j
   have a9:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have aa:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases a9 with ⟨gi,a4,hi⟩;rcases aa with ⟨gj,ah,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem ah (G.inv_mem a4),by simp [← hi,hj]⟩
 have w:¬ (_t y).SameCycle u.succ 0:=_m y u;have a0:¬ (_t z).SameCycle u.succ 0:=_m z u
 have ab:fullCycleType x'=fullCycleType x+{1}:=by
   have q:t=t⁻¹ := by simp [t]
   rw [show x'=t*_t x*t⁻¹ by rw [← q],_aZ,_V]
 have ac:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by have h:=_a7 (_t y) w;rw [_V,_z,_a3] at h;have c:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [c] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have ad:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by have h:=_E (_t z) a0;rw [_V,_z,_a3] at h;have c:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [c] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨o,a1,ab,ac,ad,?_,?_,?_,?_⟩
 . intro e l
   have h1:¬ (_t y).SameCycle u.succ e.succ:=fun h =>
     l ((_x y u e).mp h)
   have h2:¬ (_t y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m y e h.symm
   refine ⟨by rw [_bq (_t y) h1 h2,_z],fun hsc => ?_⟩
   rcases (_w (_t y) w e.succ).mp hsc with ha|hb
   . exact h1 ha
   . exact h2 hb
 . intro e r;have h1:(_t y).SameCycle u.succ e.succ:=(_x y u e).mpr r
   have hsc:y'.SameCycle u.succ e.succ :=
     (_w (_t y) w e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_az (_t y) w,_z,_a3, _h r]
 . intro e l
   have h1:¬ (_t z).SameCycle u.succ e.succ:=fun h =>
     l ((_x z u e).mp h)
   have h2:¬ (_t z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m z e h.symm
   refine ⟨by rw [_a4 (_t z) h1 h2,_z],fun hsc => ?_⟩
   rcases (_i (_t z) a0 e.succ).mp hsc with ha|hb
   . exact h1 ha
   . exact h2 hb
 . intro e r;have h1:(_t z).SameCycle u.succ e.succ:=(_x z u e).mpr r
   have hsc:z'.SameCycle u.succ e.succ :=
     (_i (_t z) a0 e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _h hsc,_W (_t z) a0,_z,_a3, _h r]
private lemma _cR {α : Type*} (p:Perm α) {a : α} (ha:p a=a) (k : ℤ):(p ^ k) a=a:=by
 have b:p⁻¹ a=a:=by
   have h1:p⁻¹ (p a)=a:=_X p a;rwa [ha] at h1
 induction k using Int.induction_on with
 | zero=>rfl
 | succ n ih =>
   rw [zpow_add_one,mul_apply,ha,ih]
 | pred n ih =>
   rw [zpow_sub_one,mul_apply,b,ih]
private lemma _bn {α : Type*} {p:Perm α} {a b : α} (ha:p a=a):p.SameCycle a b↔a=b:=by
 constructor
 . rintro ⟨k,rfl⟩
   exact (_cR p ha k).symm
 . rintro rfl
   exact SameCycle.refl p a
private lemma _at {α : Type*} (p q:Perm α) (a b : α):(q*p*q⁻¹).SameCycle (q a) (q b)↔p.SameCycle a b:=by
 constructor
 . rintro ⟨k,hk⟩
   refine ⟨k,?_⟩;rw [conj_zpow] at hk;simp only [mul_apply,_X] at hk;exact q.injective hk
 . rintro ⟨k,rfl⟩
   refine ⟨k,?_⟩;rw [conj_zpow];simp only [mul_apply,_X]
private lemma _cE {α : Type*} [Fintype α] [DecidableEq α] (p q:Perm α) (a : α):oL (q*p*q⁻¹) (q a)=oL p a:=by
 classical
 unfold oL
 have b:_G (q*p*q⁻¹) (q a)=(_G p a).image q:=by
   ext x
   simp only [_q,mem_image];constructor
   . intro hx;refine ⟨q⁻¹ x,?_,_p q x⟩;rw [← _at p q a (q⁻¹ x),_p];exact hx
   . rintro ⟨y,hy,rfl⟩
     exact (_at p q a y).mpr hy
 rw [b,card_image_of_injective _ q.injective]
private lemma _bb {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) (m:ℕ) (hm:0< m) (f:(p ^ m) a=a) (g:∀ i j:ℕ,i< m-> j< m->(p ^ i) a=(p ^ j) a-> i=j):oL p a=m/\∀ w : α,p.SameCycle a w↔∃ i:ℕ,i< m/\(p ^ i) a=w:=by
 classical
 have d:∀ w : α,p.SameCycle a w↔∃ i:ℕ,i< m/\(p ^ i) a=w:=by
   intro w;constructor
   . rintro ⟨t,rfl⟩
     have b:∀ q:ℕ,(p ^ (m*q)) a=a:=by
       intro q
       induction q with
       | zero=>rfl
       | succ q ih =>
         rw [Nat.mul_succ,pow_add,mul_apply,f,ih]
     have e:∀ n:ℕ,∃ i:ℕ,i< m/\(p ^ i) a=(p ^ n) a:=by
       intro n;refine ⟨n % m,Nat.mod_lt n hm,?_⟩
       conv_rhs=>rw [← Nat.div_add_mod n m,add_comm,pow_add,mul_apply,b]
     cases t with
     | ofNat n =>
       rcases e n with ⟨i,hi,l⟩
       exact ⟨i,hi,by simpa [zpow_natCast] using l⟩
     | negSucc n =>
       let k:=n+1;have o:k<= m*k:=Nat.le_mul_of_pos_left k hm
       have c:(p ^ (Int.negSucc n)) a=(p ^ (m*k - k)) a:=by
         have h1:(p ^ (k : ℤ)) ((p ^ (Int.negSucc n)) a)=a:=by
           rw [← mul_apply,← zpow_add]
           have hz:(k : ℤ)+Int.negSucc n=0:=by omega
           rw [hz,zpow_zero];rfl
         have h2:(p ^ (k : ℤ)) ((p ^ (m*k - k)) a)=a:=by
           rw [zpow_natCast,← mul_apply,← pow_add,
             show k+(m*k - k)=m*k by omega,b]
         exact (p ^ (k : ℤ)).injective (h1.trans h2.symm)
       rcases e (m*k - k) with ⟨i,hi,l⟩;exact ⟨i,hi,l.trans c.symm⟩
   . rintro ⟨i,_,rfl⟩
     exact _n rfl
 have h:_G p a=(Finset.range m).image (fun i=>(p ^ i) a):=by
   ext w
   simp only [_q,mem_image,Finset.mem_range];exact d w
 refine ⟨?_,d⟩
 unfold oL
 rw [h,Finset.card_image_of_injOn,Finset.card_range];intro i hi j hj r;exact g i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) r
private lemma _bm {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):(p ^ oL p a) a=a/\(∀ i j:ℕ,i< oL p a-> j< oL p a->(p ^ i) a=(p ^ j) a-> i=j)/\(∀ w : α,p.SameCycle a w↔∃ i:ℕ,i< oL p a/\(p ^ i) a=w):=by
 classical
 have h:∃ n:ℕ,0< n/\(p ^ n) a=a:=by refine ⟨orderOf p,orderOf_pos p,?_⟩;rw [pow_orderOf_eq_one];rfl
 let m:=Nat.find h;have b:0< m/\(p ^ m) a=a:=Nat.find_spec h
 have f:∀ i j:ℕ,i< m-> j< m->(p ^ i) a=(p ^ j) a-> i=j:=by
   intro i j hi hj k
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt|hgt
   . have c:j - i< m:=by omega
     have d:0< j - i:=by omega
     have e:(p ^ (j - i)) a=a:=by
       apply (p ^ i).injective
       rw [← mul_apply,← pow_add,show i+(j - i)=j by omega];exact k.symm
     exact Nat.find_min h c ⟨d,e⟩
   . have c:i - j< m:=by omega
     have d:0< i - j:=by omega
     have e:(p ^ (i - j)) a=a:=by
       apply (p ^ j).injective
       rw [← mul_apply,← pow_add,show j+(i - j)=i by omega];exact k
     exact Nat.find_min h c ⟨d,e⟩
 have g:=_bb p a m b.1 b.2 f;rw [g.1];exact ⟨b.2,f,g.2⟩
private lemma _bC {d:ℕ} (p:Perm (Fin d)):(fullCycleType p).count 0=0:=by
 refine count_eq_zero.mpr (fun hmem => ?_);simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with a|⟨_,h1⟩
 . have:=two_le_of_mem_cycleType a;omega
 . omega
private lemma _ac {d k c:ℕ} {p:Perm (Fin d)} (hk:0< k) (hd:k*c=d) (f:∀ i:Fin d,oL p i=k):fullCycleType p=Multiset.replicate c k:=by
 classical
 ext m
 by_cases hm:m=0
 . subst hm;rw [_bC,count_replicate]
   split_ifs with h
   . omega
   . rfl
 . have b:0< m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left b;rw [_a2,count_replicate]
   by_cases e:m=k
   . subst e;simp only [ite_true]
     have a:Finset.univ.filter (fun u:Fin d=>oL p u=m)=Finset.univ:=by
       ext u
       simp [f u]
     rw [a,card_univ,Fintype.card_fin,hd]
   . simp only [Ne.symm e,ite_false,mul_zero]
     have a:Finset.univ.filter (fun u:Fin d=>oL p u=m) = ∅ := by
       ext u
       simp [f u,Ne.symm e]
     rw [a,Finset.card_empty]
private lemma _ck {d₁ d₂:ℕ}
   {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
   (h:x₁*y₁*z₁=1) (i:x₂*y₂*z₂=1)
   (t:Transitive x₁ y₁ z₁) (u:Transitive x₂ y₂ z₂)
   (u₁:Fin d₁) (u₂:Fin d₂) :
   let i₁:=finSumFinEquiv (Sum.inl u₁);let i₂:=finSumFinEquiv (Sum.inr u₂);let x':=_g x₁ x₂;let y':=_g y₁ y₂*swap i₁ i₂;let z':=swap i₁ i₂*_g z₁ z₂
   x'*y'*z'=1/\Transitive x' y' z':=by
 intro i₁ i₂ x' y' z'
 have r:x'*y'*z'=1:=by
   calc x'*y'*z'
       = _g x₁ x₂*_g y₁ y₂*(swap i₁ i₂*swap i₁ i₂)*_g z₁ z₂:=by simp only [x',y',z'];group
     _=_g x₁ x₂*_g y₁ y₂*_g z₁ z₂:=by rw [swap_mul_self,mul_one]
     _=_g (x₁*y₁*z₁) (x₂*y₂*z₂):=by rw [_bl,_bl]
     _=1:=by rw [h,i,_cj]
 refine ⟨r,?_⟩;rw [_bs r];set G:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))))
 have j:x' ∈ G:=subset_closure (by simp);have l:y' ∈ G:=subset_closure (by simp);have o:¬ (_g y₁ y₂).SameCycle i₁ i₂:=_A y₁ y₂ u₁ u₂
 have m:∀ a b:Fin (d₁ + d₂),(_g y₁ y₂).SameCycle a b->∃ g ∈ G,g a=b:=by
   intro a b a2
   have aa:y'.SameCycle a b:=by
     by_cases a0:(_g y₁ y₂).SameCycle i₁ a
     . have ab:(_g y₁ y₂).SameCycle i₁ b:=a0.trans a2;have h1:=(_i (_g y₁ y₂) o a).mpr (Or.inl a0);have h2:=(_i (_g y₁ y₂) o b).mpr (Or.inl ab);exact h1.symm.trans h2
     . by_cases a1:(_g y₁ y₂).SameCycle i₂ a
       . have ac:(_g y₁ y₂).SameCycle i₂ b:=a1.trans a2;have h1:=(_i (_g y₁ y₂) o a).mpr (Or.inr a1);have h2:=(_i (_g y₁ y₂) o b).mpr (Or.inr ac);exact h1.symm.trans h2
       . exact (_M (_g y₁ y₂) a0 a1).mpr a2
   rcases aa with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G l k,hk⟩
 have c:∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_bs h).mp t a b;rcases h1 with ⟨g₁,x,rfl⟩
   induction x using closure_induction generalizing a with
   | mem s hs =>
     simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with a3|a4
     . rw [a3];exact ⟨x',j,_aJ x₁ x₂ a⟩
     . rw [a4];exact m _ _ ((_s y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
   | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,a5,e⟩;rcases ih1 (g2 a) with ⟨k1,a6,f⟩
     exact ⟨k1*k2,Subgroup.mul_mem G a6 a5,by rw [mul_apply,e,f];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,y⟩;rw [_p] at y;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr y.symm⟩
 have d:∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_bs i).mp u a b;rcases h2 with ⟨g₂,z,rfl⟩
   induction z using closure_induction generalizing a with
   | mem s hs =>
     simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with a3|a4
     . rw [a3];exact ⟨x',j,_a9 x₁ x₂ a⟩
     . rw [a4];exact m _ _ ((_I y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
   | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,a5,e⟩;rcases ih1 (g2 a) with ⟨k1,a6,f⟩
     exact ⟨k1*k2,Subgroup.mul_mem G a6 a5,by rw [mul_apply,e,f];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,y⟩;rw [_p] at y;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr y.symm⟩
 have n:∃ g ∈ G,g i₁=finSumFinEquiv (Sum.inr (y₂ u₂)):=by refine ⟨y',l,?_⟩;change _g y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a9]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b=>exact c a b
   | inr b =>
     rcases c a u₁ with ⟨g1,a7,f⟩;rcases n with ⟨gb,a8,v⟩;rcases d (y₂ u₂) b with ⟨g2,a9,e⟩
     exact ⟨g2*gb*g1,Subgroup.mul_mem G (Subgroup.mul_mem G a9 a8) a7,by
       rw [mul_apply,mul_apply,f,
         show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,v,e]⟩
 | inr a =>
   cases sq with
   | inr b=>exact d a b
   | inl b =>
     rcases d a (y₂ u₂) with ⟨g1,a7,f⟩;rcases n with ⟨gb,a8,v⟩;rcases c u₁ b with ⟨g2,a9,e⟩
     have w:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr v.symm
     exact ⟨g2*gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G a9 (Subgroup.inv_mem G a8)) a7,
       by rw [mul_apply,mul_apply,f,w,
         show i₁=finSumFinEquiv (Sum.inl u₁) from rfl,e]⟩
private lemma _d7:∃ x y z:Perm (Fin 4), x*y*z=1/\Transitive x y z/\fullCycleType x={2,2}/\fullCycleType y={4}/\fullCycleType z={4}/\x 0=z (z 0)/\x 0≠0/\x (x 0)=0:=by
 let x:Perm (Fin 4):=Equiv.addRight (2:Fin 4);let y:Perm (Fin 4):=Equiv.addRight (1:Fin 4);let z:Perm (Fin 4):=Equiv.addRight (1:Fin 4)
 have l:x*y*z=1:=by
   ext i
   fin_cases i <;> decide
 have r:Transitive x y z:=by
   rw [_F l];intro i j
   have e:z ∈ Subgroup.closure ({y,z}:Set (Perm (Fin 4))) :=
     subset_closure (by simp)
   fin_cases i <;> fin_cases j
   . exact ⟨1,Subgroup.one_mem _,rfl⟩
   . exact ⟨z,e,by decide⟩
   . exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   . exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   . exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   . exact ⟨1,Subgroup.one_mem _,rfl⟩
   . exact ⟨z,e,by decide⟩
   . exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   . exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   . exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   . exact ⟨1,Subgroup.one_mem _,rfl⟩
   . exact ⟨z,e,by decide⟩
   . exact ⟨z,e,by decide⟩
   . exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   . exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   . exact ⟨1,Subgroup.one_mem _,rfl⟩
 have m:∀ i:Fin 4,oL x i=2:=by
   intro i
   have f:∀ n:ℕ,((x ^ n) i).val=(i.val+2*n) % 4:=by
     intro n
     induction n with
     | zero=>simpa using (Nat.mod_eq_of_lt i.isLt).symm
     | succ n ih =>
       rw [pow_succ',mul_apply];change (((x ^ n) i).val+2) % 4=(i.val+2*(n+1)) % 4;rw [ih];omega
   have g:(x ^ 2) i=i:=Fin.ext (by rw [f];omega)
   exact (_bb x i 2 (by omega) g (by
     intro a b ha hb p;have hv:=congrArg Fin.val p;rw [f a,f b] at hv
     omega)).1
 have o:∀ i:Fin 4,oL z i=4:=by
   intro i
   have f:∀ n:ℕ,((z ^ n) i).val=(i.val+n) % 4:=by
     intro n
     induction n with
     | zero=>simpa using (Nat.mod_eq_of_lt i.isLt).symm
     | succ n ih =>
       rw [pow_succ',mul_apply];change (((z ^ n) i).val+1) % 4=(i.val+(n+1)) % 4;rw [ih];omega
   have g:(z ^ 4) i=i:=Fin.ext (by rw [f];omega)
   exact (_bb z i 4 (by omega) g (by
     intro a b ha hb p;have hv:=congrArg Fin.val p;rw [f a,f b] at hv
     omega)).1
 have s:fullCycleType x={2,2}:=by
   have h:=_ac (d:=4) (k:=2) (c:=2)
     (by omega) (by omega) m
   simpa [replicate_succ] using h
 have q:fullCycleType z={4}:=by
   simpa using _ac (d:=4) (k:=4) (c:=1)
     (by omega) (by omega) o
 exact ⟨x,y,z,l,r,s,q,q,by decide,by decide,by decide⟩
private def _ae (d:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x*y*z=1/\Transitive x y z /\
   oL x g=b.card+c.card - 1 /\
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 /\
   fullCycleType y=b/\fullCycleType z=c /\
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w/\x.SameCycle g (y w)) /\
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w/\x.SameCycle g (y w))
private lemma _ap {d d':ℕ} (h:d=d') {b c:Multiset ℕ} (ht:_ae d b c):_ae d' b c:=by subst h;exact ht
private lemma _aB {d:ℕ} {b c:Multiset ℕ} (ht:_ae d b c):_ae d c b:=by
 rcases ht with ⟨x,y,z,g,k,t,n,a0,a1,a2,a3,a4⟩
 have f:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
     _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
     _=1:=by rw [k];group
 have l:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have m:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs
     rcases hs with hs|hs|hs <;> rw [hs]
     . exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases t i j with ⟨p,hp,a5⟩;exact ⟨p,m hp,a5⟩
 have r:z⁻¹ = x*y:=by
   calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [k,one_mul]
     _=x*y:=by group
 have a:∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_O,r,mul_apply]
   exact ⟨fun h=>h.trans ⟨-1,by simp⟩,fun h=>h.trans ⟨1,rfl⟩⟩
 have e:oL x⁻¹ g=oL x g:=by simp only [oL];congr 1;ext v;simp only [_q];exact _O x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,f,l,?_,?_,?_,?_,?_,?_⟩
 . rw [e,n,add_comm]
 . rw [_R,a0,add_comm]
 . rw [_R,a2]
 . rw [_R,a1]
 . intro u;rcases a4 u with ⟨w,o,q⟩;exact ⟨w,(_O z u w).mpr o,(a w).mpr q⟩
 . intro u;rcases a3 u with ⟨w,o,q⟩;exact ⟨w,(_O y u w).mpr o,(a w).mpr q⟩
private lemma _cw:_ae 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j=>⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u=>⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u=>⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 . simp [oL,_as (rfl:(1:Perm (Fin 1)) 0=0)]
 . simp [fullCycleType]
 . simp [fullCycleType]
 . simp [fullCycleType]
private lemma _cx (r:ℕ):∀ {d k s1 s2:ℕ} {b c:Multiset ℕ}, k<= d->(∃ (x y z:Perm (Fin d)) (g u:Fin d), x*y*z=1/\Transitive x y z/\oL x g=k/\fullCycleType x=k::ₘMultiset.replicate (d - k) 1/\fullCycleType y=s1::ₘb/\fullCycleType z=s2::ₘc/\oL y u=s1/\oL z u=s2/\(∀ v:Fin d,∃ w:Fin d,y.SameCycle v w/\x.SameCycle g (y w))/\(∀ v:Fin d,∃ w:Fin d,z.SameCycle v w/\x.SameCycle g (y w)))->∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)), x*y*z=1/\Transitive x y z/\oL x g=k/\fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1/\fullCycleType y=(s1+r)::ₘb/\fullCycleType z=(s2+r)::ₘc/\oL y u=s1+r/\oL z u=s2+r/\(∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w/\x.SameCycle g (y w))/\(∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w/\x.SameCycle g (y w)):=by
 induction r with
 | zero=>intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,a9,af,aa,ag,ah,ai,ab,ac,ad,ae⟩;rcases _cC a9 af u with ⟨hxyz',htr',hfx',hfy',hfz',_,a3,_,a4⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t*_t x*t;let y':=t*_t y;let z':=_t z*t;let g':=t g.succ
   have i:∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_t x).SameCycle (t a) (t b):=by
     intro a b
     have m:x'=t*_t x*t⁻¹ := by simp [x',t]
     rw [m];constructor
     . rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t*_t x*t⁻¹) ^ n=t*(_t x) ^ n*t⁻¹ := conj_zpow;rw [h1,mul_apply,mul_apply] at hn;have h2:=congrArg t hn
       have a5:t⁻¹ a=t a:=by simp [t]
       rw [a5] at h2;simpa [t] using h2
     . rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t*_t x*t⁻¹) ^ n=t*(_t x) ^ n*t⁻¹ := conj_zpow;rw [h1,mul_apply,mul_apply]
       have a5:t⁻¹ a=t a:=by simp [t]
       rw [a5,hn];simp [t]
   have o:oL x' g'=k:=by
     have p:(_G x' g').card=(_G (_t x) g.succ).card:=by
       refine card_bij (fun a _=>t a) ?_ ?_ ?_
       . intro a ha;rw [_q] at ha ⊢;rw [i] at ha;simpa [g',t] using ha
       . intro a1 _ a2 _ h;exact t.injective h
       . intro b hb;rw [_q] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_q,i];simpa [g',t] using hb
     rw [oL,p,← oL,_z,aa]
   have q:fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t*_t x*t)=_;rw [hfx',ag]
     have a6:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,a6]
   have s:fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [ah,ab] at hfy'
     have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega];simp only [← singleton_add];abel
     exact add_right_cancel h1
   have a0:fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [ai,ac] at hfz'
     have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega];simp only [← singleton_add];abel
     exact add_right_cancel h1
   have f:∀ e:Fin (d+r),x.SameCycle g (y e)-> x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [i]
     have h1:t g'=g.succ:=by simp [g',t]
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_H]
     rw [h1,h2,_bI];exact he
   have a7:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_Q]⟩;have a8:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_Q]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',o,q,s,a0,
     by rw [(a3 u (SameCycle.refl _ _)).1,ab];omega,
     by rw [(a4 u (SameCycle.refl _ _)).1,ac];omega,?_,?_⟩
   . intro v
     refine Fin.cases ?_ (fun e => ?_) v
     . rcases ad u with ⟨w,j,l⟩;exact ⟨w.succ,a7.trans ((_Y y u u w).mpr j),f w l⟩
     . rcases ad e with ⟨w,j,l⟩;exact ⟨w.succ,(_Y y u e w).mpr j,f w l⟩
   . intro v
     refine Fin.cases ?_ (fun e => ?_) v
     . rcases ae u with ⟨w,j,l⟩;exact ⟨w.succ,a8.symm.trans ((_v z u u w).mpr j),f w l⟩
     . rcases ae e with ⟨w,j,l⟩;exact ⟨w.succ,(_v z u e w).mpr j,f w l⟩
private lemma _aa {d m y0:ℕ} {b c:Multiset ℕ} (hm:1<= m) (hmy:m< y0) (ao:b.card+c.card<= d) (ht:_ae d b ((y0 - m)::ₘc)):_ae (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,ac,au,ad,av,aw,ap,ax,aq⟩
 have a6:y0 - m ∈ fullCycleType z:=by rw [ap];exact mem_cons_self _ _
 rcases _f a6 with ⟨u0,ay⟩;rcases aq u0 with ⟨u,s,a⟩
 have k:oL z u=y0 - m:=by rw [← _h s,ay]
 have i:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by rw [← _h a,ad]
 rcases _ch ac au u with ⟨t,ae,a0,af,a1,az,b0,ag,_,_,ah⟩;let x1:=_t x*swap (y u).succ (0:Fin (d+1));let y1:=_t y;let z1:=swap u.succ (0:Fin (d+1))*_t z;let g1:Fin (d+1):=g.succ
 have l:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have o:oL x1 g1=b.card+c.card+1:=by have h:x1.SameCycle g1 (y u).succ:=(_v x (y u) g (y u)).mpr a;rw [_h h];have ar:¬ (_t x).SameCycle (y u).succ 0:=_m x (y u);have ho:=_W (_t x) ar;rw [_z,_a3,i,l] at ho;exact ho
 have p:fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [av,i,l] at a0
   have h1:fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [a0]
     have a7:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [a7];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have q:fullCycleType y1=1::ₘb:=by rw [af,aw,add_comm,singleton_add]
 have r:fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [ap,k] at a1
   have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by rw [a1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have j:x1.SameCycle g1 0:=by
   have h:x1.SameCycle g1 (y u).succ:=(_v x (y u) g (y u)).mpr a;exact h.trans ⟨1,by simp [x1,_Q]⟩
 have a8:∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w/\x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   . exact ⟨0,SameCycle.refl _ _,by simpa [y1,_Q] using j⟩
   . rcases ax e with ⟨w,ai,aj⟩
     exact ⟨w.succ,(_bI y e w).mpr ai,
       by simpa [y1,_H] using (_v x (y u) g (y w)).mpr aj⟩
 have a9:∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w/\x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   . exact ⟨0,SameCycle.refl _ _,by simpa [y1,_Q] using j⟩
   . rcases aq e with ⟨w,ai,aj⟩
     exact ⟨w.succ,(_Y z u e w).mpr ai,
       by simpa [y1,_H] using (_v x (y u) g (y w)).mpr aj⟩
 have n:∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1*y1*z1=1/\Transitive x1 y1 z1 /\
     oL x1 g1=b.card+c.card+1 /\
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 /\
     fullCycleType y1=1::ₘb/\fullCycleType z1=(y0 - m+1)::ₘc /\
     oL y1 u1=1/\oL z1 u1=y0 - m+1 /\
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w/\x1.SameCycle g1 (y1 w)) /\
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w/\x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,t,ae,o,p,q,r,az,by rw [b0,k],a8,a9⟩
 rcases _cx (m - 1) (by omega) n with
   ⟨xf,yf,zf,gf,_,a2,ak,a3,al,a4,a5,_,_,am,an⟩
 have aa:d+1+(m - 1)=d+m:=by omega
 have as:1+(m - 1)=m:=by omega
 have ab:y0 - m+1+(m - 1)=y0:=by omega
 have f:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [as] at a4;rw [ab] at a5
 exact _ap aa ⟨xf,yf,zf,gf,a2,ak,by rw [f];exact a3,
   by rw [f];exact al,a4,a5,am,an⟩
private lemma _cD {d g:ℕ} {b c:Multiset ℕ} (_hd:1<= d) (hg:1<= g) (ht:_ae d b c):_ae (d*g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases c8:g=1
 . subst c8;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2<= g:=by omega
 rcases ht with ⟨x,y,z,gf,bi,ca,bz,c4,cb,cc,cd,ce⟩
 let z0:Fin g:=⟨0,by omega⟩;let f:Fin g:=⟨g - 1,by omega⟩
 have ag:¬ (0< z0.val):=by change ¬ (0< 0);omega
 have o:¬ (f.val+1< g):=by change ¬ (g - 1+1< g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p=>if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩=>by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩=>by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if h:p.2.val+1< g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p=>if h:0< p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,f)
     left_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:k.val+1< g
       . rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       . have bj:k=f:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg ag,_X,bj]
     right_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:0< k.val
       . have b9:k.val - 1+1< g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos b9];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       . have ba:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg o,_p,ba] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if h:0< p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,f)
     invFun:=fun p=>if h:p.2.val+1< g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:0< k.val
       . have b9:k.val - 1+1< g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos b9];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       . have ba:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg o,_X,ba]
     right_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:k.val+1< g
       . rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       . have bj:k=f:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg ag,_p,bj] }
 have bk:Xp*Yp*Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0< k.val
   . have ah:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have b9:k.val - 1+1< g:=by omega
     have bl:(⟨k.val - 1+1,b9⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have ai:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by change (if h:k.val - 1+1< g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos b9,bl]
     have bm:k≠ z0:=fun h=>by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have aj:Xp (e,k)=(e,k):=by simp [Xp,bm]
     rw [ah,ai,aj]
   . have ba:k=z0:=Fin.ext (by change k.val=0;omega)
     have ah:Zp (e,k)=(z e,f):=by simp [Zp,hk]
     have ai:Yp (z e,f)=(y (z e),z0):=by change (if h:f.val+1< g then (z e,⟨f.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg o]
     have aj:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have b0:x (y (z e))=e:=by have:=congrArg (fun p:Perm (Fin d)=>p e) bi;simpa [mul_apply] using this
     rw [ah,ai,aj,b0,ba]
 have a5:∀ (e:Fin d) (j:ℕ) (hj:j< g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero=>intro _;simp [z0]
   | succ j ih =>
     intro hj;rw [pow_succ',mul_apply,ih (by omega)];simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have ak:∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have b1:Yp ^ g=Yp*Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [b1,mul_apply,a5 e (g - 1) (by omega)]
   have bn:¬ (g - 1+1< g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,bn,↓reduceDIte]
 have al:∀ (e:Fin d) (n : ℤ),(Yp ^ (n*(g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     have h1:((n : ℤ)+1)*(g : ℤ)=(g : ℤ)+(n : ℤ)*(g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_one,mul_apply,zpow_natCast];exact ak ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1)*(g : ℤ) = -(g : ℤ)+(-(n : ℤ))*(g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_neg_one,mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,ak,_p]
 have a0:∀ (e:Fin d) (j:ℕ),j< g->(Zp ^ j) (e,f)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero=>intro _;simp [f]
   | succ j ih =>
     intro hj;rw [pow_succ',mul_apply,ih (by omega)]
     have bo:0< g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,bo,↓reduceDIte];exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have am:∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have b1:Zp ^ g=Zp ^ (g - 1)*Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [b1,mul_apply]
   have au:Zp (e,z0)=(z e,f):=by simp only [Zp,Equiv.coe_fn_mk,ag,↓reduceDIte]
   rw [au,a0 (z e) (g - 1) (by omega)];exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have an:∀ (e:Fin d) (n : ℤ),(Zp ^ (n*(g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     have h1:((n : ℤ)+1)*(g : ℤ)=(g : ℤ)+(n : ℤ)*(g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_one,mul_apply,zpow_natCast];exact am ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1)*(g : ℤ) = -(g : ℤ)+(-(n : ℤ))*(g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_neg_one,mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,am,_p]
 have a3:∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using a5 e k.val k.isLt⟩
 have aa:∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,f) (e,k):=fun e k =>
   ⟨((g - 1 - k.val:ℕ) : ℤ),by
     rw [zpow_natCast];have h:=a0 e (g - 1 - k.val) (by omega);have bp:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [bp] using h⟩
 have a6:∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have b2:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h=>(a3 e1 k1).trans (h.trans (a3 e2 k2).symm), fun h=>(a3 e1 k1).symm.trans (h.trans (a3 e2 k2))⟩
   rw [b2];constructor
   . rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have ao:m=r+q*(g : ℤ):=by have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have c3:0<= r:=Int.emod_nonneg m (by positivity);have c5:r< (g : ℤ):=Int.emod_lt_of_pos m (by positivity);rw [ao,zpow_add,mul_apply,al] at hm;have c6:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg c3).symm;rw [c6,zpow_natCast,a5 ((y ^ q) e1) r.toNat (by omega)] at hm;have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   . rintro ⟨n,hn⟩
     exact ⟨n*(g : ℤ),by rw [al,hn]⟩
 have a7:∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have av:∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (aa e z0).symm.trans (aa e k)
   have b2:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h=>(av e1 k1).trans (h.trans (av e2 k2).symm), fun h=>(av e1 k1).symm.trans (h.trans (av e2 k2))⟩
   rw [b2];constructor
   . rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have ao:m=r+q*(g : ℤ):=by have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have c3:0<= r:=Int.emod_nonneg m (by positivity);have c5:r< (g : ℤ):=Int.emod_lt_of_pos m (by positivity);rw [ao,zpow_add,mul_apply,an] at hm
     by_cases ax:r=0
     . rw [ax,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     . have c7:r=(r.toNat - 1:ℕ)+1:=by omega
       have bb:r.toNat - 1< g:=by omega
       rw [c7,zpow_add_one,mul_apply] at hm
       have bq:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),f):=by simp [Zp,z0]
       rw [bq,zpow_natCast,a0 (z ((z ^ q) e1)) (r.toNat - 1) bb] at hm;have h2:=congrArg (fun p:Fin d × Fin g=>p.2.val) hm;simp [z0] at h2;omega
   . rintro ⟨n,hn⟩
     exact ⟨n*(g : ℤ),by rw [an,hn]⟩
 have ae:∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply,ih,
       zpow_add,zpow_one,mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply,ih,
       zpow_add,zpow_neg_one,mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have a4:∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0/\x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   . rintro ⟨n,hn⟩;rw [ae] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   . rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [ae,hn]⟩
 have aw:∀ (e:Fin d) (k:Fin g),k≠ z0-> Xp (e,k)=(e,k):=fun e k hk=>by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d*g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d*g)) :=
   MulEquiv.mk φ.permCongr (fun a b=>by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply:∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u=>by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have ay:X*Y*Z=1:=by change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,bk,map_one]
 have br:Transitive X Y Z:=by
   rw [_F ay];have b3:=(_F bi).mp ca;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d*g))));have ap:Y ∈ G:=subset_closure (by simp);have b4:Z ∈ G:=subset_closure (by simp)
   have af:∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem ap _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,a5 e k.val k.isLt]⟩
   have aq:∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 bx
     induction bx using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl|rfl
       . exact ⟨Y ^ g,G.pow_mem ap _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,ak]⟩
       . exact ⟨Z ^ g,G.pow_mem b4 _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,am]⟩
     | one=>intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,cf,hb⟩;rcases iha (b e) with ⟨pa,c0,ha⟩
       exact ⟨pa*pb,G.mul_mem c0 cf,by rw [mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,c0,ha⟩;refine ⟨pa⁻¹,G.inv_mem c0,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases af ei ki with ⟨p1,cg,h1⟩;rcases b3 ei ej with ⟨p0,bx,h0⟩;rcases aq p0 bx ei with ⟨p2,ch,h2⟩;rcases af ej kj with ⟨p3,ci,h3⟩;refine ⟨p3*p2*p1⁻¹,G.mul_mem (G.mul_mem ci ch) (G.inv_mem cg),?_⟩;rw [mul_apply,mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have l:∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   . rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   . rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have t:∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   . intro a ha;rw [_q] at ha ⊢
     have:=(l P u (φ.symm a)).mp (by simpa using ha);exact this
   . intro a1 _ a2 _ h;exact φ.symm.injective h
   . intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_q,l];exact _q.mp hv
 have bc:∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g*oL y e:=by
   intro e k
   have b5:_G Yp (e,k)=_G y e ×ˢ Finset.univ:=by ext ⟨e',k'⟩;simp [_q,a6]
   rw [oL,b5,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have bd:∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g*oL z e:=by
   intro e k
   have b5:_G Zp (e,k)=_G z e ×ˢ Finset.univ:=by ext ⟨e',k'⟩;simp [_q,a7]
   rw [oL,b5,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have ac:∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _=>p.1) ?_ ?_ ?_
   . intro ⟨e',k'⟩ h;rw [_q,a4] at h;exact _q.mpr h.2
   . intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 bp;rw [_q,a4] at h1 h2;exact Prod.ext bp (h1.1.trans h2.1.symm)
   . intro e' c9;exact ⟨(e',z0),_q.mpr ((a4 e e' z0).mpr ⟨rfl,_q.mp c9⟩),rfl⟩
 have ar:∀ (e:Fin d) (k:Fin g),k≠ z0-> oL Xp (e,k)=1:=fun e k hk =>
   (_S Xp (e,k)).mpr (aw e k hk)
 have ab:∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g*oL p e) ->
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p az
   classical
   ext m
   by_cases bh:m=0
   . subst bh
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h=>by
       rcases _f h with ⟨u,hu⟩;exact (_d0 _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h=>by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _f hq with ⟨u,hu⟩;have b6:0< q:=hu ▸ _d0 p u
       exact (Nat.mul_pos (by omega:0< g) b6).ne' h0)
     rw [h1,h2]
   have ad:0< m:=Nat.pos_of_ne_zero bh;apply Nat.eq_of_mul_eq_mul_left ad;rw [_a2]
   have a8:(Finset.univ.filter (fun u:Fin (d*g)=>oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     . intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=az (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← t,Equiv.apply_symm_apply];exact hu.2
     . intro u1 _ u2 _ h;exact φ.symm.injective h
     . intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [t,az];exact hv.2
   rw [a8]
   by_cases b8:g ∣ m
   . rcases b8 with ⟨q,rfl⟩
     have as:Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=g*q) =
         (Finset.univ.filter (fun e:Fin d=>oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠0)]
     rw [as,card_product,card_univ,Fintype.card_fin,← _a2]
     have bs:((fullCycleType p).map (g * ·)).count (g*q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a=>g*a) (fullCycleType p)
         (fun a b h=>Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [bs];ring
   . have bt:Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=m) = ∅ := by rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact b8 ⟨oL p e,h.symm⟩
     have be:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h=>by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact b8 ⟨q,hq.symm⟩)
     rw [bt,Finset.card_empty,be,mul_zero]
 have bu:fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d*g - (b.card+c.card - 1)) 1:=by
   classical
   have b7:fullCycleType X=fullCycleType x+Multiset.replicate (d*(g - 1)) 1:=by
     ext m
     by_cases bh:m=0
     . subst bh
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h=>by
         rcases _f h with ⟨u,hu⟩;exact (_d0 _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d*(g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h=>by
           rcases _f h with ⟨u,hu⟩;exact (_d0 _ u).ne' hu)
       rw [h1,h2]
     have ad:0< m:=Nat.pos_of_ne_zero bh;apply Nat.eq_of_mul_eq_mul_left ad;rw [_a2,count_add,mul_add,_a2]
     have a8:(Finset.univ.filter (fun u:Fin (d*g)=>oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       . intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← t];simpa using hu.2⟩
       . intro u1 _ u2 _ h;exact φ.symm.injective h
       . intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [t];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [a8]
     by_cases bw:m=1
     . subst bw
       have bf:Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d=>oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product, mem_singleton,Finset.mem_erase]
         by_cases hk:k=z0
         . subst hk;simp [ac]
         . simp [hk,ar e k hk]
       rw [bf,Finset.card_union_of_disjoint,card_product,card_product, Finset.card_singleton,mul_one,card_univ,Fintype.card_fin, Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin, Multiset.count_replicate_self,one_mul];rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     . have as:Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d=>oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,mem_singleton]
         by_cases hk:k=z0
         . subst hk;simp [ac]
         . simp [hk,ar e k hk,Ne.symm bw]
       rw [as,card_product,Finset.card_singleton,mul_one,count_replicate, if_neg (Ne.symm bw),mul_zero,add_zero]
   rw [b7,c4,cons_add,← replicate_add];congr 1
   have hkd:b.card+c.card - 1<= d:=by
     have h1:=congrArg Multiset.sum c4
     have bg:(fullCycleType x).sum=d:=by simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aV x;omega
     rw [bg] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d*(g - 1)=d*g - (b.card+c.card - 1):=by
     have hdg:d+d*(g - 1)=d*g:=by
       calc d+d*(g - 1)=d*1+d*(g - 1):=by ring
         _=d*(1+(g - 1)):=by rw [← Nat.mul_add]
         _=d*g:=by congr 1;omega
     omega
   rw [this]
 have a9:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),ay,br,?_,?_,?_,?_,?_,?_⟩
 . rw [a9,t,ac,bz]
 . rw [a9];exact bu
 . rw [← cb];exact ab Yp y bc
 . rw [← cc];exact ab Zp z bd
 . intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases cd e with ⟨w,c1,c2⟩;refine ⟨φ (w,f),(l Yp _ _).mpr ((a6 e w k f).mpr c1),?_⟩
   have bv:Y (φ (w,f)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply];congr 1;change (if h:f.val+1< g then (w,⟨f.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg o]
   rw [bv,l,a4];exact ⟨rfl,c2⟩
 . intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases ce e with ⟨w,c1,c2⟩;refine ⟨φ (w,f),(l Zp _ _).mpr ((a7 e w k f).mpr c1),?_⟩
   have bv:Y (φ (w,f)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply];congr 1;change (if h:f.val+1< g then (w,⟨f.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg o]
   rw [bv,l,a4];exact ⟨rfl,c2⟩
private lemma _b3 {d xb yc:ℕ} {b c:Multiset ℕ} (hb3:3<= b.card) (hc3:3<= c.card) (r:∀ x ∈ b,0< x) (q:∀ x ∈ c,0< x) (a5:b.sum=d) (a6:c.sum=d) (b4:(b+c).gcd=1) (b8:b.card+c.card - 1<= d) (s:xb ∈ b) (ag:∀ y ∈ b,xb<= y) (a7:∀ y ∈ c,xb<= y) (f:yc ∈ c) (a8:xb< yc):∃ y ∈ c,xb< y/\((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd*(b.card+c.card - 2)<= d - xb:=by
 set a:=b.erase xb
 have a1:a.sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase s);rw [a5,sum_cons] at this;dsimp only [a];omega
 have t:a.card=b.card - 1:=card_erase_of_mem s;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(a+c1).gcd
 by_cases h1:g1*(b.card+c.card - 2)<= d - xb
 . exact ⟨yc,f,a8,h1⟩
 . have ap:xb<= d+2 - (b.card+c.card) :=
     _aU (by omega) (by omega) a5 a6 b8 ag a7
   have aq:2<= g1:=by
     have ar:0< g1:=_aL (by simp [c1]) (fun z hz=>by
       rcases mem_add.mp hz with h|h
       . exact r z (mem_of_mem_erase h)
       . rcases mem_cons.mp h with rfl|h'
         . omega
         . exact q z (mem_of_mem_erase h'))
     by_contra hlt;have ah:g1=1:=by omega
     rw [ah,one_mul] at h1;omega
   have a9:c.erase yc≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem f] at this;simp at this;omega
   rcases exists_mem_of_ne_zero a9 with ⟨y2,k⟩;have u:y2 ∈ c:=mem_of_mem_erase k;have g:∀ z ∈ a,g1 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inl hz))
   have e:∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have j:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have n:¬ g1 ∣ xb:=by
     intro b3
     have as:g1 ∣ yc:=by
       have:yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add j b3
     have aa:∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h|h
       . by_cases an:z=xb;rwa [an];exact g z ((mem_erase_of_ne an).mpr h)
       . by_cases ao:z=yc;rwa [ao];exact e z ((mem_erase_of_ne ao).mpr h)
     have ae:g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr aa;rw [b4] at ae;have:=Nat.le_of_dvd (by decide) ae;omega
   have a2:xb< y2:=by have hle2:xb<= y2:=a7 y2 u;have hne2:y2≠ xb:=fun h=>n (h ▸ e y2 k);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(a+c2).gcd
   by_cases h2:g2*(b.card+c.card - 2)<= d - xb
   . exact ⟨y2,u,a2,h2⟩
   . exfalso
     have au:2<= g2:=by
       have av:0< g2:=_aL (by simp [c2]) (fun z hz=>by
         rcases mem_add.mp hz with h|h
         . exact r z (mem_of_mem_erase h)
         . rcases mem_cons.mp h with rfl|h'
           . omega
           . exact q z (mem_of_mem_erase h'))
       by_contra hlt;have ai:g2=1:=by omega
       rw [ai,one_mul] at h2;omega
     have o:∀ z ∈ a,g2 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inl hz))
     have m:∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have a3:Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have ay:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have b9:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have aj:p ∣ yc:=dvd_trans b9 (m yc (_cS f k))
       have b5:p ∣ xb:=by
         have az:p ∣ yc - xb:=dvd_trans ay j
         have:xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub aj az
       have aa:∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h|h
         . by_cases an:z=xb;rwa [an];exact dvd_trans ay (g z ((mem_erase_of_ne an).mpr h))
         . by_cases ao:z=yc;rwa [ao];exact dvd_trans ay (e z ((mem_erase_of_ne ao).mpr h))
       rw [← b4];exact Multiset.dvd_gcd.mpr aa
     have ab:a.card*(g1*g2)<= a.sum:=by apply _k;intro z hz;exact Nat.le_of_dvd (r z (mem_of_mem_erase hz)) (a3.mul_dvd_of_dvd_of_dvd (g z hz) (o z hz))
     set l:=(c.erase yc).erase y2
     have v:l.card=c.card - 2:=by dsimp only [l];rw [card_erase_of_mem k,card_erase_of_mem f];simp only [Nat.pred_eq_sub_one];omega
     have ac:l.card*(g1*g2)<= l.sum:=by
       apply _k;intro z hz;have b6:z ∈ c.erase yc:=mem_of_mem_erase hz;have ba:z ∈ c:=mem_of_mem_erase b6
       have bb:z ∈ c.erase y2:=by
         have ae:=cons_erase k;have b0:=cons_erase f
         have bc:c=y2::ₘyc::ₘl:=by rw [← b0,← ae,cons_swap]
         have bd:c.erase y2=yc::ₘl:=by rw [bc,Multiset.erase_cons_head]
         rw [bd];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (q z ba) (a3.mul_dvd_of_dvd_of_dvd (e z b6) (m z bb))
     have ad:l.sum+2<= d - xb:=by have ae:=congrArg Multiset.sum (cons_erase k);have b0:=congrArg Multiset.sum (cons_erase f);rw [a6,sum_cons] at b0;rw [sum_cons] at ae;have aw:=q yc f;dsimp only [l];omega
     have af:(b.card+c.card - 3)*(g1*g2)+2<=2*(d - xb):=by
       have hA:(b.card - 1)*(g1*g2)<= d - xb:=by rwa [t,a1] at ab
       have hB:(c.card - 2)*(g1*g2)+2<= d - xb:=by rw [v] at ac;omega
       have hC:(b.card+c.card - 3)*(g1*g2)=(b.card - 1)*(g1*g2)+(c.card - 2)*(g1*g2):=by rw [← Nat.add_mul];congr 1;omega
       omega
     have b7:g1≠ g2:=by
       intro be
       have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← be] at a3;rw [a3] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have ax:0< mn:=by omega
     have b1:3*mn<= g1*g2:=by
       by_cases a0:g1<= g2
       . have i:mn=g1:=min_eq_left a0
         have ak:3<= g2:=by omega
         rw [i,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 ak
       . have i:mn=g2:=min_eq_right (le_of_not_ge a0)
         have al:3<= g1:=by omega
         rw [i];exact Nat.mul_le_mul_right g2 al
     have b2:d - xb< mn*(b.card+c.card - 2):=by
       by_cases a0:g1<= g2
       . have i:mn=g1:=min_eq_left a0;rw [i];omega
       . have i:mn=g2:=min_eq_right (le_of_not_ge a0);rw [i];omega
     have a4:3*mn*(b.card+c.card - 3)< 2*mn*(b.card+c.card - 2):=by
       have hL:(b.card+c.card - 3)*(3*mn)<=(b.card+c.card - 3)*(g1*g2) :=
         Nat.mul_le_mul_left _ b1
       have hL':3*mn*(b.card+c.card - 3)=(b.card+c.card - 3)*(3*mn):=by ring
       have hR':2*mn*(b.card+c.card - 2)=2*(mn*(b.card+c.card - 2)):=by ring
       omega
     have w:mn*(3*(b.card+c.card - 3))< mn*(2*(b.card+c.card - 2)):=by
       calc mn*(3*(b.card+c.card - 3))=3*mn*(b.card+c.card - 3):=by ring
         _< 2*mn*(b.card+c.card - 2):=a4
         _=mn*(2*(b.card+c.card - 2)):=by ring
     have am:3*(b.card+c.card - 3)< 2*(b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left w
     omega
private lemma _au (n:ℕ):∀ {d:ℕ} {b c:Multiset ℕ}, b.card+c.card=n-> b≠0-> c≠0->(∀ x ∈ b,0< x)->(∀ x ∈ c,0< x)-> b.sum=d-> c.sum=d->(b+c).gcd*(b.card+c.card - 1)<= d-> _ae d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have c4:∀ {d:ℕ} {b c:Multiset ℕ},
       b.card+c.card=n ->
       b≠0-> c≠0 ->
       (∀ x ∈ b,0< x)->(∀ x ∈ c,0< x) ->
       b.sum=d-> c.sum=d ->
       (b+c).gcd=1-> b.card+c.card - 1<= d ->
       _ae d b c:=by
     intro d b c hn bx ci o a0 r t bz df;have cj:1<= b.card:=card_pos.mpr bx;have ck:1<= c.card:=card_pos.mpr ci
     by_cases e6:b.card=1
     . rcases card_eq_one.mp e6 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using r
       subst bv
       have dv:1+c.card=n:=by simpa using hn
       by_cases dc:c.card=1
       . rcases card_eq_one.mp dc with ⟨cv,rfl⟩
         have dw:cv=d:=by simpa using t
         subst cv
         have dx:d=1:=by
           have cl:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx=>by
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl|rfl <;> exact dvd_refl _)
           rw [bz] at cl;have b6:0< d:=o d (by simp)
           have:=Nat.le_of_dvd (by decide) cl
           omega
         subst dx;exact _cw
       . rcases exists_mem_of_ne_zero ci with ⟨c0,ai⟩;set f:=c.erase c0
         have b7:f≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem ai] at this;simp at this;omega
         have ab:∀ x ∈ f,0< x:=fun x hx=>a0 x (mem_of_mem_erase hx)
         have al:f.sum=d - c0:=by have:=congrArg Multiset.sum (cons_erase ai);rw [t,sum_cons] at this;dsimp only [f];omega
         have c5:c0< d:=by rcases exists_mem_of_ne_zero b7 with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=ab z hz;omega
         have b8:f.card=c.card - 1:=card_erase_of_mem ai
         have c6:({d - c0}+f).gcd*(({d - c0}:Multiset ℕ).card+f.card - 1)<= d - c0:=by
           have h1:f.card*({d - c0}+f).gcd<= f.sum :=
             _k (fun z hz=>Nat.le_of_dvd (ab z hz) (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [al] at h1
           have:1+f.card - 1=f.card:=by omega
           rw [this,mul_comm];exact h1
         have a7:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=f)
           (by simp [b8];omega) (by simp) b7 (by intro x hx;simp at hx;omega) ab
           (by simp) al c6
         have a2:=_aB a7
         have c7:f.card+(0:Multiset ℕ).card<= d - c0:=by have:=_k (m:=1) (s:=f) (fun z hz=>ab z hz);simp [al] at this ⊢;omega
         have a8:=_aa (d:=d - c0) (m:=c0) (y0:=d) (b:=f) (c:=0)
           (a0 c0 ai) c5 c7 a2
         have a1:=_aB (_ap (d':=d) (by omega) a8);rwa [cons_erase ai] at a1
     . by_cases dc:c.card=1
       . rcases card_eq_one.mp dc with ⟨cv,rfl⟩
         have dw:cv=d:=by simpa using t
         subst cv
         have dv:b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero bx with ⟨b0,aj⟩;set i:=b.erase b0
         have b9:i≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem aj] at this;simp at this;omega
         have ac:∀ x ∈ i,0< x:=fun x hx=>o x (mem_of_mem_erase hx)
         have am:i.sum=d - b0:=by have:=congrArg Multiset.sum (cons_erase aj);rw [r,sum_cons] at this;dsimp only [i];omega
         have c8:b0< d:=by rcases exists_mem_of_ne_zero b9 with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=ac z hz;omega
         have ba:i.card=b.card - 1:=card_erase_of_mem aj
         have c6:(i+{d - b0}).gcd*(i.card+({d - b0}:Multiset ℕ).card - 1)<= d - b0:=by
           have h1:i.card*(i+{d - b0}).gcd<= i.sum :=
             _k (fun z hz=>Nat.le_of_dvd (ac z hz) (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [am] at h1
           have:i.card+1 - 1=i.card:=by omega
           rw [this,mul_comm];exact h1
         have a7:=ih (n - 1) (by omega) (d:=d - b0) (b:=i) (c:={d - b0})
           (by simp [ba];omega) b9 (by simp) ac (by intro x hx;simp at hx;omega)
           am (by simp) c6
         have c9:i.card+(0:Multiset ℕ).card<= d - b0:=by have:=_k (m:=1) (s:=i) (fun z hz=>ac z hz);simp [am] at this ⊢;omega
         have a8:=_aa (d:=d - b0) (m:=b0) (y0:=d) (b:=i) (c:=0)
           (o b0 aj) c8 c9 a7
         have a1:=_ap (d':=d) (by omega) a8;rwa [cons_erase aj] at a1
       ·
         have d2:2<= b.card:=by omega
         have d3:2<= c.card:=by omega
         have aa:∀ {b' c':Multiset ℕ},
             b'.card=2->2<= c'.card-> b'.card+c'.card=n ->
             (∀ x ∈ b',0< x)->(∀ x ∈ c',0< x) ->
             b'.sum=d-> c'.sum=d->(b'+c').gcd=1-> b'.card+c'.card - 1<= d ->
             _ae d b' c':=by
           intro b' c' dg dh dt hb'pos hc'pos hb'sum hc'sum bm hle';rcases Multiset.card_eq_two.mp dg with ⟨u1,u2,rfl⟩
           have d4:∃ b1 b2:ℕ,({u1,u2}:Multiset ℕ)={b1,b2}/\b1<= b2:=by
             by_cases e7:u1<= u2
             . exact ⟨u1,u2,rfl,e7⟩
             . exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases d4 with ⟨b1,b2,cy,hb12⟩;rw [cy] at hb'pos hb'sum bm hle' dt ⊢
           have hn'':2+c'.card=n:=by simpa using dt
           have di:2+c'.card - 1<= d:=by simpa using hle'
           have bb:c'≠0:=card_pos.mp (by omega)
           rcases _ad bb with ⟨ay,v,av⟩
           have bn:0< b1:=hb'pos b1 (by simp);have cz:0< b2:=hb'pos b2 (by simp)
           have ap:b1+b2=d:=by simpa using hb'sum
           by_cases b5:b1< ay
           . set a:=c'.erase ay;set c2:=(ay - b1)::ₘa
             have an:c2.sum=d - b1:=by have:=congrArg Multiset.sum (cons_erase v);rw [hc'sum,sum_cons] at this;simp only [c2,a,sum_cons];omega
             have ao:∀ z ∈ c2,0< z:=fun z hz=>by
               rcases mem_cons.mp hz with rfl|h'
               . omega
               . exact hc'pos z (mem_of_mem_erase h')
             have bc:c2.card=c'.card:=by simp only [c2,card_cons,a,card_erase_of_mem v,Nat.pred_eq_sub_one];omega
             have ca:({b2}+c2).gcd*(({b2}:Multiset ℕ).card+c2.card - 1)<= d - b1:=by
               have h1:c2.card*({b2}+c2).gcd<= c2.sum :=
                 _k (fun z hz=>Nat.le_of_dvd (ao z hz) (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [an] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have a7:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [bc];omega) (by simp) (by simp [c2])
               (fun z hz=>by simp at hz;omega) ao (by simp;omega) an ca
             have bo:({b2}:Multiset ℕ).card+a.card<= d - b1:=by have h1:=_k (m:=1) (s:=c2) (fun z hz=>ao z hz);simp only [mul_one,an,c2,card_cons] at h1;simp only [card_singleton];omega
             have a8:=_aa (d:=d - b1) (m:=b1) (y0:=ay) (b:={b2}) (c:=a)
               bn b5 bo a7
             have a1:=_ap (d':=d) (by omega) a8;have cm:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [cm,cons_erase v] at a1;exact a1
           ·
             rcases _ar bb with ⟨x,hx_in,ak⟩;set a:=c'.erase x
             have a6:a≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
             have k:∀ z ∈ a,0< z:=fun z hz=>hc'pos z (mem_of_mem_erase hz)
             have j:a.sum=d - x:=by have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [a];omega
             have e:a.card=c'.card - 1:=card_erase_of_mem hx_in
             have bd:x< b2:=by
               by_contra hge
               have hxe:x=b2:=by have:=ak ay v;omega
               have cn:b1=b2:=by have:=ak ay v;omega
               have c1:∀ z ∈ c',z=b2:=fun z hz=>by
                 have:=ak z hz;have:=av z hz;omega
               have d5:c'.sum=c'.card*b2:=by
                 have h1:c'=Multiset.replicate c'.card b2:=Multiset.eq_replicate.mpr ⟨rfl,c1⟩
                 conv_lhs=>rw [h1];simp [smul_eq_mul]
               have aq:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz=>by
                 rcases mem_add.mp hz with h|h
                 . simp at h;rcases h with rfl|rfl
                   . rw [cn]
                   . exact dvd_refl _
                 . rw [c1 z h])
               rw [bm] at aq
               have co:b2=1:=by have:=Nat.le_of_dvd (by decide) aq;omega
               rw [co] at cn d5 ap hle';simp at hle' d5 ap;omega
             have ch:x<= d+2 - (2+c'.card) :=
               _aU (b:={b1,b2}) (c:=c') (by simp) dh (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> have:=ak ay v <;> omega) ak
             have bp:(({b1,b2 - x}:Multiset ℕ)+a).gcd*(2+a.card - 1)<= d - x-> _ae d {b1,b2} c':=by
               intro hgd1
               have a7:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=a)
                 (by simp [e];omega) (by simp) a6
                 (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> omega) k
                 (by simp;omega) j (by simpa using hgd1)
               have a2:=_aB a7;have ad:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [ad] at a2
               have a8:=_aa (d:=d - x) (m:=x) (y0:=b2) (b:=a) (c:={b1})
                 (hc'pos x hx_in) bd (by simp [e];omega) a2
               have a1:=_aB (_ap (d':=d) (by omega) a8);have cm:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [cm,cons_erase hx_in] at a1;exact a1
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+a).gcd*(2+a.card - 1)<= d - x
             . exact bp hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+a).gcd;have b4:d - x< g1*(2+a.card - 1):=Nat.lt_of_not_le hgd1
               have bq:0< g1:=_aL (by simp) (fun z hz=>by
                 rcases mem_add.mp hz with h|h
                 . simp at h;rcases h with rfl|rfl <;> omega
                 . exact k z h)
               have p:∀ z ∈ a,g1 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inr hz))
               have cb:a.card*g1<= d - x:=by rw [← j];exact _k (fun z hz=>Nat.le_of_dvd (k z hz) (p z hz))
               have ar:g1 ∣ d - x:=by
                 have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)));have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have ae:d - x=a.card*g1:=by
                 rcases ar with ⟨q,hq⟩
                 have dy:a.card<= q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact cb) bq
                 have dz:q< a.card+1:=by
                   have:g1*q< g1*(2+a.card - 1):=by rw [← hq];exact b4
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have e0:q=a.card:=by omega
                 rw [hq,e0,mul_comm]
               have br:∀ z ∈ a,z=g1:=by
                 intro z hz;have dj:g1<= z:=Nat.le_of_dvd (k z hz) (p z hz)
                 by_contra hne
                 have dk:g1+1<= z:=by omega
                 have cp:=_k (s:=a.erase z) (m:=g1)
                   (fun w hw=>Nat.le_of_dvd (k w (mem_of_mem_erase hw)) (p w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have e1:=card_erase_of_mem hz;rw [e1,Nat.pred_eq_sub_one] at cp;rw [j,ae,sum_cons] at hs
                 have:a.card*g1=(a.card - 1)*g1+g1:=by
                   have h1:1<= a.card:=card_pos.mpr a6
                   conv_lhs=>rw [(by omega:a.card=(a.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have af:¬ g1 ∣ x:=by
                 intro e8;have d6:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)));have be:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have cc:g1 ∣ b2:=by
                   have:b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add be e8
                 have bf:∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h|h
                   . simp at h;rcases h with rfl|rfl
                     . exact d6
                     . exact cc
                   . by_cases ds:z=x
                     . rwa [ds]
                     . exact p z ((mem_erase_of_ne ds).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr bf;rw [bm] at h1
                 have cq:g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [cq,one_mul] at b4;omega
               have bg:x< b1:=by rcases exists_mem_of_ne_zero a6 with ⟨z0,du⟩;have bh:z0=g1:=br z0 du;have bi:z0 ∈ c':=mem_of_mem_erase du;have d7:x<= g1:=bh ▸ ak z0 bi;have hne1:x≠ g1:=fun h=>af (h ▸ dvd_refl g1);have hle2:g1<= b1:=le_trans (bh ▸ av z0 bi) (le_of_not_gt b5);omega
               set g2:=(({b2,b1 - x}:Multiset ℕ)+a).gcd
               have ca:g2*(2+a.card - 1)<= d - x:=by
                 by_contra h2
                 have cr:d - x< g2*(2+a.card - 1):=Nat.lt_of_not_le h2;have as:∀ z ∈ a,g2 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inr hz))
                 have cd:a.card*g2<= d - x:=by rw [← j];exact _k (fun z hz=>Nat.le_of_dvd (k z hz) (as z hz))
                 have au:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)));have e3:g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 e3
                 rcases au with ⟨q,hq⟩
                 have bs:0< g2:=_aL (by simp) (fun z hz=>by
                   rcases mem_add.mp hz with h|h
                   . simp at h;rcases h with rfl|rfl <;> omega
                   . exact k z h)
                 have dy:a.card<= q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact cd) bs
                 have dz:q< a.card+1:=by
                   have:g2*q< g2*(2+a.card - 1):=by rw [← hq];exact cr
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have aw:d - x=a.card*g2:=by rw [hq,(by omega:q=a.card),mul_comm]
                 have d8:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr a6) (ae.symm.trans aw);have cc:g1 ∣ b2:=d8 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)));have be:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:x=b2 - (b2 - x):=by omega
                 exact af (this ▸ Nat.dvd_sub cc be)
               have a7:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=a)
                 (by simp [e];omega) (by simp) a6
                 (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> omega) k
                 (by simp;omega) j
                 (by change g2*(({b2,b1 - x}:Multiset ℕ).card+a.card - 1)<= d - x;simpa using ca)
               have a2:=_aB a7;have ad:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [ad] at a2
               have a8:=_aa (d:=d - x) (m:=x) (y0:=b1) (b:=a) (c:={b2})
                 (hc'pos x hx_in) bg (by simp [e];omega) a2
               have a1:=_aB (_ap (d':=d) (by omega) a8);have cm:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [cm,cons_erase hx_in] at a1;exact a1
         by_cases dd:b.card=2
         . exact aa dd d3 hn o a0 r t bz df
         . by_cases de:c.card=2
           . exact _aB (aa de d2 (by omega) a0 o t r
               (by rwa [add_comm]) (by omega))
           . have dl:3<= b.card:=by omega
             have dm:3<= c.card:=by omega
             rcases _ar bx with ⟨xb,a3,a4⟩;rcases _ar ci with ⟨xc,a9,a5⟩;rcases _ad ci with ⟨yc,az,cf⟩;rcases _ad bx with ⟨yb,b3,cg⟩
             have c3:¬ (yc<= xb/\yb<= xc):=by
               rintro ⟨h1,h2⟩
               have bf:∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h|h
                 . have:=a4 z h;have:=cg z h;have:=a5 yc az;omega
                 . have:=a5 z h;have:=cf z h;have:=a4 yb b3;omega
               have bj:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz=>by rw [bf z hz])
               rw [bz] at bj
               have cs:xb=1:=by have:=o xb a3;have:=Nat.le_of_dvd (by decide) bj;omega
               have hbs:b.sum=b.card:=by
                 have d9:b=Multiset.replicate b.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz=>cs ▸ bf z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs=>rw [d9];simp
               have d5:c.sum=c.card:=by
                 have d9:c=Multiset.replicate c.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz=>cs ▸ bf z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs=>rw [d9];simp
               omega
             by_cases bl:xb<= xc/\xb< yc
             . rcases _b3 dl dm o a0 r t bz df
                   a3 a4 (fun z hz=>le_trans bl.1 (a5 z hz)) az bl.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set ag:=b.erase xb;set a:=c.erase y
               have ah:ag.sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase a3);rw [r,sum_cons] at this;dsimp only [ag];omega
               have j:((y - xb)::ₘa).sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase hy_in);rw [t,sum_cons] at this;simp only [sum_cons,a];omega
               have u:ag.card=b.card - 1:=card_erase_of_mem a3;have e:a.card=c.card - 1:=card_erase_of_mem hy_in
               have d0:xb<= d+2 - (b.card+c.card) :=
                 _aU d2 d3 r t df a4 (fun z hz=>le_trans bl.1 (a5 z hz))
               have a7:=ih (n - 1) (by omega) (d:=d - xb) (b:=ag) (c:=(y - xb)::ₘa)
                 (by simp [u,e];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz=>o z (mem_of_mem_erase hz))
                 (fun z hz=>by rcases mem_cons.mp hz with rfl|h';omega;exact a0 z (mem_of_mem_erase h'))
                 ah j (by simpa [u,e,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have a8:=_aa (d:=d - xb) (m:=xb) (y0:=y) (b:=ag) (c:=a)
                 (o xb a3) hxb_lty (by omega) a7
               have ct:xb<= d:=r ▸ le_sum_of_mem a3;have a1:=_ap (d':=d) (by omega) a8;rw [cons_erase a3,cons_erase hy_in] at a1;exact a1
             . have ax:xc<= xb/\xc< yb:=by
                 have h1:xb<= yb:=a4 yb b3;have h2:xc<= yc:=a5 yc az
                 by_cases hle':xb<= xc
                 . have:yc<= xb:=by omega
                   omega
                 . omega
               rcases _b3 dm dl a0 o t r (by rwa [add_comm]) (by omega)
                   a9 a5 (fun z hz=>le_trans ax.1 (a4 z hz)) b3 ax.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set a:=c.erase xc;set ag:=b.erase y
               have j:a.sum=d - xc:=by have:=congrArg Multiset.sum (cons_erase a9);rw [t,sum_cons] at this;dsimp only [a];omega
               have ah:((y - xc)::ₘag).sum=d - xc:=by have:=congrArg Multiset.sum (cons_erase hy_in);rw [r,sum_cons] at this;simp only [sum_cons,ag];omega
               have e:a.card=c.card - 1:=card_erase_of_mem a9;have u:ag.card=b.card - 1:=card_erase_of_mem hy_in
               have d1:xc<= d+2 - (c.card+b.card) :=
                 _aU d3 d2 t r (by omega) a5 (fun z hz=>le_trans ax.1 (a4 z hz))
               have a7:=ih (n - 1) (by omega) (d:=d - xc) (b:=a) (c:=(y - xc)::ₘag)
                 (by simp [e,u];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz=>a0 z (mem_of_mem_erase hz))
                 (fun z hz=>by rcases mem_cons.mp hz with rfl|h';omega;exact o z (mem_of_mem_erase h'))
                 j ah (by simpa [e,u,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have a8:=_aa (d:=d - xc) (m:=xc) (y0:=y) (b:=a) (c:=ag)
                 (a0 xc a9) hxc_lty (by omega) a7
               have cu:xc<= d:=t ▸ le_sum_of_mem a9;have a1:=_aB (_ap (d':=d) (by omega) a8);rw [cons_erase a9,cons_erase hy_in] at a1;exact a1
   intro d b c hn bx ci o a0 r t hgd
   have ce:b+c≠0:=by intro h;have:=congrArg Multiset.card h;simp at this;exact bx this.1
   have bt:∀ x ∈ b+c,0< x:=fun x hx=>by
     rcases mem_add.mp hx with h|h;exact o x h;exact a0 x h
   have l:0< (b+c).gcd:=_aL ce bt
   have b6:1<= d:=by rcases exists_mem_of_ne_zero bx with ⟨x,hx⟩;have h1:x<= b.sum:=le_sum_of_mem hx;have:=o x hx;omega
   set g:=(b+c).gcd;have dn:∀ x ∈ b,g ∣ x:=fun x hx=>gcd_dvd (mem_add.mpr (Or.inl hx));have dp:∀ x ∈ c,g ∣ x:=fun x hx=>gcd_dvd (mem_add.mpr (Or.inr hx));have da:=_bY l dn;have dq:=_bY l dp
   have cw:g ∣ d:=by rw [← r];exact ⟨(b.map (· / g)).sum,by rw [← da.2,mul_comm]⟩
   set b':=b.map (· / g);set c':=c.map (· / g);set d':=d / g
   have hb'sum:b'.sum=d':=by apply Nat.eq_of_mul_eq_mul_right l;rw [da.2,r,Nat.div_mul_cancel cw]
   have hc'sum:c'.sum=d':=by apply Nat.eq_of_mul_eq_mul_right l;rw [dq.2,t,Nat.div_mul_cancel cw]
   have hb'pos:∀ y ∈ b',0< y:=fun y hy=>by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (o x hx) (dn x hx)) l
   have hc'pos:∀ y ∈ c',0< y:=fun y hy=>by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (a0 x hx) (dp x hx)) l
   have bu:(b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have bk:∀ x ∈ b+c,g*(b'+c').gcd ∣ x:=by
       intro x hx;have e4:g ∣ x:=gcd_dvd hx
       have hx_in:x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h|h
         . exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         . exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in);rwa [Nat.mul_div_cancel' e4] at h3
     have h5:g*(b'+c').gcd<= g:=Nat.le_of_dvd l (Multiset.dvd_gcd.mpr bk)
     have dr:0< (b'+c').gcd:=_aL (by simp [b',c',bx]) (fun y hy=>by
       rcases mem_add.mp hy with h|h;exact hb'pos y h;exact hc'pos y h)
     have d7:(b'+c').gcd<=1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g*(b'+c').gcd<= g*1) l
     have db:(b'+c').gcd=1:=by omega
     rw [db]
   have bw:1<= d':=Nat.div_pos (Nat.le_of_dvd b6 cw) l
   have hle':b'.card+c'.card - 1<= d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have:g*(b.card+c.card - 1)<= g*d':=by rwa [Nat.mul_div_cancel' cw]
     exact Nat.le_of_mul_le_mul_left this l
   have e5:=c4 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',bx]) (by simp [c',ci])
     hb'pos hc'pos hb'sum hc'sum bu hle'
   have cx:=_cD bw l e5;rw [da.1,dq.1] at cx;exact _ap (Nat.div_mul_cancel cw) cx
private def _u {d:ℕ}:List (List (Fin d))-> Perm (Fin d)
 | []=>1
 | l :: ls=>l.formPerm*_u ls
private lemma _c8 {d:ℕ} (L:List (List (Fin d))) (x:Fin d) (a:_u L x≠ x):∃ l ∈ L,x ∈ l:=by
 induction L with
 | nil=>simp [_u] at a
 | cons l ls ih =>
   by_cases b:_u ls x=x
   . refine ⟨l,by simp,?_⟩
     by_contra hnot
     have hl:l.formPerm x≠ x:=by simpa [_u,mul_apply,b] using a
     exact hl (List.formPerm_apply_of_notMem hnot)
   . rcases ih b with ⟨l',hl',hxl'⟩;exact ⟨l',List.mem_cons_of_mem _ hl',hxl'⟩
private lemma _U {d:ℕ} (L:List (List (Fin d))) (b:∀ l ∈ L,l.Nodup) (g:∀ l ∈ L,2<= l.length) (c:L.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2)):(_u L).cycleType=(L.map List.length:Multiset ℕ):=by
 induction L with
 | nil=>simp [_u]
 | cons l ls ih =>
   rw [List.pairwise_cons] at c;have e:l.Nodup:=b l (by simp);have f:2<= l.length:=g l (by simp)
   have a:Equiv.Perm.Disjoint l.formPerm (_u ls):=by
     intro x
     by_cases hx:x ∈ l
     . right;by_contra hne;rcases _c8 ls x hne with ⟨l',hl',hxl'⟩;exact c.1 l' hl' x hx hxl'
     . left;exact List.formPerm_apply_of_notMem hx
   have i:l.formPerm.cycleType={l.length}:=by
     have hc:=(List.isCycle_formPerm e f).cycleType
     have h:l.formPerm.support.card=l.length:=by
       rw [List.support_formPerm_of_nodup l e
         (by intro x hx;have:=congrArg List.length hx;simp at this;omega)]
       exact List.toFinset_card_of_nodup e
     rw [hc,h]
   have j:=ih (fun l' hl'=>b l' (List.mem_cons_of_mem _ hl'))
     (fun l' hl'=>g l' (List.mem_cons_of_mem _ hl')) c.2
   simp only [_u,a.cycleType_mul,i,j,List.map_cons, singleton_add];rfl
private def _aK {d:ℕ} (y z:Perm (Fin d)):List Bool-> Perm (Fin d)
 | []=>1
 | false :: ps=>y*_aK y z ps
 | true :: ps=>z*_aK y z ps
private def _bT {d:ℕ} (y z:Perm (Fin d)):List Bool-> Fin d-> Fin d
 | [],v=>v
 | false :: ps,v=>y (_bT y z ps v)
 | true :: ps,v=>z (_bT y z ps v)
private lemma _bt {d:ℕ} (y z:Perm (Fin d)) (ps:List Bool) (v:Fin d):_aK y z ps v=_bT y z ps v:=by
 induction ps with
 | nil=>rfl
 | cons b ps ih=>cases b <;> simp [_aK,_bT,ih]
private lemma _cn {d:ℕ} (y z:Perm (Fin d)) (ps:List Bool):_aK y z ps ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
 induction ps with
 | nil=>exact Subgroup.one_mem _
 | cons b ps ih =>
   cases b
   . exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
   . exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
private def _aO {d:ℕ} (fy fz:Fin d-> Fin d):List Bool-> Fin d-> Fin d
 | [],v=>v
 | false :: ps,v=>fy (_aO fy fz ps v)
 | true :: ps,v=>fz (_aO fy fz ps v)
private lemma _bi {d:ℕ} (y z:Perm (Fin d)) (fy fz:Fin d-> Fin d) (hy:∀ v,y v=fy v) (hz:∀ v,z v=fz v) (ps:List Bool) (v:Fin d):_bT y z ps v=_aO fy fz ps v:=by
 induction ps with
 | nil=>rfl
 | cons b ps ih=>cases b <;> simp [_bT,_aO,hy,hz,ih]
private lemma _bD {d:ℕ} {x y z:Perm (Fin d)}
   (p:x*y*z=1) (a6:Transitive x y z)
   {u v:Fin d} (q:¬ y.SameCycle u v) (r:¬ z.SameCycle u v) :
   let t:=swap u v;let y':=y*t;let z':=t*z
   x*y'*z'=1/\Transitive x y' z' /\
   fullCycleType y'+{oL y u,oL y v}=fullCycleType y+{oL y u+oL y v} /\
   fullCycleType z'+{oL z u,oL z v}=fullCycleType z+{oL z u+oL z v}:=by
 intro t y' z'
 have h:x*y'*z'=1:=by
   calc x*(y*t)*(t*z)=x*y*(t*t)*z:=by group
     _=x*y*z:=by simp [t]
     _=1:=p
 have w:Transitive x y' z':=by
   rw [_F h];have l:=(_F p).mp a6;let G':=Subgroup.closure ({y',z'}:Set (Perm (Fin d)));have a7:y' ∈ G':=subset_closure (by simp);have a8:z' ∈ G':=subset_closure (by simp)
   have c:∀ a b:Fin d,y.SameCycle a b->∃ g ∈ G',g a=b:=by
     intro a b o
     have a0:y'.SameCycle a b:=by
       by_cases m:y.SameCycle u a
       . have a1:y.SameCycle u b:=m.trans o;have h1:=(_i y q a).mpr (Or.inl m);have h2:=(_i y q b).mpr (Or.inl a1);exact h1.symm.trans h2
       . by_cases n:y.SameCycle v a
         . have a2:y.SameCycle v b:=n.trans o;have h1:=(_i y q a).mpr (Or.inr n);have h2:=(_i y q b).mpr (Or.inr a2);exact h1.symm.trans h2
         . exact (_M y m n).mpr o
     rcases a0 with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G' a7 k,hk⟩
   have e:∀ a b:Fin d,z.SameCycle a b->∃ g ∈ G',g a=b:=by
     intro a b o
     have a0:z'.SameCycle a b:=by
       by_cases m:z.SameCycle u a
       . have a1:z.SameCycle u b:=m.trans o;have h1:=(_w z r a).mpr (Or.inl m);have h2:=(_w z r b).mpr (Or.inl a1);exact h1.symm.trans h2
       . by_cases n:z.SameCycle v a
         . have a2:z.SameCycle v b:=n.trans o;have h1:=(_w z r a).mpr (Or.inr n);have h2:=(_w z r b).mpr (Or.inr a2);exact h1.symm.trans h2
         . exact (_ai z m n).mpr o
     rcases a0 with ⟨k,hk⟩;exact ⟨z' ^ k,zpow_mem G' a8 k,hk⟩
   intro i j;rcases l i j with ⟨g0,a9,rfl⟩
   induction a9 using closure_induction generalizing i with
   | mem s hs =>
     simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
     . exact c i (s i) ⟨1,by simp⟩
     . exact e i (s i) ⟨1,by simp⟩
   | one=>exact ⟨1,G'.one_mem,rfl⟩
   | mul f1 f2 _ _ ih1 ih2 =>
     rcases ih2 i with ⟨g2,aa,a3⟩;rcases ih1 (f2 i) with ⟨g1,ab,a4⟩
     exact ⟨g1*g2,G'.mul_mem ab aa,by rw [mul_apply,a3,a4];rfl⟩
   | inv f _ ih =>
     rcases ih (f⁻¹ i) with ⟨g,hg,a5⟩;rw [_p] at a5;exact ⟨g⁻¹,G'.inv_mem hg,(Perm.inv_eq_iff_eq).mpr a5.symm⟩
 exact ⟨h,w,_E y q,_a7 z r⟩
private def _aT (d f:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
   x*y*z=1/\Transitive x y z /\
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 /\
   fullCycleType y=b/\fullCycleType z=c
private lemma _a5 {d d' f f':ℕ} {b c:Multiset ℕ} (hd:d=d') (hf:f=f') (hr:_aT d f b c):_aT d' f' b c:=by subst hd;subst hf;exact hr
private lemma _bf {d f:ℕ} {b c:Multiset ℕ} (hr:_aT d f b c):_aT d f c b:=by
 rcases hr with ⟨x,y,z,a,e,g,h,i⟩
 rcases _cy ⟨x,y,z,g,h,i,a,e⟩ with
   ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩
 exact ⟨x',y',z',hxyz',htr',hfx',hfy',hfz'⟩
private lemma _ax {d:ℕ} {b c:Multiset ℕ} (ht:_ae d b c):_aT d (b.card+c.card - 1) b c:=by rcases ht with ⟨x,y,z,_,a,e,_,f,g,h,_,_⟩;exact ⟨x,y,z,a,e,f,g,h⟩
private lemma _bO {d f:ℕ} {x:Perm (Fin d)} {g:Fin d} (n:2<= f) (o:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (w:Fin d) (hn:¬ x.SameCycle g w):x w=w:=by
 have e:x.cycleType={f}:=by
   have h1:=congrArg (Multiset.filter (2<= ·)) o
   have j:(fullCycleType x).filter (2<= ·)=x.cycleType:=by
     simp only [fullCycleType,Multiset.filter_add]
     have p:x.cycleType.filter (2<= ·)=x.cycleType :=
       Multiset.filter_eq_self.mpr (fun m hm=>two_le_of_mem_cycleType hm)
     have h:(Multiset.replicate (d - x.cycleType.sum) 1).filter (2<= ·)=0:=by
       ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
       split_ifs <;> omega
     rw [p,h,add_zero]
   have k:(f::ₘMultiset.replicate (d - f) 1).filter (2<= ·)={f}:=by
     rw [filter_cons_of_pos _ n]
     have h:(Multiset.replicate (d - f) 1).filter (2<= ·)=0:=by
       ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
       split_ifs <;> omega
     rw [h];rfl
   rw [j,k] at h1;exact h1
 have a:x.support.card=f:=by rw [← Perm.sum_cycleType,e];simp
 have l:_G x g ⊆ x.support:=by intro v hv;rw [Perm.mem_support];intro i;have q:x.SameCycle g v:=_q.mp hv;have hov:oL x v=1:=(_S x v).mpr i;have:=_h q;omega
 have c:_G x g=x.support :=
   Finset.eq_of_subset_of_card_le l (by rw [a];exact le_of_eq hg.symm)
 by_contra hne
 have b:w ∈ x.support:=Perm.mem_support.mpr hne;rw [← c,_q] at b;exact hn b
private lemma _b9 {d:ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by have hle:=_aV p;simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];omega
private lemma _bP {d:ℕ} (p:Perm (Fin d)):∀ m ∈ fullCycleType p,0< m:=by
 intro m hm;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h|⟨_,rfl⟩
 . have:=two_le_of_mem_cycleType h;omega
 . omega
private lemma _cq {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (q:x*y*z=1) (aa:Transitive x y z) (ab:2<= f) (ac:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (hy2:2<=(fullCycleType y).card) (u:Fin d):∃ e:Fin d,y.SameCycle u e/\x.SameCycle g (y e):=by
 by_contra hnone
 push Not at hnone
 have r:z⁻¹ = x*y:=by
   calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [q,one_mul]
     _=x*y:=by group
 have ad:∀ e:Fin d,y.SameCycle u e-> z⁻¹ e=y e:=by intro e he;have a2:x (y e)=y e:=_bO ab ac hg (y e) (hnone e he);rw [r,mul_apply,a2]
 have j:∀ a:Fin d,a ∈ _G y u↔y a ∈ _G y u:=by
   intro a;simp only [_q]
   exact ⟨fun h=>h.trans ⟨1,rfl⟩,fun h=>h.trans ⟨-1,by simp⟩⟩
 have k:(_G y u).image (⇑z⁻¹) ⊆ _G y u:=by intro b hb;rcases mem_image.mp hb with ⟨a,ha,rfl⟩;rw [ad a (_q.mp ha)];exact (j a).mp ha
 have i:(_G y u).image (⇑z⁻¹)=_G y u :=
   Finset.eq_of_subset_of_card_le k (by rw [card_image_of_injective _ z⁻¹.injective])
 have l:∀ a:Fin d,a ∈ _G y u↔z a ∈ _G y u:=by
   intro a;constructor
   . intro ha;have a3:a ∈ (_G y u).image (⇑z⁻¹):=i.symm ▸ ha;rcases mem_image.mp a3 with ⟨b,hb,ah⟩
     have ae:z a=b:=by rw [← ah,_p z]
     rw [ae];exact hb
   . intro ag;have h1:z⁻¹ (z a) ∈ (_G y u).image (⇑z⁻¹):=Finset.mem_image_of_mem (⇑z⁻¹) ag;rw [_X z,i] at h1;exact h1
 have a4:∀ v:Fin d,v ∈ _G y u:=by
   intro v;rcases (_F q).mp aa u v with ⟨p,hp,rfl⟩
   have t:∀ a:Fin d,a ∈ _G y u-> p a ∈ _G y u:=by
     induction hp using closure_induction with
     | mem s hs =>
       intro a ha;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
       . exact (j a).mp ha
       . exact (l a).mp ha
     | one=>intro a ha;exact ha
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a ha;rw [mul_apply];exact ih1 (f2 a) (ih2 a ha)
     | inv f _ ih =>
       intro a ha
       have a5:(_G y u).image (⇑f)=_G y u :=
         Finset.eq_of_subset_of_card_le
           (fun b hb=>by rcases mem_image.mp hb with ⟨c,hc,rfl⟩;exact ih c hc)
           (by rw [card_image_of_injective _ f.injective])
       have a3:a ∈ (_G y u).image (⇑f):=a5.symm ▸ ha;rcases mem_image.mp a3 with ⟨c,hc,ai⟩
       have af:f⁻¹ a=c:=by rw [← ai,_X f]
       rw [af];exact hc
   exact t u (_bH y u)
 have w:oL y u=d:=by have a0:_G y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr a4;simp [oL,a0]
 have n:d ∈ fullCycleType y:=by have a1:=_ao y u;rw [w] at a1;exact a1
 obtain ⟨rest,hrest⟩:=exists_cons_of_mem n;have a6:(d::ₘrest).sum=d:=hrest ▸ _b9 y;rw [sum_cons] at a6
 have o:rest=0:=by
   by_contra hne
   rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩
   have a7:0< m:=_bP y m (by rw [hrest];exact mem_cons_of_mem hm);have a9:m<= rest.sum:=le_sum_of_mem hm;omega
 have a8:(fullCycleType y).card=1:=by rw [hrest,o];simp
 omega
private lemma _ah {d:ℕ} [NeZero d] {x y z:Perm (Fin d)} (a:∀ k:Fin d,(x ^ k.val) 0=k):Transitive x y z:=by
 let G:=Subgroup.closure ({x,y,z}:Set (Perm (Fin d)));have hx:x ∈ G:=subset_closure (by simp);intro i j;refine ⟨x ^ j.val*(x ^ i.val)⁻¹,G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)),?_⟩;rw [mul_apply]
 have b:(x ^ i.val)⁻¹ i=0:=by
   calc (x ^ i.val)⁻¹ i=(x ^ i.val)⁻¹ ((x ^ i.val) 0):=by rw [a i]
     _=0:=_X (x ^ i.val) 0
 rw [b,a j]
private lemma _aF {d:ℕ} {p:Perm (Fin d)} {u:Fin d} (c:p u≠ u) (h2:p (p u)=u):oL p u=2:=by
 have a:_G p u={u,p u}:=by
   ext v
   simp only [_q,Finset.mem_insert,mem_singleton];constructor
   . rintro ⟨k,rfl⟩
     have b:∀ m : ℤ,(p ^ m) u=u\/(p ^ m) u=p u:=by
       intro m;have e:p⁻¹ u=p u:=(Perm.inv_eq_iff_eq).mpr h2.symm
       induction m using Int.induction_on with
       | zero=>exact Or.inl rfl
       | succ n ih =>
         rw [add_comm,zpow_add,zpow_one,mul_apply]
         rcases ih with h|h <;> rw [h]
         . exact Or.inr rfl
         . exact Or.inl h2
       | pred n ih =>
         rw [sub_eq_neg_add,zpow_add,zpow_neg_one,mul_apply]
         rcases ih with h|h <;> rw [h]
         . exact Or.inr e
         . exact Or.inl (_X p u)
     exact b k
   . rintro (hv|hv)
     . rw [hv]
     . rw [hv];exact ⟨1,by simp⟩
 simp only [oL,a,Finset.card_pair c.symm]
private def _b4 (d f:ℕ) (b c:Multiset ℕ) (w v:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x*y*z=1/\Transitive x y z /\
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 /\
   fullCycleType y=b/\fullCycleType z=c /\
   oL y u=w/\oL z u=v
private lemma _cU {d d' f f':ℕ} {b c:Multiset ℕ} {w v:ℕ} (hd:d=d') (hf:f=f') (hr:_b4 d f b c w v):_b4 d' f' b c w v:=by subst hd;subst hf;exact hr
private lemma _bJ {d f:ℕ} {b c:Multiset ℕ} {w v:ℕ} (hr:_b4 d f b c w v):_b4 d f c b v w:=by
 rcases hr with ⟨x,y,z,u,h,k,l,m,n,o,q⟩
 have a:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
     _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
     _=1:=by rw [h];group
 have e:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have g:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl|rfl
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases k i j with ⟨p,hp,r⟩;exact ⟨p,g hp,r⟩
 exact ⟨x⁻¹,z⁻¹,y⁻¹,u,a,e,by rw [_R,l],
   by rw [_R,n],by rw [_R,m],
   by rw [_cL,q],by rw [_cL,o]⟩
private lemma _aH {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (j:x*y*z=1) (a1:Transitive x y z) (hf1:1<= f) (a2:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (u:Fin d):∃ e:Fin d,y.SameCycle u e/\x.SameCycle g (y e):=by
 by_cases a9:2<=(fullCycleType y).card
 . have a4:2<= f:=by
     by_contra hlt
     have k:f=1:=by omega
     have a5:x=1:=Equiv.ext fun v=>by
       have i:=_ao x v;rw [a2,k] at i
       have a6:oL x v=1:=by
         rcases mem_cons.mp i with h|h
         . exact h
         . exact (mem_replicate.mp h).2
       exact (_S x v).mp a6
     have a7:z=y⁻¹ := by rw [a5,one_mul] at j;exact eq_inv_of_mul_eq_one_right j
     have r:∀ a b:Fin d,y.SameCycle a b:=by
       intro a b;rcases (_F j).mp a1 a b with ⟨p,hp,rfl⟩
       induction hp using closure_induction generalizing a with
       | mem s hs =>
         simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
         . exact ⟨1,by simp⟩
         . rw [a7];exact ⟨-1,by simp⟩
       | one=>exact SameCycle.refl _ _
       | mul f1 f2 _ _ ih1 ih2=>exact (ih2 a).trans (ih1 (f2 a))
       | inv f _ ih =>
         have h:=(ih (f⁻¹ a)).symm;rw [_p] at h;exact h
     have l:oL y u=d:=by have hu:_G y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr (fun v=>_q.mpr (r u v));simp [oL,hu]
     have n:d ∈ fullCycleType y:=by have h:=_ao y u;rw [l] at h;exact h
     obtain ⟨rest,hrest⟩:=exists_cons_of_mem n;have o:(d::ₘrest).sum=d:=hrest ▸ _b9 y;rw [sum_cons] at o
     have q:rest=0:=by
       by_contra hne
       rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩;have t:=_bP y m (hrest ▸ mem_cons_of_mem hm);have a3:=le_sum_of_mem hm;omega
     have w:(fullCycleType y).card=1:=by rw [hrest,q];simp
     omega
   exact _cq j a1 a4 a2 hg a9 u
 . have a0:1<=(fullCycleType y).card :=
     card_pos.mpr (_an (_ao y u))
   have a8:(fullCycleType y).card=1:=by omega
   rcases card_eq_one.mp a8 with ⟨m,hm⟩
   have o:m=d:=by have:=_b9 y;rw [hm,Multiset.sum_singleton] at this;exact this
   have l:oL y u=d:=by rw [o] at hm;exact _B hm u
   have c:_G y u=Finset.univ :=
     eq_univ_of_card _ (by rw [Fintype.card_fin];exact l)
   refine ⟨y⁻¹ g,_q.mp (c ▸ mem_univ _),?_⟩;rw [_p]
private lemma _aY {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (a:x*y*z=1) (m:Transitive x y z) (n:1<= f) (o:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (u:Fin d):∃ e:Fin d,z.SameCycle u e/\x.SameCycle g (y e):=by
 have b:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
     _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
     _=1:=by rw [a];group
 have c:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have h:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl|rfl
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     . exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases m i j with ⟨p,hp,r⟩;exact ⟨p,h hp,r⟩
 have k:fullCycleType x⁻¹ = f::ₘMultiset.replicate (d - f) 1:=by rw [_R];exact o
 rcases _aH b c n k (by rw [_cL];exact hg) u with ⟨e,hez,hex⟩
 have q:z⁻¹ = x*y:=by
   calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [a,one_mul]
     _=x*y:=by group
 have l:x.SameCycle g (y e):=by
   rw [_O,q,mul_apply] at hex;exact hex.trans ⟨-1,by simp⟩
 exact ⟨e,(_O z u e).mp hez,l⟩
private lemma _cM {d:ℕ} {x y z:Perm (Fin d)}
   (b5:x*y*z=1) (c1:Transitive x y z)
   {a b:Fin d} (c2:a≠ b) (an:z a=b) (bi:z b=a) :
   let p0:Fin (d+2):=0;let p1:Fin (d+2):=(0:Fin (d+1)).succ;let a':Fin (d+2):=a.succ.succ;let b':Fin (d+2):=b.succ.succ;let x0:=_t (_t x);let y0:=_t (_t y);let z0:=_t (_t z);let x':=swap b' p0*swap a' p1*x0;let y':=y0*swap p0 p1;let z':=(swap b' p0*z0*swap b' p0)*swap b' p1
   x'*y'*z'=1/\Transitive x' y' z' /\
   fullCycleType y'=2::ₘfullCycleType y /\
   fullCycleType z'=2::ₘfullCycleType z /\
   oL y' p0=2/\oL z' p0=2 /\
   (∀ u:Fin d,oL y' u.succ.succ=oL y u) /\
   (∀ u:Fin d,u≠ a-> u≠ b-> oL z' u.succ.succ=oL z u) /\
   (x.SameCycle a b-> fullCycleType x'+{oL x a}=fullCycleType x+{oL x a+2}) /\
   (¬ x.SameCycle a b ->
     fullCycleType x'+{oL x a,oL x b}=fullCycleType x+{oL x a+1,oL x b+1}):=by
 intro p0 p1 a' b' x0 y0 z0 x' y' z';have l:p0≠ p1:=(Fin.succ_ne_zero _).symm;have o:a'≠ p0:=Fin.succ_ne_zero _;have a7:b'≠ p0:=Fin.succ_ne_zero _;have ad:a'≠ p1:=fun h=>Fin.succ_ne_zero a (Fin.succ_injective _ h);have p:b'≠ p1:=fun h=>Fin.succ_ne_zero b (Fin.succ_injective _ h);have e:a'≠ b':=fun h=>c2 (Fin.succ_injective _ (Fin.succ_injective _ h))
 have b6:x⁻¹ = y*z:=by
   calc x⁻¹ = x⁻¹ * (x*y*z):=by rw [b5,mul_one]
     _=y*z:=by group
 have ao:y'*z'=x0⁻¹ * swap a' p1*swap b' p0:=by
   apply Equiv.ext;intro v
   have h0:x0⁻¹ = y0*z0:=by simp only [x0,y0,z0,_da,← _bA,b6]
   refine Fin.cases ?_ (fun v1=>Fin.cases ?_ (fun u => ?_) v1) v
   . show (y'*z') p0=(x0⁻¹ * swap a' p1*swap b' p0) p0
     simp only [mul_apply,y',z',h0, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right, swap_apply_of_ne_of_ne e.symm p]
     have bk:z0 b'=a':=by simp only [z0,b',a',_H,bi]
     rw [bk,swap_apply_of_ne_of_ne e o,swap_apply_of_ne_of_ne o ad]
   . show (y'*z') p1=(x0⁻¹ * swap a' p1*swap b' p0) p1
     simp only [mul_apply,y',z',h0, swap_apply_right,swap_apply_left,swap_apply_of_ne_of_ne p.symm l.symm];have a8:z0 p0=p0:=_Q _
     have ap:z0 a'=b':=by simp only [z0,a',b',_H,an]
     rw [a8,swap_apply_right,swap_apply_of_ne_of_ne a7 p,ap]
   . by_cases b2:u=a
     . subst b2
       show (y'*z') a'=(x0⁻¹ * swap a' p1*swap b' p0) a'
       simp only [mul_apply,y',z',h0, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o,swap_apply_left]
       have ap:z0 a'=b':=by simp only [z0,a',b',_H,an]
       have q:z0 p1=p1:=by simp only [z0,p1,_H,_Q]
       rw [ap,swap_apply_left,swap_apply_left,q]
     . by_cases b3:u=b
       . subst b3
         show (y'*z') b'=(x0⁻¹ * swap a' p1*swap b' p0) b'
         simp only [mul_apply,y',z',h0, swap_apply_left,swap_apply_of_ne_of_ne p.symm l.symm, swap_apply_of_ne_of_ne o.symm l]
         have q:z0 p1=p1:=by simp only [z0,p1,_H,_Q]
         have a8:z0 p0=p0:=_Q _;rw [q,swap_apply_of_ne_of_ne p.symm l.symm,swap_apply_right,a8]
       . have bl:u.succ.succ≠ a':=fun h=>b2 (Fin.succ_injective _ (Fin.succ_injective _ h));have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h));have aq:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have ae:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
         have ar:(z u).succ.succ≠ b':=fun h=>by
           have:=Fin.succ_injective _ (Fin.succ_injective _ h);exact b2 (z.injective (this.trans an.symm))
         have af:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;have bm:(z u).succ.succ≠ p1:=fun h=>Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
         simp only [mul_apply,z0,y',z',h0, swap_apply_of_ne_of_ne r ae,swap_apply_of_ne_of_ne r aq, swap_apply_of_ne_of_ne bl ae,swap_apply_of_ne_of_ne ar af, swap_apply_of_ne_of_ne af bm,_H]
 have ak:x'*y'*z'=1:=by
   rw [mul_assoc,ao]
   calc (swap b' p0*swap a' p1*x0)*(x0⁻¹ * swap a' p1*swap b' p0)
       = swap b' p0*swap a' p1*(x0*x0⁻¹)*swap a' p1*swap b' p0:=by group
     _=swap b' p0*(swap a' p1*swap a' p1)*swap b' p0:=by simp [mul_assoc]
     _=1:=by simp
 have bn:Transitive x' y' z':=by
   rw [_F ak];have as:=(_F b5).mp c1;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))));have bj:y' ∈ G:=subset_closure (by simp);have b4:z' ∈ G:=subset_closure (by simp)
   have t:z' p0=a':=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right,_H,bi,swap_apply_of_ne_of_ne e o]
   have al:y' p0=p1:=by simp only [y',y0,mul_apply,swap_apply_left,p1,_H,_Q]
   have b7:z' p1=b':=by simp only [z',z0,p0,p1,b',mul_apply,swap_apply_right,swap_apply_left,_Q]
   have a9:z' a'=p0:=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o, _H,an,swap_apply_left]
   have b8:z' b'=p1:=by simp only [z',z0,p0,p1,b',mul_apply,swap_apply_left, swap_apply_of_ne_of_ne p.symm l.symm,_Q,_H]
   have am:∀ u:Fin d,
       (∃ g ∈ G,g u.succ.succ=(y u).succ.succ) /\
       (∃ g ∈ G,g u.succ.succ=(z u).succ.succ):=by
     intro u;have bz:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have c0:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
     refine ⟨⟨y',bj,by simp only [y',y0,mul_apply,swap_apply_of_ne_of_ne bz c0,_H]⟩,?_⟩
     by_cases b2:u=a
     . subst b2;refine ⟨z'*y'*z',G.mul_mem (G.mul_mem b4 bj) b4,?_⟩;simp only [mul_apply,an];change z' (y' (z' a'))=b';rw [a9,al,b7]
     . by_cases b3:u=b
       . subst b3
         have b9:y' p1=p0:=by simp only [y',y0,mul_apply,swap_apply_right,p0,_Q]
         refine ⟨z'*y'*z',G.mul_mem (G.mul_mem b4 bj) b4,?_⟩;simp only [mul_apply,bi];change z' (y' (z' b'))=a';rw [b8,b9,t]
       . have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h))
         have ar:(z u).succ.succ≠ b':=fun h =>
           b2 (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans an.symm))
         have af:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;refine ⟨z',b4,?_⟩;simp only [z',z0,p0,p1,b',mul_apply,swap_apply_of_ne_of_ne r c0, swap_apply_of_ne_of_ne r bz,_H,swap_apply_of_ne_of_ne ar af]
   have ba:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ u:Fin d,∃ g ∈ G,g u.succ.succ=(g0 u).succ.succ:=by
     intro g0 bw
     induction bw using closure_induction with
     | mem s hs =>
       intro u;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
       . exact (am u).1
       . exact (am u).2
     | one=>intro u;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro u;rcases ih2 u with ⟨g2,c4,h2⟩;rcases ih1 (f2 u) with ⟨g1,c5,h1⟩
       exact ⟨g1*g2,G.mul_mem c5 c4,by rw [mul_apply,h2,h1,mul_apply]⟩
     | inv f _ ih =>
       intro u;rcases ih (f⁻¹ u) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩;rw [_p] at h;exact (Perm.inv_eq_iff_eq).mpr h.symm
   have a4:∀ v:Fin (d+2),∃ g ∈ G,g p0=v:=by
     intro v
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun v1=>Fin.cases ⟨y',bj,al⟩ (fun u => ?_) v1) v
     rcases as a u with ⟨g0,bw,c6⟩;rcases ba g0 bw a with ⟨g,hg,c7⟩
     exact ⟨g*z',G.mul_mem hg b4,by rw [mul_apply,t,c7,c6]⟩
   intro i j;rcases a4 i with ⟨gi,c8,hi⟩;rcases a4 j with ⟨gj,c9,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem c9 (G.inv_mem c8),by rw [mul_apply,← hi,_X,hj]⟩

 have bb:¬ y0.SameCycle p0 p1:=fun h=>_m (_t y) 0 h.symm;have bc:oL y0 p0=1:=_a3 (_t y)
 have bd:oL y0 p1=1:=by rw [show oL y0 p1=oL (_t y) 0 from _z (_t y) 0,_a3]
 have bo:fullCycleType y'=2::ₘfullCycleType y:=by
   have h:=_E y0 bb;rw [bc,bd,_V,_V] at h;have m:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [m] at h
   have h1:fullCycleType y'+({1}+{1})=(2::ₘfullCycleType y)+({1}+{1}):=by rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have au:oL y' p0=2:=by rw [_W y0 bb,bc,bd]
 have a0:∀ u:Fin d,oL y' u.succ.succ=oL y u:=by
   intro u;have h1:¬ y0.SameCycle p0 u.succ.succ:=fun h=>_m (_t y) u.succ h.symm
   have h2:¬ y0.SameCycle p1 u.succ.succ:=fun h =>
     _m y u ((_x (_t y) 0 u.succ).mp h).symm
   rw [_a4 y0 h1 h2,_z,_z]

 set z1:=swap b' p0*z0*swap b' p0
 have a1:z1 b'=b':=by simp [z1,z0,p0,b',_Q]
 have aa:z1 p1=p1:=by
   simp only [z1,z0,mul_apply,swap_apply_of_ne_of_ne p.symm l.symm]
   have q:_t (_t z) p1=p1:=by simp only [p1,_H,_Q]
   rw [q,swap_apply_of_ne_of_ne p.symm l.symm]
 have bp:¬ z1.SameCycle b' p1:=by intro aj;have:=_as a1;have n:p1 ∈ _G z1 b':=_q.mpr aj;rw [this,mem_singleton] at n;exact p n.symm
 have ag:oL z1 b'=1:=(_S z1 b').mpr a1;have ah:oL z1 p1=1:=(_S z1 p1).mpr aa
 have bq:fullCycleType z1=fullCycleType z+{1}+{1}:=by
   have a6:swap b' p0=(swap b' p0)⁻¹ := by simp
   rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],_aZ,
     _V,_V]
 have br:fullCycleType z'=2::ₘfullCycleType z:=by
   have h:=_E z1 bp;rw [ag,ah,bq] at h;have m:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [m] at h
   have h1:fullCycleType z'+({1}+{1})=(2::ₘfullCycleType z)+({1}+{1}):=by rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have t:z' p0=a':=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right,_H,bi,swap_apply_of_ne_of_ne e o]
 have a9:z' a'=p0:=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o, _H,an,swap_apply_left]
 have av:oL z' p0=2:=_aF (by rw [t];exact o) (by rw [t,a9])
 have a2:∀ u:Fin d,u≠ a-> u≠ b-> oL z' u.succ.succ=oL z u:=by
   intro u b2 b3;have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h));have ae:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
   have h1:¬ z1.SameCycle b' u.succ.succ:=by intro aj;have n:u.succ.succ ∈ _G z1 b':=_q.mpr aj;rw [_as a1,mem_singleton] at n;exact r n
   have h2:¬ z1.SameCycle p1 u.succ.succ:=by intro aj;have n:u.succ.succ ∈ _G z1 p1:=_q.mpr aj;rw [_as aa,mem_singleton] at n;exact ae n
   rw [_a4 z1 h1 h2];have aq:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have be:swap b' p0 u.succ.succ=u.succ.succ:=swap_apply_of_ne_of_ne r aq
   have a6:swap b' p0=(swap b' p0)⁻¹ := by simp
   have bf:(_G z1 u.succ.succ).card=(_G z0 u.succ.succ).card:=by
     refine card_bij (fun w _=>swap b' p0 w) ?_ (fun _ _ _ _ h=>(swap b' p0).injective h) ?_
     . intro w hw;rcases _q.mp hw with ⟨k,hk⟩;rw [_q];refine ⟨k,?_⟩
       rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],conj_zpow,
         mul_apply,mul_apply,← a6,be] at hk
       have:=congrArg (swap b' p0) hk;simpa using this
     . intro w hw;rcases _q.mp hw with ⟨k,hk⟩
       refine ⟨swap b' p0 w,_q.mpr ⟨k,?_⟩,by simp⟩
       rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],conj_zpow,
         mul_apply,mul_apply,← a6,be,hk]
   change (_G z1 u.succ.succ).card=oL z u;rw [bf,show (_G z0 u.succ.succ).card=oL z0 u.succ.succ from rfl, _z,_z]

 set x1:=swap a' p1*x0
 have aw:¬ x0.SameCycle a' p1:=fun h =>
   _m x a ((_x (_t x) a.succ 0).mp h)
 have ab:oL x0 a'=oL x a:=by rw [_z,_z]
 have ax:oL x0 b'=oL x b:=by rw [_z,_z]
 have a5:oL x0 p1=1:=by rw [_z,_a3]
 have bg:fullCycleType x1+{oL x a}=fullCycleType x+{oL x a+1}+{1}:=by
   have h:=_a7 x0 aw;rw [ab,a5,_V,_V] at h;have m:({oL x a,1}:Multiset ℕ)={oL x a}+{1}:=rfl;rw [m] at h
   have h1:(fullCycleType x1+{oL x a})+{1}=(fullCycleType x+{oL x a+1}+{1})+{1}:=by rw [add_assoc,h];abel
   exact add_right_cancel h1
 have ac:x1 p0=p0:=by simp only [x1,x0,mul_apply];have bh:_t (_t x) p0=p0:=_Q _;rw [bh,swap_apply_of_ne_of_ne o.symm l]
 have bs:¬ x1.SameCycle b' p0:=by intro aj;have n:b' ∈ _G x1 p0:=_q.mpr aj.symm;rw [_as ac,mem_singleton] at n;exact a7 n
 have ai:oL x1 p0=1:=(_S x1 p0).mpr ac;have ay:x'=swap b' p0*x1:=mul_assoc _ _ _;have c:=_a7 x1 bs;rw [← ay,ai] at c;refine ⟨ak,bn,bo,br,au,av,a0,a2,?_,?_⟩
 . intro aj
   have bt:x0.SameCycle a' b' :=
     (_x (_t x) a.succ b.succ).mpr ((_x x a b).mpr aj)
   have bu:x1.SameCycle a' b':=(_w x0 aw b').mpr (Or.inl bt)
   have a3:oL x1 b'=oL x a+1:=by rw [← _h bu,_az x0 aw,ab,a5]
   rw [a3] at c;have m:({oL x a+1,1}:Multiset ℕ)={oL x a+1}+{1}:=rfl;rw [m] at c
   have h1:(fullCycleType x'+{oL x a})+({oL x a+1}+{1}) =
       (fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by
     calc (fullCycleType x'+{oL x a})+({oL x a+1}+{1})
         = (fullCycleType x'+({oL x a+1}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x a+1+1}:=by rw [c];abel
       _=(fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by rw [bg,show oL x a+1+1=oL x a+2 by omega];abel
   exact add_right_cancel h1
 . intro bx
   have c3:¬ x0.SameCycle a' b':=fun h =>
     bx ((_x x a b).mp ((_x (_t x) a.succ b.succ).mp h))
   have bv:¬ x0.SameCycle p1 b':=fun h =>
     _m x b ((_x (_t x) 0 b.succ).mp h).symm
   have a3:oL x1 b'=oL x b:=by rw [_bq x0 c3 bv,ax]
   rw [a3] at c;have az:({oL x b,1}:Multiset ℕ)={oL x b}+{1}:=rfl;have b0:({oL x a,oL x b}:Multiset ℕ)={oL x a}+{oL x b}:=rfl;have b1:({oL x a+1,oL x b+1}:Multiset ℕ)={oL x a+1}+{oL x b+1}:=rfl;rw [az] at c;rw [b0,b1]
   have h1:(fullCycleType x'+({oL x a}+{oL x b}))+{1} =
       (fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by
     calc (fullCycleType x'+({oL x a}+{oL x b}))+{1}
         = (fullCycleType x'+({oL x b}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x b+1}:=by rw [c];abel
       _=(fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by rw [bg];abel
   exact add_right_cancel h1
private lemma _b1 {d:ℕ} {b cr:Multiset ℕ} (hr:_aT d d b (2::ₘcr)):_b4 (d+2) (d+2) (2::ₘb) (2::ₘ2::ₘcr) 2 2:=by
 rcases hr with ⟨x,y,z,q,t,u,w,r⟩
 have c:fullCycleType x={d}:=by simpa using u
 rcases _f (r ▸ mem_cons_self 2 cr) with ⟨a,ha⟩;set b0:=z a
 have m:a≠ b0:=by intro heq;have:=(_S z a).mpr heq.symm;omega
 have s:z b0=a:=by
   have n:({a,b0}:Finset (Fin d)) ⊆ _G z a:=by
     intro v hv;simp only [Finset.mem_insert,mem_singleton] at hv;rcases hv with hv|hv
     . rw [hv];exact _bH z a
     . rw [hv];exact _q.mpr ⟨1,by simp [b0]⟩
   have heq:({a,b0}:Finset (Fin d))=_G z a :=
     Finset.eq_of_subset_of_card_le n (by rw [Finset.card_pair m];exact le_of_eq ha)
   have e:z b0 ∈ ({a,b0}:Finset (Fin d)):=by rw [heq];exact _q.mpr ⟨2,by simp [b0,pow_two]⟩
   simp only [Finset.mem_insert,mem_singleton] at e;rcases e with h|h
   . exact h
   . exact absurd (z.injective h) m.symm
 rcases _cM q t m rfl s with
   ⟨hxyz',htr',hfy',hfz',k,l,_,_,f,_⟩
 have i:x.SameCycle a b0:=by
   have o:oL x a=d:=_B c a;have j:_G x a=Finset.univ:=eq_univ_of_card _ (by rw [Fintype.card_fin];exact o);exact _q.mp (j ▸ mem_univ b0)
 have g:=f i;rw [_B c a,c] at g
 have p:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_t (_t x)) =
     (d+2)::ₘMultiset.replicate (d+2 - (d+2)) 1:=by
   have h1:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_t (_t x))+{d} =
       ({d+2}:Multiset ℕ)+{d}:=by rw [g,add_comm]
   have h2:=add_right_cancel h1;simpa using h2
 exact ⟨_,_,_,0,hxyz',htr',p,by rw [hfy',w],by rw [hfz',r],k,l⟩
private lemma _aC {d f w v:ℕ} {b_rem c_rem:Multiset ℕ} (bp:1<= f) (hfd:f<= d) (hr:_aT d f (w::ₘb_rem) (v::ₘc_rem)):_b4 (d+2) (f+2) ((w+2)::ₘb_rem) ((v+2)::ₘc_rem) (w+2) (v+2):=by
 rcases hr with ⟨x,y,z,b4,bm,bg,br,bs⟩;rcases _f (bg ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _f (br ▸ mem_cons_self w b_rem) with ⟨bn,be⟩;rcases _f (bs ▸ mem_cons_self v c_rem) with ⟨bo,bf⟩;rcases _aH b4 bm bp bg hg bn with ⟨k,aw,aa⟩;rcases _aY b4 bm bp bg hg bo with ⟨a,ax,ay⟩;have u:oL y k=w:=(_h aw).symm.trans be;have ao:oL z a=v:=(_h ax).symm.trans bf;have a0:oL x (y k)=f:=(_h aa).symm.trans hg
 rcases _d9 b4 bm k with
   ⟨az,b5,aq,ar,b6,ak,al,_,_,_,t⟩
 set bh:=swap k.succ (0:Fin (d+1));set ba:=swap (y k).succ (0:Fin (d+1));set ab:=_t x*ba;set a3:=_t y*bh;set av:=_t z
 have ac:fullCycleType ab=(f+1)::ₘMultiset.replicate (d - f) 1:=by
   rw [a0,bg] at aq;exact add_right_cancel (by rw [aq];simp only [← singleton_add];abel)
 have ad:fullCycleType a3=(w+1)::ₘb_rem:=by
   rw [u,br] at ar;exact add_right_cancel (by rw [ar];simp only [← singleton_add];abel)
 have ae:fullCycleType av=1::ₘv::ₘc_rem:=by rw [b6,bs,_j]
 have a4:¬ (_t x).SameCycle (y k).succ 0:=_m x (y k)
 have m:oL ab (a3 a.succ)=f+1:=by
   have b2:oL ab (y k).succ=f+1:=by rw [_W (_t x) a4,_z,_a3,a0]
   by_cases bq:a=k
   . subst bq
     have p:a3 a.succ=0:=by show _t y (swap a.succ 0 a.succ)=0;rw [swap_apply_left,_Q]
     rw [p]
     have bi:ab.SameCycle (y a).succ 0 :=
       (_i (_t x) a4 0).mpr (Or.inr (SameCycle.refl _ 0))
     rw [← _h bi,b2]
   . have bt:a.succ≠ k.succ:=fun h=>bq (Fin.succ_injective _ h)
     have p:a3 a.succ=(y a).succ:=by
       show _t y (swap k.succ 0 a.succ)=(y a).succ
       rw [swap_apply_of_ne_of_ne bt (Fin.succ_ne_zero a),_H]
     rw [p]
     have bb:(_t x).SameCycle (y k).succ (y a).succ :=
       (_x x (y k) (y a)).mpr (aa.symm.trans ay)
     have bj:ab.SameCycle (y k).succ (y a).succ :=
       (_i (_t x) a4 (y a).succ).mpr (Or.inl bb)
     rw [← _h bj,b2]
 have c:oL av a.succ=v:=(t a).1.trans ao
 rcases _ch az b5 a.succ with
   ⟨b0,b7,as,b8,au,o,am,an,a2,_,a7⟩
 set bk:=swap a.succ.succ (0:Fin (d+2));set bc:=swap (a3 a.succ).succ (0:Fin (d+2));set bd:=_t ab*bc;set a1:=_t a3;set q:=bk*_t av
 have af:fullCycleType bd=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
   rw [m,ac] at as
   have bl:d+2 - (f+2)=d - f:=by omega
   rw [bl];exact add_right_cancel (by rw [as];simp only [← singleton_add];abel)
 have ag:fullCycleType a1=1::ₘ(w+1)::ₘb_rem:=by rw [b8,ad,_j]
 have ah:fullCycleType q=1::ₘ(v+1)::ₘc_rem:=by
   rw [c,ae] at au;exact add_right_cancel (by rw [au];simp only [← singleton_add];abel)
 set n:Fin (d+2):=(0:Fin (d+1)).succ;set b:Fin (d+2):=0;have a5:¬ a1.SameCycle n b:=_m a3 0;have b3:¬ av.SameCycle a.succ 0:=_m z a;have l:=a2 (0:Fin (d+1)) b3;have a6:¬ q.SameCycle n b:=fun hsc=>l.2 (an.trans hsc.symm)
 have e:oL a1 n=w+1:=by rw [(a7 0).1,ak,u]
 have i:oL q n=1:=by rw [l.1,al]
 have j:oL q b=v+1:=by rw [am,c]
 rcases _bD b0 b7 a5 a6 with ⟨b1,b9,a8,a9⟩
 have ai:fullCycleType (a1*swap n b)=(w+2)::ₘb_rem:=by
   rw [e,o,ag] at a8;have ap:({w+1,1}:Multiset ℕ)={w+1}+{1}:=rfl;rw [ap] at a8;exact add_right_cancel (by rw [a8];simp only [← singleton_add];abel)
 have aj:fullCycleType (swap n b*q)=(v+2)::ₘc_rem:=by
   rw [i,j,ah] at a9;have ap:({1,v+1}:Multiset ℕ)={1}+{v+1}:=rfl;rw [ap] at a9;exact add_right_cancel (by rw [a9,show 1+(v+1)=v+2 by omega];simp only [← singleton_add];abel)
 have r:oL (a1*swap n b) b=w+2:=by have hsc:=(_i a1 a5 b).mpr (Or.inr (SameCycle.refl _ b));rw [← _h hsc,_W a1 a5,e,o]
 have s:oL (swap n b*q) b=v+2:=by have hsc:=(_w q a6 b).mpr (Or.inr (SameCycle.refl _ b));rw [← _h hsc,_az q a6,i,j];omega
 exact ⟨bd,a1*swap n b,swap n b*q,b,b1,b9,af,ai,aj, r,s⟩
private lemma _bj (t:ℕ):∀ {d f w v:ℕ} {br cr:Multiset ℕ},f<= d-> _b4 d f (w::ₘbr) (v::ₘcr) w v-> _b4 (d+t) f ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero=>intro d f w v br cr _ hr;simpa using hr
 | succ t ih =>
   intro d f w v br cr l hr;rcases ih l hr with ⟨x,y,z,u,i,m,n,o,p,j,k⟩;rcases _cC i m u with ⟨hxyz',htr',hfx',hfy',hfz',_,a,_,b⟩
   have c:fullCycleType (swap u.succ 0*_t x*swap u.succ 0) =
       f::ₘMultiset.replicate (d+t+1 - f) 1:=by
     rw [hfx',n,cons_add]
     have h:Multiset.replicate (d+t - f) 1+{1}=Multiset.replicate (d+t+1 - f) 1:=by rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [h]
   have e:fullCycleType (swap u.succ 0*_t y)=(w+t+1)::ₘbr:=by
     rw [j,o] at hfy';exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
   have g:fullCycleType (_t z*swap u.succ 0)=(v+t+1)::ₘcr:=by
     rw [k,p] at hfz';exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
   exact _cU (by omega) rfl ⟨_,_,_,u.succ,hxyz',htr',c,e,g,
     by rw [(a u (SameCycle.refl _ _)).1,j];omega,
     by rw [(b u (SameCycle.refl _ _)).1,k];omega⟩
private lemma _af {d d₂ f w w₂:ℕ} {b_rem c b₂_rem c₂:Multiset ℕ} (a8:1<= f) (hfd:f<= d) (hr:_aT d f (w::ₘb_rem) c) {x₂ y₂ z₂:Perm (Fin d₂)} (u₂:Fin d₂) (b:x₂*y₂*z₂=1) (n:Transitive x₂ y₂ z₂) (e:fullCycleType x₂={d₂}) (o:fullCycleType y₂=w₂::ₘb₂_rem) (p:fullCycleType z₂=c₂) (q:oL y₂ u₂=w₂):_aT (d+d₂) (f+d₂) ((w+w₂)::ₘ(b_rem+b₂_rem)) (c+c₂):=by
 rcases hr with ⟨x,y,z,a0,a6,a4,a7,ab⟩;rcases _f (a4 ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _f (a7 ▸ mem_cons_self w b_rem) with ⟨a5,a1⟩;rcases _aH a0 a6 a8 a4 hg a5 with ⟨a,l,m⟩;have i:oL y a=w:=(_h l).symm.trans a1;have j:oL x (y a)=f:=(_h m).symm.trans hg;have r:oL x₂ (y₂ u₂)=d₂:=_B e (y₂ u₂);set s:=finSumFinEquiv (Sum.inl a);set t:=finSumFinEquiv (Sum.inr u₂);set u:=finSumFinEquiv (Sum.inl (y a));set v:=finSumFinEquiv (Sum.inr (y₂ u₂));have a9:¬ (_g x x₂).SameCycle u v:=_A x x₂ (y a) (y₂ u₂);have aa:¬ (_g y y₂).SameCycle s t:=_A y y₂ a u₂
 have a2:fullCycleType (_g x x₂*swap u v) =
     (f+d₂)::ₘMultiset.replicate (d+d₂ - (f+d₂)) 1:=by
   have h:=_E (_g x x₂) a9;rw [_N,_ab,_ag,j,r,a4,e] at h;have k:({f,d₂}:Multiset ℕ)={f}+{d₂}:=rfl;rw [k] at h;rw [show d+d₂ - (f+d₂)=d - f by omega];exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have a3:fullCycleType (_g y y₂*swap s t)=(w+w₂)::ₘ(b_rem+b₂_rem):=by
   have h:=_E (_g y y₂) aa;rw [_N,_ab,_ag,i,q,a7,o] at h;have k:({w,w₂}:Multiset ℕ)={w}+{w₂}:=rfl;rw [k] at h;exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 exact ⟨_g x x₂*swap u v,_g y y₂*swap s t,_g z z₂,
   _bx a0 b a u₂,_bk a0 b a6 n a u₂,
   a2,a3,by rw [_N,ab,p]⟩
private lemma _bz:∃ (x y z:Perm (Fin 4)) (u:Fin 4), x*y*z=1/\Transitive x y z/\fullCycleType x={4}/\fullCycleType y=4::ₘ0/\fullCycleType z={2,2}/\oL y u=4:=by
 let x:Perm (Fin 4):=_u [[0,1,2,3]];let y:Perm (Fin 4):=_u [[0,1,2,3]];let z:Perm (Fin 4):=_u [[0,2],[1,3]]
 have a:fullCycleType x={4}:=by
   have hc:=_U ([[0,1,2,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide);simp only [fullCycleType,x,hc];decide
 refine ⟨x,y,z,0,Equiv.ext (fun v=>by fin_cases v <;> decide),
   _ah (fun k=>by fin_cases k <;> decide),
   a,a,?_,_B a 0⟩
 have hc:=_U ([[0,2],[1,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide);simp only [fullCycleType,z,hc];decide
private lemma _co:∃ (x y z:Perm (Fin 6)) (u:Fin 6), x*y*z=1/\Transitive x y z/\fullCycleType x={6}/\fullCycleType y=2::ₘ{4}/\fullCycleType z={2,2,2}/\oL y u=2:=by
 let x:Perm (Fin 6):=_u [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_u [[0,3],[1,2,4,5]];let z:Perm (Fin 6):=_u [[0,4],[1,3],[2,5]]
 refine ⟨x,y,z,0,Equiv.ext (fun v=>by fin_cases v <;> decide),
   _ah (fun k=>by fin_cases k <;> decide),
   ?_,?_,?_,_aF (by decide) (by decide)⟩
 . have hc:=_U ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 . have hc:=_U ([[0,3],[1,2,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 . have hc:=_U ([[0,4],[1,3],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
private lemma _cp:∃ (x y z:Perm (Fin 8)) (u:Fin 8), x*y*z=1/\Transitive x y z/\fullCycleType x={8}/\fullCycleType y=2::ₘ{3,3}/\fullCycleType z={2,2,2,2}/\oL y u=2:=by
 let x:Perm (Fin 8):=_u [[0,1,2,3,4,5,6,7]];let y:Perm (Fin 8):=_u [[0,3,5],[1,4,7],[2,6]];let z:Perm (Fin 8):=_u [[0,4],[1,5],[2,7],[3,6]]
 refine ⟨x,y,z,2,Equiv.ext (fun v=>by fin_cases v <;> decide),
   _ah (fun k=>by fin_cases k <;> decide),
   ?_,?_,?_,_aF (by decide) (by decide)⟩
 . have hc:=_U ([[0,1,2,3,4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 . have hc:=_U ([[0,3,5],[1,4,7],[2,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 . have hc:=_U ([[0,4],[1,5],[2,7],[3,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
private lemma _cN:_b4 6 6 {2,2,2} {3,3} 2 3:=by
 let x:Perm (Fin 6):=_u [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_u [[0,3],[1,4],[2,5]];let z:Perm (Fin 6):=_u [[0,2,4],[1,3,5]]
 have a:x*y*z=1:=Equiv.ext (fun v=>by fin_cases v <;> decide)
 have d:Transitive x y z:=_ah (fun k=>by fin_cases k <;> decide)
 have e:fullCycleType x=6::ₘMultiset.replicate (6 - 6) 1:=by
   have hc:=_U ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide);simp only [fullCycleType,x,hc];decide
 have f:fullCycleType y={2,2,2}:=by
   have hc:=_U ([[0,3],[1,4],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide);simp only [fullCycleType,y,hc];decide
 have c:fullCycleType z={3,3}:=by
   have hc:=_U ([[0,2,4],[1,3,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide);simp only [fullCycleType,z,hc];decide
 have g:oL y 0=2:=_aF (by decide) (by decide)
 have h:oL z 0=3:=by have b:oL z 0 ∈ ({3,3}:Multiset ℕ):=c ▸ _ao z 0;simp at b;omega
 exact ⟨x,y,z,0,a,d,e,f,c,g,h⟩
private lemma _bK {d f v:ℕ} {b cr:Multiset ℕ} (s:1<= f) (hfd:f<= d) (hr:_aT d f b (v::ₘcr)):_b4 (d+1) (f+1) (1::ₘb) ((v+1)::ₘcr) 1 (v+1):=by
 rcases hr with ⟨x,y,z,k,q,o,t,r⟩;rcases _f (o ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _f (r ▸ mem_cons_self v cr) with ⟨p,l⟩;rcases _aY k q s o hg p with ⟨e,u,w⟩;have a:oL z e=v:=(_h u).symm.trans l;have j:oL x (y e)=f:=(_h w).symm.trans hg;rcases _ch k q e with ⟨hxyz',htr',hfx',hfy',hfz',m,n,_,_,_,_⟩
 have c:fullCycleType (_t x*swap (y e).succ 0) =
     (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rw [j,o] at hfx';rw [show d+1 - (f+1)=d - f by omega];exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have h:fullCycleType (_t y)=1::ₘb:=by rw [hfy',t,_j]
 have i:fullCycleType (swap e.succ 0*_t z)=(v+1)::ₘcr:=by
   rw [a,r] at hfz';exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,0,hxyz',htr',c,h,i,m,by rw [n,a]⟩
private lemma _c2 {d f w:ℕ} {br c:Multiset ℕ} (b:1<= f) (e:f<= d) (hr:_aT d f (w::ₘbr) c):_aT (d+2) (f+1) ((w+2)::ₘbr) (2::ₘc):=by
 have h1:=_bJ (_bK b e (_bf hr));have h2:=_bj 1 (by omega) h1
 rcases h2 with ⟨x,y,z,_,a,g,h,i,j,_,_⟩
 exact ⟨x,y,z,a,g,h,by simpa [add_assoc] using i,by simpa using j⟩
private lemma _bd {b:Multiset ℕ} (g:∀ x ∈ b,1<= x) (f:∀ x ∈ b,x<=4):b.card=b.count 1+b.count 2+b.count 3+b.count 4/\b.sum=b.count 1+2*b.count 2+3*b.count 3+4*b.count 4:=by
 have e:=(Multiset.filter_add_not (2<= ·) b).symm
 have i:b.filter (fun x=>¬ 2<= x)=Multiset.replicate (b.count 1) 1:=by
   ext x;rw [count_filter,count_replicate]
   by_cases h:x=1
   . subst h;simp
   . simp only [if_neg (Ne.symm h)]
     split_ifs with hx2
     . rfl
     . exact count_eq_zero.mpr (fun hm=>by have:=g x hm;omega)
 rcases _b5
     (fun x hx=>(Multiset.mem_filter.mp hx).2)
     (fun x hx=>f x (Multiset.mem_filter.mp hx).1) with ⟨hge_c,hge_s⟩
 have a:∀ v,2<= v->(b.filter (2<= ·)).count v=b.count v:=fun v hv=>by
   rw [count_filter];simp [hv]
 rw [a 2 (by decide),a 3 (by decide),a 4 (by decide)] at hge_c hge_s;have c:=congrArg Multiset.card e;have d:=congrArg Multiset.sum e;rw [i] at c d;simp only [card_add,card_replicate,sum_add, sum_replicate,smul_eq_mul,mul_one] at c d;rw [hge_c] at c;rw [hge_s] at d;exact ⟨by omega,by omega⟩
private lemma _b2 (h:ℕ):∀ {d f:ℕ} {c:Multiset ℕ}, 1<= f-> f<= d-> c≠0->(∀ y ∈ c,1<= y)-> c.sum=d->1+c.card+2*h=f+1-> _aT d f {d} c:=by
 induction h with
 | zero =>
   intro d f c aq a9 ai g b s
   have a5:({d}+c).gcd*c.card<= d:=by
     have aj:∀ y ∈ c,({d}+c).gcd<= y:=fun y hy =>
       _aS (g y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
     have:=_k aj;rw [b,mul_comm] at this;exact this
   have ak:=_au (({d}:Multiset ℕ).card+c.card) rfl (by simp) ai
     (by intro x hx;rw [Multiset.mem_singleton.mp hx];omega) g (by simp) b
     (by simp only [card_singleton];simpa [show 1+c.card - 1=c.card by omega] using a5)
   exact _a5 rfl (by simp only [card_singleton];omega) (_ax ak)
 | succ h ih =>
   intro d f c aq a9 ai g b s
   by_cases a0:∃ v ∈ c,3<= v
   . rcases a0 with ⟨v,a2,hv3⟩;obtain ⟨cr,rfl⟩:=exists_cons_of_mem a2
     have n:∀ y ∈ (v - 2)::ₘcr,1<= y:=fun y hy=>by
       rcases mem_cons.mp hy with rfl|hy';· omega
       . exact g y (mem_cons_of_mem hy')
     have u:((v - 2)::ₘcr).sum=d - 2:=by rw [sum_cons] at b ⊢;omega
     have t:=ih (d:=d - 2) (f:=f - 2) (c:=(v - 2)::ₘcr)
       (by rw [card_cons] at s;omega) (by omega) (by simp) n u
       (by rw [card_cons] at s ⊢;omega)
     have hl:=_aC (d:=d - 2) (f:=f - 2) (w:=d - 2) (v:=v - 2) (b_rem:=0) (c_rem:=cr)
       (by rw [card_cons] at s;omega) (by omega) t
     rcases hl with ⟨x,y,z,_,af,ar,as,au,av,_,_⟩
     have ah:d - 2+2=d:=by rw [sum_cons] at b;omega
     have al:f - 2+2=f:=by rw [card_cons] at s;omega
     have am:v - 2+2=v:=by omega
     exact _a5 ah al ⟨x,y,z,af,ar,as,by simpa [ah] using au,by simpa [am] using av⟩
   . push Not at a0
     have a6:∀ y ∈ c,y<=2:=fun y hy=>by have:=a0 y hy;omega
     have an:=_ba g a6
     have ao:2<= c.count 2:=by clear * - an b a9 s;omega
     rcases _a0 (m:=c) (v:=2) (k:=2) ao with ⟨c',e⟩
     have a:c'.card+2=c.card:=by have:=congrArg Multiset.card e;simp only [card_add,card_replicate] at this;omega
     have i:c'.sum+4=d:=by have:=congrArg Multiset.sum e;rw [b] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     by_cases a1:c'=0
     . subst a1
       have a4:d=4:=by simpa using i.symm
       have ad:f=4:=by
         have:c.card=2:=by simpa using a.symm
         clear * - a9 s a4 this;omega
       rcases _bz with ⟨aa,ab,ac,_,j,o,p,q,r,_⟩
       have ae:c={2,2}:=by simpa using e
       exact _a5 a4.symm ad.symm ⟨aa,ab,ac,j,o,by simpa using p,
         by simpa [a4] using q,ae ▸ r⟩
     . have n:∀ y ∈ c',1<= y:=fun y hy=>g y (e ▸ mem_add.mpr (Or.inr hy));have l:1<= c'.card:=card_pos.mpr a1
       have t:=ih (d:=d - 4) (f:=f - 4) (c:=c')
         (by clear * - s a l;omega) (by clear * - a9 s a l i;omega)
         a1 n (by omega) (by clear * - s a;omega)
       rcases _bz with ⟨aa,ab,ac,ag,j,o,p,q,r,a3⟩
       have ap:=_af (d:=d - 4) (f:=f - 4) (w:=d - 4) (b_rem:=0)
         (by clear * - s a l;omega)
         (by clear * - a9 s a l i;omega) t
         ag j o p q r a3
       have a4:d - 4+4=d:=by omega
       have ad:f - 4+4=f:=by clear * - s a l;omega
       have a7:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;have a8:=_a5 a4 ad ap;rw [a4,add_zero,add_comm c',← a7,← e] at a8;exact a8
private lemma _cb:∀ (d:ℕ) {f:ℕ} {b c:Multiset ℕ}, 2<= f-> f<= d->1<= b.card->1<= c.card->(∀ x ∈ b,1<= x)->(∀ y ∈ c,1<= y/\y<=2)-> b.sum=d-> c.sum=d-> b.card+c.card+2=f+1-> _aT d f b c:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
   intro f b c hf2 ap hb1 hc1 o a0 a j p
   by_cases c7:b.card=1\/c.card=1
   . rcases c7 with b7|b8
     . rcases card_eq_one.mp b7 with ⟨w,rfl⟩
       have ca:w=d:=by simpa using a
       subst ca
       exact _b2 1 (by omega) ap (card_pos.mp (by omega))
         (fun y hy=>(a0 y hy).1) j (by simpa using p)
     . rcases card_eq_one.mp b8 with ⟨v,rfl⟩
       have cb:v=d:=by simpa using j
       subst cb
       exact _bf (_b2 1 (by omega) ap (card_pos.mp (by omega))
         o a (by simpa [add_comm] using p))
   . have a2:2<= b.card:=by omega
     have ae:2<= c.card:=by omega
     have bb:=_ba (fun y hy=>(a0 y hy).1) (fun y hy=>(a0 y hy).2)
     have q:c.count 2=b.card+(d - f)+1:=by clear * - bb j ap p;omega

     by_cases an:∃ u ∈ b+c,Odd u
     ·
       by_cases h5:∃ w ∈ b,5<= w
       . rcases h5 with ⟨w,ah,hw5⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem ah
         have c8:3<= c.count 2:=by clear * - q a2;omega
         rcases _a0 (m:=c) (v:=2) (k:=2) (by omega) with ⟨c',i⟩
         have aq:2 ∈ c':=count_pos.mp (by
           have:=congrArg (Multiset.count 2) i
           simp only [count_add,Multiset.count_replicate_self] at this;omega)
         have aj:∃ u ∈ ((w - 4)::ₘbr)+c',Odd u:=by
           rcases an with ⟨u,ai,l⟩;rcases mem_add.mp ai with bz|bs
           . rcases mem_cons.mp bz with cf|hub'
             . rw [cf] at l
               exact ⟨w - 4,mem_add.mpr (Or.inl (mem_cons_self _ _)),
                 by rcases l with ⟨m,hm⟩;exact ⟨m - 2,by omega⟩⟩
             . exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),l⟩
           . rw [i] at bs;rcases mem_add.mp bs with h2|huc'
             . have:=(mem_replicate.mp h2).2;rcases l with ⟨m,hm⟩;omega
             . exact ⟨u,mem_add.mpr (Or.inr huc'),l⟩
         have af:(((w - 4)::ₘbr)+c').gcd=1:=by rcases aj with ⟨u,b9,ba⟩;exact _al (mem_add.mpr (Or.inr aq)) b9 ba
         have e:c'.card+2=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
         have s:c'.sum+4=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
         have be:=_au (((w - 4)::ₘbr).card+c'.card) (d:=d - 4) rfl
           (by simp) (_an aq)
           (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
           (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
           (by rw [sum_cons] at a ⊢;omega) (by omega)
           (by rw [af,one_mul,card_cons] at *;clear * - p e ap s;omega)
         rcases _bz with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
         have bf:_aT (d - 4) (f - 4) ((w - 4)::ₘbr) c' :=
           _a5 rfl (by rw [card_cons] at p ⊢;clear * - p e;omega)
             (_ax be)
         have bg:=_af (d:=d - 4) (f:=f - 4)
           (by clear * - p a2 bb q;omega)
           (by clear * - ap p a2 bb q;omega) bf ao a1 a6 a7 a8 a9 aa
         have a3:=_a5 (d':=d) (f':=f) (by omega) (by clear * - p a2 bb q;omega) bg;have bh:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;rw [show w - 4+4=w by omega,add_zero,add_comm c',← bh,← i] at a3;exact a3
       . push Not at h5
         have az:∀ x ∈ b,x<=4:=fun x hx=>by have:=h5 x hx;omega
         have ag:=_bd o az
         have ak:2*b.count 4+b.count 3=b.count 1+2*(d - f)+2+c.count 1:=by clear * - ag a bb j q;omega

         by_cases bd:3<= b.count 3
         . rcases _a0 (m:=b) (v:=3) (k:=3) bd with ⟨br,n⟩
           have cc:4<= c.count 2:=by
             have:3<= b.card:=by clear * - ag bd;omega
             clear * - q this;omega
           rcases _a0 (m:=c) (v:=2) (k:=4) cc with ⟨c',i⟩
           have g:br.card+3=b.card:=by have:=congrArg Multiset.card n;simp only [card_add,card_replicate] at this;omega
           have t:br.sum+9=d:=by have:=congrArg Multiset.sum n;rw [a] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
           have e:c'.card+4=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
           have s:c'.sum+8=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
           have a4:c'≠0:=by intro h0;subst h0;simp at s;omega
           have a5:1<= c'.card:=card_pos.mpr a4
           have af:((1::ₘbr)+c').gcd=1 :=
             _ay (mem_add.mpr (Or.inl (mem_cons_self 1 br)))
           have be:=_au ((1::ₘbr).card+c'.card) (d:=d - 8) rfl
             (by simp) a4
             (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (n ▸ mem_add.mpr (Or.inr hx'))))
             (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
             (by rw [sum_cons];omega) (by omega)
             (by rw [af,one_mul,card_cons];clear * - p g e ap t;omega)
           rcases _cp with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
           have bf:_aT (d - 8) (f - 8) (1::ₘbr) c' :=
             _a5 rfl (by rw [card_cons];clear * - p g e;omega)
               (_ax be)
           have bg:=_af (d:=d - 8) (f:=f - 8)
             (by clear * - p g e a5;omega)
             (by clear * - ap p g e t;omega) bf ao a1 a6 a7 a8 a9 aa
           have a3:=_a5 (d':=d) (f':=f) (by omega)
             (by clear * - p g e a5;omega) bg
           have bi:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have bj:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
           rw [show (1+2)::ₘ(br+{3,3})=b by rw [n,bi];simp only [← singleton_add];abel,
             show c'+{2,2,2,2}=c by rw [add_comm,← bj,← i]] at a3
           exact a3

         . by_cases bq:2<= b.count 4
           . rcases _a0 (m:=b) (v:=4) (k:=2) bq with ⟨br,n⟩
             have c8:3<= c.count 2:=by clear * - q a2;omega
             rcases _a0 (m:=c) (v:=2) (k:=3) c8 with ⟨c',i⟩
             have g:br.card+2=b.card:=by have:=congrArg Multiset.card n;simp only [card_add,card_replicate] at this;omega
             have t:br.sum+8=d:=by have:=congrArg Multiset.sum n;rw [a] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have e:c'.card+3=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
             have s:c'.sum+6=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have aj:∃ u ∈ (2::ₘbr)+c',Odd u:=by
               rcases an with ⟨u,ai,l⟩;rcases mem_add.mp ai with bz|bs
               . rw [n] at bz;rcases mem_add.mp bz with h4|hub'
                 . have:=(mem_replicate.mp h4).2;rcases l with ⟨m,hm⟩;omega
                 . exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),l⟩
               . rw [i] at bs;rcases mem_add.mp bs with h2|huc'
                 . have:=(mem_replicate.mp h2).2;rcases l with ⟨m,hm⟩;omega
                 . exact ⟨u,mem_add.mpr (Or.inr huc'),l⟩
             have af:((2::ₘbr)+c').gcd=1:=by
               rcases aj with ⟨u,b9,ba⟩
               exact _al
                 (mem_add.mpr (Or.inl (mem_cons_self 2 br))) b9 ba
             have a4:c'≠0:=by intro h0;subst h0;simp at s;omega
             have a5:1<= c'.card:=card_pos.mpr a4
             have be:=_au ((2::ₘbr).card+c'.card) (d:=d - 6) rfl
               (by simp) a4
               (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (n ▸ mem_add.mpr (Or.inr hx'))))
               (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
               (by rw [sum_cons];omega) (by omega)
               (by rw [af,one_mul,card_cons];clear * - p g e ap t;omega)
             rcases _co with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
             have bf:_aT (d - 6) (f - 6) (2::ₘbr) c' :=
               _a5 rfl (by rw [card_cons];clear * - p g e;omega)
                 (_ax be)
             have bg:=_af (d:=d - 6) (f:=f - 6)
               (by clear * - p g e a5;omega)
               (by clear * - ap p g e t;omega) bf ao a1 a6 a7 a8 a9 aa
             have a3:=_a5 (d':=d) (f':=f) (by omega)
               (by clear * - p g e a5;omega) bg
             have ar:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have as:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
             rw [show (2+2)::ₘ(br+{4})=b by rw [n,ar];simp only [← singleton_add];abel,
               show c'+{2,2,2}=c by rw [add_comm,← as,← i]] at a3
             exact a3

           . by_cases hs:f< d
             . have hs1:d - f=1:=by clear * - ak bd bq hs;omega
               have bk:b.count 4=1:=by clear * - ak bd bq hs;omega
               have bl:4 ∈ b:=count_pos.mp (by omega);have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega);obtain ⟨br,rfl⟩:=exists_cons_of_mem bl;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
               have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
                 (f:=f - 1) (b:=2::ₘbr) (c:=cr)
                 (by clear * - p a2 ae;omega) (by omega) (by simp)
                 (by rw [card_cons] at ae;omega)
                 (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
                 (fun y hy=>a0 y (mem_cons_of_mem hy))
                 (by rw [sum_cons] at a ⊢;omega)
                 (by rw [sum_cons] at j;omega)
                 (by simp only [card_cons] at p ⊢;omega)
               have a3:=_c2 (d:=d - 2) (f:=f - 1) (by clear * - p a2 ae;omega) (by omega) r;exact _a5 (by rw [sum_cons] at a;omega) (by clear * - p a2 ae;omega) a3
             . have b2:f=d:=by omega
               subst f

               by_cases h2b:2 ∈ b
               . have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega)
                 obtain ⟨br,rfl⟩:=exists_cons_of_mem h2b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
                 have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
                   (f:=d - 2) (b:=br) (c:=cr)
                   (by clear * - p a2 ae;omega) le_rfl
                   (by rw [card_cons] at a2;omega) (by rw [card_cons] at ae;omega)
                   (fun x hx=>o x (mem_cons_of_mem hx))
                   (fun y hy=>a0 y (mem_cons_of_mem hy))
                   (by rw [sum_cons] at a;omega)
                   (by rw [sum_cons] at j;omega)
                   (by rw [card_cons,card_cons] at p;omega)
                 have aq:2 ∈ cr:=count_pos.mp (by
                   have:=count_cons_self 2 cr
                   clear * - q a2 this;omega)
                 obtain ⟨cr',rfl⟩:=exists_cons_of_mem aq;rcases _b1 r with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                 exact _a5 (by rw [sum_cons] at a;omega)
                   (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩

               . by_cases bw:1 ∈ b
                 . have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega)
                   obtain ⟨br,rfl⟩:=exists_cons_of_mem bw;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
                   have r:=ih (d - 1) (by rw [sum_cons] at a;omega)
                     (f:=d - 1) (b:=br) (c:=1::ₘcr)
                     (by clear * - p a2 ae;omega) le_rfl
                     (by rw [card_cons] at a2;omega) (by simp)
                     (fun x hx=>o x (mem_cons_of_mem hx))
                     (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>a0 y (mem_cons_of_mem hy')))
                     (by rw [sum_cons] at a;omega)
                     (by rw [sum_cons] at j ⊢;omega)
                     (by simp only [card_cons] at p ⊢;omega)
                   rcases _bK (d:=d - 1) (f:=d - 1) (by clear * - p a2 ae;omega) le_rfl r with
                     ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                   exact _a5 (by rw [sum_cons] at a;omega)
                     (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩

                 . by_cases bx:1 ∈ c
                   . have bk:b.count 4=1:=by have bc:b.count 1=0:=count_eq_zero.mpr bw;have au:1<= c.count 1:=count_pos.mpr bx;clear * - ak bd bq bc au;omega
                     have bl:4 ∈ b:=count_pos.mp (by omega);obtain ⟨br,rfl⟩:=exists_cons_of_mem bl;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bx
                     have r:=ih (d - 1) (by rw [sum_cons] at a;omega)
                       (f:=d - 1) (b:=3::ₘbr) (c:=cr)
                       (by clear * - p a2 ae;omega) le_rfl
                       (by simp) (by rw [card_cons] at ae;omega)
                       (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
                       (fun y hy=>a0 y (mem_cons_of_mem hy))
                       (by rw [sum_cons] at a ⊢;omega)
                       (by rw [sum_cons] at j;omega)
                       (by simp only [card_cons] at p ⊢;omega)
                     rcases _bJ (_bK (d:=d - 1) (f:=d - 1) (by clear * - p a2 ae;omega) le_rfl (_bf r)) with
                       ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                     exact _a5 (by rw [sum_cons] at a;omega)
                       (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩

                   . have bc:b.count 1=0:=count_eq_zero.mpr bw;have c0:b.count 2=0:=count_eq_zero.mpr h2b;have b3:c.count 1=0:=count_eq_zero.mpr bx
                     have al:b.count 3=2:=by clear * - ak ag a2 bc c0 b3 bd bq;omega
                     have b0:b.count 4=0:=by clear * - ak bc b3 al;omega
                     have c1:d=6:=by clear * - ag a bc c0 al b0;omega
                     have bm:b={3,3}:=by
                       have b4:∀ x ∈ b,x=3:=fun x hx=>by
                         have h1:=o x hx;have h4:=az x hx;have cd:x≠1:=fun h=>bw (h ▸ hx);have c9:x≠2:=fun h=>h2b (h ▸ hx)
                         have hn4:x≠4:=fun h=>by
                           have:=count_pos.mpr (h ▸ hx);omega
                         omega
                       rw [_l b4,show b.card=2 by clear * - ag bc c0 al b0;omega];rfl
                     have bn:c={2,2,2}:=by
                       have b4:∀ y ∈ c,y=2:=fun y hy=>by
                         have:=a0 y hy;have cd:y≠1:=fun h=>bx (h ▸ hy);omega
                       rw [_l b4,show c.card=3 by clear * - bb j b3 c1;omega];rfl
                     rcases _bJ _cN with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩;exact _a5 c1.symm c1.symm ⟨x,y,z,ad,av,aw,bm.symm ▸ ax,bn.symm ▸ ay⟩

     . push Not at an
       have ab:∀ x ∈ b,Even x:=fun x hx =>
         Nat.not_odd_iff_even.mp (an x (mem_add.mpr (Or.inl hx)))
       have ac:∀ y ∈ c,y=2:=fun y hy=>by
         have c2:=Nat.not_odd_iff_even.mp (an y (mem_add.mpr (Or.inr hy)));have:=a0 y hy;rcases c2 with ⟨m,hm⟩;omega
       have am:∀ x ∈ b,2<= x:=fun x hx=>by
         have:=o x hx;rcases ab x hx with ⟨m,hm⟩;omega
       have bl:∃ w ∈ b,4<= w:=by
         by_contra hno;push Not at hno
         have h2b:∀ x ∈ b,x=2:=fun x hx=>by
           have:=am x hx;have:=hno x hx;rcases ab x hx with ⟨m,hm⟩;omega
         have ce:b.sum=2*b.card:=by rw [_l h2b];simp [mul_comm]
         have b5:c.sum=2*c.card:=by rw [_l ac];simp [mul_comm]
         clear * - ce b5 a j ap p;omega
       rcases bl with ⟨w,ah,cg⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem ah
       have b1:2 ∈ c:=by
         have bo:c≠0:=card_pos.mp (by omega)
         rcases exists_mem_of_ne_zero bo with ⟨y,hy⟩;exact ac y hy ▸ hy
       obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
       by_cases hs:f< d
       . have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
           (f:=f - 1) (b:=(w - 2)::ₘbr) (c:=cr)
           (by clear * - p a2 ae;omega) (by omega) (by simp) (by rw [card_cons] at ae;omega)
           (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
           (fun y hy=>a0 y (mem_cons_of_mem hy))
           (by rw [sum_cons] at a ⊢;omega)
           (by rw [sum_cons] at j;omega)
           (by simp only [card_cons] at p ⊢;omega)
         have a3:=_c2 (d:=d - 2) (f:=f - 1) (by clear * - p a2 ae;omega) (by omega) r
         have bp:_aT d f ((w - 2+2)::ₘbr) (2::ₘcr) :=
           _a5 (by rw [sum_cons] at a;omega) (by clear * - p a2 ae;omega) a3
         rwa [show w - 2+2=w by omega] at bp
       . have b2:f=d:=by omega
         subst f

         have c3:2 ∈ br:=by
           by_contra c9
           have c4:∀ x ∈ br,4<= x:=fun x hx=>by
             have:=am x (mem_cons_of_mem hx);have c2:=ab x (mem_cons_of_mem hx);have hne:x≠2:=fun h=>c9 (h ▸ hx);rcases c2 with ⟨m,hm⟩;omega
           have c5:=_k c4
           have b5:(2::ₘcr).sum=2*(2::ₘcr).card:=by rw [_l ac];simp;omega
           rw [sum_cons] at a;rw [card_cons] at p a2;clear * - c5 a b5 j p a2 cg;omega
         obtain ⟨br',rfl⟩:=exists_cons_of_mem c3
         have c6:2 ∈ cr:=by
           have b6:cr≠0:=card_pos.mp (by rw [card_cons] at ae;omega)
           rcases exists_mem_of_ne_zero b6 with ⟨y,hy⟩;exact ac y (mem_cons_of_mem hy) ▸ hy
         obtain ⟨cr',rfl⟩:=exists_cons_of_mem c6
         have r:=ih (d - 2) (by rw [sum_cons,sum_cons] at a;omega)
           (f:=d - 2) (b:=w::ₘbr') (c:=2::ₘcr')
           (by clear * - p a2 ae;omega) le_rfl (by simp) (by simp)
           (fun x hx=>by
             rcases mem_cons.mp hx with rfl|hx'
             . omega
             . exact o x (mem_cons_of_mem (mem_cons_of_mem hx')))
           (fun y hy=>a0 y (mem_cons_of_mem hy))
           (by simp only [sum_cons] at a ⊢;omega)
           (by simp only [sum_cons] at j ⊢;omega)
           (by simp only [card_cons] at p ⊢;omega)
         rcases _b1 r with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
         exact _a5 (by rw [sum_cons,sum_cons] at a;omega)
           (by rw [sum_cons,sum_cons] at a;omega)
           ⟨x,y,z,ad,av,aw,by rw [ax,cons_swap],ay⟩
private lemma _bF (h:ℕ):∀ {d f:ℕ} {b c:Multiset ℕ}, 1<= h->2<= f-> f<= d-> b≠0-> c≠0->(∀ x ∈ b,1<= x)->(∀ y ∈ c,1<= y)-> b.sum=d-> c.sum=d-> b.card+c.card+2*h=f+1-> _aT d f b c:=by
 induction h with
 | zero=>intro _ _ _ _ hh;omega
 | succ h ih =>
   intro d f b c _ d4 al d5 d6 r s n p aq
   by_cases c3:b.card=1\/c.card=1
   . rcases c3 with dk|dl
     . rcases card_eq_one.mp dk with ⟨w,rfl⟩
       have d8:w=d:=by simpa using n
       subst d8;exact _b2 (h+1) (by omega) al d6 s p (by simpa using aq)
     . rcases card_eq_one.mp dl with ⟨v,rfl⟩
       have d9:v=d:=by simpa using p
       subst d9;exact _bf (_b2 (h+1) (by omega) al d5 r n (by simpa [add_comm] using aq))
   . have cd:2<= b.card:=by have:=card_pos.mpr d5;omega
     have ce:2<= c.card:=by have:=card_pos.mpr d6;omega
     by_cases dh:h=0
     . subst dh
       by_cases aa:(∃ w ∈ b,3<= w)/\(∃ v ∈ c,3<= v)
       ·
         by_cases b5:2 ∣ (b+c).gcd
         . rcases aa with ⟨⟨w,an,dm⟩,⟨v,bj,dn⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem an;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bj
           have ac:∀ x ∈ (w::ₘbr)+(v::ₘcr),2 ∣ x:=fun x hx =>
             b5.trans (gcd_dvd hx)
           have hw4:4<= w:=by rcases ac w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩;omega
           have hv4:4<= v:=by rcases ac v (mem_add.mpr (Or.inr (mem_cons_self _ _))) with ⟨m,hm⟩;omega
           have hs1:f< d:=by
             have cf:∀ x ∈ br+cr,2<= x:=fun x hx=>by
               have ag:x ∈ (w::ₘbr)+(v::ₘcr):=by
                 rcases mem_add.mp hx with h|h
                 . exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 . exact mem_add.mpr (Or.inr (mem_cons_of_mem h))
               rcases ac x ag with ⟨m,hm⟩
               have bo:1<= x:=by
                 rcases mem_add.mp ag with h|h
                 . exact r x h
                 . exact s x h
               omega
             have cg:=_k cf;rw [sum_add,card_add] at cg;rw [sum_cons] at n p;rw [card_cons,card_cons] at aq;omega
           set B0:=(w - 3)::ₘbr;set C0:=(v - 3)::ₘcr;set g0:=(B0+C0).gcd
           have ar:Odd g0:=by
             have ch:g0 ∣ w - 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
             have b9:Odd (w - 3):=by
               rcases ac w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩
               exact ⟨m - 2,by omega⟩
             exact Odd.of_dvd_nat b9 ch
           have ba:g0*(B0.card+C0.card - 1)<= d - 3:=by
             have bp:Nat.Coprime 2 g0:=by rcases ar with ⟨m,hm⟩;rw [hm,Nat.coprime_two_left];exact ⟨m,rfl⟩
             have aj:∀ x ∈ br+cr,2*g0<= x:=fun x hx=>by
               have da:2 ∣ x:=ac x (by
                 rcases mem_add.mp hx with h|h
                 . exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 . exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
               have db:g0 ∣ x:=gcd_dvd (by
                 rcases mem_add.mp hx with h|h
                 . exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 . exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
               have bq:0< x:=by
                 rcases mem_add.mp hx with h|h
                 . exact r x (mem_cons_of_mem h)
                 . exact s x (mem_cons_of_mem h)
               exact _aS bq (bp.mul_dvd_of_dvd_of_dvd da db)
             have a9:=_k aj
             have d0:g0<= w - 3:=_aS (by omega)
               (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
             have d1:g0<= v - 3:=_aS (by omega)
               (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
             have bb:g0+3<= w:=by omega
             have bc:g0+3<= v:=by omega
             rw [sum_add] at a9;rw [sum_cons] at n p;simp only [B0,C0,card_cons,card_add] at a9 ⊢
             have ci:2*(g0*(br.card+cr.card+1)+3)<=2*d:=by nlinarith only [a9,bb,bc,n,p]
             rw [show br.card+1+(cr.card+1) - 1=br.card+cr.card+1 by omega];omega
           have cj:=_au (B0.card+C0.card) (d:=d - 3) rfl
             (by simp [B0]) (by simp [C0])
             (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>r x (mem_cons_of_mem ag)))
             (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>s y (mem_cons_of_mem hy')))
             (by simp [B0];rw [sum_cons] at n;omega)
             (by simp [C0];rw [sum_cons] at p;omega) ba
           have ck:_aT (d - 3) (f - 2) B0 C0 :=
             _a5 rfl (by simp only [B0,C0,card_cons] at *;omega) (_ax cj)
           have h1:=_aC (d:=d - 3) (f:=f - 2) (by omega) (by omega) ck;have h2:=_bj 1 (d:=d - 3+2) (f:=f - 2+2) (by omega) h1
           rcases h2 with ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
           exact _a5 (by omega) (by omega)
             ⟨x,y,z,ao,c6,c7,by rwa [show w - 3+2+1=w by omega] at bk,
               by rwa [show v - 3+2+1=v by omega] at bl⟩
         ·
           have as:(∃ u ∈ b,Odd u)\/(∃ u ∈ c,Odd u):=by
             by_contra hno;push Not at hno
             apply b5;rw [Multiset.dvd_gcd];intro x hx;rcases mem_add.mp hx with h|h
             . rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
             . rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
           have b3:∀ (X Y:Multiset ℕ),2<= X.card->2<= Y.card ->
               (∀ x ∈ X,1<= x)->(∀ y ∈ Y,1<= y)-> X.sum=d-> Y.sum=d ->
               X.card+Y.card+2=f+1 ->
               (∃ w ∈ X,3<= w)->(∃ v ∈ Y,3<= v)->(∃ u ∈ X,Odd u) ->
               _aT d f X Y:=by
             intro X Y ab di b6 d7 b7 b2 g ⟨wX,hwX_m,hwX3⟩ ⟨vY,hvY_m,hvY3⟩ ⟨u,hu_m,hu_odd⟩;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem hvY_m;set Y0:=(vY - 2)::ₘYr
             have j:∀ (w0:ℕ) (Xr:Multiset ℕ),X=w0::ₘXr->3<= w0 ->
                 (((w0 - 2)::ₘXr)+Y0).gcd*(X.card+(vY::ₘYr).card - 1)<= d - 2 ->
                 _aT d f X (vY::ₘYr):=by
               intro w0 Xr l hw03 dj
               have cj:=_au (((w0 - 2)::ₘXr).card+Y0.card) (d:=d - 2) rfl
                 (by simp) (by simp [Y0])
                 (fun x hx=>by
                   rcases mem_cons.mp hx with rfl|ag;· omega
                   . exact b6 x (l ▸ mem_cons_of_mem ag))
                 (fun y hy=>by
                   rcases mem_cons.mp hy with rfl|hy';· omega
                   . exact d7 y (mem_cons_of_mem hy'))
                 (by rw [l,sum_cons] at b7;simp;omega)
                 (by rw [sum_cons] at b2;simp [Y0];omega)
                 (by simpa [l,Y0] using dj)
               have ck:_aT (d - 2) (f - 2) ((w0 - 2)::ₘXr) Y0 :=
                 _a5 rfl (by simp only [Y0,card_cons] at *;rw [l,card_cons] at g;omega)
                   (_ax cj)
               rcases _aC (d:=d - 2) (f:=f - 2) (by omega) (by omega) ck with
                 ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
               have cl:d - 2+2=d:=by rw [sum_cons] at b2;omega
               have bd:f - 2+2=f:=by omega
               rw [show w0 - 2+2=w0 by omega,← l] at bk;rw [show vY - 2+2=vY by omega] at bl;exact _a5 cl bd ⟨x,y,z,ao,c6,c7,bk,bl⟩
             by_cases cy:1 ∈ X
             . obtain ⟨Xr,l⟩:=exists_cons_of_mem hwX_m
               have cm:1 ∈ Xr:=by
                 rw [l] at cy
                 exact (mem_cons.mp cy).elim (fun h=>by omega) (fun h=>h)
               have bs:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                 _ay (mem_add.mpr (Or.inl (mem_cons_of_mem cm)))
               exact j wX Xr l hwX3 (by rw [bs,one_mul];omega)
             . by_cases cz:2 ∈ X
               . obtain ⟨Xr,l⟩:=exists_cons_of_mem hwX_m
                 have cn:2 ∈ Xr:=by
                   rw [l] at cz
                   exact (mem_cons.mp cz).elim (fun h=>by omega) (fun h=>h)
                 have au:∃ z ∈ (wX - 2)::ₘXr,Odd z:=by
                   rw [l] at hu_m;rcases mem_cons.mp hu_m with dp|hu'
                   . rw [dp] at hu_odd
                     exact ⟨wX - 2,mem_cons_self _ _,by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩⟩
                   . exact ⟨u,mem_cons_of_mem hu',hu_odd⟩
                 rcases au with ⟨z0,c8,c9⟩
                 have bs:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                   _al
                     (mem_add.mpr (Or.inl (mem_cons_of_mem cn)))
                     (mem_add.mpr (Or.inl c8)) c9
                 exact j wX Xr l hwX3 (by rw [bs,one_mul];omega)
               . have ak:∀ x ∈ X,3<= x:=fun x hx=>by
                   have:=b6 x hx;have hn1:x≠1:=fun h=>cy (h ▸ hx);have hn2:x≠2:=fun h=>cz (h ▸ hx);omega
                 obtain ⟨Xr,l⟩:=exists_cons_of_mem hu_m;have co:3<= u:=ak u hu_m
                 by_cases bi:u=3
                 . have bs:(((u - 2)::ₘXr)+Y0).gcd=1 :=
                     _ay (by rw [bi];exact mem_add.mpr (Or.inl (mem_cons_self 1 Xr)))
                   exact j u Xr l co (by rw [bs,one_mul];omega)
                 . have be:Xr≠0:=card_pos.mp (by rw [l,card_cons] at ab;omega)
                   rcases exists_mem_of_ne_zero be with ⟨w2,b8⟩;have bt:3<= w2:=ak w2 (l ▸ mem_cons_of_mem b8);obtain ⟨R,rfl⟩:=exists_cons_of_mem b8;set g1:=(((u - 2)::ₘw2::ₘR)+Y0).gcd;set g2:=(((w2 - 2)::ₘu::ₘR)+Y0).gcd
                   have cp:Nat.Coprime g1 g2:=by
                     rw [Nat.coprime_iff_gcd_eq_one];set k:=Nat.gcd g1 g2;have dc:k ∣ g1:=Nat.gcd_dvd_left g1 g2;have cq:k ∣ g2:=Nat.gcd_dvd_right g1 g2;have cs:k ∣ u - 2:=dc.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))));have bu:k ∣ u:=cq.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                     have av:k ∣ 2:=by rw [show 2=u - (u - 2) by omega];exact Nat.dvd_sub bu cs
                     have bf:Odd k:=Odd.of_dvd_nat hu_odd bu;have d2:k<=2:=Nat.le_of_dvd (by decide) av
                     rcases bf with ⟨m,hm⟩;omega
                   by_cases c4:g1=1
                   . exact j u (w2::ₘR) l co (by change g1*_<= _;rw [c4,one_mul];omega)
                   . by_cases c5:g2=1
                     . exact j w2 (u::ₘR) (by rw [l,cons_swap]) bt
                         (by change g2*_<= _;rw [c5,one_mul];omega)
                     . have aw:Odd g1:=Odd.of_dvd_nat (by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                       have ax:Odd g2:=Odd.of_dvd_nat hu_odd
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                       have d3:3<= g1:=by rcases aw with ⟨m,hm⟩;omega
                       have bv:3<= g2:=by rcases ax with ⟨m,hm⟩;omega
                       have bg:∀ x ∈ R+Y0,g1*g2<= x:=fun x hx=>by
                         have h1:g1 ∣ x:=gcd_dvd (by
                           rcases mem_add.mp hx with h|h
                           . exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                           . exact mem_add.mpr (Or.inr h))
                         have h2:g2 ∣ x:=gcd_dvd (by
                           rcases mem_add.mp hx with h|h
                           . exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                           . exact mem_add.mpr (Or.inr h))
                         have bo:0< x:=by
                           rcases mem_add.mp hx with h|h
                           . exact b6 x (l ▸ mem_cons_of_mem (mem_cons_of_mem h))
                           . rcases mem_cons.mp h with rfl|hy';· omega
                             . exact d7 x (mem_cons_of_mem hy')
                         exact _aS bo (cp.mul_dvd_of_dvd_of_dvd h1 h2)
                       have ah:=_k bg
                       have ct:g1<= u - 2:=_aS (by omega)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                       have bh:g1<= w2:=_aS (by omega)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                       rw [sum_add,card_add] at ah;rw [l,sum_cons,sum_cons] at b7;rw [sum_cons] at b2
                       have cu:Y0.sum+2=d:=by simp [Y0];omega
                       have cv:Y0.card=(vY::ₘYr).card:=by simp [Y0]
                       have ay:g1+2<= u:=by omega
                       rw [l,card_cons,card_cons] at ab
                       have dd:3*g1<= g1*g2:=by rw [mul_comm 3 g1];exact Nat.mul_le_mul_left g1 bv
                       have bw:(R.card+Y0.card)*(3*g1)<= R.sum+Y0.sum :=
                         le_trans (Nat.mul_le_mul_left _ dd) ah
                       have ci:2*(g1*(R.card+Y0.card+1)+2)<=2*d:=by nlinarith only [bw,ay,bh,b7,cu]
                       have cw:g1*(R.card+1+1+(vY::ₘYr).card - 1)<= d - 2:=by
                         rw [← cv,show R.card+1+1+Y0.card - 1=R.card+Y0.card+1 by omega];omega
                       exact j u (w2::ₘR) l co (by
                         change g1*(X.card+(vY::ₘYr).card - 1)<= d - 2
                         rw [l,card_cons,card_cons];exact cw)
           rcases as with bm|bn
           . exact b3 b c cd ce r s n p aq aa.1 aa.2 bm
           . exact _bf (b3 c b ce cd s r p n (by omega) aa.2 aa.1 bn)
       ·
         by_cases a3:∀ y ∈ c,y<=2
         . exact _cb d d4 al (by omega) (by omega) r
             (fun y hy=>⟨s y hy,a3 y hy⟩) n p aq
         . have ae:∀ x ∈ b,x<=2:=by
             intro x hx;by_contra hgt;apply a3;intro y hy;by_contra hgt2
             exact aa ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
           exact _bf (_cb d d4 al (by omega) (by omega) s
             (fun x hx=>⟨r x hx,ae x hx⟩) p n (by omega))
     ·
       have a0:1<= h:=by omega
       by_cases aa:(∃ w ∈ b,3<= w)/\(∃ v ∈ c,3<= v)
       . rcases aa with ⟨⟨w,an,dm⟩,⟨v,bj,dn⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem an;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bj
         have a1:=ih (d:=d - 2) (f:=f - 2) (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
           a0 (by rw [card_cons,card_cons] at aq;omega)
           (by omega) (by simp) (by simp)
           (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>r x (mem_cons_of_mem ag)))
           (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>s y (mem_cons_of_mem hy')))
           (by rw [sum_cons] at n ⊢;omega)
           (by rw [sum_cons] at p ⊢;omega)
           (by rw [card_cons,card_cons] at aq ⊢;omega)
         rcases _aC (d:=d - 2) (f:=f - 2) (by rw [card_cons,card_cons] at aq;omega) (by omega) a1 with
           ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
         have cl:d - 2+2=d:=by rw [sum_cons] at n;omega
         have bd:f - 2+2=f:=by rw [card_cons,card_cons] at aq;omega
         rw [show w - 2+2=w by omega] at bk;rw [show v - 2+2=v by omega] at bl;exact _a5 cl bd ⟨x,y,z,ao,c6,c7,bk,bl⟩
       ·
         have b4:∀ (X Y:Multiset ℕ),2<= X.card->2<= Y.card ->
             (∀ x ∈ X,1<= x)->(∀ y ∈ Y,1<= y/\y<=2)-> X.sum=d-> Y.sum=d ->
             X.card+Y.card+2*(h+1)=f+1-> _aT d f X Y:=by
           intro X Y ab di b6 am b7 b2 g;have o:=_ba (fun y hy=>(am y hy).1) (fun y hy=>(am y hy).2)
           have e:Y.count 2=X.card+(d - f)+2*h+1:=by clear * - o b2 al g;omega
           by_cases h5:∃ w ∈ X,5<= w
           . rcases h5 with ⟨w,an,hw5⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem an
             have cq:2<= Y.count 2:=by clear * - e ab a0;omega
             rcases _a0 (m:=Y) (v:=2) (k:=2) cq with ⟨Y',i⟩
             have a:Y'.card+2=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
             have ai:Y'.sum+4=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have a1:=ih (d:=d - 4) (f:=f - 4) (b:=(w - 4)::ₘXr) (c:=Y')
               a0 (by clear * - g ab a e o a0;omega)
               (by clear * - al g ab a e o a0;omega)
               (by simp) (card_pos.mp (by clear * - a e o ab a0;omega))
               (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (mem_cons_of_mem ag)))
               (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
               (by rw [sum_cons] at b7 ⊢;omega) (by omega)
               (by rw [card_cons] at g ⊢;clear * - g a;omega)
             rcases _bz with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
             have bx:=_af (d:=d - 4) (f:=f - 4)
               (by clear * - g ab a e o a0;omega)
               (by clear * - al g ab a e o a0;omega) a1 ap t a4 a5 a6 a7 a8
             have ad:=_a5 (d':=d) (f':=f) (by omega) (by clear * - g ab a e o a0;omega) bx;have bz:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;rw [show w - 4+4=w by omega,add_zero,add_comm Y',← bz,← i] at ad;exact ad
           . push Not at h5
             have c0:∀ x ∈ X,x<=4:=fun x hx=>by have:=h5 x hx;omega
             have af:=_bd b6 c0
             have cx:2*X.count 4+X.count 3=X.count 1+2*(d - f)+4*h+2+Y.count 1:=by clear * - af b7 o b2 e;omega
             by_cases ak:3<= X.count 3
             . rcases _a0 (m:=X) (v:=3) (k:=3) ak with ⟨Xr,q⟩
               have de:4<= Y.count 2:=by clear * - e ab a0;omega
               rcases _a0 (m:=Y) (v:=2) (k:=4) de with ⟨Y',i⟩
               have a2:Xr.card+3=X.card:=by have:=congrArg Multiset.card q;simp only [card_add,card_replicate] at this;omega
               have az:Xr.sum+9=d:=by have:=congrArg Multiset.sum q;rw [b7] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have a:Y'.card+4=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
               have ai:Y'.sum+8=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have a1:=ih (d:=d - 8) (f:=f - 8) (b:=1::ₘXr) (c:=Y')
                 a0 (by clear * - g af ak o e a0;omega)
                 (by clear * - al g af ak o e a0;omega)
                 (by simp) (card_pos.mp (by clear * - a e o af ak a0;omega))
                 (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (q ▸ mem_add.mpr (Or.inr ag))))
                 (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
                 (by rw [sum_cons];omega) (by omega)
                 (by rw [card_cons];clear * - g a2 a;omega)
               rcases _cp with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
               have bx:=_af (d:=d - 8) (f:=f - 8)
                 (by clear * - g af ak o e a0;omega)
                 (by clear * - al g af ak o e a0;omega) a1 ap t a4 a5 a6 a7 a8
               have ad:=_a5 (d':=d) (f':=f) (by omega) (by clear * - g af ak o e a0;omega) bx;have c1:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have c2:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
               rw [show (1+2)::ₘ(Xr+{3,3})=X by rw [q,c1];simp only [← singleton_add];abel,
                 show Y'+{2,2,2,2}=Y by rw [add_comm,← c2,← i]] at ad
               exact ad
             . have df:2<= X.count 4:=by clear * - cx ak a0;omega
               rcases _a0 (m:=X) (v:=4) (k:=2) df with ⟨Xr,q⟩
               have dg:3<= Y.count 2:=by clear * - e ab a0;omega
               rcases _a0 (m:=Y) (v:=2) (k:=3) dg with ⟨Y',i⟩
               have a2:Xr.card+2=X.card:=by have:=congrArg Multiset.card q;simp only [card_add,card_replicate] at this;omega
               have az:Xr.sum+8=d:=by have:=congrArg Multiset.sum q;rw [b7] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have a:Y'.card+3=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
               have ai:Y'.sum+6=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have a1:=ih (d:=d - 6) (f:=f - 6) (b:=2::ₘXr) (c:=Y')
                 a0 (by clear * - g ab o e a0;omega)
                 (by clear * - al g ab o e a0;omega)
                 (by simp) (card_pos.mp (by clear * - a e o ab a0;omega))
                 (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (q ▸ mem_add.mpr (Or.inr ag))))
                 (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
                 (by rw [sum_cons];omega) (by omega)
                 (by rw [card_cons];clear * - g a2 a;omega)
               rcases _co with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
               have bx:=_af (d:=d - 6) (f:=f - 6)
                 (by clear * - g ab o e a0;omega)
                 (by clear * - al g ab o e a0;omega) a1 ap t a4 a5 a6 a7 a8
               have ad:=_a5 (d':=d) (f':=f) (by omega) (by clear * - g ab o e a0;omega) bx;have b0:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have b1:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
               rw [show (2+2)::ₘ(Xr+{4})=X by rw [q,b0];simp only [← singleton_add];abel,
                 show Y'+{2,2,2}=Y by rw [add_comm,← b1,← i]] at ad
               exact ad
         by_cases a3:∀ y ∈ c,y<=2
         . exact b4 b c cd ce r (fun y hy=>⟨s y hy,a3 y hy⟩) n p aq
         . have ae:∀ x ∈ b,x<=2:=by
             intro x hx;by_contra hgt;apply a3;intro y hy;by_contra hgt2
             exact aa ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
           exact _bf (b4 c b ce cd s (fun x hx=>⟨r x hx,ae x hx⟩) p n (by omega))
private lemma _C {d:ℕ} (p:Perm (Fin d)) (L:List (List (Fin d))) (hp:p=_u L) (a:∀ l ∈ L,l.Nodup) (c:∀ l ∈ L,2<= l.length) (b:L.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2)):fullCycleType p=(L.map List.length:Multiset ℕ) + Multiset.replicate (d - (L.map List.length).sum) 1:=by subst hp;simp only [fullCycleType,_U L a c b,Multiset.sum_coe]
private lemma _aR {d:ℕ} (x:Perm (Fin d)) (fx:Fin d-> Fin d) (e:∀ v:Fin d,x v=fx v) (u:Fin d) (r:ℕ) (hr:0< r) (j:(fx^[r]) u=u) (l:∀ k:Fin r,0< k.val->(fx^[k.val]) u≠ u):oL x u=r/\_G x u=Finset.univ.image (fun k:Fin r=>(x^[k.val]) u):=by
 have c:∀ n v,(x^[n]) v=(fx^[n]) v:=by
   intro n;induction n with
   | zero=>intro _;rfl
   | succ n ih=>intro v;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact e _
 have g:(x^[r]) u=u:=by rw [c];exact j
 have f:∀ k:Fin r,0< k.val->(x^[k.val]) u≠ u:=fun k hk=>by rw [c];exact l k hk
 have o:Function.Injective (fun k:Fin r=>(x^[k.val]) u):=by
   intro a b t
   by_contra hne
   rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with s|s
   . have h1:(x^[b.val - a.val]) ((x^[a.val]) u)=(x^[a.val]) u:=by rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt s)];exact t.symm
     have h2:(x^[a.val]) ((x^[b.val - a.val]) u)=(x^[a.val]) u:=by rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact f ⟨b.val - a.val,by omega⟩ (show 0< b.val - a.val by omega)
       ((x.bijective.iterate a.val).1 h2)
   . have h1:(x^[a.val - b.val]) ((x^[b.val]) u)=(x^[b.val]) u:=by rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt s)];exact t
     have h2:(x^[b.val]) ((x^[a.val - b.val]) u)=(x^[b.val]) u:=by rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact f ⟨a.val - b.val,by omega⟩ (show 0< a.val - b.val by omega)
       ((x.bijective.iterate b.val).1 h2)
 have h:_G x u=Finset.univ.image (fun k:Fin r=>(x^[k.val]) u):=by
   ext v;simp only [_q,mem_image,mem_univ,true_and]
   constructor
   . intro hv;obtain ⟨n,rfl⟩:=hv.exists_nat_pow_eq;refine ⟨⟨n % r,Nat.mod_lt n hr⟩,?_⟩
     have p:∀ m:ℕ,(x ^ (r*m)) u=u:=by
       have i:(x ^ r) u=u:=by rw [Equiv.Perm.coe_pow];exact g
       intro m;induction m with
       | zero=>simp
       | succ k ih=>rw [Nat.mul_succ,pow_add,mul_apply,i,ih]
     have q:n=n % r+r*(n / r):=(Nat.mod_add_div n r).symm
     conv_rhs=>rw [q,pow_add,mul_apply,p]
     rw [Equiv.Perm.coe_pow]
   . rintro ⟨k,rfl⟩
     exact ⟨(k.val : ℤ),by rw [zpow_natCast,Equiv.Perm.coe_pow]⟩
 exact ⟨by rw [oL,h,card_image_of_injective _ o,card_univ,Fintype.card_fin],h⟩
private lemma _bQ {d:ℕ} (hd:0< d) (x y z:Perm (Fin d)) (fy fz fx:Fin d-> Fin d) (paths:Fin d-> List Bool) (a:∀ v:Fin d,y v=fy v) (b:∀ v:Fin d,z v=fz v) (f:∀ v:Fin d,x v=fx v) (k:∀ v:Fin d,fy (fz (fx v))=v) (c:∀ v:Fin d,_aO fy fz (paths v) ⟨0,hd⟩=v):x*y*z=1/\Transitive x y z:=by
 have e:(y*z)*x=1:=Equiv.ext fun v=>by
   change y (z (x v))=v;rw [f,b,a];exact k v
 have l:x*y*z=1:=by have g:x=(y*z)⁻¹ := eq_inv_of_mul_eq_one_right e;rw [g,mul_assoc,inv_mul_cancel]
 refine ⟨l,?_⟩;rw [_F l];let h:Fin d:=⟨0,hd⟩;intro i j
 have n:_aK y z (paths i) h=i:=by rw [_bt,_bi y z fy fz a b];exact c i
 have o:_aK y z (paths j) h=j:=by rw [_bt,_bi y z fy fz a b];exact c j
 refine ⟨_aK y z (paths j)*(_aK y z (paths i))⁻¹, Subgroup.mul_mem _ (_cn y z (paths j)) (Subgroup.inv_mem _ (_cn y z (paths i))),?_⟩
 change _aK y z (paths j) ((_aK y z (paths i))⁻¹ i)=j
 have m:(_aK y z (paths i))⁻¹ i=h :=
   ((_aK y z (paths i)).symm_apply_eq).mpr n.symm
 rw [m,o]
private def e2 (m:Multiset ℕ):ℕ := (m.map (fun x=>x - 2)).sum
private lemma _br {α : Type*} {x : α} {s t:Multiset α} (h:x::ₘs=x::ₘt):s=t:=by
 have h':{x}+s={x}+t:=by simpa only [singleton_add] using h
 exact add_left_cancel h'
private def _d1 (d f:ℕ) (B C:Multiset ℕ) (K:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x*y*z=1/\Transitive x y z /\
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 /\
   fullCycleType y=B/\fullCycleType z=C /\
   oL x u=1/\oL z u=K
private lemma _bE {d:ℕ} (hd:2<= d):_d1 d 1 {d} {d} d:=by
 have:NeZero d:=⟨by omega⟩
 let e0:Fin d:=⟨0,by omega⟩;let y:Perm (Fin d):=finRotate d;let z:Perm (Fin d):=y⁻¹
 have a:∀ k:ℕ,(y ^ k) e0=⟨k % d,Nat.mod_lt k (by omega)⟩:=by
   intro k
   induction k with
   | zero=>exact Fin.ext (by simp [e0])
   | succ k ih =>
     rw [pow_succ',mul_apply,ih];change finRotate d ⟨k % d,Nat.mod_lt k (by omega)⟩=⟨(k+1) % d,Nat.mod_lt _ (by omega)⟩
     have f:(1:Fin d).val=1:=by rw [Fin.val_one' d,Nat.mod_eq_of_lt (by omega:1< d)]
     apply Fin.ext;rw [finRotate_apply,Fin.val_add,f,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
 have c:∀ i:Fin d,y.SameCycle e0 i:=fun i =>
   ⟨(i.val : ℤ),by rw [zpow_natCast,a];exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
 have r:Transitive (1:Perm (Fin d)) y z:=by
   intro i j
   have b:y ∈ Subgroup.closure ({(1:Perm (Fin d)),y,z}:Set (Perm (Fin d))) :=
     subset_closure (by simp)
   have s:(y ^ i.val) e0=i:=by rw [a];exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
   have t:(y ^ j.val) e0=j:=by rw [a];exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
   refine ⟨y ^ j.val*(y ^ i.val)⁻¹, Subgroup.mul_mem _ (pow_mem _ b _) (Subgroup.inv_mem _ (pow_mem _ b _)),?_⟩
   have l:(y ^ i.val)⁻¹ i=e0:=by
     calc (y ^ i.val)⁻¹ i=(y ^ i.val)⁻¹ ((y ^ i.val) e0):=congrArg _ s.symm
       _=e0:=_X _ e0
   rw [mul_apply,l,t]
 have e:oL y e0=d:=by
   have m:_G y e0=Finset.univ:=by ext i;simp [_q,c i]
   rw [oL,m,card_univ,Fintype.card_fin]
 have q:fullCycleType y={d}:=by
   have o:y e0≠ e0:=by
     have h1:=a 1;rw [pow_one] at h1;rw [h1];intro h;have:=congrArg Fin.val h;dsimp [e0] at this;rw [Nat.mod_eq_of_lt (by omega:1< d)] at this;omega
   have g:y.IsCycle:=⟨e0,o,fun i _=>c i⟩
   have u:y.cycleType={d}:=by
     rw [g.cycleType]
     have p:y.support=_G y e0:=by rw [_aw o,g.cycleOf_eq o]
     rw [p];exact congrArg (fun n=>({n}:Multiset ℕ)) e
   rw [fullCycleType,u,Multiset.sum_singleton,Nat.sub_self,Multiset.replicate_zero,add_zero]
 have v:fullCycleType (1:Perm (Fin d))=1::ₘMultiset.replicate (d - 1) 1:=by
   rw [fullCycleType,cycleType_one,sum_zero,Nat.sub_zero,zero_add]
   have:d=(d - 1)+1:=by omega
   conv_lhs=>rw [this,replicate_add,replicate_one,add_comm,singleton_add]
 refine ⟨1,y,z,e0,by simp [z],r,v,q,by rw [show z=y⁻¹ from rfl,_R,q],
   (_S 1 e0).mpr rfl,by rw [show z=y⁻¹ from rfl,_cL,e]⟩
private lemma _y (a b:ℕ):({a,b}:Multiset ℕ)={a}+{b}:=by rw [singleton_add];rfl
private lemma _bc {d:ℕ} (p:Perm (Fin d))
   {e₁ e₂:Fin d} (b6:e₁≠ e₂)
   {k₁ k₂ k₃ k₄:Fin 4}
   (ah:k₁≠ k₂) (ai:k₁≠ k₃) (ar:k₁≠ k₄)
   (aj:k₂≠ k₃) (as:k₂≠ k₄) (au:k₃≠ k₄) :
   let ι : Fin d ↪ Fin (d+4) :=
     ⟨fun i=>finSumFinEquiv (Sum.inl i),fun _ _ h=>Sum.inl.inj (finSumFinEquiv.injective h)⟩
   let b₁:Fin (d+4):=finSumFinEquiv (Sum.inr k₁);let b₂:Fin (d+4):=finSumFinEquiv (Sum.inr k₂);let b₃:Fin (d+4):=finSumFinEquiv (Sum.inr k₃);let b₄:Fin (d+4):=finSumFinEquiv (Sum.inr k₄)
   let p':Perm (Fin (d+4)) :=
     _g p (1:Perm (Fin 4))*swap (ι e₁) b₁*swap (ι e₁) b₂ *
       swap (ι e₂) b₃*swap (ι e₂) b₄
   (p' (ι e₁)=b₂/\p' b₂=b₁/\p' b₁ = ι (p e₁)/\p' (ι e₂)=b₄/\p' b₄=b₃/\p' b₃ = ι (p e₂)/\(∀ v:Fin d,v≠ e₁-> v≠ e₂-> p' (ι v) = ι (p v))) /\
   (¬ p.SameCycle e₁ e₂-> fullCycleType p'+{oL p e₁,oL p e₂}=fullCycleType p+{oL p e₁ + 2,oL p e₂ + 2}/\oL p' (ι e₁)=oL p e₁ + 2/\oL p' (ι e₂)=oL p e₂ + 2/\¬ p'.SameCycle (ι e₁) (ι e₂)) /\
   (p.SameCycle e₁ e₂ ->
     fullCycleType p'+{oL p e₁}=fullCycleType p+{oL p e₁ + 4} /\
     oL p' (ι e₁)=oL p e₁ + 4/\p'.SameCycle (ι e₁) (ι e₂)):=by
 intro ι b₁ b₂ b₃ b₄ p';let g:Perm (Fin (d+4)):=_g p (1:Perm (Fin 4));let l:Perm (Fin (d+4)):=g*swap (ι e₁) b₁;let e:Perm (Fin (d+4)):=l*swap (ι e₁) b₂;let q:Perm (Fin (d+4)):=e*swap (ι e₂) b₃;have a8:p'=q*swap (ι e₂) b₄:=rfl
 have f:∀ (v:Fin d) (k:Fin 4),ι v≠ finSumFinEquiv (Sum.inr k) :=
   fun v k h=>Sum.inl_ne_inr (finSumFinEquiv.injective h)
 have a9 : ι e₁≠ ι e₂:=fun h=>b6 (ι.injective h);have av:b₁≠ b₂:=fun h=>ah (Sum.inr.inj (finSumFinEquiv.injective h));have aw:b₁≠ b₃:=fun h=>ai (Sum.inr.inj (finSumFinEquiv.injective h));have ax:b₁≠ b₄:=fun h=>ar (Sum.inr.inj (finSumFinEquiv.injective h));have ay:b₂≠ b₃:=fun h=>aj (Sum.inr.inj (finSumFinEquiv.injective h));have az:b₂≠ b₄:=fun h=>as (Sum.inr.inj (finSumFinEquiv.injective h));have b0:b₃≠ b₄:=fun h=>au (Sum.inr.inj (finSumFinEquiv.injective h));have a6:∀ v:Fin d,g (ι v) = ι (p v):=fun v=>_aJ p 1 v
 have s:∀ k:Fin 4,g (finSumFinEquiv (Sum.inr k))=finSumFinEquiv (Sum.inr k) :=
   fun k=>by simpa using _a9 p (1:Perm (Fin 4)) k
 have b7:p' (ι e₁)=b₂/\p' b₂=b₁/\p' b₁ = ι (p e₁) /\
     p' (ι e₂)=b₄/\p' b₄=b₃/\p' b₃ = ι (p e₂) /\
     (∀ v:Fin d,v≠ e₁-> v≠ e₂-> p' (ι v) = ι (p v)):=by
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   . simp only [p',mul_apply]
     rw [swap_apply_of_ne_of_ne a9 (f e₁ k₄), swap_apply_of_ne_of_ne a9 (f e₁ k₃), swap_apply_left, swap_apply_of_ne_of_ne (f e₁ k₂).symm av.symm];exact s k₂
   . simp only [p',mul_apply]
     rw [swap_apply_of_ne_of_ne (f e₂ k₂).symm az, swap_apply_of_ne_of_ne (f e₂ k₂).symm ay, swap_apply_right,swap_apply_left];exact s k₁
   . simp only [p',mul_apply]
     rw [swap_apply_of_ne_of_ne (f e₂ k₁).symm ax, swap_apply_of_ne_of_ne (f e₂ k₁).symm aw, swap_apply_of_ne_of_ne (f e₁ k₁).symm av, swap_apply_right];exact a6 e₁
   . simp only [p',mul_apply]
     rw [swap_apply_left, swap_apply_of_ne_of_ne (f e₂ k₄).symm b0.symm, swap_apply_of_ne_of_ne (f e₁ k₄).symm az.symm, swap_apply_of_ne_of_ne (f e₁ k₄).symm ax.symm];exact s k₄
   . simp only [p',mul_apply]
     rw [swap_apply_right,swap_apply_left, swap_apply_of_ne_of_ne (f e₁ k₃).symm ay.symm, swap_apply_of_ne_of_ne (f e₁ k₃).symm aw.symm];exact s k₃
   . simp only [p',mul_apply]
     rw [swap_apply_of_ne_of_ne (f e₂ k₃).symm b0, swap_apply_right, swap_apply_of_ne_of_ne a9.symm (f e₂ k₂), swap_apply_of_ne_of_ne a9.symm (f e₂ k₁)];exact a6 e₂
   . intro v bj bk;have h1 : ι v≠ ι e₁:=fun h=>bj (ι.injective h);have h2 : ι v≠ ι e₂:=fun h=>bk (ι.injective h);simp only [p',mul_apply]
     rw [swap_apply_of_ne_of_ne h2 (f v k₄), swap_apply_of_ne_of_ne h2 (f v k₃), swap_apply_of_ne_of_ne h1 (f v k₂), swap_apply_of_ne_of_ne h1 (f v k₁)];exact a6 v
 have b8:fullCycleType (1:Perm (Fin 4))={1,1,1,1}:=by
   have bi:∀ i:Fin 4,oL (1:Perm (Fin 4)) i=1 :=
     fun i=>(_S (1:Perm (Fin 4)) i).mpr rfl
   have h:=_ac (d:=4) (k:=1) (c:=4)
     (p:=(1:Perm (Fin 4))) (by omega) (by omega) bi
   simpa [replicate_succ] using h
 have bd:fullCycleType g=fullCycleType p+{1,1,1,1}:=by rw [show g=_g p 1 from rfl,_N,b8]
 have a0:∀ v:Fin d,oL g (ι v)=oL p v:=fun v=>_ab p 1 v
 have a1:∀ k:Fin 4,oL g (finSumFinEquiv (Sum.inr k))=1:=fun k=>by
   rw [show g=_g p 1 from rfl,_ag,(_S (1:Perm (Fin 4)) k).mpr rfl]
 have j:∀ (v:Fin d) (k:Fin 4),¬ g.SameCycle (ι v) (finSumFinEquiv (Sum.inr k)) :=
   fun v k=>_A p 1 v k
 have u:∀ (k k':Fin 4),k≠ k' ->
     ¬ g.SameCycle (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr k')):=fun k k' hkk'=>by
   rw [_bn (s k)];exact fun h=>hkk' (Sum.inr.inj (finSumFinEquiv.injective h))

 have ak:¬ g.SameCycle (ι e₁) b₁:=j e₁ k₁
 have be:fullCycleType l + {oL p e₁,1}=fullCycleType g + {oL p e₁ + 1}:=by
   have h:=_E g ak;rwa [a0 e₁,a1 k₁] at h
 have aa:oL l (ι e₁)=oL p e₁ + 1:=by rw [_W g ak,a0 e₁,a1 k₁]
 have m:¬ l.SameCycle (ι e₁) b₂:=by
   intro h;rcases (_i g ak b₂).mp h with h1|h2
   . exact j e₁ k₂ h1
   . exact u k₁ k₂ ah h2
 have t:∀ k:Fin 4,k≠ k₁ ->
     oL l (finSumFinEquiv (Sum.inr k))=1 /\
     (∀ w,l.SameCycle (finSumFinEquiv (Sum.inr k)) w↔g.SameCycle (finSumFinEquiv (Sum.inr k)) w):=by
   intro k hk;have ha:¬ g.SameCycle (ι e₁) (finSumFinEquiv (Sum.inr k)):=j e₁ k;have hb:¬ g.SameCycle b₁ (finSumFinEquiv (Sum.inr k)):=u k₁ k hk.symm
   exact ⟨by rw [_a4 g ha hb,a1 k],
     fun w=>_M g ha hb⟩

 have bf:fullCycleType e + {oL p e₁ + 1,1}=fullCycleType l + {oL p e₁ + 2}:=by
   have h:=_E l m;rw [aa,(t k₂ ah.symm).1] at h;simpa [show oL p e₁ + 1+1=oL p e₁ + 2 by omega] using h
 have ab:oL e (ι e₁)=oL p e₁ + 2:=by rw [_W l m,aa,(t k₂ ah.symm).1]
 have r:∀ k:Fin 4,k≠ k₁-> k≠ k₂ ->
     oL e (finSumFinEquiv (Sum.inr k))=1 /\
     (∀ w,e.SameCycle (finSumFinEquiv (Sum.inr k)) w↔g.SameCycle (finSumFinEquiv (Sum.inr k)) w):=by
   intro k bl bm;have h1:=t k bl
   have ha:¬ l.SameCycle (ι e₁) (finSumFinEquiv (Sum.inr k)):=fun h=>by
     have:=(h1.2 (ι e₁)).mp h.symm;exact j e₁ k this.symm
   have hb:¬ l.SameCycle b₂ (finSumFinEquiv (Sum.inr k)):=fun h=>by
     have:=(h1.2 b₂).mp h.symm;exact u k₂ k bm.symm this.symm
   exact ⟨by rw [_a4 l ha hb,h1.1],
     fun w=>(_M l ha hb).trans (h1.2 w)⟩
 have n:¬ e.SameCycle (ι e₂) b₃:=fun h=>by
   have:=((r k₃ ai.symm aj.symm).2 (ι e₂)).mp h.symm;exact j e₂ k₃ this.symm

 have bg:fullCycleType q + {oL e (ι e₂),1}=fullCycleType e + {oL e (ι e₂)+1}:=by
   have h:=_E e n;rwa [(r k₃ ai.symm aj.symm).1] at h
 have ac:oL q (ι e₂)=oL e (ι e₂)+1:=by rw [_W e n,(r k₃ ai.symm aj.symm).1]
 have x:oL q b₄=1/\(∀ w,q.SameCycle b₄ w↔g.SameCycle b₄ w):=by
   have h2:=r k₄ ar.symm as.symm
   have ha:¬ e.SameCycle (ι e₂) b₄:=fun h=>by
     have:=(h2.2 (ι e₂)).mp h.symm;exact j e₂ k₄ this.symm
   have hb:¬ e.SameCycle b₃ b₄:=fun h=>by
     have:=(h2.2 b₃).mp h.symm;exact u k₃ k₄ au this.symm
   exact ⟨by rw [_a4 e ha hb,h2.1],
     fun w=>(_M e ha hb).trans (h2.2 w)⟩
 have o:¬ q.SameCycle (ι e₂) b₄:=fun h=>by
   have:=(x.2 (ι e₂)).mp h.symm;exact j e₂ k₄ this.symm

 have bh:fullCycleType p'+{oL e (ι e₂)+1,1}=fullCycleType q + {oL e (ι e₂)+2}:=by
   have h:=_E q o;rw [ac,x.1] at h;simpa [a8,show oL e (ι e₂)+1+1=oL e (ι e₂)+2 by omega] using h
 have y:oL p' (ι e₂)=oL e (ι e₂)+2:=by rw [a8,_W q o,ac,x.1]

 have z:fullCycleType p'+{oL p e₁}+{oL e (ι e₂)} =
     fullCycleType p+{oL p e₁ + 2}+{oL e (ι e₂)+2}:=by
   have b9 :
       (fullCycleType p'+{oL p e₁}+{oL e (ι e₂)}) +
         ({oL e (ι e₂)+1}+{oL p e₁ + 1}+{1,1,1,1}) =
       (fullCycleType p+{oL p e₁ + 2}+{oL e (ι e₂)+2}) +
         ({oL e (ι e₂)+1}+{oL p e₁ + 1}+{1,1,1,1}):=by
     have al:∀ a b:ℕ,({a,b}:Multiset ℕ)={a}+{b}:=fun _ _=>rfl;have b1:({1,1,1,1}:Multiset ℕ)={1}+{1}+{1}+{1}:=rfl;rw [al] at be bf bg bh;rw [b1] at bd ⊢
     calc (fullCycleType p'+{oL p e₁}+{oL e (ι e₂)}) +
             ({oL e (ι e₂)+1}+{oL p e₁ + 1}+({1}+{1}+{1}+{1}))
         = (fullCycleType p'+({oL e (ι e₂)+1}+{1}))+{oL p e₁}+{oL e (ι e₂)} +
             {oL p e₁ + 1}+({1}+{1}+{1}):=by abel
       _=(fullCycleType q + {oL e (ι e₂)+2})+{oL p e₁}+{oL e (ι e₂)} +
             {oL p e₁ + 1}+({1}+{1}+{1}):=by rw [bh]
       _=(fullCycleType q + ({oL e (ι e₂)}+{1}))+{oL e (ι e₂)+2}+{oL p e₁} +
             {oL p e₁ + 1}+({1}+{1}):=by abel
       _=(fullCycleType e + {oL e (ι e₂)+1})+{oL e (ι e₂)+2}+{oL p e₁} +
             {oL p e₁ + 1}+({1}+{1}):=by rw [bg]
       _=(fullCycleType e + ({oL p e₁ + 1}+{1}))+{oL e (ι e₂)+1} +
             {oL e (ι e₂)+2}+{oL p e₁}+{1}:=by abel
       _=(fullCycleType l + {oL p e₁ + 2})+{oL e (ι e₂)+1} +
             {oL e (ι e₂)+2}+{oL p e₁}+{1}:=by rw [bf]
       _=(fullCycleType l + ({oL p e₁}+{1}))+{oL p e₁ + 2}+{oL e (ι e₂)+1} +
             {oL e (ι e₂)+2}:=by abel
       _=(fullCycleType g + {oL p e₁ + 1})+{oL p e₁ + 2}+{oL e (ι e₂)+1} +
             {oL e (ι e₂)+2}:=by rw [be]
       _=(fullCycleType p+({1}+{1}+{1}+{1})+{oL p e₁ + 1})+{oL p e₁ + 2} +
             {oL e (ι e₂)+1}+{oL e (ι e₂)+2}:=by rw [bd]
       _=(fullCycleType p+{oL p e₁ + 2}+{oL e (ι e₂)+2}) +
             ({oL e (ι e₂)+1}+{oL p e₁ + 1}+({1}+{1}+{1}+{1})):=by abel
   exact add_right_cancel b9
 refine ⟨b7,?_,?_⟩
 ·
   intro b4
   have ad:¬ g.SameCycle (ι e₁) (ι e₂):=fun h =>
     b4 ((_s p 1 e₁ e₂).mp h)
   have a2:¬ g.SameCycle b₁ (ι e₂):=fun h=>j e₂ k₁ h.symm
   have ae:¬ l.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_i g ak (ι e₂)).mp h with h1|h2
     . exact ad h1
     . exact a2 h2
   have a3:¬ l.SameCycle b₂ (ι e₂):=fun h=>by
     have:=((t k₂ ah.symm).2 (ι e₂)).mp h;exact j e₂ k₂ this.symm
   have am:oL l (ι e₂)=oL p e₂:=by rw [_a4 g ad a2,a0 e₂]
   have a7:oL e (ι e₂)=oL p e₂:=by rw [_a4 l ae a3,am]
   have af:¬ e.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_i l m (ι e₂)).mp h with h1|h2
     . exact ae h1
     . exact a3 h2
   have a4:¬ e.SameCycle b₃ (ι e₁):=fun h=>by
     have:=((r k₃ ai.symm aj.symm).2 (ι e₁)).mp h;exact j e₁ k₃ this.symm
   have ag:¬ q.SameCycle (ι e₂) (ι e₁):=by
     intro h;rcases (_i e n (ι e₁)).mp h with h1|h2
     . exact af h1.symm
     . exact a4 h2
   have a5:¬ q.SameCycle b₄ (ι e₁):=fun h=>by
     have:=(x.2 (ι e₁)).mp h;exact j e₁ k₄ this.symm
   have an:oL q (ι e₁)=oL p e₁ + 2:=by rw [_a4 e (fun h=>af h.symm) a4,ab]
   have ao:oL p' (ι e₁)=oL p e₁ + 2:=by rw [a8,_a4 q ag a5,an]
   have ap:¬ p'.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_i q o (ι e₁)).mp h.symm with h1|h2
     . exact ag h1
     . exact a5 h2
   rw [a7] at z y;refine ⟨?_,ao,y,ap⟩;simpa only [_y,add_assoc] using z
 ·
   intro b5;have ba:g.SameCycle (ι e₁) (ι e₂):=(_s p 1 e₁ e₂).mpr b5
   have bb:l.SameCycle (ι e₁) (ι e₂) :=
     (_i g ak (ι e₂)).mpr (Or.inl ba)
   have b2:e.SameCycle (ι e₁) (ι e₂) :=
     (_i l m (ι e₂)).mpr (Or.inl bb)
   have a7:oL e (ι e₂)=oL p e₁ + 2:=by rw [← _h b2,ab]
   have bc:q.SameCycle (ι e₂) (ι e₁) :=
     (_i e n (ι e₁)).mpr (Or.inl b2.symm)
   have b3:p'.SameCycle (ι e₂) (ι e₁) :=
     (_i q o (ι e₁)).mpr (Or.inl bc)
   rw [a7] at z y
   have aq:fullCycleType p'+{oL p e₁}=fullCycleType p+{oL p e₁ + 4}:=by
     have h1:(fullCycleType p'+{oL p e₁})+{oL p e₁ + 2} =
         (fullCycleType p+{oL p e₁ + 4})+{oL p e₁ + 2}:=by
       rw [z,show oL p e₁ + 2+2=oL p e₁ + 4 by omega];abel
     exact add_right_cancel h1
   refine ⟨aq,?_,b3.symm⟩;rw [_h b3.symm,y]
private lemma _b6 {d:ℕ} {x y z:Perm (Fin d)} (a:x*y*z=1):Transitive x y z↔∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,z}:Set (Perm (Fin d))),g i=j:=by
 have hy:y=x⁻¹ * z⁻¹ := by
   calc y=x⁻¹ * (x*y*z)*z⁻¹ := by group
     _=x⁻¹ * 1*z⁻¹ := by rw [a]
     _=x⁻¹ * z⁻¹ := by group
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   . rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl|rfl
     . exact subset_closure (by simp)
     . rw [hy]
       exact Subgroup.mul_mem _
         (Subgroup.inv_mem _ (subset_closure (by simp)))
         (Subgroup.inv_mem _ (subset_closure (by simp)))
     . exact subset_closure (by simp)
   . apply Subgroup.closure_mono;intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs ⊢
     rcases hs with rfl|rfl <;> simp
 constructor <;> intro h i j <;> rcases h i j with ⟨g,hg,c⟩
 . exact ⟨g,b ▸ hg,c⟩
 . exact ⟨g,b.symm ▸ hg,c⟩
private lemma _bR {M:Multiset ℕ} {m:ℕ} (h:2<=(M.filter (m<= ·)).card):∃ x₁ x₂:ℕ,m<= x₁/\m<= x₂/\∃ R:Multiset ℕ,M=x₁::ₘx₂::ₘR:=by
 have g:M.filter (m<= ·)≠0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero g with ⟨x₁,b⟩;rcases Multiset.mem_filter.mp b with ⟨e,a⟩;obtain ⟨M₁,rfl⟩:=exists_cons_of_mem e
 have i:(M₁.filter (m<= ·)).card+1=((x₁::ₘM₁).filter (m<= ·)).card:=by rw [filter_cons_of_pos (p:=(m<= ·)) M₁ a,card_cons]
 have j:M₁.filter (m<= ·)≠0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero j with ⟨x₂,c⟩;rcases Multiset.mem_filter.mp c with ⟨f,d⟩;obtain ⟨R,rfl⟩:=exists_cons_of_mem f;exact ⟨x₁,x₂,a,d,R,rfl⟩
private def _D (f k s:ℕ):Multiset ℕ :=
 f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1)
private def _b (d f k s:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x*y*z=1/\Transitive x y z /\
   fullCycleType x=_D f k s /\
   fullCycleType y=b/\fullCycleType z=c /\
   oL x g=f /\
   (∀ v:Fin d,∃ e:Fin d,x.SameCycle g e/\y.SameCycle v e) /\
   (∀ v:Fin d,∃ e:Fin d,x.SameCycle g e/\z.SameCycle v e)
private def _a (d f k s:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g u:Fin d),
   x*y*z=1/\Transitive x y z /\
   fullCycleType x=_D f k s /\
   fullCycleType y=b/\fullCycleType z=c /\
   oL x g=f /\
   (∀ v:Fin d,∃ e:Fin d,x.SameCycle g e/\y.SameCycle v e) /\
   (∀ v:Fin d,∃ e:Fin d,x.SameCycle g e/\z.SameCycle v e) /\
   x.SameCycle g u/\x.SameCycle g (y u)
private def _ca (d₂ L₁ L₂ dk ds:ℕ) (b₂ c₂:Multiset ℕ):Prop :=
 ∃ (x₂ y₂ z₂:Perm (Fin d₂)) (a:Fin d₂),
   x₂*y₂*z₂=1/\Transitive x₂ y₂ z₂ /\
   fullCycleType x₂=L₁::ₘL₂::ₘ(Multiset.replicate dk 2+Multiset.replicate ds 1) /\
   fullCycleType y₂=b₂/\fullCycleType z₂=c₂ /\
   oL x₂ a=L₁/\oL x₂ (y₂ a)=L₂/\¬ x₂.SameCycle a (y₂ a) /\
   (∀ u:Fin d₂,∃ e:Fin d₂,(x₂.SameCycle a e\/x₂.SameCycle (y₂ a) e)/\y₂.SameCycle u e) /\
   (∀ u:Fin d₂,∃ e:Fin d₂,(x₂.SameCycle a e\/x₂.SameCycle (y₂ a) e)/\z₂.SameCycle u e)
private lemma _P {d d' f f' k k' s s':ℕ} {b c:Multiset ℕ} (hd:d=d') (hf:f=f') (hk:k=k') (hs:s=s') (h:_b d f k s b c):_b d' f' k' s' b c:=by subst hd;subst hf;subst hk;subst hs;exact h
private lemma _J {d f k s:ℕ} {b c:Multiset ℕ} (h:_b d f k s b c):_b d f k s c b:=by
 rcases h with ⟨x,y,z,g,n,t,u,w,a0,hg,l,m⟩
 have a:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   have h1:x*(y*z)=1:=by simpa [mul_assoc] using n
   have h2:y*z=x⁻¹ := eq_inv_of_mul_eq_one_right h1
   have h3:z⁻¹ * y⁻¹ = x:=by
     calc z⁻¹ * y⁻¹ = (y*z)⁻¹ := (mul_inv_rev y z).symm
       _=(x⁻¹)⁻¹ := congrArg Inv.inv h2
       _=x:=inv_inv x
   calc x⁻¹ * z⁻¹ * y⁻¹ = x⁻¹ * (z⁻¹ * y⁻¹):=mul_assoc _ _ _
     _=x⁻¹ * x:=congrArg (x⁻¹ * ·) h3
     _=1:=inv_mul_cancel x
 have o:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   rw [_F a]
   have q:Subgroup.closure ({y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro p hp;simp only [mem_insert_iff,mem_singleton_iff] at hp;rcases hp with hp|hp
     . rw [hp,← inv_inv y]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
     . rw [hp,← inv_inv z]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases (_F n).mp t i j with ⟨p,hp,a1⟩;exact ⟨p,q hp,a1⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,a,o,
   by rw [_R,u],by rw [_R,a0],by rw [_R,w],
   by rw [_cL,hg],?_,?_⟩
 . intro v;rcases m v with ⟨e,r,a2⟩;exact ⟨e,(_O x g e).mpr r,(_O z v e).mpr a2⟩
 . intro v;rcases l v with ⟨e,r,a3⟩;exact ⟨e,(_O x g e).mpr r,(_O y v e).mpr a3⟩
private lemma _L {d d' f f' k k' s s':ℕ} {b c:Multiset ℕ} (hd:d=d') (hf:f=f') (hk:k=k') (hs:s=s') (h:_a d f k s b c):_a d' f' k' s' b c:=by subst hd;subst hf;subst hk;subst hs;exact h
private lemma _aA {d f k s:ℕ} {b c:Multiset ℕ} (h:_a d f k s b c):_a d f k s c b:=by
 rcases h with ⟨x,y,z,g,u,l,a0,a1,a2,a3,hg,m,n,a4,a5⟩
 have a:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   have h1:x*(y*z)=1:=by simpa [mul_assoc] using l
   have h2:y*z=x⁻¹ := eq_inv_of_mul_eq_one_right h1
   have h3:z⁻¹ * y⁻¹ = x:=by
     calc z⁻¹ * y⁻¹ = (y*z)⁻¹ := (mul_inv_rev y z).symm
       _=(x⁻¹)⁻¹ := congrArg Inv.inv h2
       _=x:=inv_inv x
   calc x⁻¹ * z⁻¹ * y⁻¹ = x⁻¹ * (z⁻¹ * y⁻¹):=mul_assoc _ _ _
     _=x⁻¹ * x:=congrArg (x⁻¹ * ·) h3
     _=1:=inv_mul_cancel x
 have q:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   rw [_F a]
   have r:Subgroup.closure ({y,z}:Set (Perm (Fin d))) <=
       Subgroup.closure ({z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro p hp;simp only [mem_insert_iff,mem_singleton_iff] at hp;rcases hp with hp|hp
     . rw [hp,← inv_inv y]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
     . rw [hp,← inv_inv z]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases (_F l).mp a0 i j with ⟨p,hp,a6⟩;exact ⟨p,r hp,a6⟩
 have o:z⁻¹ = x*y:=(eq_inv_of_mul_eq_one_left l).symm
 have w:x.SameCycle g (z⁻¹ u):=by
   rw [o,mul_apply];exact a5.trans ⟨1,by simp⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,u,a,q,
   by rw [_R,a1],by rw [_R,a3],by rw [_R,a2],
   by rw [_cL,hg],?_,?_,(_O x g u).mpr a4,(_O x g (z⁻¹ u)).mpr w⟩
 . intro v;rcases n v with ⟨e,t,a7⟩;exact ⟨e,(_O x g e).mpr t,(_O z v e).mpr a7⟩
 . intro v;rcases m v with ⟨e,t,a8⟩;exact ⟨e,(_O x g e).mpr t,(_O y v e).mpr a8⟩
private lemma _Z {d f k s:ℕ} {b c:Multiset ℕ} (h:_a d f k s b c):_b d f k s b c:=by rcases h with ⟨x,y,z,g,_,h1,h2,h3,h4,h5,h6,h7,h8,_,_⟩;exact ⟨x,y,z,g,h1,h2,h3,h4,h5,h6,h7,h8⟩
private lemma _b7 {d f:ℕ} {b c:Multiset ℕ} (n:1<= f) (o:f<= d) (hr:_aT d f b c):_b d f 0 (d - f) b c:=by
 have _:=o;rcases hr with ⟨x,y,z,a,l,i,p,q⟩;rcases _f (i ▸ mem_cons_self f _) with ⟨g,hg⟩
 have j:fullCycleType x=_D f 0 (d - f):=by rw [i,_D,Multiset.replicate_zero,zero_add]
 have h:z⁻¹ = x*y:=(eq_inv_of_mul_eq_one_left a).symm;refine ⟨x,y,z,g,a,l,j,p,q,hg,?_,?_⟩
 . intro v;rcases _aH a l n i hg v with ⟨e,r,m⟩
   exact ⟨y e,m,r.trans ⟨1,by simp⟩⟩
 . intro v;rcases _aY a l n i hg v with ⟨e,s,m⟩
   refine ⟨x (y e),m.trans ⟨1,by simp⟩,?_⟩
   have k:x (y e)=z⁻¹ e:=by rw [h,mul_apply]
   rw [k];exact s.trans ⟨-1,by simp⟩
private lemma _cF {d:ℕ} {c:Multiset ℕ} (e:1<= c.card) (a:∀ v ∈ c,1<= v) (b:c.sum=d):_b d c.card 0 (d - c.card) {d} c:=by
 have g:c.card<= d:=by have h1:=_k a;omega
 have f:c≠0:=by intro h;rw [h,Multiset.card_zero] at e;omega
 exact _b7 e g (_b2 0 e g f a b (by omega))
private lemma _av {d f k s:ℕ} {x y z:Perm (Fin d)} {g e:Fin d}
   (a2:x*y*z=1) (a4:Transitive x y z)
   (a5:fullCycleType x=_D f k s) (hg:oL x g=f)
   (p:∀ v:Fin d,∃ e':Fin d,x.SameCycle g e'/\y.SameCycle v e')
   (q:∀ v:Fin d,∃ e':Fin d,x.SameCycle g e'/\z.SameCycle v e')
   (a1:x.SameCycle g (y e)) :
   let t:=swap e.succ (0:Fin (d+1));let ty:=swap (y e).succ (0:Fin (d+1));let x':=_t x*ty;let y':=_t y*t;let z':=_t z
   x'*y'*z'=1/\Transitive x' y' z' /\
   fullCycleType x'=_D (f+1) k s /\
   fullCycleType y'+{oL y e}=fullCycleType y+{oL y e+1} /\
   fullCycleType z'=1::ₘfullCycleType z /\
   oL x' g.succ=f+1/\x'.SameCycle g.succ 0 /\
   (∀ v:Fin d,x'.SameCycle g.succ v.succ↔x.SameCycle g v) /\
   oL y' 0=oL y e+1/\oL z' 0=1/\y'.SameCycle e.succ 0 /\
   (∀ v:Fin (d+1),∃ e':Fin (d+1),x'.SameCycle g.succ e'/\y'.SameCycle v e') /\
   (∀ v:Fin (d+1),∃ e':Fin (d+1),x'.SameCycle g.succ e'/\z'.SameCycle v e'):=by
 rcases _d9 a2 a4 e with
   ⟨hxyz',htr',hfx',hfy',hfz',r,u,a0,_,_,_⟩
 set t:=swap e.succ (0:Fin (d+1));set ty:=swap (y e).succ (0:Fin (d+1));set x':=_t x*ty;set y':=_t y*t;set z':=_t z;have h:oL x (y e)=f:=(_h a1).symm.trans hg
 have j:fullCycleType x'=_D (f+1) k s:=by
   rw [h,a5,_D] at hfx';rw [_D];exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have l:fullCycleType z'=1::ₘfullCycleType z:=by rw [hfz',_j]
 have a3:¬ (_t x).SameCycle (y e).succ 0:=_m x (y e)
 have a:∀ v:Fin d,x'.SameCycle g.succ v.succ↔x.SameCycle g v :=
   fun v=>_v x (y e) g v
 have c:x'.SameCycle g.succ (y e).succ:=(a (y e)).mpr a1
 have i:x'.SameCycle (y e).succ 0 :=
   (_i (_t x) a3 0).mpr (Or.inr (SameCycle.refl _ 0))
 have b:x'.SameCycle g.succ 0:=c.trans i
 have m:oL x' g.succ=f+1:=by rw [_h c,_W (_t x) a3,_z,_a3,h]
 have n:∀ v:Fin (d+1),∃ e':Fin (d+1),x'.SameCycle g.succ e'/\y'.SameCycle v e':=by
   intro v
   refine Fin.cases ?_ ?_ v
   . exact ⟨0,b,SameCycle.refl _ 0⟩
   . intro w;rcases p w with ⟨e',hxe',hye'⟩
     exact ⟨e'.succ,(a e').mpr hxe', (_v y e w e').mpr hye'⟩
 have o:∀ v:Fin (d+1),∃ e':Fin (d+1),x'.SameCycle g.succ e'/\z'.SameCycle v e':=by
   intro v
   refine Fin.cases ?_ ?_ v
   . exact ⟨0,b,SameCycle.refl _ 0⟩
   . intro w;rcases q w with ⟨e',hxe',hze'⟩;exact ⟨e'.succ,(a e').mpr hxe',(_x z w e').mpr hze'⟩
 exact ⟨hxyz',htr',j,hfy',l,m,b,a, r,u,a0,n,o⟩
private lemma _c0 {d f k s w:ℕ} {br c:Multiset ℕ} (h:_b d f k s (w::ₘbr) c):_b (d+1) (f+1) k s ((w+1)::ₘbr) (1::ₘc):=by
 rcases h with ⟨x,y,z,g,p,u,v,q,a0,hg,a,i⟩;rcases _f (q ▸ mem_cons_self w br) with ⟨uw,a1⟩;rcases a uw with ⟨j,l,m⟩;set e:Fin d:=y⁻¹ j;have r:y e=j:=_p y j;have n:x.SameCycle g (y e):=r ▸ l
 have o:oL y e=w:=by
   have t:y.SameCycle uw e:=m.trans ⟨-1,by simp [e]⟩;exact (_h t).symm.trans a1
 rcases _av p u v hg a i n with
   ⟨hxyz',htr',hfx',hfy',hfz',hoLx',_,_,_,_,_,hfaceY',hfaceZ'⟩
 have b:fullCycleType (_t y*swap e.succ 0)=(w+1)::ₘbr:=by
   rw [o,q] at hfy';exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,g.succ,hxyz',htr',hfx',b,by rw [hfz',a0],hoLx',hfaceY',hfaceZ'⟩
private lemma _cQ {d f k s v:ℕ} {cr:Multiset ℕ} (h:_b d f k s {d} (v::ₘcr)):_b (d+1) f k (s+1) {d+1} ((v+1)::ₘcr):=by
 rcases h with ⟨x,y,z,g,a5,ab,ac,a8,a9,hg,n,o⟩;rcases _f (a9 ▸ mem_cons_self v cr) with ⟨u,ad⟩;have aa:oL y u=d:=_B a8 u;rcases _cC a5 ab u with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,_⟩;set t:=swap u.succ (0:Fin (d+1));set x':=t*_t x*t;set y':=t*_t y;set z':=_t z*t;set g':=t g.succ;have i:t⁻¹ = t:=Equiv.swap_inv _ _
 have p:fullCycleType x'=_D f k (s+1):=by
   rw [hfx',ac,_D,_D,cons_add,add_assoc];congr 2;rw [replicate_add,replicate_one]
 have r:fullCycleType y'={d+1}:=by
   rw [aa,a8] at hfy';exact add_right_cancel (by rw [hfy'];abel)
 have a0:fullCycleType z'=(v+1)::ₘcr:=by
   rw [ad,a9] at hfz';exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 have j:oL x' g'=f:=by have h1:=_cE (_t x) t g.succ;rw [i] at h1;rw [h1,_z,hg]
 have a:∀ w:Fin d,x'.SameCycle g' (t w.succ)↔x.SameCycle g w:=by intro w;have h1:=_at (_t x) t g.succ w.succ;rw [i] at h1;exact h1.trans (_x x g w)
 have b:y'.SameCycle 0 u.succ:=by
   refine ⟨1,?_⟩
   show t (_t y 0)=u.succ
   rw [_Q,swap_apply_right]
 have c:z'.SameCycle u.succ 0:=by
   refine ⟨1,?_⟩
   show _t z (t u.succ)=0
   rw [swap_apply_left,_Q]
 have l:∀ w:Fin d,y'.SameCycle w.succ (t w.succ):=by
   intro w
   by_cases hw:w=u
   . subst hw;rw [swap_apply_left];exact b.symm
   . have a4:w.succ≠ u.succ:=fun h0=>hw (Fin.succ_injective _ h0);rw [swap_apply_of_ne_of_ne a4 (Fin.succ_ne_zero w)]
 have m:∀ w:Fin d,z'.SameCycle w.succ (t w.succ):=by
   intro w
   by_cases hw:w=u
   . subst hw;rw [swap_apply_left];exact c
   . have a4:w.succ≠ u.succ:=fun h0=>hw (Fin.succ_injective _ h0);rw [swap_apply_of_ne_of_ne a4 (Fin.succ_ne_zero w)]
 have a1:∀ q:Fin (d+1),∃ e:Fin (d+1),x'.SameCycle g' e/\y'.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . rcases n u with ⟨e,a3,a6⟩
     exact ⟨t e.succ,(a e).mpr a3, b.trans (((_Y y u u e).mpr a6).trans (l e))⟩
   . intro w;rcases n w with ⟨e,a3,a6⟩
     exact ⟨t e.succ,(a e).mpr a3, ((_Y y u w e).mpr a6).trans (l e)⟩
 have a2:∀ q:Fin (d+1),∃ e:Fin (d+1),x'.SameCycle g' e/\z'.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . rcases o u with ⟨e,a3,a7⟩
     exact ⟨t e.succ,(a e).mpr a3, c.symm.trans (((_v z u u e).mpr a7).trans (m e))⟩
   . intro w;rcases o w with ⟨e,a3,a7⟩
     exact ⟨t e.succ,(a e).mpr a3, ((_v z u w e).mpr a7).trans (m e)⟩
 exact ⟨x',y',z',g',hxyz',htr',p,r,a0,j,a1,a2⟩
private lemma _bu {d f k s w v:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) (v::ₘcr)):∃ (x y z:Perm (Fin (d+2))) (g u p:Fin (d+2)), x*y*z=1/\Transitive x y z/\fullCycleType x=_D (f+2) k s/\fullCycleType y=(w+2)::ₘbr/\fullCycleType z=(v+2)::ₘcr/\oL x g=f+2/\(∀ q:Fin (d+2),∃ e:Fin (d+2),x.SameCycle g e/\y.SameCycle q e)/\(∀ q:Fin (d+2),∃ e:Fin (d+2),x.SameCycle g e/\z.SameCycle q e)/\x.SameCycle g u/\x.SameCycle g (y u)/\x.SameCycle g p/\oL y p=w+2/\oL z p=v+2:=by
 rcases h with ⟨x,y,z,g,c7,ck,cl,cg,ch,hg,bg,bh⟩;rcases _f (cg ▸ mem_cons_self w br) with ⟨cb,c8⟩;rcases _f (ch ▸ mem_cons_self v cr) with ⟨cc,c9⟩;rcases bg cb with ⟨ai,ao,ap⟩;rcases bh cc with ⟨aj,aq,ar⟩;set aa:Fin d:=y⁻¹ ai;have bv:y aa=ai:=_p y ai;have bn:x.SameCycle g (y aa):=bv ▸ ao
 have ak:oL y aa=w:=(_h (ap.trans ⟨-1,by simp [aa]⟩)).symm.trans c8;set a:Fin d:=z aj;have ci:y*z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using c7)
 have bw:y a=x⁻¹ aj:=by rw [show a=z aj from rfl,← mul_apply,ci]
 have bo:x.SameCycle g (y a):=by
   rw [bw];exact aq.trans ⟨-1,by simp⟩
 have bc:oL z a=v:=(_h (ar.trans ⟨1,by simp [a]⟩)).symm.trans c9
 rcases _av c7 ck cl hg bg bh bn with
   ⟨bq,bz,c0,bi,c1,bs,al,as,b6,b7,_,b8,b9⟩
 set ad:=_t x*swap (y aa).succ (0:Fin (d+1));set n:=_t y*swap aa.succ (0:Fin (d+1));set bd:=_t z
 have av:fullCycleType n=(w+1)::ₘbr:=by
   rw [ak,cg] at bi;exact add_right_cancel (by rw [bi];simp only [← singleton_add];abel)
 have aw:fullCycleType bd=1::ₘv::ₘcr:=by rw [c1,ch]
 have a3:ad.SameCycle g.succ (n a.succ):=by
   by_cases cf:a=aa
   . have ae:n a.succ=0:=by
       show _t y (swap aa.succ 0 a.succ)=0
       rw [cf,swap_apply_left,_Q]
     rw [ae];exact al
   . have cj:a.succ≠ aa.succ:=fun h0=>cf (Fin.succ_injective _ h0)
     have ae:n a.succ=(y a).succ:=by
       show _t y (swap aa.succ 0 a.succ)=(y a).succ
       rw [swap_apply_of_ne_of_ne cj (Fin.succ_ne_zero a),_H]
     rw [ae];exact (as (y a)).mpr bo
 have m:oL ad (n a.succ)=f+1:=(_h a3).symm.trans bs;have o:oL bd a.succ=v:=(_z z a).trans bc
 rcases _ch bq bz a.succ with
   ⟨bt,c2,bj,c3,bk,ac,ba,bb,am,_,au⟩
 set ca:=swap a.succ.succ (0:Fin (d+2));set c6:=swap (n a.succ).succ (0:Fin (d+2));set a5:=_t ad*c6;set a4:=_t n;set a2:=ca*_t bd;set ab:Fin (d+2):=g.succ.succ
 have ax:fullCycleType a5=_D (f+2) k s:=by
   rw [m,c0,_D] at bj;rw [_D];exact add_right_cancel (by rw [bj];simp only [← singleton_add];abel)
 have ay:fullCycleType a4=1::ₘ(w+1)::ₘbr:=by rw [c3,av,_j]
 have az:fullCycleType a2=1::ₘ(v+1)::ₘcr:=by
   rw [o,aw] at bk;exact add_right_cancel (by rw [bk];simp only [← singleton_add];abel)
 have be:¬ (_t ad).SameCycle (n a.succ).succ 0:=_m ad (n a.succ)
 have c:∀ q:Fin (d+1),a5.SameCycle ab q.succ↔ad.SameCycle g.succ q :=
   fun q=>_v ad (n a.succ) g.succ q
 have a6:a5.SameCycle ab (n a.succ).succ:=(c (n a.succ)).mpr a3
 have j:a5.SameCycle ab 0 :=
   a6.trans ((_i (_t ad) be 0).mpr (Or.inr (SameCycle.refl _ 0)))
 have af:oL a5 ab=f+2:=by rw [_h a6,_W (_t ad) be,_z,_a3,m]
 set i:Fin (d+2):=(0:Fin (d+1)).succ;set l:Fin (d+2):=0;have b:a5.SameCycle ab i:=(c 0).mpr al;have a7:¬ a4.SameCycle i l:=_m n 0;have bx:¬ bd.SameCycle a.succ 0:=_m z a;have a8:=am (0:Fin (d+1)) bx;have a9:¬ a2.SameCycle i l:=fun hsc=>a8.2 (bb.trans hsc.symm)
 have t:oL a4 i=w+1:=by rw [(au 0).1,b6,ak]
 have a0:oL a2 i=1:=by rw [a8.1,b7]
 have a1:oL a2 l=v+1:=by rw [ba,o]
 have b0:∀ q:Fin (d+2),∃ e:Fin (d+2),a5.SameCycle ab e/\a4.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . exact ⟨0,j,SameCycle.refl _ 0⟩
   . intro r;rcases b8 r with ⟨e,c4,cd⟩;exact ⟨e.succ,(c e).mpr c4,(_x n r e).mpr cd⟩
 have b1:∀ q:Fin (d+2),∃ e:Fin (d+2),a5.SameCycle ab e/\a2.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . exact ⟨0,j,SameCycle.refl _ 0⟩
   . intro r;rcases b9 r with ⟨e,c4,ce⟩;exact ⟨e.succ,(c e).mpr c4,(_Y bd a.succ r e).mpr ce⟩
 rcases _bD bt c2 a7 a9 with ⟨bu,c5,bl,bm⟩;set bf:=a4*swap i l;set bp:=swap i l*a2
 have b2:fullCycleType bf=(w+2)::ₘbr:=by
   rw [t,ac,ay,_y] at bl;exact add_right_cancel (by rw [bl];simp only [← singleton_add];abel)
 have b3:fullCycleType bp=(v+2)::ₘcr:=by
   rw [a0,a1,az,_y] at bm
   exact add_right_cancel (by
     rw [bm,show 1+(v+1)=v+2 by omega]
     simp only [← singleton_add];abel)
 have ag:oL bf l=w+2:=by have hsc:=(_i a4 a7 l).mpr (Or.inr (SameCycle.refl _ l));rw [← _h hsc,_W a4 a7,t,ac]
 have ah:oL bp l=v+2:=by have hsc:=(_w a2 a9 l).mpr (Or.inr (SameCycle.refl _ l));rw [← _h hsc,_az a2 a9,a0,a1];omega
 have b4:∀ q:Fin (d+2),∃ e:Fin (d+2),a5.SameCycle ab e/\bf.SameCycle q e:=by
   intro q
   by_cases h1:a4.SameCycle i q
   . exact ⟨i,b,((_i a4 a7 q).mpr (Or.inl h1)).symm⟩
   . by_cases h2:a4.SameCycle l q
     . exact ⟨i,b,((_i a4 a7 q).mpr (Or.inr h2)).symm⟩
     . rcases b0 q with ⟨e,c4,cd⟩;exact ⟨e,c4,(_M a4 h1 h2).mpr cd⟩
 have b5:∀ q:Fin (d+2),∃ e:Fin (d+2),a5.SameCycle ab e/\bp.SameCycle q e:=by
   intro q
   by_cases h1:a2.SameCycle i q
   . exact ⟨i,b,((_w a2 a9 q).mpr (Or.inl h1)).symm⟩
   . by_cases h2:a2.SameCycle l q
     . exact ⟨i,b,((_w a2 a9 q).mpr (Or.inr h2)).symm⟩
     . rcases b1 q with ⟨e,c4,ce⟩;exact ⟨e,c4,(_ai a2 h1 h2).mpr ce⟩
 have an:bf i=l:=by
   show _t n (swap i l i)=0
   rw [swap_apply_left,_Q]
 exact ⟨a5,bf,bp,ab,i,l,bu,c5,ax,b2,b3,af, b4,b5,b,an ▸ j,j,ag,ah⟩
private lemma _aE {d f k s w v:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) (v::ₘcr)):_a (d+2) (f+2) k s ((w+2)::ₘbr) ((v+2)::ₘcr):=by
 rcases _bu h with
   ⟨x,y,z,g,u,_,h1,h2,h3,h4,h5,h6,h7,h8,a,b,_,_,_⟩
 exact ⟨x,y,z,g,u,h1,h2,h3,h4,h5,h6,h7,h8,a,b⟩
private lemma _bL {d f k s w v:ℕ} {br cr:Multiset ℕ} {x₁ y₁ z₁:Perm (Fin d)} {g₁ u₁:Fin d} (a0:x₁*y₁*z₁=1) (a8:Transitive x₁ y₁ z₁) (a9:fullCycleType x₁=_D f k s) (aa:fullCycleType y₁=w::ₘbr) (ab:fullCycleType z₁=v::ₘcr) (ah:oL x₁ g₁=f) (m:∀ q:Fin d,∃ e:Fin d,x₁.SameCycle g₁ e/\y₁.SameCycle q e) (n:∀ q:Fin d,∃ e:Fin d,x₁.SameCycle g₁ e/\z₁.SameCycle q e) (a1:x₁.SameCycle g₁ u₁) (a2:oL y₁ u₁=w) (a3:oL z₁ u₁=v):_b (d+4) f (k+2) s ((w+4)::ₘbr) ((v+4)::ₘcr):=by
 rcases _d7 with ⟨x,b,c,a6,af,ag,y,z,_,_,_⟩;have a7:=_ck a0 a6 a8 af u₁ (0:Fin 4);set g:Fin (d+4):=finSumFinEquiv (Sum.inl u₁);set i:Fin (d+4):=finSumFinEquiv (Sum.inr (0:Fin 4));set g':Fin (d+4):=finSumFinEquiv (Sum.inl g₁);set x':=_g x₁ x;set y':=_g y₁ b*swap g i;set z':=swap g i*_g z₁ c;have ai:¬ (_g y₁ b).SameCycle g i:=_A y₁ b u₁ 0;have aj:¬ (_g z₁ c).SameCycle g i:=_A z₁ c u₁ 0;have j:oL b 0=4:=_B y 0;have l:oL c 0=4:=_B z 0
 have o:∀ r:Fin 4,b.SameCycle 0 r:=by
   intro r;have t:_G b 0=Finset.univ:=eq_univ_of_card _ (by rw [Fintype.card_fin];exact j);exact _q.mp (by rw [t];exact mem_univ r)
 have p:∀ r:Fin 4,c.SameCycle 0 r:=by
   intro r;have t:_G c 0=Finset.univ:=eq_univ_of_card _ (by rw [Fintype.card_fin];exact l);exact _q.mp (by rw [t];exact mem_univ r)
 have ak:fullCycleType x'=_D f (k+2) s:=by
   rw [_N,a9,ag,_D,_D,_y, replicate_add]
   have ao:Multiset.replicate 2 2={2}+{2}:=by rw [show (2:ℕ)=1+1 from rfl,replicate_add,replicate_one]
   rw [ao];simp only [← singleton_add];abel
 have al:fullCycleType y'=(w+4)::ₘbr:=by
   have h:=_E (_g y₁ b) ai;rw [_N,_ab,_ag,aa,y,a2,j] at h;exact add_right_cancel (by rw [h,_y];simp only [← singleton_add];abel)
 have am:fullCycleType z'=(v+4)::ₘcr:=by
   have h:=_a7 (_g z₁ c) aj;rw [_N,_ab,_ag,ab,z,a3,l] at h;exact add_right_cancel (by rw [h,_y];simp only [← singleton_add];abel)
 have u:oL x' g'=f:=(_ab x₁ x g₁).trans ah;have a:x'.SameCycle g' g:=(_s x₁ x g₁ u₁).mpr a1
 have a4:∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle g' e/\y'.SameCycle q e:=by
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inr r =>
     have ac:(_g y₁ b).SameCycle i (finSumFinEquiv (Sum.inr r)) :=
       (_I y₁ b 0 r).mpr (o r)
     exact ⟨g,a,((_i (_g y₁ b) ai _).mpr (Or.inr ac)).symm⟩
   | inl r =>
     by_cases hr:y₁.SameCycle u₁ r
     . have ac:(_g y₁ b).SameCycle g (finSumFinEquiv (Sum.inl r)) :=
         (_s y₁ b u₁ r).mpr hr
       exact ⟨g,a,((_i (_g y₁ b) ai _).mpr (Or.inl ac)).symm⟩
     . have ad:¬ (_g y₁ b).SameCycle g (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>hr ((_s y₁ b u₁ r).mp h0)
       have ae:¬ (_g y₁ b).SameCycle i (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>_A y₁ b r 0 h0.symm
       rcases m r with ⟨e,an,ap⟩
       exact ⟨finSumFinEquiv (Sum.inl e),(_s x₁ x g₁ e).mpr an, (_M (_g y₁ b) ad ae).mpr ((_s y₁ b r e).mpr ap)⟩
 have a5:∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle g' e/\z'.SameCycle q e:=by
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inr r =>
     have ac:(_g z₁ c).SameCycle i (finSumFinEquiv (Sum.inr r)) :=
       (_I z₁ c 0 r).mpr (p r)
     exact ⟨g,a,((_w (_g z₁ c) aj _).mpr (Or.inr ac)).symm⟩
   | inl r =>
     by_cases hr:z₁.SameCycle u₁ r
     . have ac:(_g z₁ c).SameCycle g (finSumFinEquiv (Sum.inl r)) :=
         (_s z₁ c u₁ r).mpr hr
       exact ⟨g,a,((_w (_g z₁ c) aj _).mpr (Or.inl ac)).symm⟩
     . have ad:¬ (_g z₁ c).SameCycle g (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>hr ((_s z₁ c u₁ r).mp h0)
       have ae:¬ (_g z₁ c).SameCycle i (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>_A z₁ c r 0 h0.symm
       rcases n r with ⟨e,an,aq⟩
       exact ⟨finSumFinEquiv (Sum.inl e),(_s x₁ x g₁ e).mpr an, (_ai (_g z₁ c) ad ae).mpr ((_s z₁ c r e).mpr aq)⟩
 exact ⟨x',y',z',g',a7.1,a7.2,ak,al,am,u,a4,a5⟩
private lemma _cA {d f k s w v:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) (v::ₘcr)):_b (d+6) (f+2) (k+2) s ((w+6)::ₘbr) ((v+6)::ₘcr):=by
 rcases _bu h with
   ⟨x,y,z,g,_,p,c,l,m,n,o,hg,a,b,_,_,e,i,j⟩
 exact _bL c l m n o hg a b e i j
private lemma _cV {d f k s v:ℕ} {cr:Multiset ℕ} (h:_b d f k s {d} (v::ₘcr)):_b (d+4) f (k+2) s {d+4} ((v+4)::ₘcr):=by rcases h with ⟨x,y,z,g,n,r,t,p,q,hg,j,a⟩;rcases _f (q ▸ mem_cons_self v cr) with ⟨o,m⟩;rcases a o with ⟨l,i,b⟩;have c:oL y l=d:=_B p l;have e:oL z l=v:=(_h b).symm.trans m;exact _bL n r t p q hg j a i c e
private lemma _d3 {d f k s w:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) cr):_b (d+5) (f+1) (k+2) s ((w+5)::ₘbr) (5::ₘcr):=by
 rcases h with ⟨x,y,z,g,a7,aa,ab,a8,ac,hg,n,t⟩;rcases _f (a8 ▸ mem_cons_self w br) with ⟨uw,ad⟩;rcases n uw with ⟨u,v,a0⟩;set e:Fin d:=y⁻¹ u;have a9:y e=u:=_p y u;have a5:x.SameCycle g (y e):=a9 ▸ v
 have a4:oL y e=w:=(_h (a0.trans ⟨-1,by simp [e]⟩)).symm.trans ad
 rcases _av a7 aa ab hg n t a5 with
   ⟨p,a1,a2,o,a3,q,r,_,i,j,_,l,m⟩
 have b:fullCycleType (_t y*swap e.succ 0)=(w+1)::ₘbr:=by
   rw [a4,a8] at o;exact add_right_cancel (by rw [o];simp only [← singleton_add];abel)
 have c:fullCycleType (_t z)=1::ₘcr:=by rw [a3,ac]
 have a:oL (_t y*swap e.succ 0) 0=w+1:=by rw [i,a4]
 have a6:=_bL p a1 a2 b c q l m
   r a j
 simpa only [show d+1+4=d+5 by omega,show w+1+4=w+5 by omega] using a6
private lemma _aI {d f k s:ℕ} {x y z:Perm (Fin d)} {g p₁ p₃:Fin d} (ba:x*y*z=1) (c0:Transitive x y z) (c1:fullCycleType x=_D f k s) (hg:oL x g=f) (b1:∀ q:Fin d,∃ e:Fin d,x.SameCycle g e/\y.SameCycle q e) (b2:∀ q:Fin d,∃ e:Fin d,x.SameCycle g e/\z.SameCycle q e) (bb:p₁≠ p₃):∃ (x' y' z':Perm (Fin (d+4))) (g':Fin (d+4)), x'*y'*z'=1/\Transitive x' y' z'/\fullCycleType x'=_D f (k+2) s/\oL x' g'=f/\(∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle g' e/\y'.SameCycle q e)/\(∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle g' e/\z'.SameCycle q e)/\(¬ y.SameCycle p₁ p₃-> fullCycleType y'+{oL y p₁,oL y p₃}=fullCycleType y+{oL y p₁ + 2,oL y p₃ + 2})/\(y.SameCycle p₁ p₃-> fullCycleType y'+{oL y p₁}=fullCycleType y+{oL y p₁ + 4})/\(¬ z.SameCycle p₁ p₃-> fullCycleType z'+{oL z p₁,oL z p₃}=fullCycleType z+{oL z p₁ + 2,oL z p₃ + 2})/\(z.SameCycle p₁ p₃-> fullCycleType z'+{oL z p₁}=fullCycleType z+{oL z p₁ + 4}):=by
 let c:Fin d:=z⁻¹ p₁;let l:Fin d:=z⁻¹ p₃;have bn:c≠ l:=fun h=>bb (z⁻¹.injective h);have ah:z c=p₁:=_p z p₁;have ai:z l=p₃:=_p z p₃
 let ι : Fin d ↪ Fin (d+4) :=
   ⟨fun i=>finSumFinEquiv (Sum.inl i),fun _ _ h=>Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let a3:Fin (d+4):=finSumFinEquiv (Sum.inr (0:Fin 4));let a4:Fin (d+4):=finSumFinEquiv (Sum.inr (1:Fin 4));let a5:Fin (d+4):=finSumFinEquiv (Sum.inr (2:Fin 4));let a6:Fin (d+4):=finSumFinEquiv (Sum.inr (3:Fin 4));let o:Perm (Fin 4):=swap (0:Fin 4) 2*swap 1 3;let x':Perm (Fin (d+4)):=_g x o
 let y':Perm (Fin (d+4)) :=
   _g y (1:Perm (Fin 4))*swap (ι p₁) a4*swap (ι p₁) a5 *
     swap (ι p₃) a6*swap (ι p₃) a3
 let z':Perm (Fin (d+4)) :=
   _g z (1:Perm (Fin 4))*swap (ι c) a3*swap (ι c) a4 *
     swap (ι l) a5*swap (ι l) a6
 have ac:=_bc y bb (k₁:=1) (k₂:=2) (k₃:=3) (k₄:=0)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 have ad:=_bc z bn (k₁:=0) (k₂:=1) (k₃:=2) (k₄:=3)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 rcases ac with ⟨⟨ao,b6,bj,ap,b7,bk,ag⟩,aq,ar⟩;rcases ad with ⟨⟨hzu1',as,bl,hzu3',au,bm,ab⟩,av,aw⟩;have a0:∀ v:Fin d,x' (ι v) = ι (x v):=fun v=>_aJ x o v
 have bc:x' a3=a5:=by change _g x o (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 2);rw [_a9];congr 2
 have bd:x' a4=a6:=by change _g x o (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 3);rw [_a9];congr 2
 have be:x' a5=a3:=by change _g x o (finSumFinEquiv (Sum.inr 2))=finSumFinEquiv (Sum.inr 0);rw [_a9];congr 2
 have bf:x' a6=a4:=by change _g x o (finSumFinEquiv (Sum.inr 3))=finSumFinEquiv (Sum.inr 1);rw [_a9];congr 2
 have t:∀ v:Fin d,x (y (z v))=v:=fun v=>by
   have h:=congrArg (fun p:Perm (Fin d)=>p v) ba;simpa [mul_apply] using h
 have az:x'*y'*z'=1:=by
   apply Equiv.ext;intro w;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective w;simp only [mul_apply,Perm.one_apply]
   cases sw with
   | inl v =>
     change x' (y' (z' (ι v))) = ι v
     by_cases b8:v=c
     . subst b8;rw [hzu1',bj,a0,← ah,t c]
     . by_cases b9:v=l
       . subst b9;rw [hzu3',bk,a0,← ai,t l]
       . have bo:z v≠ p₁:=fun h=>b8 (z.injective (h.trans ah.symm));have bp:z v≠ p₃:=fun h=>b9 (z.injective (h.trans ai.symm));rw [ab v b8 b9,ag (z v) bo bp,a0,t v]
   | inr r =>
     fin_cases r
     . change x' (y' (z' a3))=a3;rw [bl,ah,ao,be]
     . change x' (y' (z' a4))=a4;rw [as,b7,bf]
     . change x' (y' (z' a5))=a5;rw [bm,ai,ap,bc]
     . change x' (y' (z' a6))=a6;rw [au,b6,bd]
 have bq:fullCycleType o={2,2}:=by
   have h:=_C o [[0,2],[1,3]] (by decide)
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have br:fullCycleType x'=_D f (k+2) s:=by
   rw [show x'=_g x o from rfl,_N,c1,bq, _D,_D,_y,replicate_add]
   have c2:Multiset.replicate 2 2={2}+{2}:=by rw [show (2:ℕ)=1+1 from rfl,replicate_add,replicate_one]
   rw [c2];simp only [← singleton_add];abel
 have ae:(z' ^ 3) (ι c) = ι (z c):=by rw [pow_succ,pow_succ,pow_one,mul_apply,mul_apply,hzu1',as,bl]
 have af:(z' ^ 3) (ι l) = ι (z l):=by rw [pow_succ,pow_succ,pow_one,mul_apply,mul_apply,hzu3',au,bm]
 have b3:(y' ^ 3) (ι p₁) = ι (y p₁):=by rw [pow_succ,pow_succ,pow_one,mul_apply,mul_apply,ao,b6,bj]
 have b4:(y' ^ 3) (ι p₃) = ι (y p₃):=by rw [pow_succ,pow_succ,pow_one,mul_apply,mul_apply,ap,b7,bk]
 have bs:Transitive x' y' z':=by
   rw [_b6 az];let G:=Subgroup.closure ({x',z'}:Set (Perm (Fin (d+4))));have bt:x' ∈ G:=subset_closure (by simp);have a1:z' ∈ G:=subset_closure (by simp)
   have aj:∀ v:Fin d,∃ q ∈ G,q (ι v) = ι (z v):=fun v=>by
     by_cases b8:v=c
     . subst b8;exact ⟨z' ^ 3,pow_mem G a1 3,ae⟩
     . by_cases b9:v=l
       . subst b9;exact ⟨z' ^ 3,pow_mem G a1 3,af⟩
       . exact ⟨z',a1,ab v b8 b9⟩
   have m:∀ a b:Fin d,∃ q ∈ G,q (ι a) = ι b:=fun a b=>by
     rcases (_b6 ba).mp c0 a b with ⟨g0,c7,rfl⟩
     induction c7 using closure_induction generalizing a with
     | mem r hr =>
       simp only [mem_insert_iff,mem_singleton_iff] at hr;rcases hr with rfl|rfl
       . exact ⟨x',bt,a0 a⟩
       . exact aj a
     | one=>exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       rcases ih2 a with ⟨g2,c8,bv⟩;rcases ih1 (f2 a) with ⟨g1,c9,bw⟩
       exact ⟨g1*g2,G.mul_mem c9 c8,by rw [mul_apply,bv,bw];rfl⟩
     | inv r _ ih =>
       rcases ih (r⁻¹ a) with ⟨q,hq,bz⟩;rw [_p] at bz;exact ⟨q⁻¹,G.inv_mem hq,(Perm.inv_eq_iff_eq).mpr bz.symm⟩
   have a7:∀ w:Fin (d+4),∃ q ∈ G,q (ι c)=w:=fun w=>by
     obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective w
     cases sw with
     | inl b=>exact m c b
     | inr r =>
       fin_cases r
       . exact ⟨z'*z',G.mul_mem a1 a1,by rw [mul_apply,hzu1',as];rfl⟩
       . exact ⟨z',a1,hzu1'⟩
       . rcases m c l with ⟨q,hq,bx⟩
         exact ⟨z'*z'*q,G.mul_mem (G.mul_mem a1 a1) hq,by
           rw [mul_apply,mul_apply,bx,hzu3',au];rfl⟩
       . rcases m c l with ⟨q,hq,bx⟩
         exact ⟨z'*q,G.mul_mem a1 hq,by rw [mul_apply,bx,hzu3'];rfl⟩
   intro i j;rcases a7 i with ⟨gi,ca,hi⟩;rcases a7 j with ⟨gj,cb,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem cb (G.inv_mem ca),by simp [← hi,hj]⟩
 have ak:∀ a b:Fin d,y.SameCycle a b-> y'.SameCycle (ι a) (ι b):=by
   intro a b bu
   have b5:∀ n:ℕ,y'.SameCycle (ι a) (ι ((y ^ n) a)):=by
     intro n
     induction n with
     | zero=>exact SameCycle.refl _ _
     | succ n ih =>
       rw [pow_succ',mul_apply];refine ih.trans ?_;set w:=(y ^ n) a
       by_cases bh:w=p₁
       . rw [bh];exact ⟨((3:ℕ) : ℤ),by rw [zpow_natCast,b3]⟩
       . by_cases bi:w=p₃
         . rw [bi];exact ⟨((3:ℕ) : ℤ),by rw [zpow_natCast,b4]⟩
         . exact ⟨1,by rw [zpow_one];exact ag w bh bi⟩
   rcases (_bm y a).2.2 b |>.mp bu with ⟨n,_,rfl⟩;exact b5 n
 have al:∀ a b:Fin d,z.SameCycle a b-> z'.SameCycle (ι a) (ι b):=by
   intro a b bu
   have b5:∀ n:ℕ,z'.SameCycle (ι a) (ι ((z ^ n) a)):=by
     intro n
     induction n with
     | zero=>exact SameCycle.refl _ _
     | succ n ih =>
       rw [pow_succ',mul_apply];refine ih.trans ?_;set w:=(z ^ n) a
       by_cases bh:w=c
       . rw [bh];exact ⟨((3:ℕ) : ℤ),by rw [zpow_natCast,ae]⟩
       . by_cases bi:w=l
         . rw [bi];exact ⟨((3:ℕ) : ℤ),by rw [zpow_natCast,af]⟩
         . exact ⟨1,by rw [zpow_one];exact ab w bh bi⟩
   rcases (_bm z a).2.2 b |>.mp bu with ⟨n,_,rfl⟩;exact b5 n
 have am:∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle (ι g) e/\y'.SameCycle q e:=by
   have u:∀ v:Fin d,∃ e:Fin (d+4),x'.SameCycle (ι g) e/\y'.SameCycle (ι v) e:=by intro v;rcases b1 v with ⟨e,a2,ax⟩;exact ⟨ι e,(_s x o g e).mpr a2,ak v e ax⟩
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inl v=>exact u v
   | inr r =>
     fin_cases r
     . rcases u p₃ with ⟨e,a2,ax⟩
       have a8:y'.SameCycle (ι p₃) a3:=⟨1,by rw [zpow_one];exact ap⟩;exact ⟨e,a2,a8.symm.trans ax⟩
     . rcases u p₁ with ⟨e,a2,ax⟩
       have a8:y'.SameCycle (ι p₁) a4 :=
         ⟨((2:ℕ) : ℤ),by rw [zpow_natCast,pow_succ,pow_one,mul_apply,ao,b6]⟩
       exact ⟨e,a2,a8.symm.trans ax⟩
     . rcases u p₁ with ⟨e,a2,ax⟩
       have a8:y'.SameCycle (ι p₁) a5:=⟨1,by rw [zpow_one];exact ao⟩;exact ⟨e,a2,a8.symm.trans ax⟩
     . rcases u p₃ with ⟨e,a2,ax⟩
       have a8:y'.SameCycle (ι p₃) a6 :=
         ⟨((2:ℕ) : ℤ),by rw [zpow_natCast,pow_succ,pow_one,mul_apply,ap,b7]⟩
       exact ⟨e,a2,a8.symm.trans ax⟩
 have an:∀ q:Fin (d+4),∃ e:Fin (d+4),x'.SameCycle (ι g) e/\z'.SameCycle q e:=by
   have u:∀ v:Fin d,∃ e:Fin (d+4),x'.SameCycle (ι g) e/\z'.SameCycle (ι v) e:=by intro v;rcases b2 v with ⟨e,a2,ay⟩;exact ⟨ι e,(_s x o g e).mpr a2,al v e ay⟩
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inl v=>exact u v
   | inr r =>
     fin_cases r
     . rcases u c with ⟨e,a2,ay⟩
       have a8:z'.SameCycle (ι c) a3 :=
         ⟨((2:ℕ) : ℤ),by rw [zpow_natCast,pow_succ,pow_one,mul_apply,hzu1',as]⟩
       exact ⟨e,a2,a8.symm.trans ay⟩
     . rcases u c with ⟨e,a2,ay⟩
       have a8:z'.SameCycle (ι c) a4:=⟨1,by rw [zpow_one];exact hzu1'⟩;exact ⟨e,a2,a8.symm.trans ay⟩
     . rcases u l with ⟨e,a2,ay⟩
       have a8:z'.SameCycle (ι l) a5 :=
         ⟨((2:ℕ) : ℤ),by rw [zpow_natCast,pow_succ,pow_one,mul_apply,hzu3',au]⟩
       exact ⟨e,a2,a8.symm.trans ay⟩
     . rcases u l with ⟨e,a2,ay⟩
       have a8:z'.SameCycle (ι l) a6:=⟨1,by rw [zpow_one];exact hzu3'⟩;exact ⟨e,a2,a8.symm.trans ay⟩
 have a9:z.SameCycle c p₁:=⟨1,by simpa using ah⟩;have aa:z.SameCycle l p₃:=⟨1,by simpa using ai⟩;have b0:oL z c=oL z p₁:=_h a9;have bg:oL z l=oL z p₃:=_h aa
 refine ⟨x',y',z',ι g,az,bs,br,(_ab x o g).trans hg, am,an,fun hny=>(aq hny).1,fun hsy=>(ar hsy).1,?_,?_⟩
 . intro c5;have c3:¬ z.SameCycle c l:=fun h=>c5 (a9.symm.trans (h.trans aa));have h:=(av c3).1;rw [b0,bg] at h;exact h
 . intro c6;have c4:z.SameCycle c l:=a9.trans (c6.trans aa.symm);have h:=(aw c4).1;rw [b0] at h;exact h
private lemma _cc {d f k s v₁ v₂:ℕ} {cr:Multiset ℕ} (h:_b d f k s {d} (v₁::ₘv₂::ₘcr)):_b (d+4) f (k+2) s {d+4} ((v₁ + 2)::ₘ(v₂ + 2)::ₘcr):=by
 rcases h with ⟨x,y,z,g,r,a3,a4,a0,t,hg,e,i⟩;rcases _f (t ▸ mem_cons_self v₁ _) with ⟨a,n⟩
 rcases _aj z a (by rw [n,t]) with ⟨j,a1,u⟩
 have o:a≠ j:=fun heq=>a1 (heq ▸ SameCycle.refl _ _);have l:oL y a=d:=_B a0 a
 have a2:y.SameCycle a j:=by
   have m:_G y a=Finset.univ :=
     eq_univ_of_card _ (by rw [Fintype.card_fin];exact l)
   exact _q.mp (by rw [m];exact mem_univ j)
 rcases _aI r a3 a4 hg e i o with
   ⟨x',y',z',g',hxyz',htr',hfx',hg',hfaceY',hfaceZ',_,b,c,_⟩
 have p:fullCycleType y'={d+4}:=by
   have v:=b a2;rw [l,a0] at v;exact add_right_cancel (by rw [v];abel)
 have q:fullCycleType z'=(v₁ + 2)::ₘ(v₂ + 2)::ₘcr:=by
   have w:=c a1;rw [n,u,t,_y,_y] at w;exact add_right_cancel (by rw [w];simp only [← singleton_add];abel)
 exact ⟨x',y',z',g',hxyz',htr',hfx',p,q,hg',hfaceY',hfaceZ'⟩
private lemma _d2 {d f k s w:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) cr):_b (d+6) (f+2) (k+2) s ((w+6)::ₘbr) (3::ₘ3::ₘcr):=by
 rcases h with ⟨x,y,z,g,be,bi,bj,bh,bk,hg,ac,ax⟩;rcases _f (bh ▸ mem_cons_self w br) with ⟨uw,bl⟩;rcases ac uw with ⟨ay,az,b0⟩;set p:Fin d:=y⁻¹ ay;have ao:y p=ay:=_p y ay;have af:x.SameCycle g (y p):=ao ▸ az
 have n:oL y p=w:=(_h (b0.trans ⟨-1,by simp [p]⟩)).symm.trans bl
 rcases _av be bi bj hg ac ax af with
   ⟨ai,b1,b2,ad,b3,aj,ak,_,v,a0,_,a1,a2⟩
 set b9:=_t x*swap (y p).succ (0:Fin (d+1));set b:=_t y*swap p.succ (0:Fin (d+1));set ag:=_t z
 have q:fullCycleType b=(w+1)::ₘbr:=by
   rw [n,bh] at ad;exact add_right_cancel (by rw [ad];simp only [← singleton_add];abel)
 have r:fullCycleType ag=1::ₘcr:=by rw [b3,bk]
 have j:oL b 0=w+1:=by rw [v,n]
 set c:Fin (d+1):=b⁻¹ 0;have ap:b c=0:=_p b 0;have ah:b9.SameCycle g.succ (b c):=ap ▸ ak;have a:b.SameCycle 0 c:=⟨-1,by simp [c]⟩;have o:oL b c=w+1:=(_h a).symm.trans j
 rcases _av ai b1 b2 aj a1 a2 ah with
   ⟨al,b4,b5,ae,b6,am,_,_,a3,a4,a5,a6,a7⟩
 set x₂:=_t b9*swap (b c).succ (0:Fin (d+2));set aq:=_t b*swap c.succ (0:Fin (d+2));set ar:=_t ag
 have t:fullCycleType aq=(w+2)::ₘbr:=by
   rw [o,q] at ae;exact add_right_cancel (by rw [ae];simp only [← singleton_add];abel)
 have u:fullCycleType ar=1::ₘ1::ₘcr:=by rw [b6,r]
 set aa:Fin (d+2):=(0:Fin (d+1)).succ;set as:Fin (d+2):=0;have bd:aa≠ as:=Fin.succ_ne_zero 0
 have ab:aq.SameCycle aa as :=
   ((_v b c 0 c).mpr a).trans a5
 have e:oL aq aa=w+2:=by rw [_h ab,a3,o]
 have au:¬ ar.SameCycle aa as:=_m ag 0;have i:oL ar aa=1:=(_z ag 0).trans a0
 rcases _aI al b4 b5 am a6 a7 bd with
   ⟨bf,ba,bb,bg,an,b7,b8,bc,a8,a9,_,l,m,_⟩
 have av:fullCycleType ba=(w+6)::ₘbr:=by
   have h1:=l ab;rw [e,t] at h1
   exact add_right_cancel (by
     rw [h1,show w+2+4=w+6 by omega]
     simp only [← singleton_add];abel)
 have aw:fullCycleType bb=3::ₘ3::ₘcr:=by
   have h1:=m au;rw [i,a4,u,_y,_y] at h1;exact add_right_cancel (by rw [h1];simp only [← singleton_add];abel)
 exact ⟨bf,ba,bb,bg,an,b7,b8,av,aw,bc,a8,a9⟩
private lemma _ce {d f k s w₁ w₂:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w₁::ₘw₂::ₘbr) cr):_b (d+6) (f+2) (k+2) s ((w₁ + 3)::ₘ(w₂ + 3)::ₘbr) (3::ₘ3::ₘcr):=by
 rcases h with ⟨x,y,z,g,bl,bp,bq,bo,bs,hg,ak,b2⟩;rcases _f (bo ▸ mem_cons_self w₁ _) with ⟨bd,b3⟩;rcases ak bd with ⟨v,a3,a4⟩;set ai:Fin d:=y⁻¹ v;have an:x.SameCycle g (y ai):=(_p y v) ▸ a3
 have t:oL y ai=w₁:=(_h (a4.trans ⟨-1,by simp [ai]⟩)).symm.trans b3
 rcases _av bl bp bq hg ak b2 an with
   ⟨ar,b4,b5,al,b6,as,_,_,a5,a6,_,l,a7⟩
 set bc:=_t x*swap (y ai).succ (0:Fin (d+1));set b:=_t y*swap ai.succ (0:Fin (d+1));set ao:=_t z
 have j:fullCycleType b=(w₁ + 1)::ₘw₂::ₘbr:=by
   rw [t,bo] at al;exact add_right_cancel (by rw [al];simp only [← singleton_add];abel)
 have a0:fullCycleType ao=1::ₘcr:=by rw [b6,bs]
 have i:oL b 0=w₁ + 1:=by rw [a5,t]
 rcases _aj b 0 (by rw [i,j]) with ⟨be,a8,bf⟩
 rcases l be with ⟨w,a9,aa⟩;set e:Fin (d+1):=b⁻¹ w;have ap:bc.SameCycle g.succ (b e):=(_p b w) ▸ a9
 have a:b.SameCycle be e:=aa.trans ⟨-1,by simp [e]⟩
 have u:oL b e=w₂:=(_h a).symm.trans bf;have c:¬ b.SameCycle 0 e:=fun hsc=>a8 (hsc.trans a.symm)
 rcases _av ar b4 b5 as l a7 ap with
   ⟨au,b7,b8,am,b9,av,_,_,ab,ac,ad,ae,af⟩
 set x₂:=_t bc*swap (b e).succ (0:Fin (d+2));set aj:=_t b*swap e.succ (0:Fin (d+2));set ax:=_t ao
 have a1:fullCycleType aj=(w₁ + 1)::ₘ(w₂ + 1)::ₘbr:=by
   rw [u,j] at am;exact add_right_cancel (by rw [am];simp only [← singleton_add];abel)
 have a2:fullCycleType ax=1::ₘ1::ₘcr:=by rw [b9,a0]
 set p:Fin (d+2):=(0:Fin (d+1)).succ;set aq:Fin (d+2):=0;have bj:p≠ aq:=Fin.succ_ne_zero 0
 have ay:¬ aj.SameCycle p aq:=by intro hsc;have bk:aj.SameCycle p e.succ:=hsc.trans ad.symm;exact c ((_v b e 0 e).mp bk)
 have m:oL aj p=w₁ + 1:=by
   have ha:¬ (_t b).SameCycle e.succ p:=fun hsc =>
     c ((_x b e 0).mp hsc).symm
   have hb:¬ (_t b).SameCycle 0 p:=fun hsc =>
     _m b 0 hsc.symm
   rw [_a4 (_t b) ha hb,_z,i]
 have n:oL aj aq=w₂ + 1:=by rw [ab,u]
 have az:¬ ax.SameCycle p aq:=_m ao 0;have o:oL ax p=1:=(_z ao 0).trans a6
 rcases _aI au b7 b8 av ae af bj with
   ⟨bm,bg,bh,bn,aw,ba,bb,bi,ag,ah,q,_,r,_⟩
 have b0:fullCycleType bg=(w₁ + 3)::ₘ(w₂ + 3)::ₘbr:=by
   have h1:=q ay;rw [m,n,a1,_y,_y] at h1
   exact add_right_cancel (by
     rw [h1,show w₁ + 1+2=w₁ + 3 by omega,show w₂ + 1+2=w₂ + 3 by omega]
     simp only [← singleton_add];abel)
 have b1:fullCycleType bh=3::ₘ3::ₘcr:=by
   have h1:=r az;rw [o,ac,a2,_y,_y] at h1;exact add_right_cancel (by rw [h1];simp only [← singleton_add];abel)
 exact ⟨bm,bg,bh,bn,aw,ba,bb,b0,b1,bi,ag,ah⟩
private lemma _c3 {d f k s w v:ℕ} {br cr:Multiset ℕ} (h:_b d f k s (w::ₘbr) (v::ₘcr)):_b (d+6) (f+2) (k+2) s ((w+3)::ₘ3::ₘbr) ((v+3)::ₘ3::ₘcr):=by
 rcases h with ⟨x,y,z,g,c2,c7,c8,c6,c9,hg,b6,bm⟩;rcases _f (c6 ▸ mem_cons_self w br) with ⟨uw,ca⟩;rcases b6 uw with ⟨ag,ap,aq⟩;set b2:Fin d:=y⁻¹ ag;have ba:x.SameCycle g (y b2):=(_p y ag) ▸ ap
 have ad:oL y b2=w:=(_h (aq.trans ⟨-1,by simp [b2]⟩)).symm.trans ca
 rcases _av c2 c7 c8 hg b6 bm ba with
   ⟨ah,bn,bo,b7,bp,bd,_,_,ar,u,_,as,a0⟩
 set l:=_t x*swap (y b2).succ (0:Fin (d+1));set i:=_t y*swap b2.succ (0:Fin (d+1));set o:=_t z
 have ai:fullCycleType i=(w+1)::ₘbr:=by
   rw [ad,c6] at b7;exact add_right_cancel (by rw [b7];simp only [← singleton_add];abel)
 have p:fullCycleType o=1::ₘv::ₘcr:=by rw [bp,c9]
 have a8:oL i 0=w+1:=by rw [ar,ad]
 rcases _aj o 0 (by rw [u,p]) with ⟨bv,au,bw⟩
 rcases a0 bv with ⟨a6,av,aw⟩;set b:Fin (d+1):=o a6
 have bg:i*o=l⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using ah)
 have bh:i b=l⁻¹ a6:=by rw [show b=o a6 from rfl,← mul_apply,bg]
 have ae:l.SameCycle g.succ (i b):=by
   rw [bh];exact av.trans ⟨-1,by simp⟩
 have a:o.SameCycle bv b:=aw.trans ⟨1,by simp [b]⟩
 have af:oL o b=v:=(_h a).symm.trans bw;have a1:¬ o.SameCycle b 0:=fun hsc=>au (hsc.symm.trans a.symm);have c:oL l (i b)=f+1:=(_h ae).symm.trans bd
 rcases _ch ah bn b with
   ⟨be,bq,b8,bs,b9,ax,ay,az,a7,_,aa⟩
 set a9:=_t l*swap (i b).succ (0:Fin (d+2));set bb:=_t i;set b3:=swap b.succ (0:Fin (d+2))*_t o;set aj:Fin (d+2):=g.succ.succ
 have ak:fullCycleType a9=_D (f+2) k s:=by
   rw [c,bo,_D] at b8;rw [_D];exact add_right_cancel (by rw [b8];simp only [← singleton_add];abel)
 have al:fullCycleType bb=1::ₘ(w+1)::ₘbr:=by rw [bs,ai,_j]
 have am:fullCycleType b3=1::ₘ(v+1)::ₘcr:=by
   rw [af,p] at b9;exact add_right_cancel (by rw [b9];simp only [← singleton_add];abel)
 have b4:¬ (_t l).SameCycle (i b).succ 0:=_m l (i b)
 have j:∀ q:Fin (d+1),a9.SameCycle aj q.succ↔l.SameCycle g.succ q :=
   fun q=>_v l (i b) g.succ q
 have m:a9.SameCycle aj (i b).succ:=(j (i b)).mpr ae
 have t:a9.SameCycle aj 0 :=
   m.trans ((_i (_t l) b4 0).mpr (Or.inr (SameCycle.refl _ 0)))
 have a2:oL a9 aj=f+2:=by rw [_h m,_W (_t l) b4,_z,_a3,c]
 have an:∀ q:Fin (d+2),∃ e:Fin (d+2),a9.SameCycle aj e/\bb.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . exact ⟨0,t,SameCycle.refl _ 0⟩
   . intro r;rcases as r with ⟨e,c3,cb⟩;exact ⟨e.succ,(j e).mpr c3,(_x i r e).mpr cb⟩
 have ao:∀ q:Fin (d+2),∃ e:Fin (d+2),a9.SameCycle aj e/\b3.SameCycle q e:=by
   intro q
   refine Fin.cases ?_ ?_ q
   . exact ⟨0,t,SameCycle.refl _ 0⟩
   . intro r;rcases a0 r with ⟨e,c3,cc⟩;exact ⟨e.succ,(j e).mpr c3,(_Y o b r e).mpr cc⟩
 set b5:Fin (d+2):=(0:Fin (d+1)).succ;set bc:Fin (d+2):=0;have c1:b5≠ bc:=Fin.succ_ne_zero 0;have bi:¬ bb.SameCycle b5 bc:=_m i 0
 have a3:oL bb b5=w+1:=by rw [(aa 0).1,a8]
 have n:=a7 (0:Fin (d+1)) a1;have bj:¬ b3.SameCycle b5 bc:=fun hsc=>n.2 (az.trans hsc.symm)
 have a4:oL b3 b5=1:=by rw [n.1,u]
 have a5:oL b3 bc=v+1:=by rw [ay,af]
 rcases _aI be bq ak a2 an ao c1 with
   ⟨c4,bx,bz,c5,bf,bt,bu,c0,b0,b1,ab,_,ac,_⟩
 have bk:fullCycleType bx=(w+3)::ₘ3::ₘbr:=by
   have h1:=ab bi;rw [a3,ax,al,_y,_y] at h1
   exact add_right_cancel (by
     rw [h1,show w+1+2=w+3 by omega]
     simp only [← singleton_add];abel)
 have bl:fullCycleType bz=(v+3)::ₘ3::ₘcr:=by
   have h1:=ac bj;rw [a4,a5,am,_y,_y] at h1
   exact add_right_cancel (by
     rw [h1,show v+1+2=v+3 by omega]
     simp only [← singleton_add];abel)
 exact ⟨c4,bx,bz,c5,bf,bt,bu,bk,bl,c0,b0,b1⟩
private lemma _aq {d₁ d₂ f₁ f₂ k₁ k₂ s₁ s₂ w₁ w₂:ℕ} {br₁ br₂ c₁ c₂:Multiset ℕ} (b1:_b d₁ f₁ k₁ s₁ (w₁::ₘbr₁) c₁) (h₂:_b d₂ f₂ k₂ s₂ (w₂::ₘbr₂) c₂):_b (d₁ + d₂) (f₁ + f₂) (k₁ + k₂) (s₁ + s₂) ((w₁ + w₂)::ₘ(br₁ + br₂)) (c₁ + c₂):=by
 rcases b1 with ⟨g,b,aj,au,a4,ak,al,a9,am,av,j,a6⟩;rcases h₂ with ⟨i,a,an,aw,a5,ao,ap,aa,aq,ax,k,a7⟩;rcases _f (a9 ▸ mem_cons_self w₁ br₁) with ⟨b8,ay⟩;rcases _f (aa ▸ mem_cons_self w₂ br₂) with ⟨b9,az⟩;rcases j b8 with ⟨p,w,x⟩;rcases k b9 with ⟨s,y,z⟩;set d:Fin d₁:=b⁻¹ p;set c:Fin d₂:=a⁻¹ s;have af:b d=p:=_p b p;have ag:a c=s:=_p a s;have a0:g.SameCycle au (b d):=af ▸ w;have l:i.SameCycle aw (a c):=ag ▸ y;have a1:oL g (b d)=f₁:=(_h a0).symm.trans av;have a2:oL i (a c)=f₂:=(_h l).symm.trans ax
 have ab:oL b d=w₁:=(_h (x.trans ⟨-1,by simp [d]⟩)).symm.trans ay;have ac:oL a c=w₂:=(_h (z.trans ⟨-1,by simp [c]⟩)).symm.trans az
 set m:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl d);set a8:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr c);set n:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (b d));set u:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (a c));set x':=_g g i*swap n u;set y':=_g b a*swap m a8;set z':=_g aj an;have as:x'*y'*z'=1:=_bx a4 a5 d c;have b2:Transitive x' y' z':=_bk a4 a5 ak ao d c;have b0:¬ (_g g i).SameCycle n u:=_A g i (b d) (a c);have b3:¬ (_g b a).SameCycle m a8:=_A b a d c
 have b4:fullCycleType x'=_D (f₁ + f₂) (k₁ + k₂) (s₁ + s₂):=by
   have h:=_E (_g g i) b0;rw [_N,_ab,_ag,al,ap,a1,a2, _D,_D,_y] at h;rw [_D,replicate_add,replicate_add];exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have b5:fullCycleType y'=(w₁ + w₂)::ₘ(br₁ + br₂):=by
   have h:=_E (_g b a) b3;rw [_N,_ab,_ag,a9,aa,ab,ac, _y] at h;exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have b6:fullCycleType z'=c₁ + c₂:=by rw [_N,am,aq]
 have v:oL x' n=f₁ + f₂:=by rw [_W (_g g i) b0,_ab,_ag,a1,a2]
 have a3:∀ r:Fin d₁,g.SameCycle au r-> x'.SameCycle n (finSumFinEquiv (Sum.inl r)):=by
   intro r hr
   exact (_i (_g g i) b0 _).mpr
     (Or.inl ((_s g i (b d) r).mpr (a0.symm.trans hr)))
 have o:∀ r:Fin d₂,i.SameCycle aw r-> x'.SameCycle n (finSumFinEquiv (Sum.inr r)):=by
   intro r hr
   exact (_i (_g g i) b0 _).mpr
     (Or.inr ((_I g i (a c) r).mpr (l.symm.trans hr)))
 have t:x'.SameCycle n u:=o (a c) l
 have f:y'.SameCycle m u:=by
   refine ⟨1,?_⟩
   show _g b a (swap m a8 m)=u
   rw [swap_apply_left,_a9]
 have ad:∀ q:Fin (d₁ + d₂),∃ e:Fin (d₁ + d₂),x'.SameCycle n e/\y'.SameCycle q e:=by
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inl r =>
     by_cases hr:b.SameCycle d r
     . have b7:y'.SameCycle m (finSumFinEquiv (Sum.inl r)) :=
         (_i (_g b a) b3 _).mpr
           (Or.inl ((_s b a d r).mpr hr))
       exact ⟨u,t,b7.symm.trans f⟩
     . have ah:¬ (_g b a).SameCycle m (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>hr ((_s b a d r).mp h0)
       have ai:¬ (_g b a).SameCycle a8 (finSumFinEquiv (Sum.inl r)) :=
         fun h0=>_A b a r c h0.symm
       rcases j r with ⟨e,ar,ba⟩
       exact ⟨finSumFinEquiv (Sum.inl e),a3 e ar, (_M (_g b a) ah ai).mpr ((_s b a r e).mpr ba)⟩
   | inr r =>
     by_cases hr:a.SameCycle c r
     . have b7:y'.SameCycle m (finSumFinEquiv (Sum.inr r)) :=
         (_i (_g b a) b3 _).mpr
           (Or.inr ((_I b a c r).mpr hr))
       exact ⟨u,t,b7.symm.trans f⟩
     . have ah:¬ (_g b a).SameCycle m (finSumFinEquiv (Sum.inr r)) :=
         _A b a d r
       have ai:¬ (_g b a).SameCycle a8 (finSumFinEquiv (Sum.inr r)) :=
         fun h0=>hr ((_I b a c r).mp h0)
       rcases k r with ⟨e,ar,ba⟩
       exact ⟨finSumFinEquiv (Sum.inr e),o e ar, (_M (_g b a) ah ai).mpr ((_I b a r e).mpr ba)⟩
 have ae:∀ q:Fin (d₁ + d₂),∃ e:Fin (d₁ + d₂),x'.SameCycle n e/\z'.SameCycle q e:=by
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inl r =>
     rcases a6 r with ⟨e,ar,bb⟩;exact ⟨finSumFinEquiv (Sum.inl e),a3 e ar,(_s aj an r e).mpr bb⟩
   | inr r =>
     rcases a7 r with ⟨e,ar,bb⟩;exact ⟨finSumFinEquiv (Sum.inr e),o e ar,(_I aj an r e).mpr bb⟩
 exact ⟨x',y',z',n,as,b2,b4,b5,b6,v,ad,ae⟩
private lemma _a8 {d₁ d₂ f₁ k₁ s₁ L₁ L₂ dk ds:ℕ} {b₁ c₁ b₂ c₂:Multiset ℕ} (bk:_a d₁ f₁ k₁ s₁ b₁ c₁) (h₂:_ca d₂ L₁ L₂ dk ds b₂ c₂):_a (d₁ + d₂) (f₁ + (L₁ + L₂)) (k₁ + dk) (s₁ + ds) (b₁ + b₂) (c₁ + c₂):=by
 rcases bk with ⟨y,t,ad,bv,ab,aw,_,ba,bb,bc,bg,ai,aj,bj,c5⟩;rcases h₂ with ⟨g,d,ae,a,ax,_,bd,be,bf,c6,c7,c0,ak,al⟩;set o:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl ab);set a3:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr a);set b:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y (t ab)));set u:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (g (d a)));set τ : Perm (Fin (d₁ + d₂)):=swap o a3;set σ : Perm (Fin (d₁ + d₂)):=swap b u;set l:Perm (Fin (d₁ + d₂)):=_g y g;set f:Perm (Fin (d₁ + d₂)):=l * τ;set x':Perm (Fin (d₁ + d₂)) := σ * f;set y':Perm (Fin (d₁ + d₂)) := τ * _g t d * τ;set z':Perm (Fin (d₁ + d₂)):=_g ad ae
 have a8:ad⁻¹ = y*t:=(eq_inv_of_mul_eq_one_left aw).symm;have a9:ae⁻¹ = g*d:=(eq_inv_of_mul_eq_one_left ax).symm
 have am:z'⁻¹ o=b:=by rw [show z'=_g ad ae from rfl,_bB,_aJ,a8,mul_apply]
 have an:z'⁻¹ a3=u:=by rw [show z'=_g ad ae from rfl,_bB,_a9,a9,mul_apply]
 have hσ : σ = z'⁻¹ * τ * z':=by
   apply Equiv.ext;intro w;simp only [mul_apply,σ,τ,← am,← an]
   by_cases b8:z' w=o
   . rw [b8,swap_apply_left,show w=z'⁻¹ o from by rw [← b8,_X],swap_apply_left]
   . by_cases b9:z' w=a3
     . rw [b9,swap_apply_right,show w=z'⁻¹ a3 from by rw [← b9,_X],swap_apply_right]
     . have c1:w≠ z'⁻¹ o:=fun h=>b8 (by rw [h,_p])
       have c2:w≠ z'⁻¹ a3:=fun h=>b9 (by rw [h,_p])
       rw [swap_apply_of_ne_of_ne c1 c2,swap_apply_of_ne_of_ne b8 b9,_X]
 have az:x'*y'*z'=1:=by
   have hτ2 : τ * τ = 1:=swap_mul_self o a3
   have bl:l*_g t d=z'⁻¹ := by rw [show l=_g y g from rfl,show z'=_g ad ae from rfl, ← _bl,← a8,← a9,_bB]
   calc x'*y'*z'
       = (z'⁻¹ * τ * z')*(l * τ)*(τ * _g t d * τ)*z':=by rw [← hσ]
     _=z'⁻¹ * τ * z'*l*(τ * τ)*_g t d * τ * z':=by simp only [mul_assoc]
     _=z'⁻¹ * τ * z'*(l*_g t d) * τ * z':=by rw [hτ2,mul_one];simp only [mul_assoc]
     _=z'⁻¹ * τ * (z'*z'⁻¹) * τ * z':=by rw [bl];simp only [mul_assoc]
     _=z'⁻¹ * (τ * τ)*z':=by rw [mul_inv_cancel,mul_one];simp only [mul_assoc]
     _=1:=by rw [hτ2,mul_one,inv_mul_cancel]
 have s:¬ l.SameCycle o a3:=_A y g ab a
 have a4:oL l o=f₁:=by rw [_ab,(_h bj).symm.trans bg]
 have a5:oL l a3=L₁:=(_ag y g a).trans c6
 have a6:oL f o=f₁ + L₁:=by rw [_W l s,a4,a5]
 have af:fullCycleType f+{f₁,L₁}=fullCycleType l + {f₁ + L₁}:=by have h:=_E l s;rw [a4,a5] at h;exact h
 have ah:y.SameCycle ab (y (t ab)):=bj.symm.trans (c5.trans ⟨1,by simp⟩)
 have k:f.SameCycle o b :=
   (_i l s b).mpr (Or.inl ((_s y g _ _).mpr ah))
 have a1:oL f b=f₁ + L₁ :=
   (_h k).symm.trans a6
 have v:¬ l.SameCycle o u:=_A y g ab (g (d a))
 have x:¬ l.SameCycle a3 u:=by
   intro c4;have bi:g.SameCycle a (g (d a)):=(_I y g a (g (d a))).mp c4;have ac:g.SameCycle (d a) (g (d a)):=⟨1,by simp⟩;exact c0 (bi.trans ac.symm)
 have a7:¬ f.SameCycle o u:=by
   rw [_i l s u]
   rintro (h|h)
   . exact v h
   . exact x h
 have c:¬ f.SameCycle b u:=fun h =>
   a7 (k.trans h)
 have a2:oL f u=L₂:=by
   rw [_a4 l v x,_ag];exact (_h (⟨1,by simp⟩:g.SameCycle (d a) (g (d a)))).symm.trans c7
 have bm:fullCycleType x'=_D (f₁ + (L₁ + L₂)) (k₁ + dk) (s₁ + ds):=by
   have bi:=_a7 f c;rw [a1,a2,_y] at bi;rw [_y] at af
   have b0:fullCycleType x'+{f₁ + L₁}+{L₂}+({f₁}+{L₁}) =
       fullCycleType l + {f₁ + L₁}+{f₁ + (L₁ + L₂)}:=by
     calc fullCycleType x'+{f₁ + L₁}+{L₂}+({f₁}+{L₁})
         = (fullCycleType x'+({f₁ + L₁}+{L₂}))+({f₁}+{L₁}):=by abel
       _=(fullCycleType f+{f₁ + L₁ + L₂})+({f₁}+{L₁}):=by rw [bi]
       _=(fullCycleType f+({f₁}+{L₁}))+{f₁ + (L₁ + L₂)}:=by rw [show f₁ + L₁ + L₂=f₁ + (L₁ + L₂) by omega];abel
       _=fullCycleType l + {f₁ + L₁}+{f₁ + (L₁ + L₂)}:=by rw [af]
   rw [_N,ba,bd,_D] at b0;rw [_D,replicate_add,replicate_add]
   have bn:fullCycleType x'+({f₁ + L₁}+{L₂}+{f₁}+{L₁}) =
       (f₁ + (L₁ + L₂))::ₘ(Multiset.replicate k₁ 2+Multiset.replicate dk 2 + (Multiset.replicate s₁ 1+Multiset.replicate ds 1)) +
         ({f₁ + L₁}+{L₂}+{f₁}+{L₁}):=by
     have b2:fullCycleType x'+({f₁ + L₁}+{L₂}+{f₁}+{L₁}) =
         (f₁::ₘ(Multiset.replicate k₁ 2+Multiset.replicate s₁ 1) + L₁::ₘL₂::ₘ(Multiset.replicate dk 2+Multiset.replicate ds 1)) +
           {f₁ + L₁}+{f₁ + (L₁ + L₂)}:=by
       rw [← b0];abel
     rw [b2];simp only [← singleton_add];abel
   exact add_right_cancel bn
 have ao:oL x' b=f₁ + (L₁ + L₂):=by rw [_az f c,a1,a2];omega
 have hτ_inv : τ⁻¹ = τ := Equiv.swap_inv _ _
 have bo:fullCycleType y'=b₁ + b₂:=by have h:=_aZ (_g t d) τ;rw [hτ_inv,_N,bb,be] at h;exact h
 have bp:fullCycleType z'=c₁ + c₂:=by rw [_N,bc,bf]
 have aa:∀ r:Fin d₁,y.SameCycle bv r-> x'.SameCycle b (finSumFinEquiv (Sum.inl r)):=by
   intro r hr
   have ap:f.SameCycle o (finSumFinEquiv (Sum.inl r)) :=
     (_i l s _).mpr
       (Or.inl ((_s y g ab r).mpr (bj.symm.trans hr)))
   exact (_w f c _).mpr (Or.inl (k.symm.trans ap))
 have z:∀ r:Fin d₂,g.SameCycle a r-> x'.SameCycle b (finSumFinEquiv (Sum.inr r)):=by
   intro r hr
   have ap:f.SameCycle o (finSumFinEquiv (Sum.inr r)) :=
     (_i l s _).mpr
       (Or.inr ((_I y g a r).mpr hr))
   exact (_w f c _).mpr (Or.inl (k.symm.trans ap))
 have a0:∀ r:Fin d₂,g.SameCycle (d a) r-> x'.SameCycle b (finSumFinEquiv (Sum.inr r)):=by
   intro r hr;have ac:g.SameCycle (d a) (g (d a)):=⟨1,by simp⟩
   have b3:l.SameCycle u (finSumFinEquiv (Sum.inr r)) :=
     (_I y g (g (d a)) r).mpr (ac.symm.trans hr)
   have ap:f.SameCycle u (finSumFinEquiv (Sum.inr r)) :=
     (_M l v x).mpr b3
   exact (_w f c _).mpr (Or.inr ap)
 have aq:x'.SameCycle b o:=aa ab bj;have b4:x'.SameCycle b a3:=z a (SameCycle.refl _ _)
 have hx'_τ : ∀ w:Fin (d₁ + d₂),x'.SameCycle b w-> x'.SameCycle b (τ w):=by
   intro w hw
   by_cases b8:w=o
   . subst b8;rw [swap_apply_left];exact b4
   . by_cases b9:w=a3
     . subst b9;rw [swap_apply_right];exact aq
     . rw [swap_apply_of_ne_of_ne b8 b9];exact hw
 have au:∀ q:Fin (d₁ + d₂),∃ e:Fin (d₁ + d₂),x'.SameCycle b e/\y'.SameCycle q e:=by
   intro q;obtain ⟨sw,hsw⟩:=finSumFinEquiv.surjective (τ q)
   have b1 : τ (finSumFinEquiv sw)=q:=by
     rw [hsw];show (τ * τ) q=q
     rw [swap_mul_self,Perm.one_apply]
   cases sw with
   | inl r =>
     rcases ai r with ⟨e,ay,bw⟩
     have b5:(_g t d).SameCycle (finSumFinEquiv (Sum.inl r)) (finSumFinEquiv (Sum.inl e)) :=
       (_s t d r e).mpr bw
     have ar:=(_at (_g t d) τ _ _).mpr b5;rw [hτ_inv,b1] at ar;exact ⟨τ (finSumFinEquiv (Sum.inl e)),hx'_τ _ (aa e ay),ar⟩
   | inr r =>
     rcases ak r with ⟨e,ay,bw⟩
     have b5:(_g t d).SameCycle (finSumFinEquiv (Sum.inr r)) (finSumFinEquiv (Sum.inr e)) :=
       (_I t d r e).mpr bw
     have ar:=(_at (_g t d) τ _ _).mpr b5;rw [hτ_inv,b1] at ar
     have b6:x'.SameCycle b (finSumFinEquiv (Sum.inr e)):=by
       rcases ay with bx|bz
       . exact z e bx
       . exact a0 e bz
     exact ⟨τ (finSumFinEquiv (Sum.inr e)),hx'_τ _ b6,ar⟩
 have ag:∀ q:Fin (d₁ + d₂),∃ e:Fin (d₁ + d₂),x'.SameCycle b e/\z'.SameCycle q e:=by
   intro q;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective q
   cases sw with
   | inl r =>
     rcases aj r with ⟨e,ay,bh⟩;exact ⟨finSumFinEquiv (Sum.inl e),aa e ay,(_s ad ae r e).mpr bh⟩
   | inr r =>
     rcases al r with ⟨e,ay,bh⟩
     have b6:x'.SameCycle b (finSumFinEquiv (Sum.inr e)):=by
       rcases ay with bx|bz
       . exact z e bx
       . exact a0 e bz
     exact ⟨finSumFinEquiv (Sum.inr e),b6,(_I ad ae r e).mpr bh⟩
 have bq:Transitive x' y' z':=by
   rw [_b6 az];let G:=Subgroup.closure ({x',z'}:Set (Perm (Fin (d₁ + d₂))));have br:x' ∈ G:=subset_closure (by simp);have bs:z' ∈ G:=subset_closure (by simp)
   have as:∀ q:Fin (d₁ + d₂),∃ p ∈ G,p q=b:=by
     intro q;rcases ag q with ⟨e,ay,bh⟩;rcases bh with ⟨m,hm⟩;rcases ay with ⟨n,hn⟩
     refine ⟨x' ^ (-n)*z' ^ m, G.mul_mem (zpow_mem G br (-n)) (zpow_mem G bs m),?_⟩
     rw [mul_apply,hm,← hn,← mul_apply,← zpow_add,neg_add_cancel,zpow_zero, Perm.one_apply]
   intro i j;rcases as i with ⟨pi,c8,hi⟩;rcases as j with ⟨pj,c9,hj⟩
   exact ⟨pj⁻¹ * pi,G.mul_mem (G.inv_mem c9) c8,by
     rw [mul_apply,hi,← hj,_X]⟩
 have b7:y' o=finSumFinEquiv (Sum.inr (d a)):=by
   have bt:finSumFinEquiv (Sum.inr (d a))≠ o:=fun h=>by
     have:=finSumFinEquiv.injective h;cases this
   have bu:finSumFinEquiv (Sum.inr (d a))≠ a3:=fun h=>by
     have c3:d a=a:=Sum.inr.inj (finSumFinEquiv.injective h);exact c0 (by rw [c3])
   show τ (_g t d (τ o))=finSumFinEquiv (Sum.inr (d a))
   rw [swap_apply_left,_a9,swap_apply_of_ne_of_ne bt bu]
 have av:x'.SameCycle b (y' o):=by rw [b7];exact a0 (d a) (SameCycle.refl _ _)
 exact ⟨x',y',z',b,o,az,bq,bm,bo,bp,ao,au,ag, aq,av⟩
private lemma _b0 {d f k s m:ℕ} {b c:Multiset ℕ} (hm:2<= m) (h:_a d f k s b c):_a (d+m) (f+2) k (s+(m - 2)) (m::ₘb) (m::ₘc):=by
 have a2:_ca m 1 1 0 (m - 2) {m} {m}:=by
   rcases _bE hm with
     ⟨e,g,y,a,z,a1,r,t,v,a0,_⟩
   have i:∀ w:Fin m,e w=w:=by
     intro w;have a3:oL e w ∈ fullCycleType e:=_ao e w;rw [r] at a3;rcases mem_cons.mp a3 with h1|h1
     . exact (_S e w).mp h1
     . exact (_S e w).mp (Multiset.eq_of_mem_replicate h1)
   have x:fullCycleType e =
       1::ₘ1::ₘ(Multiset.replicate 0 2+Multiset.replicate (m - 2) 1):=by
     rw [r,Multiset.replicate_zero,zero_add,show m - 1=(m - 2)+1 by omega,
       replicate_add,replicate_one,add_comm,singleton_add]
   have j:oL e (g a)=1:=(_S e (g a)).mpr (i (g a));have l:oL g a=m:=_B t a;have n:oL y a=m:=_B v a
   have a5:¬ e.SameCycle a (g a):=by rw [_bn (i a)];intro a6;have h1:oL g a=1:=(_S g a).mpr a6.symm;omega
   have o:∀ u:Fin m,g.SameCycle u a:=by
     intro u
     have q:_G g a=Finset.univ :=
       eq_univ_of_card _ (by rw [Fintype.card_fin];exact l)
     exact (_q.mp (by rw [q];exact mem_univ u)).symm
   have p:∀ u:Fin m,y.SameCycle u a:=by
     intro u
     have q:_G y a=Finset.univ :=
       eq_univ_of_card _ (by rw [Fintype.card_fin];exact n)
     exact (_q.mp (by rw [q];exact mem_univ u)).symm
   exact ⟨e,g,y,a,z,a1,x,t,v,a0,j,a5, fun u=>⟨a,Or.inl (SameCycle.refl _ _),o u⟩, fun u=>⟨a,Or.inl (SameCycle.refl _ _),p u⟩⟩
 have a4:=_a8 h a2;rw [_j,_j] at a4;exact _L rfl rfl (by omega) rfl a4
private lemma _bS {d f k s w₁ w₂ v₁ v₂:ℕ} {br cr:Multiset ℕ} {x y z:Perm (Fin d)} {g u e₁ e₂:Fin d} (ai:x*y*z=1) (aq:Transitive x y z) (ar:fullCycleType x=_D f k s) (as:fullCycleType y=w₁::ₘw₂::ₘbr) (au:fullCycleType z=v₁::ₘv₂::ₘcr) (hg:oL x g=f) (a8:∀ v,∃ e,x.SameCycle g e/\y.SameCycle v e) (a9:∀ v,∃ e,x.SameCycle g e/\z.SameCycle v e) (av:x.SameCycle g u) (aw:x.SameCycle g (y u)) (aj:e₁≠ u) (ab:e₁≠ y u) (ak:e₂≠ u) (ac:e₂≠ y u) (ax:¬ y.SameCycle e₁ e₂) (ay:¬ z.SameCycle e₁ e₂) (ad:oL y e₁=w₁) (ae:oL y e₂=w₂) (af:oL z e₁=v₁) (ag:oL z e₂=v₂):∀ t:ℕ,_a (d+2*t) f k (s+2*t) ((w₁ + t)::ₘ(w₂ + t)::ₘbr) ((v₁ + t)::ₘ(v₂ + t)::ₘcr):=by
 have a7:∀ {d₀ s₀ a₁ a₂ b₁ b₂:ℕ} {x₀ y₀ z₀:Perm (Fin d₀)} {g₀ u₀ r₁ r₂:Fin d₀},
     x₀*y₀*z₀=1-> Transitive x₀ y₀ z₀ ->
     fullCycleType x₀=_D f k s₀ ->
     fullCycleType y₀=a₁::ₘa₂::ₘbr-> fullCycleType z₀=b₁::ₘb₂::ₘcr ->
     oL x₀ g₀=f ->
     (∀ v,∃ e,x₀.SameCycle g₀ e/\y₀.SameCycle v e) ->
     (∀ v,∃ e,x₀.SameCycle g₀ e/\z₀.SameCycle v e) ->
     x₀.SameCycle g₀ u₀-> x₀.SameCycle g₀ (y₀ u₀) ->
     r₁≠ u₀-> r₁≠ y₀ u₀-> r₂≠ u₀-> r₂≠ y₀ u₀ ->
     ¬ y₀.SameCycle r₁ r₂->¬ z₀.SameCycle r₁ r₂ ->
     oL y₀ r₁=a₁-> oL y₀ r₂=a₂-> oL z₀ r₁=b₁-> oL z₀ r₂=b₂ ->
     ∃ (x' y' z':Perm (Fin (d₀ + 1))) (g' u' r₁' r₂':Fin (d₀ + 1)),
       x'*y'*z'=1/\Transitive x' y' z' /\
       fullCycleType x'=_D f k (s₀ + 1) /\
       fullCycleType y'=(a₁ + 1)::ₘa₂::ₘbr/\fullCycleType z'=(b₁ + 1)::ₘb₂::ₘcr /\
       oL x' g'=f /\
       (∀ v,∃ e,x'.SameCycle g' e/\y'.SameCycle v e) /\
       (∀ v,∃ e,x'.SameCycle g' e/\z'.SameCycle v e) /\
       x'.SameCycle g' u'/\x'.SameCycle g' (y' u') /\
       r₁'≠ u'/\r₁'≠ y' u'/\r₂'≠ u'/\r₂'≠ y' u' /\
       ¬ y'.SameCycle r₁' r₂'/\¬ z'.SameCycle r₁' r₂' /\
       oL y' r₁'=a₁ + 1/\oL y' r₂'=a₂/\oL z' r₁'=b₁ + 1/\oL z' r₂'=b₂:=by
   intro d₀ s₀ a₁ a₂ b₁ b₂ x₀ y₀ z₀ g₀ u₀ r₁ r₂
     hxyz₀ htr₀ hfx₀ hfy₀ hfz₀ hg₀ hfY₀ hfZ₀ hu1₀ hu2₀
     hr1u hr1yu hr2u hr2yu hny₀ hnz₀ hoLy1₀ hoLy2₀ hoLz1₀ hoLz2₀
   rcases _cC hxyz₀ htr₀ r₁ with
     ⟨hxyz',htr',hfx',hfy',hfz',p,a5,r,a6⟩
   set sw:=swap r₁.succ (0:Fin (d₀ + 1));set x':=sw*_t x₀*sw;set y':=sw*_t y₀;set z':=_t z₀*sw;set g':=sw g₀.succ;have b:sw⁻¹ = sw:=Equiv.swap_inv _ _
   have a0:fullCycleType x'=_D f k (s₀ + 1):=by
     rw [hfx',hfx₀,_D,_D,cons_add,add_assoc];congr 2;rw [replicate_add,replicate_one]
   have a1:fullCycleType y'=(a₁ + 1)::ₘa₂::ₘbr:=by
     rw [hoLy1₀,hfy₀] at hfy';exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
   have a2:fullCycleType z'=(b₁ + 1)::ₘb₂::ₘcr:=by
     rw [hoLz1₀,hfz₀] at hfz';exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
   have j:oL x' g'=f:=by have h1:=_cE (_t x₀) sw g₀.succ;rw [b] at h1;rw [h1,_z,hg₀]
   have a:∀ w:Fin d₀,x'.SameCycle g' (sw w.succ)↔x₀.SameCycle g₀ w:=by intro w;have h1:=_at (_t x₀) sw g₀.succ w.succ;rw [b] at h1;exact h1.trans (_x x₀ g₀ w)
   have c:y'.SameCycle 0 r₁.succ:=by
     refine ⟨1,?_⟩
     show sw (_t y₀ 0)=r₁.succ
     rw [_Q,swap_apply_right]
   have i:z'.SameCycle r₁.succ 0:=by
     refine ⟨1,?_⟩
     show _t z₀ (sw r₁.succ)=0
     rw [swap_apply_left,_Q]
   have l:∀ w:Fin d₀,y'.SameCycle w.succ (sw w.succ):=by
     intro w
     by_cases hw:w=r₁
     . subst hw;rw [swap_apply_left];exact c.symm
     . rw [swap_apply_of_ne_of_ne (fun h0=>hw (Fin.succ_injective _ h0)) (Fin.succ_ne_zero w)]
   have m:∀ w:Fin d₀,z'.SameCycle w.succ (sw w.succ):=by
     intro w
     by_cases hw:w=r₁
     . subst hw;rw [swap_apply_left];exact i
     . rw [swap_apply_of_ne_of_ne (fun h0=>hw (Fin.succ_injective _ h0)) (Fin.succ_ne_zero w)]
   have a3:∀ q:Fin (d₀ + 1),∃ e:Fin (d₀ + 1),x'.SameCycle g' e/\y'.SameCycle q e:=by
     intro q
     refine Fin.cases ?_ ?_ q
     . rcases hfY₀ r₁ with ⟨e,aa,ao⟩
       exact ⟨sw e.succ,(a e).mpr aa, c.trans (((_Y y₀ r₁ r₁ e).mpr ao).trans (l e))⟩
     . intro w;rcases hfY₀ w with ⟨e,aa,ao⟩
       exact ⟨sw e.succ,(a e).mpr aa, ((_Y y₀ r₁ w e).mpr ao).trans (l e)⟩
   have a4:∀ q:Fin (d₀ + 1),∃ e:Fin (d₀ + 1),x'.SameCycle g' e/\z'.SameCycle q e:=by
     intro q
     refine Fin.cases ?_ ?_ q
     . rcases hfZ₀ r₁ with ⟨e,aa,ap⟩
       exact ⟨sw e.succ,(a e).mpr aa, i.symm.trans (((_v z₀ r₁ r₁ e).mpr ap).trans (m e))⟩
     . intro w;rcases hfZ₀ w with ⟨e,aa,ap⟩
       exact ⟨sw e.succ,(a e).mpr aa, ((_v z₀ r₁ w e).mpr ap).trans (m e)⟩
   have ah:sw u₀.succ=u₀.succ :=
     swap_apply_of_ne_of_ne (fun h0=>hr1u (Fin.succ_injective _ h0).symm) (Fin.succ_ne_zero u₀)
   have n:sw (y₀ u₀).succ=(y₀ u₀).succ :=
     swap_apply_of_ne_of_ne (fun h0=>hr1yu (Fin.succ_injective _ h0).symm) (Fin.succ_ne_zero _)
   have o:y' u₀.succ=(y₀ u₀).succ:=by
     show sw (_t y₀ u₀.succ)=(y₀ u₀).succ
     rw [_H,n]
   have al:x'.SameCycle g' u₀.succ:=by rw [← ah];exact (a u₀).mpr hu1₀
   have am:x'.SameCycle g' (y' u₀.succ):=by rw [o,← n];exact (a (y₀ u₀)).mpr hu2₀
   refine ⟨x',y',z',g',u₀.succ,r₁.succ,r₂.succ,hxyz',htr',a0,a1,a2,
     j,a3,a4,al,am,
     fun h0=>hr1u (Fin.succ_injective _ h0),
     by rw [o];exact fun h0=>hr1yu (Fin.succ_injective _ h0),
     fun h0=>hr2u (Fin.succ_injective _ h0),
     by rw [o];exact fun h0=>hr2yu (Fin.succ_injective _ h0),
     (p r₂ hny₀).2,(r r₂ hnz₀).2,
     by rw [(a5 r₁ (SameCycle.refl _ _)).1,hoLy1₀],
     by rw [(p r₂ hny₀).1,hoLy2₀],
     by rw [(a6 r₁ (SameCycle.refl _ _)).1,hoLz1₀],
     by rw [(r r₂ hnz₀).1,hoLz2₀]⟩
 have an:∀ t:ℕ,
     ∃ (x' y' z':Perm (Fin (d+2*t))) (g' u' e₁' e₂':Fin (d+2*t)),
       x'*y'*z'=1/\Transitive x' y' z' /\
       fullCycleType x'=_D f k (s+2*t) /\
       fullCycleType y'=(w₁ + t)::ₘ(w₂ + t)::ₘbr /\
       fullCycleType z'=(v₁ + t)::ₘ(v₂ + t)::ₘcr /\
       oL x' g'=f /\
       (∀ v,∃ e,x'.SameCycle g' e/\y'.SameCycle v e) /\
       (∀ v,∃ e,x'.SameCycle g' e/\z'.SameCycle v e) /\
       x'.SameCycle g' u'/\x'.SameCycle g' (y' u') /\
       e₁'≠ u'/\e₁'≠ y' u'/\e₂'≠ u'/\e₂'≠ y' u' /\
       ¬ y'.SameCycle e₁' e₂'/\¬ z'.SameCycle e₁' e₂' /\
       oL y' e₁'=w₁ + t/\oL y' e₂'=w₂ + t/\oL z' e₁'=v₁ + t/\oL z' e₂'=v₂ + t:=by
   intro t
   induction t with
   | zero =>
     exact ⟨x,y,z,g,u,e₁,e₂,ai,aq,ar,as,au,hg,a8,a9, av,aw,aj,ab,ak,ac,ax,ay,ad,ae,af,ag⟩
   | succ t ih =>
     rcases ih with ⟨x₀,y₀,z₀,g₀,u₀,r₁,r₂, hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hg₀,hfY₀,hfZ₀,hu1₀,hu2₀, hr1u,hr1yu,hr2u,hr2yu,hny₀,hnz₀,hoLy1₀,hoLy2₀,hoLz1₀,hoLz2₀⟩
     rcases a7 hxyz₀ htr₀ hfx₀ hfy₀ hfz₀ hg₀ hfY₀ hfZ₀ hu1₀ hu2₀
         hr1u hr1yu hr2u hr2yu hny₀ hnz₀ hoLy1₀ hoLy2₀ hoLz1₀ hoLz2₀ with
       ⟨x₁,y₁,z₁,g₁,u₁,r₁₁,r₂₁, hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hg₁,hfY₁,hfZ₁,hu1₁,hu2₁, hr1u₁,hr1yu₁,hr2u₁,hr2yu₁,hny₁,hnz₁,hoLy1₁,hoLy2₁,hoLz1₁,hoLz2₁⟩
     rw [cons_swap] at hfy₁ hfz₁
     rcases a7 hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hg₁ hfY₁ hfZ₁ hu1₁ hu2₁
         hr2u₁ hr2yu₁ hr1u₁ hr1yu₁ (fun h=>hny₁ h.symm) (fun h=>hnz₁ h.symm)
         hoLy2₁ hoLy1₁ hoLz2₁ hoLz1₁ with
       ⟨x₂,y₂,z₂,g₂,u₂,r₂₂,r₁₂, hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hg₂,hfY₂,hfZ₂,hu1₂,hu2₂, hr2u₂,hr2yu₂,hr1u₂,hr1yu₂,hny₂,hnz₂,hoLy2₂,hoLy1₂,hoLz2₂,hoLz1₂⟩
     rw [cons_swap] at hfy₂ hfz₂
     exact ⟨x₂,y₂,z₂,g₂,u₂,r₁₂,r₂₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hg₂,hfY₂,hfZ₂, hu1₂,hu2₂,hr1u₂,hr1yu₂,hr2u₂,hr2yu₂,fun h=>hny₂ h.symm,fun h=>hnz₂ h.symm, hoLy1₂,hoLy2₂,hoLz1₂,hoLz2₂⟩
 intro t;rcases an t with ⟨x',y',z',g',u',_,_,h1,h2,h3,h4,h5,h6,h7,h8,h9,az,_⟩;exact ⟨x',y',z',g',u',h1,h2,h3,h4,h5,h6,h7,h8,h9,az⟩
private def _cd:ℕ -> ℕ -> List Bool
 | 0,_=>[]
 | fuel+1,n=>if n<=1 then [] else (n % 2 == 1) :: _cd fuel (n / 2)
private def _aX (n:ℕ):List Bool:=_cd 16 n
private def _d {d:ℕ} (hd:0< d) (L:List ℕ) (i:Fin d):Fin d :=
 let v:=L.getD i.val 0
 if h:v< d then ⟨v,h⟩ else ⟨0,hd⟩
private lemma _r {d:ℕ} {p:Perm (Fin d)} {f:Fin d-> Fin d} (hp:∀ v,p v=f v) (n:ℕ) (u:Fin d):(p ^ n) u=(f^[n]) u/\(p^[n]) u=(f^[n]) u:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [pow_succ',Equiv.Perm.mul_apply,Function.iterate_succ_apply', Function.iterate_succ_apply',ih.1,ih.2,hp];exact ⟨rfl,rfl⟩
private lemma _ak {d f k s:ℕ} {b c:Multiset ℕ} (Lx Ly Lz:List (List (Fin d))) (ax ay az ap:List ℕ) (g:Fin d) (kxy ky kxz kz:List ℕ) (hd:0< d:=by omega) (hf:0< f:=by omega) (hLx:(∀ l ∈ Lx,l.Nodup)/\(∀ l ∈ Lx,2<= l.length)/\Lx.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide) (hLy:(∀ l ∈ Ly,l.Nodup)/\(∀ l ∈ Ly,2<= l.length)/\Ly.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide) (hLz:(∀ l ∈ Lz,l.Nodup)/\(∀ l ∈ Lz,2<= l.length)/\Lz.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide) (hfx_val:∀ v:Fin d,_u Lx v=_d hd ax v:=by intro v;fin_cases v <;> decide) (hfy_val:∀ v:Fin d,_u Ly v=_d hd ay v:=by intro v;fin_cases v <;> decide) (hfz_val:∀ v:Fin d,_u Lz v=_d hd az v:=by intro v;fin_cases v <;> decide) (hx_eq:∀ v:Fin d,_d hd ay (_d hd az (_d hd ax v))=v:=by decide) (hpaths:∀ v:Fin d, _aO (_d hd ay) (_d hd az) (_aX (ap.getD v.val 0)) ⟨0,hd⟩=v:=by decide) (hfx:(Lx.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lx.map List.length).sum) 1=_D f k s:=by simp only [_D];decide) (hfy:(Ly.map List.length:Multiset ℕ)+Multiset.replicate (d - (Ly.map List.length).sum) 1=b:=by decide) (hfz:(Lz.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lz.map List.length).sum) 1=c:=by decide) (hg_cyc:((_d hd ax)^[f]) g=g:=by decide) (hg_min:∀ j:Fin f,0< j.val->((_d hd ax)^[j.val]) g≠ g:=by decide) (hfaceY:∀ v:Fin d, ((_d hd ax)^[kxy.getD v.val 0]) g=((_d hd ay)^[ky.getD v.val 0]) v:=by decide) (hfaceZ:∀ v:Fin d, ((_d hd ax)^[kxz.getD v.val 0]) g=((_d hd az)^[kz.getD v.val 0]) v:=by decide):_b d f k s b c:=by
 let x:=_u Lx;let y:=_u Ly;let z:=_u Lz
 have a:=_bQ hd x y z (_d hd ay) (_d hd az) (_d hd ax)
   (fun v=>_aX (ap.getD v.val 0)) hfy_val hfz_val hfx_val hx_eq hpaths
 have e:=_aR x (_d hd ax) hfx_val g f hf hg_cyc hg_min;refine ⟨x,y,z,g,a.1,a.2,?_,?_,?_,e.1,?_,?_⟩
 . rw [_C x Lx rfl hLx.1 hLx.2.1 hLx.2.2];exact hfx
 . rw [_C y Ly rfl hLy.1 hLy.2.1 hLy.2.2];exact hfy
 . rw [_C z Lz rfl hLz.1 hLz.2.1 hLz.2.2];exact hfz
 . intro v;refine ⟨((_d hd ax)^[kxy.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r hfx_val (kxy.getD v.val 0) g).1
   . exact _n
       ((_r hfy_val (ky.getD v.val 0) v).1.trans (hfaceY v).symm)
 . intro v;refine ⟨((_d hd ax)^[kxz.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r hfx_val (kxz.getD v.val 0) g).1
   . exact _n
       ((_r hfz_val (kz.getD v.val 0) v).1.trans (hfaceZ v).symm)
private lemma _o {d f k s:ℕ} {b c:Multiset ℕ}
   (Lx Ly Lz:List (List (Fin d)))
   (ax ay az ap:List ℕ) (g:Fin d)
   (kxy ky kxz kz:List ℕ)
   (u:Fin d) (ku kyu:ℕ)
   (hd:0< d:=by omega) (hf:0< f:=by omega)
   (hLx:(∀ l ∈ Lx,l.Nodup)/\(∀ l ∈ Lx,2<= l.length) /\
     Lx.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hLy:(∀ l ∈ Ly,l.Nodup)/\(∀ l ∈ Ly,2<= l.length) /\
     Ly.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hLz:(∀ l ∈ Lz,l.Nodup)/\(∀ l ∈ Lz,2<= l.length) /\
     Lz.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hfx_val:∀ v:Fin d,_u Lx v=_d hd ax v:=by intro v;fin_cases v <;> decide)
   (hfy_val:∀ v:Fin d,_u Ly v=_d hd ay v:=by intro v;fin_cases v <;> decide)
   (hfz_val:∀ v:Fin d,_u Lz v=_d hd az v:=by intro v;fin_cases v <;> decide)
   (hx_eq:∀ v:Fin d,_d hd ay (_d hd az (_d hd ax v))=v:=by decide)
   (hpaths:∀ v:Fin d,
     _aO (_d hd ay) (_d hd az) (_aX (ap.getD v.val 0)) ⟨0,hd⟩=v:=by decide)
   (hfx:(Lx.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lx.map List.length).sum) 1 =
     _D f k s:=by simp only [_D];decide)
   (hfy:(Ly.map List.length:Multiset ℕ)+Multiset.replicate (d - (Ly.map List.length).sum) 1=b:=by decide)
   (hfz:(Lz.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lz.map List.length).sum) 1=c:=by decide)
   (hg_cyc:((_d hd ax)^[f]) g=g:=by decide)
   (hg_min:∀ j:Fin f,0< j.val->((_d hd ax)^[j.val]) g≠ g:=by decide)
   (hfaceY:∀ v:Fin d,
     ((_d hd ax)^[kxy.getD v.val 0]) g=((_d hd ay)^[ky.getD v.val 0]) v:=by decide)
   (hfaceZ:∀ v:Fin d,
     ((_d hd ax)^[kxz.getD v.val 0]) g=((_d hd az)^[kz.getD v.val 0]) v:=by decide)
   (hu1:((_d hd ax)^[ku]) g=u:=by decide)
   (hu2:((_d hd ax)^[kyu]) g=_d hd ay u:=by decide) :
   _a d f k s b c:=by
 let x:=_u Lx;let y:=_u Ly;let z:=_u Lz
 have a:=_bQ hd x y z (_d hd ay) (_d hd az) (_d hd ax)
   (fun v=>_aX (ap.getD v.val 0)) hfy_val hfz_val hfx_val hx_eq hpaths
 have e:=_aR x (_d hd ax) hfx_val g f hf hg_cyc hg_min;refine ⟨x,y,z,g,u,a.1,a.2,?_,?_,?_,e.1,?_,?_,?_,?_⟩
 . rw [_C x Lx rfl hLx.1 hLx.2.1 hLx.2.2];exact hfx
 . rw [_C y Ly rfl hLy.1 hLy.2.1 hLy.2.2];exact hfy
 . rw [_C z Lz rfl hLz.1 hLz.2.1 hLz.2.2];exact hfz
 . intro v;refine ⟨((_d hd ax)^[kxy.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r hfx_val (kxy.getD v.val 0) g).1
   . exact _n
       ((_r hfy_val (ky.getD v.val 0) v).1.trans (hfaceY v).symm)
 . intro v;refine ⟨((_d hd ax)^[kxz.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r hfx_val (kxz.getD v.val 0) g).1
   . exact _n
       ((_r hfz_val (kz.getD v.val 0) v).1.trans (hfaceZ v).symm)
 . exact _n ((_r hfx_val ku g).1.trans hu1)
 . exact _n
     ((_r hfx_val kyu g).1.trans (hu2.trans (hfy_val u).symm))
private lemma _aW {d₂ L₁ L₂ dk ds:ℕ} {b₂ c₂:Multiset ℕ}
   (Lx Ly Lz:List (List (Fin d₂)))
   (ax ay az ap:List ℕ) (a:Fin d₂)
   (wxy kxy ky wxz kxz kz:List ℕ)
   (hd:0< d₂:=by omega) (hL1:0< L₁:=by omega) (hL2:0< L₂:=by omega)
   (hLx:(∀ l ∈ Lx,l.Nodup)/\(∀ l ∈ Lx,2<= l.length) /\
     Lx.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hLy:(∀ l ∈ Ly,l.Nodup)/\(∀ l ∈ Ly,2<= l.length) /\
     Ly.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hLz:(∀ l ∈ Lz,l.Nodup)/\(∀ l ∈ Lz,2<= l.length) /\
     Lz.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2):=by decide)
   (hfx_val:∀ v:Fin d₂,_u Lx v=_d hd ax v:=by decide)
   (hfy_val:∀ v:Fin d₂,_u Ly v=_d hd ay v:=by decide)
   (hfz_val:∀ v:Fin d₂,_u Lz v=_d hd az v:=by decide)
   (hx_eq:∀ v:Fin d₂,_d hd ay (_d hd az (_d hd ax v))=v:=by decide)
   (hpaths:∀ v:Fin d₂,
     _aO (_d hd ay) (_d hd az) (_aX (ap.getD v.val 0)) ⟨0,hd⟩=v:=by decide)
   (hfx:(Lx.map List.length:Multiset ℕ)+Multiset.replicate (d₂ - (Lx.map List.length).sum) 1 =
     L₁::ₘL₂::ₘ(Multiset.replicate dk 2+Multiset.replicate ds 1):=by decide)
   (hfy:(Ly.map List.length:Multiset ℕ)+Multiset.replicate (d₂ - (Ly.map List.length).sum) 1=b₂:=by decide)
   (hfz:(Lz.map List.length:Multiset ℕ)+Multiset.replicate (d₂ - (Lz.map List.length).sum) 1=c₂:=by decide)
   (ha_cyc:((_d hd ax)^[L₁]) a=a:=by decide)
   (ha_min:∀ j:Fin L₁,0< j.val->((_d hd ax)^[j.val]) a≠ a:=by decide)
   (hya_cyc:((_d hd ax)^[L₂]) (_d hd ay a)=_d hd ay a:=by decide)
   (hya_min:∀ j:Fin L₂,0< j.val ->
     ((_d hd ax)^[j.val]) (_d hd ay a)≠ _d hd ay a:=by decide)
   (hneq_cyc:∀ j:Fin L₁,((_d hd ax)^[j.val]) a≠ _d hd ay a:=by decide)
   (hfaceY:∀ u:Fin d₂,
     ((_d hd ax)^[kxy.getD u.val 0])
       (if wxy.getD u.val 0=0 then a else _d hd ay a) =
     ((_d hd ay)^[ky.getD u.val 0]) u:=by decide)
   (hfaceZ:∀ u:Fin d₂,
     ((_d hd ax)^[kxz.getD u.val 0])
       (if wxz.getD u.val 0=0 then a else _d hd ay a) =
     ((_d hd az)^[kz.getD u.val 0]) u:=by decide) :
   _ca d₂ L₁ L₂ dk ds b₂ c₂:=by
 let x:=_u Lx;let y:=_u Ly;let z:=_u Lz
 have f:=_bQ hd x y z (_d hd ay) (_d hd az) (_d hd ax)
   (fun v=>_aX (ap.getD v.val 0)) hfy_val hfz_val hfx_val hx_eq hpaths
 have g:=_aR x (_d hd ax) hfx_val a L₁ hL1 ha_cyc ha_min;have e:=_aR x (_d hd ax) hfx_val (_d hd ay a) L₂ hL2 hya_cyc hya_min;have b:y a=_d hd ay a:=hfy_val a;refine ⟨x,y,z,a,f.1,f.2,?_,?_,?_,g.1,?_,?_,?_,?_⟩
 . rw [_C x Lx rfl hLx.1 hLx.2.1 hLx.2.2];exact hfx
 . rw [_C y Ly rfl hLy.1 hLy.2.1 hLy.2.2];exact hfy
 . rw [_C z Lz rfl hLz.1 hLz.2.1 hLz.2.2];exact hfz
 . rw [b];exact e.1
 . intro h;have d:y a ∈ _G x a:=_q.mpr h;rw [g.2,mem_image] at d;rcases d with ⟨j,_,hj⟩;rw [(_r hfx_val j.val a).2,b] at hj;exact hneq_cyc j hj
 . intro u
   by_cases h0:wxy.getD u.val 0=0
   . refine ⟨((_d hd ax)^[kxy.getD u.val 0]) a,Or.inl ?_,?_⟩
     . exact _n (_r hfx_val (kxy.getD u.val 0) a).1
     . have c:=hfaceY u;simp only [h0,ite_true] at c
       exact _n
         ((_r hfy_val (ky.getD u.val 0) u).1.trans c.symm)
   . refine ⟨((_d hd ax)^[kxy.getD u.val 0]) (_d hd ay a),Or.inr ?_,?_⟩
     . rw [b]
       exact _n
         (_r hfx_val (kxy.getD u.val 0) (_d hd ay a)).1
     . have c:=hfaceY u;simp only [h0,ite_false] at c
       exact _n
         ((_r hfy_val (ky.getD u.val 0) u).1.trans c.symm)
 . intro u
   by_cases h0:wxz.getD u.val 0=0
   . refine ⟨((_d hd ax)^[kxz.getD u.val 0]) a,Or.inl ?_,?_⟩
     . exact _n (_r hfx_val (kxz.getD u.val 0) a).1
     . have c:=hfaceZ u;simp only [h0,ite_true] at c
       exact _n
         ((_r hfz_val (kz.getD u.val 0) u).1.trans c.symm)
   . refine ⟨((_d hd ax)^[kxz.getD u.val 0]) (_d hd ay a),Or.inr ?_,?_⟩
     . rw [b]
       exact _n
         (_r hfx_val (kxz.getD u.val 0) (_d hd ay a)).1
     . have c:=hfaceZ u;simp only [h0,ite_false] at c
       exact _n
         ((_r hfz_val (kz.getD u.val 0) u).1.trans c.symm)
private lemma _bv {d f k s w₁ w₂ v₁ v₂:ℕ} {br cr:Multiset ℕ}
   (hd:0< d) (hf:0< f) (af:0< w₁) (ag:0< w₂) (ah:0< v₁) (ai:0< v₂)
   (Lx Ly Lz:List (List (Fin d)))
   (ax ay az ap:List ℕ) (g:Fin d)
   (kxy ky kxz kz:List ℕ)
   (u:Fin d) (ku kyu:ℕ) (e₁ e₂:Fin d)
   (a8:(∀ l ∈ Lx,l.Nodup)/\(∀ l ∈ Lx,2<= l.length)/\Lx.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2))
   (a9:(∀ l ∈ Ly,l.Nodup)/\(∀ l ∈ Ly,2<= l.length)/\Ly.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2))
   (aa:(∀ l ∈ Lz,l.Nodup)/\(∀ l ∈ Lz,2<= l.length)/\Lz.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2))
   (b:∀ v:Fin d,_u Lx v=_d hd ax v)
   (a:∀ v:Fin d,_u Ly v=_d hd ay v)
   (c:∀ v:Fin d,_u Lz v=_d hd az v)
   (a4:∀ v:Fin d,_d hd ay (_d hd az (_d hd ax v))=v)
   (w:∀ v:Fin d, _aO (_d hd ay) (_d hd az) (_aX (ap.getD v.val 0)) ⟨0,hd⟩=v)
   (aj:(Lx.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lx.map List.length).sum) 1=_D f k s)
   (ak:(Ly.map List.length:Multiset ℕ)+Multiset.replicate (d - (Ly.map List.length).sum) 1=w₁::ₘw₂::ₘbr)
   (al:(Lz.map List.length:Multiset ℕ)+Multiset.replicate (d - (Lz.map List.length).sum) 1=v₁::ₘv₂::ₘcr)
   (a0:((_d hd ax)^[f]) g=g)
   (a1:∀ j:Fin f,0< j.val->((_d hd ax)^[j.val]) g≠ g)
   (a2:∀ v:Fin d, ((_d hd ax)^[kxy.getD v.val 0]) g=((_d hd ay)^[ky.getD v.val 0]) v)
   (a3:∀ v:Fin d, ((_d hd ax)^[kxz.getD v.val 0]) g=((_d hd az)^[kz.getD v.val 0]) v)
   (am:((_d hd ax)^[ku]) g=u)
   (an:((_d hd ax)^[kyu]) g=_d hd ay u)
   (a7:e₁≠ u/\e₁≠ _d hd ay u/\e₂≠ u/\e₂≠ _d hd ay u)
   (h:((_d hd ay)^[w₁]) e₁=e₁)
   (i:∀ j:Fin w₁,0< j.val->((_d hd ay)^[j.val]) e₁≠ e₁)
   (m:((_d hd ay)^[w₂]) e₂=e₂)
   (n:∀ j:Fin w₂,0< j.val->((_d hd ay)^[j.val]) e₂≠ e₂)
   (ao:∀ j:Fin w₁,((_d hd ay)^[j.val]) e₁≠ e₂)
   (o:((_d hd az)^[v₁]) e₁=e₁)
   (p:∀ j:Fin v₁,0< j.val->((_d hd az)^[j.val]) e₁≠ e₁)
   (q:((_d hd az)^[v₂]) e₂=e₂)
   (r:∀ j:Fin v₂,0< j.val->((_d hd az)^[j.val]) e₂≠ e₂)
   (aq:∀ j:Fin v₁,((_d hd az)^[j.val]) e₁≠ e₂) :
   ∀ t:ℕ,_a (d+2*t) f k (s+2*t)
     ((w₁ + t)::ₘ(w₂ + t)::ₘbr) ((v₁ + t)::ₘ(v₂ + t)::ₘcr):=by
 let x:=_u Lx;let y:=_u Ly;let z:=_u Lz
 have ae:=_bQ hd x y z (_d hd ay) (_d hd az) (_d hd ax)
   (fun v=>_aX (ap.getD v.val 0)) a c b a4 w
 have ar:=_aR x (_d hd ax) b g f hf a0 a1;have a5:=_aR y (_d hd ay) a e₁ w₁ af h i;have ab:=_aR y (_d hd ay) a e₂ w₂ ag m n;have a6:=_aR z (_d hd az) c e₁ v₁ ah o p;have ac:=_aR z (_d hd az) c e₂ v₂ ai q r
 refine _bS (x:=x) (y:=y) (z:=z) (g:=g) (u:=u) (e₁:=e₁) (e₂:=e₂)
   ae.1 ae.2 ?_ ?_ ?_ ar.1 ?_ ?_ ?_ ?_ a7.1 ?_ a7.2.2.1 ?_ ?_ ?_ a5.1 ab.1 a6.1 ac.1
 . rw [_C x Lx rfl a8.1 a8.2.1 a8.2.2];exact aj
 . rw [_C y Ly rfl a9.1 a9.2.1 a9.2.2];exact ak
 . rw [_C z Lz rfl aa.1 aa.2.1 aa.2.2];exact al
 . intro v;refine ⟨((_d hd ax)^[kxy.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r b (kxy.getD v.val 0) g).1
   . exact _n
       ((_r a (ky.getD v.val 0) v).1.trans (a2 v).symm)
 . intro v;refine ⟨((_d hd ax)^[kxz.getD v.val 0]) g,?_,?_⟩
   . exact _n (_r b (kxz.getD v.val 0) g).1
   . exact _n
       ((_r c (kz.getD v.val 0) v).1.trans (a3 v).symm)
 . exact _n ((_r b ku g).1.trans am)
 . exact _n
     ((_r b kyu g).1.trans (an.trans (a u).symm))
 . rw [a u];exact a7.2.1
 . rw [a u];exact a7.2.2.2
 . intro ad;have e:e₂ ∈ _G y e₁:=_q.mpr ad;rw [a5.2,mem_image] at e;rcases e with ⟨j,_,hj⟩;rw [(_r a j.val e₁).2] at hj;exact ao j hj
 . intro ad;have e:e₂ ∈ _G z e₁:=_q.mpr ad;rw [a6.2,mem_image] at e;rcases e with ⟨j,_,hj⟩;rw [(_r c j.val e₁).2] at hj;exact aq j hj
private lemma _cK {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+5) (f+3) (k+1) (s+0) (b+{5}) (c+{5}) :=
 _a8 h (_aW (d₂:=5) (L₁:=2) (L₂:=1) (dk:=1) (ds:=0) (b₂:={5}) (c₂:={5}) [[0,1],[2,3]] [[0,3,1,2,4]] [[0,3,1,4,2]] [1,0,3,2,4] [3,2,4,1,0] [3,4,0,1,2] [1,4,8,2,9] ⟨2,by omega⟩ [0,0,0,0,1] [1,0,0,1,0] [1,1,0,0,0] [0,1,0,0,1] [1,0,0,1,0] [1,1,0,0,0])
private lemma _bX {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+6) (f+2) (k+2) (s+0) (b+{6}) (c+{6}) :=
 _a8 h (_aW (d₂:=6) (L₁:=1) (L₂:=1) (dk:=2) (ds:=0) (b₂:={6}) (c₂:={6}) [[0,1],[2,3]] [[0,2,4,5,1,3]] [[0,5,4,2,1,3]] [1,0,3,2,4,5] [2,3,4,0,5,1] [5,3,1,0,2,4] [1,5,2,10,4,3] ⟨4,by omega⟩ [0,0,0,0,0,1] [0,0,0,0,0,0] [2,4,1,3,0,0] [1,1,1,1,0,1] [0,0,0,0,0,0] [1,3,4,2,0,0])
private lemma _cu {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+6) (f+4) (k+1) (s+0) (b+{6}) (c+{3,3}) :=
 _a8 h (_aW (d₂:=6) (L₁:=2) (L₂:=2) (dk:=1) (ds:=0) (b₂:={6}) (c₂:={3,3}) [[0,1],[2,3],[4,5]] [[0,4,2,1,5,3]] [[0,2,5],[1,3,4]] [1,0,3,2,5,4] [4,5,1,0,2,3] [2,3,5,4,1,0] [1,5,3,11,2,7] ⟨0,by omega⟩ [0,0,0,0,1,1] [0,1,1,0,0,1] [0,0,1,1,0,0] [0,0,1,1,1,1] [0,1,1,0,0,1] [0,0,1,1,0,0])
private lemma _bW {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+8) (f+4) (k+2) (s+0) (b+{4,4}) (c+{4,4}) :=
 _a8 h (_aW (d₂:=8) (L₁:=2) (L₂:=2) (dk:=2) (ds:=0) (b₂:={4,4}) (c₂:={4,4}) [[0,1],[2,3],[4,5],[6,7]] [[0,3,7,2],[1,4,6,5]] [[0,5,1,2],[3,7,4,6]] [1,0,3,2,5,4,7,6] [3,4,0,7,6,1,5,2] [5,2,0,7,6,1,3,4] [1,6,8,2,9,3,18,4] ⟨0,by omega⟩ [0,0,1,1,0,0,0,1] [0,1,1,0,1,1,1,1] [0,0,0,0,3,1,2,1] [0,0,1,1,1,0,1,1] [0,1,1,0,0,1,0,0] [0,0,0,0,2,1,1,3])
private lemma _cB {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+9) (f+5) (k+2) (s+0) (b+{6,3}) (c+{3,3,3}) :=
 _a8 h (_aW (d₂:=9) (L₁:=3) (L₂:=2) (dk:=2) (ds:=0) (b₂:={6,3}) (c₂:={3,3,3}) [[0,1,2],[3,4],[5,6],[7,8]] [[0,7,3,5,2,4],[1,8,6]] [[0,5,8],[1,4,7],[2,6,3]] [1,2,0,4,3,6,5,8,7] [7,8,4,5,0,2,1,3,6] [5,4,6,2,7,8,3,1,0] [1,5,6,4,11,3,13,2,7] ⟨0,by omega⟩ [0,0,0,0,0,0,0,1,1] [0,1,2,2,0,2,1,0,1] [0,0,0,2,1,1,1,0,0] [0,0,0,0,1,1,0,1,1] [0,1,2,2,0,1,2,0,1] [0,0,0,1,1,1,2,0,0])
private lemma _cv {d f k s:ℕ} {b c:Multiset ℕ}
   (h:_a d f k s b c) :
   _a (d+9) (f+7) (k+1) (s+0) (b+{3,3,3}) (c+{3,3,3}) :=
 _a8 h (_aW (d₂:=9) (L₁:=5) (L₂:=2) (dk:=1) (ds:=0) (b₂:={3,3,3}) (c₂:={3,3,3}) [[0,1,2,3,4],[5,6],[7,8]] [[0,7,3],[1,6,4],[2,8,5]] [[0,6,8],[1,3,5],[2,4,7]] [1,2,3,4,0,6,5,8,7] [7,6,8,0,1,2,4,3,5] [6,3,4,5,7,1,8,2,0] [1,12,5,4,6,9,3,2,7] ⟨0,by omega⟩ [0,0,0,0,0,0,0,1,1] [0,1,2,3,4,2,4,0,1] [0,0,0,0,0,1,1,0,0] [0,0,0,0,0,0,1,1,1] [0,1,2,3,4,1,1,0,1] [0,0,0,0,0,1,1,0,0])
private lemma _aG:_b 4 2 1 0 {4} {4}/\_a 5 3 1 0 {5} {3,2}/\_a 6 4 1 0 {6} {2,2,2}/\_b 5 1 2 0 {5} {5}/\_b 6 2 2 0 {6} {4,2}/\_b 6 2 2 0 {6} {3,3}/\_b 7 3 2 0 {7} {3,2,2}/\_b 8 4 2 0 {8} {2,2,2,2}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _ak (d:=4) (f:=2) (k:=1) (s:=0) (b:={4}) (c:={4}) [[0,1],[2,3]] [[0,3,1,2]] [[0,3,1,2]] [1,0,3,2] [3,2,0,1] [3,2,0,1] [1,4,8,2] ⟨0,by omega⟩ [0,1,0,1] [0,0,1,1] [0,1,0,1] [0,0,1,1]
 . exact _o (d:=5) (f:=3) (k:=1) (s:=0) (b:={5}) (c:={3,2}) [[0,1,2],[3,4]] [[0,3,1,4,2]] [[0,4],[1,2,3]] [1,2,0,4,3] [3,4,0,1,2] [4,2,3,1,0] [1,4,6,2,3] ⟨0,by omega⟩ [0,1,2,1,2] [0,0,0,1,1] [0,1,2,1,0] [0,0,0,1,1] ⟨2,by omega⟩ 2 0
 . exact _o (d:=6) (f:=4) (k:=1) (s:=0) (b:={6}) (c:={2,2,2}) [[0,1,2,3],[4,5]] [[0,1,4,2,3,5]] [[0,2],[1,5],[3,4]] [1,2,3,0,5,4] [1,4,3,5,2,0] [2,5,0,4,3,1] [1,2,3,6,4,5] ⟨0,by omega⟩ [0,1,2,3,2,0] [0,0,0,0,1,1] [0,1,2,3,3,1] [0,0,0,0,1,1] ⟨0,by omega⟩ 0 1
 . exact _ak (d:=5) (f:=1) (k:=2) (s:=0) (b:={5}) (c:={5}) [[1,2],[3,4]] [[0,3,1,4,2]] [[0,2,3,1,4]] [0,2,1,4,3] [3,4,0,1,2] [2,4,3,1,0] [1,4,3,2,8] ⟨0,by omega⟩ [0,0,0,0,0] [0,3,1,4,2] [0,0,0,0,0] [0,2,4,3,1]
 . exact _ak (d:=6) (f:=2) (k:=2) (s:=0) (b:={6}) (c:={4,2}) [[0,1],[2,3],[4,5]] [[0,4,3,1,2,5]] [[0,3,1,5],[2,4]] [1,0,3,2,5,4] [4,2,5,1,3,0] [3,5,4,1,2,0] [1,6,5,3,2,10] ⟨2,by omega⟩ [1,0,0,1,1,1] [2,1,0,0,1,3] [1,1,0,1,0,1] [1,3,0,0,1,2]
 . exact _ak (d:=6) (f:=2) (k:=2) (s:=0) (b:={6}) (c:={3,3}) [[0,1],[2,3],[4,5]] [[0,5,2,1,4,3]] [[0,2,4],[1,3,5]] [1,0,3,2,5,4] [5,4,1,0,3,2] [2,3,4,5,0,1] [1,5,3,11,7,2] ⟨0,by omega⟩ [0,1,1,0,0,1] [0,0,1,1,2,2] [0,1,0,1,0,1] [0,0,2,2,1,1]
 . exact _ak (d:=7) (f:=3) (k:=2) (s:=0) (b:={7}) (c:={3,2,2}) [[0,1,2],[3,4],[5,6]] [[0,6,1,4,5,2,3]] [[0,5],[1,3],[2,6,4]] [1,2,0,4,3,6,5] [6,4,3,0,5,2,1] [5,3,6,1,2,0,4] [1,4,6,9,5,3,2] ⟨0,by omega⟩ [0,1,2,0,2,2,1] [0,0,0,1,2,1,1] [0,1,2,1,2,0,2] [0,0,0,1,1,1,2]
 . exact _ak (d:=8) (f:=4) (k:=2) (s:=0) (b:={8}) (c:={2,2,2,2}) [[0,1,2,3],[4,5],[6,7]] [[0,5,1,7,2,4,3,6]] [[0,4],[1,6],[2,5],[3,7]] [1,2,3,0,5,4,7,6] [5,7,4,6,3,1,0,2] [4,6,5,7,0,2,1,3] [1,4,5,6,3,2,9,8] ⟨0,by omega⟩ [0,1,2,3,3,1,0,2] [0,0,0,0,1,1,1,1] [0,1,2,3,0,2,1,3] [0,0,0,0,1,1,1,1]
private lemma _bh:_a 6 4 1 0 {4,2} {4,2}/\_a 6 4 1 0 {4,2} {3,3}/\_a 7 5 1 0 {4,3} {3,2,2}/\_a 8 6 1 0 {5,3} {2,2,2,2}/\_a 8 6 1 0 {4,4} {2,2,2,2}/\_a 8 6 1 0 {3,3,2} {3,3,2}/\_a 9 7 1 0 {3,3,3} {3,2,2,2}/\_a 10 8 1 0 {4,3,3} {2,2,2,2,2}/\_a 12 10 1 0 {3,3,3,3} {2,2,2,2,2,2}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _o (d:=6) (f:=4) (k:=1) (s:=0) (b:={4,2}) (c:={4,2}) [[0,1,2,3],[4,5]] [[0,4,1,2],[3,5]] [[0,5],[1,2,4,3]] [1,2,3,0,5,4] [4,2,0,5,1,3] [5,2,4,1,3,0] [1,4,8,5,2,3] ⟨0,by omega⟩ [0,1,2,3,1,3] [0,0,0,0,1,1] [0,1,2,3,3,0] [0,0,0,0,1,1] ⟨1,by omega⟩ 1 2
 . exact _o (d:=6) (f:=4) (k:=1) (s:=0) (b:={4,2}) (c:={3,3}) [[0,1,2,3],[4,5]] [[0,5,2,3],[1,4]] [[0,2,4],[1,3,5]] [1,2,3,0,5,4] [5,4,3,0,1,2] [2,3,4,5,0,1] [1,5,3,6,7,2] ⟨0,by omega⟩ [0,1,2,3,1,2] [0,0,0,0,1,1] [0,1,2,3,0,1] [0,0,0,0,1,1] ⟨2,by omega⟩ 2 3
 . exact _o (d:=7) (f:=5) (k:=1) (s:=0) (b:={4,3}) (c:={3,2,2}) [[0,6,1,5,2],[3,4]] [[0,3,5],[1,4,2,6]] [[0,4],[1,2,3],[5,6]] [6,5,0,4,3,2,1] [3,4,6,5,2,0,1] [4,2,3,1,0,6,5] [1,5,6,2,3,4,9] ⟨0,by omega⟩ [0,2,4,3,4,3,1] [0,0,0,1,1,0,0] [0,2,4,2,0,3,1] [0,0,0,1,1,0,0] ⟨6,by omega⟩ 1 2
 . exact _o (d:=8) (f:=6) (k:=1) (s:=0) (b:={5,3}) (c:={2,2,2,2}) [[0,7,1,2,3,6],[4,5]] [[0,1,4,2,6],[3,5,7]] [[0,2],[1,5],[3,4],[6,7]] [7,2,3,6,5,4,0,1] [1,4,6,5,2,7,0,3] [2,5,0,4,3,1,7,6] [1,2,3,9,4,5,6,10] ⟨0,by omega⟩ [0,2,3,4,3,1,5,1] [0,0,0,0,1,1,0,0] [0,2,3,4,4,2,5,1] [0,0,0,0,1,1,0,0] ⟨0,by omega⟩ 0 2
 . exact _o (d:=8) (f:=6) (k:=1) (s:=0) (b:={4,4}) (c:={2,2,2,2}) [[0,7,1,2,6,3],[4,5]] [[0,1,4,6],[2,3,5,7]] [[0,2],[1,5],[3,4],[6,7]] [7,2,6,0,5,4,3,1] [1,4,3,5,6,7,0,2] [2,5,0,4,3,1,7,6] [1,2,3,6,4,5,8,10] ⟨0,by omega⟩ [0,2,3,5,4,1,4,1] [0,0,0,0,1,1,0,0] [0,2,3,5,5,2,4,1] [0,0,0,0,1,1,0,0] ⟨0,by omega⟩ 0 2
 . exact _o (d:=8) (f:=6) (k:=1) (s:=0) (b:={3,3,2}) (c:={3,3,2}) [[0,7,1,2,6,3],[4,5]] [[0,5,6],[1,4],[2,3,7]] [[0,2,4],[1,3,5],[6,7]] [7,2,6,0,5,4,3,1] [5,4,3,7,1,6,0,2] [2,3,4,5,0,1,7,6] [1,5,3,6,7,2,4,9] ⟨0,by omega⟩ [0,2,3,5,2,4,4,1] [0,0,0,0,1,1,0,0] [0,2,3,5,0,2,4,1] [0,0,0,0,1,1,0,0] ⟨7,by omega⟩ 1 3
 . exact _o (d:=9) (f:=7) (k:=1) (s:=0) (b:={3,3,3}) (c:={3,2,2,2}) [[0,6,1,8,5,2,7],[3,4]] [[0,3,5],[1,4,7],[2,6,8]] [[0,4],[1,2,3],[5,6],[7,8]] [6,8,7,4,3,2,1,0,5] [3,4,6,5,7,0,8,1,2] [4,2,3,1,0,6,5,8,7] [1,5,11,2,3,4,9,6,13] ⟨0,by omega⟩ [0,2,5,4,6,4,1,6,3] [0,0,0,1,1,0,0,0,0] [0,2,5,2,0,4,1,6,3] [0,0,0,1,1,0,0,0,0] ⟨6,by omega⟩ 1 3
 . exact _o (d:=10) (f:=8) (k:=1) (s:=0) (b:={4,3,3}) (c:={2,2,2,2,2}) [[0,7,1,9,2,6,8,3],[4,5]] [[0,9,6],[1,4,8],[2,3,5,7]] [[0,2],[1,5],[3,4],[6,7],[8,9]] [7,9,6,0,5,4,8,1,3,2] [9,4,3,5,8,7,0,2,1,6] [2,5,0,4,3,1,7,6,9,8] [1,10,3,6,13,12,4,9,5,2] ⟨0,by omega⟩ [0,2,4,7,6,1,5,1,6,3] [0,0,0,0,1,1,0,0,0,0] [0,2,4,7,7,2,5,1,6,3] [0,0,0,0,1,1,0,0,0,0] ⟨0,by omega⟩ 0 3
 . exact _o (d:=12) (f:=10) (k:=1) (s:=0) (b:={3,3,3,3}) (c:={2,2,2,2,2,2}) [[0,7,10,1,9,2,6,8,3,11],[4,5]] [[0,9,6],[1,4,8],[2,11,7],[3,5,10]] [[0,2],[1,5],[3,4],[6,7],[8,9],[10,11]] [7,9,6,11,5,4,8,10,3,2,1,0] [9,4,11,5,8,10,0,2,1,6,3,7] [2,5,0,4,3,1,7,6,9,8,11,10] [1,10,3,26,20,21,4,9,5,2,13,6] ⟨0,by omega⟩ [0,3,5,8,7,2,6,1,7,4,2,9] [0,0,0,0,1,1,0,0,0,0,0,0] [0,3,5,8,8,3,6,1,7,4,2,9] [0,0,0,0,1,1,0,0,0,0,0,0] ⟨0,by omega⟩ 0 4
private lemma _aP:_a 7 3 2 0 {4,3} {4,3}/\_a 7 3 2 0 {5,2} {5,2}/\_a 8 4 2 0 {5,3} {4,2,2}/\_a 8 4 2 0 {5,3} {3,3,2}/\_a 8 4 2 0 {4,4} {4,2,2}/\_a 8 4 2 0 {4,4} {3,3,2}/\_a 8 4 2 0 {6,2} {4,2,2}/\_a 8 4 2 0 {6,2} {3,3,2}/\_a 9 5 2 0 {6,3} {3,2,2,2}/\_a 9 5 2 0 {5,4} {3,2,2,2}/\_a 9 5 2 0 {5,2,2} {3,3,3}/\_a 9 5 2 0 {4,3,2} {3,3,3}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _o (d:=7) (f:=3) (k:=2) (s:=0) (b:={4,3}) (c:={4,3}) [[0,1,2],[3,4],[5,6]] [[0,5,4,6],[1,2,3]] [[0,1,6],[2,3,5,4]] [1,2,0,4,3,6,5] [5,2,3,1,6,4,0] [1,6,3,5,2,4,0] [1,3,6,12,4,2,7] ⟨0,by omega⟩ [0,1,2,1,0,0,0] [0,0,0,1,2,3,1] [0,1,2,2,2,2,0] [0,0,0,3,1,2,1] ⟨1,by omega⟩ 1 2
 . exact _o (d:=7) (f:=3) (k:=2) (s:=0) (b:={5,2}) (c:={5,2}) [[0,1,2],[3,4],[5,6]] [[0,5,4,6,2],[1,3]] [[0,6],[1,2,3,5,4]] [1,2,0,4,3,6,5] [5,3,0,1,6,4,2] [6,2,3,5,1,4,0] [1,9,6,13,4,2,3] ⟨0,by omega⟩ [0,1,2,1,2,2,2] [0,0,0,1,2,3,1] [0,1,2,1,1,1,0] [0,0,0,3,1,2,1] ⟨2,by omega⟩ 2 0
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={5,3}) (c:={4,2,2}) [[0,1],[2,7,3,6],[4,5]] [[0,4,6,2,5],[1,7,3]] [[0,3,1,5],[2,4],[6,7]] [1,0,7,6,5,4,2,3] [4,7,5,1,6,0,2,3] [3,5,4,1,2,0,7,6] [1,6,5,3,2,10,4,9] ⟨2,by omega⟩ [3,1,0,2,3,3,3,1] [2,1,0,0,1,3,0,0] [2,2,0,2,0,2,3,1] [1,3,0,0,1,2,0,0] ⟨7,by omega⟩ 1 2
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={5,3}) (c:={3,3,2}) [[0,1,2,3],[4,5],[6,7]] [[0,6,4],[1,5,2,3,7]] [[0,2,7],[1,4],[3,5,6]] [1,2,3,0,5,4,7,6] [6,5,3,7,0,2,4,1] [2,4,7,5,1,6,3,0] [1,9,3,5,4,11,2,7] ⟨0,by omega⟩ [0,1,2,3,0,2,0,1] [0,0,0,0,1,1,2,1] [0,1,2,3,1,3,3,0] [0,0,0,0,1,2,1,1] ⟨2,by omega⟩ 2 3
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={4,4}) (c:={4,2,2}) [[0,1,2,3],[4,5],[6,7]] [[0,2,7,5],[1,4,3,6]] [[0,4,7,3],[1,5],[2,6]] [1,2,3,0,5,4,7,6] [2,4,7,6,3,0,1,5] [4,5,6,0,7,1,2,3] [1,10,2,6,3,8,5,4] ⟨0,by omega⟩ [0,1,2,3,3,0,1,0] [0,0,0,0,1,1,1,2] [0,1,2,3,3,1,2,3] [0,0,0,0,2,1,1,1] ⟨0,by omega⟩ 0 2
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={4,4}) (c:={3,3,2}) [[0,1,2,3],[4,5],[6,7]] [[0,4,7,3],[1,2,5,6]] [[0,7,5],[1,3],[2,6,4]] [1,2,3,0,5,4,7,6] [4,2,5,0,7,6,1,3] [7,3,6,1,2,0,4,5] [1,13,5,6,2,7,11,3] ⟨0,by omega⟩ [0,1,2,3,3,1,1,3] [0,0,0,0,2,2,1,1] [0,1,2,3,2,0,2,0] [0,0,0,0,1,1,2,2] ⟨1,by omega⟩ 1 2
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={6,2}) (c:={4,2,2}) [[0,1,2,3],[4,5],[6,7]] [[0,6,4,1,7,3],[2,5]] [[0,7],[1,3,5,6],[2,4]] [1,2,3,0,5,4,7,6] [6,7,5,0,1,2,4,3] [7,3,4,5,2,6,1,0] [1,5,9,6,4,13,2,3] ⟨0,by omega⟩ [0,1,2,3,1,2,1,3] [0,0,0,0,1,1,2,1] [0,1,2,3,2,1,1,0] [0,0,0,0,1,2,1,1] ⟨3,by omega⟩ 3 0
 . exact _o (d:=8) (f:=4) (k:=2) (s:=0) (b:={6,2}) (c:={3,3,2}) [[0,1,2,3],[4,5],[6,7]] [[0,5,1,3,6,4],[2,7]] [[0,1,4],[2,5,6],[3,7]] [1,2,3,0,5,4,7,6] [5,3,7,6,0,1,4,2] [1,4,5,7,0,6,2,3] [1,3,11,6,7,2,5,13] ⟨0,by omega⟩ [0,1,2,3,0,1,0,2] [0,0,0,0,1,1,2,1] [0,1,2,3,0,2,2,3] [0,0,0,0,1,2,1,1] ⟨1,by omega⟩ 1 3
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={6,3}) (c:={3,2,2,2}) [[0,1,2,3,4],[5,6],[7,8]] [[0,6,8],[1,7,2,3,5,4]] [[0,5],[1,8],[2,4],[3,7,6]] [1,2,3,4,0,6,5,8,7] [6,7,3,5,1,4,8,2,0] [5,8,4,7,2,0,3,6,1] [1,9,13,5,6,3,2,11,4] ⟨0,by omega⟩ [0,1,2,3,4,4,0,2,0] [0,0,0,0,0,1,2,1,1] [0,1,2,3,4,0,3,3,1] [0,0,0,0,0,1,1,2,1] ⟨2,by omega⟩ 2 3
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={5,4}) (c:={3,2,2,2}) [[0,1,8,2,7],[3,4],[5,6]] [[0,6,8,2,3],[1,4,5,7]] [[0,5],[1,3],[2,6,4],[7,8]] [1,8,7,4,3,6,5,0,2] [6,4,3,0,5,7,8,1,2] [5,3,6,1,2,0,4,8,7] [1,12,8,16,5,3,2,6,4] ⟨0,by omega⟩ [0,1,3,0,4,4,2,4,2] [0,0,0,1,2,1,1,0,0] [0,1,3,1,3,0,3,4,2] [0,0,0,1,1,1,2,0,0] ⟨8,by omega⟩ 2 3
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={5,2,2}) (c:={3,3,3}) [[0,7,1,2,8],[3,4],[5,6]] [[0,4,5,2,3],[1,6],[7,8]] [[0,7,3],[1,8,5],[2,6,4]] [7,2,8,4,3,6,5,1,0] [4,6,3,0,5,2,1,8,7] [7,8,6,0,2,1,4,3,5] [1,9,5,7,2,4,11,3,6] ⟨0,by omega⟩ [0,2,3,0,3,3,2,1,4] [0,0,0,1,2,1,1,0,0] [0,2,3,0,3,2,3,1,4] [0,0,0,1,1,1,2,0,0] ⟨7,by omega⟩ 1 4
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={4,3,2}) (c:={3,3,3}) [[0,1,2,3,4],[5,6],[7,8]] [[0,1,3,6],[2,7],[4,5,8]] [[0,8,2],[1,6,4],[3,7,5]] [1,2,3,4,0,6,5,8,7] [1,3,7,6,5,8,0,2,4] [8,6,0,7,1,3,4,5,2] [1,2,7,4,6,12,5,9,3] ⟨0,by omega⟩ [0,1,2,3,4,4,0,2,4] [0,0,0,0,0,2,1,1,1] [0,1,2,3,4,3,4,3,2] [0,0,0,0,0,1,1,2,1] ⟨0,by omega⟩ 0 1
private lemma _am:_a 9 5 2 0 {7,2} {3,2,2,2}/\_a 9 5 2 0 {5,2,2} {4,3,2}/\_a 9 5 2 0 {3,3,3} {3,3,3}/\_a 10 6 2 0 {7,3} {2,2,2,2,2}/\_a 10 6 2 0 {6,4} {2,2,2,2,2}/\_a 10 6 2 0 {5,5} {2,2,2,2,2}/\_a 10 6 2 0 {8,2} {2,2,2,2,2}/\_a 10 6 2 0 {4,3,3} {4,2,2,2}/\_a 10 6 2 0 {4,3,3} {3,3,2,2}/\_a 11 7 2 0 {5,3,3} {3,2,2,2,2}/\_a 11 7 2 0 {4,4,3} {3,2,2,2,2}/\_a 12 8 2 0 {6,3,3} {2,2,2,2,2,2}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={7,2}) (c:={3,2,2,2}) [[0,1,2,3,4],[5,6],[7,8]] [[0,5,3,4,6,2,7],[1,8]] [[0,3,6],[1,7],[2,8],[4,5]] [1,2,3,4,0,6,5,8,7] [5,8,7,4,6,3,2,0,1] [3,7,8,6,5,4,0,1,2] [1,57,14,3,5,2,7,28,29] ⟨0,by omega⟩ [0,1,2,3,4,3,2,0,1] [0,0,0,0,0,1,1,1,1] [0,1,2,3,4,4,0,1,2] [0,0,0,0,0,1,1,1,1] ⟨3,by omega⟩ 3 4
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={5,2,2}) (c:={4,3,2}) [[0,1,2,3,4],[5,6],[7,8]] [[0,5,1,8,3],[2,7],[4,6]] [[0,6],[1,3,7],[2,5,4,8]] [1,2,3,4,0,6,5,8,7] [5,8,7,0,6,1,4,2,3] [6,3,5,7,8,4,0,1,2] [1,4,17,9,5,2,3,19,8] ⟨0,by omega⟩ [0,1,2,3,4,1,4,2,3] [0,0,0,0,0,1,1,1,1] [0,1,2,3,4,4,0,1,2] [0,0,0,0,0,1,1,1,1] ⟨3,by omega⟩ 3 0
 . exact _o (d:=9) (f:=5) (k:=2) (s:=0) (b:={3,3,3}) (c:={3,3,3}) [[0,1,2,3,4],[5,6],[7,8]] [[0,5,3],[1,8,4],[2,6,7]] [[0,8,6],[1,3,7],[2,4,5]] [1,2,3,4,0,6,5,8,7] [5,8,6,0,1,3,7,2,4] [8,3,4,7,5,2,0,1,6] [1,12,5,4,6,2,7,9,3] ⟨0,by omega⟩ [0,1,2,3,4,3,2,2,4] [0,0,0,0,0,1,2,1,1] [0,1,2,3,4,2,0,1,0] [0,0,0,0,0,1,1,1,2] ⟨3,by omega⟩ 3 0
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={7,3}) (c:={2,2,2,2,2}) [[0,9,1,8,2,3],[4,5],[6,7]] [[0,5,8],[1,7,2,4,3,6,9]] [[0,4],[1,6],[2,5],[3,7],[8,9]] [9,8,3,0,5,4,7,6,2,1] [5,7,4,6,3,8,9,2,0,1] [4,6,5,7,0,2,1,3,9,8] [1,18,5,6,3,2,12,13,4,9] ⟨0,by omega⟩ [0,2,4,5,5,3,1,4,3,1] [0,0,0,0,1,1,1,1,0,0] [0,2,4,5,0,4,2,5,3,1] [0,0,0,0,1,1,1,1,0,0] ⟨9,by omega⟩ 1 2
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={6,4}) (c:={2,2,2,2,2}) [[0,1,2,3,4,5],[6,7],[8,9]] [[0,8,1,3,7,4],[2,9,5,6]] [[0,9],[1,4],[2,8],[3,6],[5,7]] [1,2,3,4,5,0,7,6,9,8] [8,3,9,7,0,6,2,4,1,5] [9,4,8,6,1,7,3,5,2,0] [1,4,5,8,9,6,12,13,2,3] ⟨0,by omega⟩ [0,1,2,3,4,5,2,4,1,5] [0,0,0,0,0,0,1,1,1,1] [0,1,2,3,4,5,3,5,2,0] [0,0,0,0,0,0,1,1,1,1] ⟨1,by omega⟩ 1 3
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={5,5}) (c:={2,2,2,2,2}) [[0,9,1,2,8,3],[4,5],[6,7]] [[0,5,1,7,8],[2,4,3,6,9]] [[0,4],[1,6],[2,5],[3,7],[8,9]] [9,2,8,0,5,4,7,6,3,1] [5,7,4,6,3,1,9,8,0,2] [4,6,5,7,0,2,1,3,9,8] [1,4,5,6,3,2,9,8,16,18] ⟨0,by omega⟩ [0,2,3,5,5,2,1,4,4,1] [0,0,0,0,1,1,1,1,0,0] [0,2,3,5,0,3,2,5,4,1] [0,0,0,0,1,1,1,1,0,0] ⟨9,by omega⟩ 1 3
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={8,2}) (c:={2,2,2,2,2}) [[0,1,2,3,4,5],[6,7],[8,9]] [[0,1,7,4,9,2,5,6],[3,8]] [[0,2],[1,6],[3,9],[4,8],[5,7]] [1,2,3,4,5,0,7,6,9,8] [1,7,5,8,9,6,0,4,3,2] [2,6,0,9,8,7,1,5,4,3] [1,2,3,33,8,6,5,4,17,16] ⟨0,by omega⟩ [0,1,2,3,4,5,0,4,3,2] [0,0,0,0,0,0,1,1,1,1] [0,1,2,3,4,5,1,5,4,3] [0,0,0,0,0,0,1,1,1,1] ⟨0,by omega⟩ 0 1
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={4,3,3}) (c:={4,2,2,2}) [[0,9,1,2,8,3],[4,5],[6,7]] [[0,5,8],[1,6,3,4],[2,7,9]] [[0,6,2,4],[1,7],[3,5],[8,9]] [9,2,8,0,5,4,7,6,3,1] [5,6,7,4,1,8,3,9,0,2] [6,7,4,5,0,3,2,1,9,8] [1,20,7,5,10,2,3,14,4,9] ⟨0,by omega⟩ [0,2,3,5,2,4,5,1,4,1] [0,0,0,0,1,1,1,1,0,0] [0,2,3,5,0,5,3,2,4,1] [0,0,0,0,1,1,1,1,0,0] ⟨9,by omega⟩ 1 3
 . exact _o (d:=10) (f:=6) (k:=2) (s:=0) (b:={4,3,3}) (c:={3,3,2,2}) [[0,1,9,2,8,3],[4,5],[6,7]] [[0,6,4],[1,5,8],[2,3,7,9]] [[0,2,7],[1,4],[3,5,6],[8,9]] [1,9,8,0,5,4,7,6,3,2] [6,5,3,7,0,8,4,9,1,2] [2,4,7,5,1,6,3,0,9,8] [1,9,3,5,4,11,2,7,22,14] ⟨0,by omega⟩ [0,1,3,5,0,4,0,2,4,2] [0,0,0,0,1,1,2,1,0,0] [0,1,3,5,1,5,5,0,4,2] [0,0,0,0,1,2,1,1,0,0] ⟨9,by omega⟩ 2 3
 . exact _o (d:=11) (f:=7) (k:=2) (s:=0) (b:={5,3,3}) (c:={3,2,2,2,2}) [[0,1,10,2,9,3,4],[5,6],[7,8]] [[0,6,8],[1,7,9],[2,3,5,4,10]] [[0,5],[1,8],[2,4],[3,7,6],[9,10]] [1,10,9,4,0,6,5,8,7,3,2] [6,7,3,5,10,4,8,9,0,1,2] [5,8,4,7,2,0,3,6,1,10,9] [1,9,13,5,6,3,2,11,4,22,12] ⟨0,by omega⟩ [0,1,3,5,6,6,0,4,0,4,2] [0,0,0,0,0,1,2,1,1,0,0] [0,1,3,5,6,0,5,5,1,4,2] [0,0,0,0,0,1,1,2,1,0,0] ⟨10,by omega⟩ 2 3
 . exact _o (d:=11) (f:=7) (k:=2) (s:=0) (b:={4,4,3}) (c:={3,2,2,2,2}) [[0,1,10,2,3,9,4],[5,6],[7,8]] [[0,6,8],[1,7,2,9],[3,5,4,10]] [[0,5],[1,8],[2,4],[3,7,6],[9,10]] [1,10,3,9,0,6,5,8,7,4,2] [6,7,9,5,10,4,8,2,0,1,3] [5,8,4,7,2,0,3,6,1,10,9] [1,9,13,5,6,3,2,11,4,25,12] ⟨0,by omega⟩ [0,1,3,4,6,6,0,3,0,5,2] [0,0,0,0,0,1,2,1,1,0,0] [0,1,3,4,6,0,4,4,1,5,2] [0,0,0,0,0,1,1,2,1,0,0] ⟨10,by omega⟩ 2 4
 . exact _o (d:=12) (f:=8) (k:=2) (s:=0) (b:={6,3,3}) (c:={2,2,2,2,2,2}) [[0,1,2,11,3,4,5,10],[6,7],[8,9]] [[0,8,1,3,7,4],[2,9,10],[5,6,11]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11]] [1,2,11,4,5,10,7,6,9,8,0,3] [8,3,9,7,0,6,11,4,1,10,2,5] [9,4,8,6,1,7,3,5,2,0,11,10] [1,4,5,8,9,26,17,16,2,3,6,13] ⟨0,by omega⟩ [0,1,2,4,5,6,3,5,1,7,7,3] [0,0,0,0,0,0,1,1,1,1,0,0] [0,1,2,4,5,6,4,6,2,0,7,3] [0,0,0,0,0,0,1,1,1,1,0,0] ⟨1,by omega⟩ 1 4
private lemma _cf:_a 12 8 2 0 {5,4,3} {2,2,2,2,2,2}/\_a 12 8 2 0 {4,4,4} {2,2,2,2,2,2}/\_a 12 8 2 0 {4,2,2,2,2} {3,3,3,3}/\_a 12 8 2 0 {3,3,3,3} {3,3,2,2,2}/\_a 13 9 2 0 {4,3,3,3} {3,2,2,2,2,2}/\_a 14 10 2 0 {5,3,3,3} {2,2,2,2,2,2,2}/\_a 14 10 2 0 {4,4,3,3} {2,2,2,2,2,2,2}/\_a 15 11 2 0 {3,3,3,3,3} {3,2,2,2,2,2,2}/\_a 16 12 2 0 {4,3,3,3,3} {2,2,2,2,2,2,2,2}/\_a 18 14 2 0 {3,3,3,3,3,3} {2,2,2,2,2,2,2,2,2}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _o (d:=12) (f:=8) (k:=2) (s:=0) (b:={5,4,3}) (c:={2,2,2,2,2,2}) [[0,11,1,10,2,3,4,5],[6,7],[8,9]] [[0,8,10],[1,3,7,4,11],[2,9,5,6]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11]] [11,10,3,4,5,0,7,6,9,8,2,1] [8,3,9,7,11,6,2,4,10,5,0,1] [9,4,8,6,1,7,3,5,2,0,11,10] [1,18,5,25,26,6,12,13,2,3,4,9] ⟨0,by omega⟩ [0,2,4,5,6,7,4,6,3,7,3,1] [0,0,0,0,0,0,1,1,1,1,0,0] [0,2,4,5,6,7,5,7,4,0,3,1] [0,0,0,0,0,0,1,1,1,1,0,0] ⟨11,by omega⟩ 1 2
 . exact _o (d:=12) (f:=8) (k:=2) (s:=0) (b:={4,4,4}) (c:={2,2,2,2,2,2}) [[0,11,1,2,3,10,4,5],[6,7],[8,9]] [[0,8,1,10],[2,9,5,6],[3,7,4,11]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11]] [11,2,3,10,5,0,7,6,9,8,4,1] [8,10,9,7,11,6,2,4,1,5,0,3] [9,4,8,6,1,7,3,5,2,0,11,10] [1,4,5,25,9,6,12,13,2,3,8,17] ⟨0,by omega⟩ [0,2,3,4,6,7,3,6,2,7,5,1] [0,0,0,0,0,0,1,1,1,1,0,0] [0,2,3,4,6,7,4,7,3,0,5,1] [0,0,0,0,0,0,1,1,1,1,0,0] ⟨11,by omega⟩ 1 4
 . exact _o (d:=12) (f:=8) (k:=2) (s:=0) (b:={4,2,2,2,2}) (c:={3,3,3,3}) [[0,10,3,8,2,11,1,9],[4,5],[6,7]] [[0,4,2,6],[1,7],[3,5],[8,9],[10,11]] [[0,8,5],[1,10,6],[2,9,7],[3,11,4]] [10,9,11,8,5,4,7,6,2,0,3,1] [4,7,6,5,2,3,0,1,9,8,11,10] [8,10,9,11,3,0,1,2,5,7,6,4] [1,17,4,5,2,7,8,13,3,6,22,11] ⟨0,by omega⟩ [0,6,4,2,4,2,0,6,3,7,1,5] [0,0,0,0,1,1,1,1,0,0,0,0] [0,6,4,2,2,0,6,4,3,7,1,5] [0,0,0,0,1,1,1,1,0,0,0,0] ⟨10,by omega⟩ 1 5
 . exact _o (d:=12) (f:=8) (k:=2) (s:=0) (b:={3,3,3,3}) (c:={3,3,2,2,2}) [[0,1,9,10,2,8,3,11],[4,5],[6,7]] [[0,6,4],[1,5,8],[2,11,9],[3,7,10]] [[0,2,7],[1,4],[3,5,6],[8,9],[10,11]] [1,9,8,11,5,4,7,6,3,10,2,0] [6,5,11,7,0,8,4,10,1,2,3,9] [2,4,7,5,1,6,3,0,9,8,11,10] [1,9,3,5,4,11,2,7,22,12,13,6] ⟨0,by omega⟩ [0,1,4,6,0,5,0,3,5,2,3,7] [0,0,0,0,1,1,2,1,0,0,0,0] [0,1,4,6,1,6,6,0,5,2,3,7] [0,0,0,0,1,2,1,1,0,0,0,0] ⟨9,by omega⟩ 2 4
 . exact _o (d:=13) (f:=9) (k:=2) (s:=0) (b:={4,3,3,3}) (c:={3,2,2,2,2,2}) [[0,1,10,2,12,9,3,4,11],[5,6],[7,8]] [[0,6,8],[1,7,9],[2,3,5,11],[4,10,12]] [[0,5],[1,8],[2,4],[3,7,6],[9,10],[11,12]] [1,10,12,4,11,6,5,8,7,3,2,0,9] [6,7,3,5,10,11,8,9,0,1,12,2,4] [5,8,4,7,2,0,3,6,1,10,9,12,11] [1,9,12,5,25,3,2,11,4,22,45,6,13] ⟨0,by omega⟩ [0,1,3,6,7,8,0,5,0,5,2,8,4] [0,0,0,0,0,1,2,1,1,0,0,0,0] [0,1,3,6,7,0,6,6,1,5,2,8,4] [0,0,0,0,0,1,1,2,1,0,0,0,0] ⟨10,by omega⟩ 2 4
 . exact _o (d:=14) (f:=10) (k:=2) (s:=0) (b:={5,3,3,3}) (c:={2,2,2,2,2,2,2}) [[0,11,1,10,2,13,3,4,5,12],[6,7],[8,9]] [[0,8,10],[1,3,7,4,11],[2,9,12],[5,6,13]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11],[12,13]] [11,10,13,4,5,12,7,6,9,8,2,1,0,3] [8,3,9,7,11,6,13,4,10,12,0,1,2,5] [9,4,8,6,1,7,3,5,2,0,11,10,13,12] [1,18,5,36,37,26,52,53,2,3,4,9,6,13] ⟨0,by omega⟩ [0,2,4,6,7,8,5,7,3,9,3,1,9,5] [0,0,0,0,0,0,1,1,1,1,0,0,0,0] [0,2,4,6,7,8,6,8,4,0,3,1,9,5] [0,0,0,0,0,0,1,1,1,1,0,0,0,0] ⟨11,by omega⟩ 1 2
 . exact _o (d:=14) (f:=10) (k:=2) (s:=0) (b:={4,4,3,3}) (c:={2,2,2,2,2,2,2}) [[0,11,1,13,10,2,3,4,12,5],[6,7],[8,9]] [[0,8,10],[1,3,7,12],[2,9,5,6],[4,11,13]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11],[12,13]] [11,13,3,4,12,0,7,6,9,8,2,1,5,10] [8,3,9,7,11,6,2,12,10,5,0,13,1,4] [9,4,8,6,1,7,3,5,2,0,11,10,13,12] [1,52,5,25,36,6,12,13,2,3,4,9,26,18] ⟨0,by omega⟩ [0,2,5,6,7,9,5,8,4,9,4,1,8,3] [0,0,0,0,0,0,1,1,1,1,0,0,0,0] [0,2,5,6,7,9,6,9,5,0,4,1,8,3] [0,0,0,0,0,0,1,1,1,1,0,0,0,0] ⟨11,by omega⟩ 1 3
 . exact _o (d:=15) (f:=11) (k:=2) (s:=0) (b:={3,3,3,3,3}) (c:={3,2,2,2,2,2,2}) [[0,1,10,2,12,9,3,14,4,11,13],[5,6],[7,8]] [[0,6,8],[1,7,9],[2,14,11],[3,5,13],[4,10,12]] [[0,5],[1,8],[2,4],[3,7,6],[9,10],[11,12],[13,14]] [1,10,12,14,11,6,5,8,7,3,2,13,9,0,4] [6,7,14,5,10,13,8,9,0,1,12,2,4,3,11] [5,8,4,7,2,0,3,6,1,10,9,12,11,14,13] [1,9,52,5,105,3,2,11,4,22,45,26,53,6,13] ⟨0,by omega⟩ [0,1,3,6,8,10,0,5,0,5,2,9,4,10,7] [0,0,0,0,0,1,2,1,1,0,0,0,0,0,0] [0,1,3,6,8,0,6,6,1,5,2,9,4,10,7] [0,0,0,0,0,1,1,2,1,0,0,0,0,0,0] ⟨10,by omega⟩ 2 4
 . exact _o (d:=16) (f:=12) (k:=2) (s:=0) (b:={4,3,3,3,3}) (c:={2,2,2,2,2,2,2,2}) [[0,11,1,13,10,2,15,3,4,12,5,14],[6,7],[8,9]] [[0,8,10],[1,3,7,12],[2,9,14],[4,11,13],[5,6,15]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11],[12,13],[14,15]] [11,13,15,4,12,14,7,6,9,8,2,1,5,10,0,3] [8,3,9,7,11,6,15,12,10,14,0,13,1,4,2,5] [9,4,8,6,1,7,3,5,2,0,11,10,13,12,15,14] [1,73,5,105,36,26,52,53,2,3,4,9,37,18,6,13] ⟨0,by omega⟩ [0,2,5,7,8,10,6,9,4,11,4,1,9,3,11,6] [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0] [0,2,5,7,8,10,7,10,5,0,4,1,9,3,11,6] [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0] ⟨11,by omega⟩ 1 3
 . exact _o (d:=18) (f:=14) (k:=2) (s:=0) (b:={3,3,3,3,3,3}) (c:={2,2,2,2,2,2,2,2,2}) [[0,11,1,13,10,2,15,3,17,4,12,16,5,14],[6,7],[8,9]] [[0,8,10],[1,17,12],[2,9,14],[3,7,16],[4,11,13],[5,6,15]] [[0,9],[1,4],[2,8],[3,6],[5,7],[10,11],[12,13],[14,15],[16,17]] [11,13,15,17,12,14,7,6,9,8,2,1,16,10,0,3,5,4] [8,17,9,7,11,6,15,16,10,14,0,13,1,4,2,5,3,12] [9,4,8,6,1,7,3,5,2,0,11,10,13,12,15,14,17,16] [1,73,5,105,36,26,52,53,2,3,4,9,37,18,6,13,106,146] ⟨0,by omega⟩ [0,2,5,7,9,12,6,11,4,13,4,1,10,3,13,6,11,8] [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0] [0,2,5,7,9,12,7,12,5,0,4,1,10,3,13,6,11,8] [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0] ⟨11,by omega⟩ 1 3
private lemma _aQ:_b 7 3 2 0 {5,2} {4,3}/\_b 7 4 1 1 {4,3} {4,3}/\_a 9 6 1 1 {3,3,3} {3,3,3}/\_b 9 5 1 2 {6,3} {3,3,3}/\_b 8 3 2 1 {5,3} {5,3}/\_b 8 3 2 1 {5,3} {4,4}/\_b 9 4 2 1 {6,3} {3,3,3}/\_b 9 4 2 1 {5,4} {3,3,3}/\_b 9 3 2 2 {5,4} {5,4}/\_b 10 5 2 1 {4,3,3} {4,3,3}:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . exact _ak (d:=7) (f:=3) (k:=2) (s:=0) (b:={5,2}) (c:={4,3}) [[0,1,2],[3,4],[5,6]] [[0,4,5,2,3],[1,6]] [[0,5,1,3],[2,6,4]] [1,2,0,4,3,6,5] [4,6,3,0,5,2,1] [5,3,6,0,2,1,4] [1,7,5,10,2,3,11] ⟨0,by omega⟩ [0,1,2,0,2,2,1] [0,0,0,1,2,1,1] [0,1,2,0,2,1,2] [0,0,0,1,1,1,2]
 . exact _ak (d:=7) (f:=4) (k:=1) (s:=1) (b:={4,3}) (c:={4,3}) [[0,1,2,3],[4,5]] [[0,5,2,3],[1,4,6]] [[0,2,6,4],[1,3,5]] [1,2,3,0,5,4,6] [5,4,3,0,6,2,1] [2,3,6,5,0,1,4] [1,5,3,6,10,2,7] ⟨0,by omega⟩ [0,1,2,3,1,2,1] [0,0,0,0,2,1,1] [0,1,2,3,0,1,0] [0,0,0,0,1,1,2]
 . exact _o (d:=9) (f:=6) (k:=1) (s:=1) (b:={3,3,3}) (c:={3,3,3}) [[0,1,2,3,4,5],[6,7]] [[0,3,5],[1,7,8],[2,6,4]] [[0,3,4],[1,5,6],[2,8,7]] [1,2,3,4,5,0,7,6,8] [3,7,6,5,2,0,4,8,1] [3,5,8,4,0,6,1,2,7] [1,19,10,2,5,4,9,38,21] ⟨0,by omega⟩ [0,1,2,3,4,5,4,1,1] [0,0,0,0,0,0,1,2,1] [0,1,2,3,4,5,1,2,2] [0,0,0,0,0,0,1,1,2] ⟨0,by omega⟩ 0 3
 . exact _ak (d:=9) (f:=5) (k:=1) (s:=2) (b:={6,3}) (c:={3,3,3}) [[0,1,2,3,4],[5,6]] [[0,3,5],[1,7,6,8,2,4]] [[0,2,4],[1,5,7],[3,8,6]] [1,2,3,4,0,6,5,7,8] [3,7,4,5,1,0,8,6,2] [2,5,4,8,0,7,3,1,6] [1,12,3,2,6,4,11,9,5] ⟨0,by omega⟩ [0,1,2,3,4,0,2,2,2] [0,0,0,0,0,1,2,3,1] [0,1,2,3,4,1,3,1,3] [0,0,0,0,0,2,1,1,2]
 . exact _ak (d:=8) (f:=3) (k:=2) (s:=1) (b:={5,3}) (c:={5,3}) [[0,1,2],[3,4],[5,6]] [[0,4,6,1,5],[2,3,7]] [[0,7,3],[1,5,4,2,6]] [1,2,0,4,3,6,5,7] [4,5,3,7,6,0,1,2] [7,5,6,0,2,4,1,3] [1,8,5,7,2,16,4,3] ⟨0,by omega⟩ [0,1,2,2,1,0,1,2] [0,0,0,2,2,1,1,1] [0,1,2,0,2,2,1,0] [0,0,0,1,1,2,1,2]
 . exact _ak (d:=8) (f:=3) (k:=2) (s:=1) (b:={5,3}) (c:={4,4}) [[0,1,2],[3,4],[5,6]] [[0,6,3],[1,2,5,4,7]] [[0,1,3,5],[2,7,4,6]] [1,2,0,4,3,6,5,7] [6,2,5,0,7,4,3,1] [1,3,7,5,6,0,2,4] [1,3,5,4,18,9,2,11] ⟨0,by omega⟩ [0,1,2,0,1,1,0,1] [0,0,0,1,2,3,2,1] [0,1,2,0,2,0,2,2] [0,0,0,2,2,1,1,3]
 . exact _ak (d:=9) (f:=4) (k:=2) (s:=1) (b:={6,3}) (c:={3,3,3}) [[0,1,2,3],[4,5],[6,7]] [[0,8,7,1,2,5],[3,4,6]] [[0,6,8],[1,5,3],[2,7,4]] [1,2,3,0,5,4,7,6,8] [8,2,5,4,6,0,3,1,7] [6,5,7,1,2,3,8,4,0] [1,8,16,6,9,17,3,4,2] ⟨0,by omega⟩ [0,1,2,3,3,0,3,1,1] [0,0,0,0,2,1,1,1,2] [0,1,2,3,2,3,0,2,0] [0,0,0,0,1,1,2,2,1]
 . exact _ak (d:=9) (f:=4) (k:=2) (s:=1) (b:={5,4}) (c:={3,3,3}) [[0,1,2,3],[4,5],[6,7]] [[0,6,4,2,5],[1,7,8,3]] [[0,8,7],[1,5,6],[2,3,4]] [1,2,3,0,5,4,7,6,8] [6,7,5,1,2,0,4,8,3] [8,5,3,4,2,6,1,0,7] [1,5,8,6,4,11,2,7,3] ⟨0,by omega⟩ [0,1,2,3,2,0,2,3,3] [0,0,0,0,1,1,2,2,1] [0,1,2,3,2,1,1,0,0] [0,0,0,0,1,2,1,1,2]
 . exact _ak (d:=9) (f:=3) (k:=2) (s:=2) (b:={5,4}) (c:={5,4}) [[0,2,3],[4,5],[6,7]] [[0,1,7,4],[2,3,6,5,8]] [[0,2,4,6,1],[3,8,5,7]] [2,1,3,0,5,4,7,6,8] [1,7,3,6,0,8,5,4,2] [2,0,4,8,6,7,1,3,5] [1,2,3,6,7,24,12,4,13] ⟨0,by omega⟩ [0,0,1,2,0,1,1,0,1] [0,3,0,0,1,2,3,2,1] [0,0,1,2,0,2,0,2,2] [0,1,0,0,3,2,2,1,3]
 . exact _ak (d:=10) (f:=5) (k:=2) (s:=1) (b:={4,3,3}) (c:={4,3,3}) [[0,4,5,1,2],[6,7],[8,9]] [[0,3,8],[1,2,4,7],[5,6,9]] [[0,1,9,3],[2,7,5],[4,8,6]] [4,2,0,3,5,1,7,6,9,8] [3,2,4,8,7,6,9,1,0,5] [1,9,7,0,8,2,4,5,6,3] [1,3,6,2,12,14,9,13,4,7] ⟨0,by omega⟩ [0,3,4,0,1,2,2,3,0,2] [0,0,0,2,0,0,2,1,1,1] [0,3,4,0,1,2,1,2,1,0] [0,0,0,1,0,0,1,1,2,2]
private lemma _e {M:Multiset ℕ} {m ex:ℕ} (o:∀ x ∈ M,m<= x) (hsum:M.sum=m*M.card+ex):(ex=0-> M=Multiset.replicate M.card m)/\(ex=1->1<= M.card/\M=(m+1)::ₘMultiset.replicate (M.card - 1) m)/\(ex=2->(1<= M.card/\M=(m+2)::ₘMultiset.replicate (M.card - 1) m)\/(2<= M.card/\M=(m+1)::ₘ(m+1)::ₘMultiset.replicate (M.card - 2) m))/\(ex=3->(1<= M.card/\M=(m+3)::ₘMultiset.replicate (M.card - 1) m)\/(2<= M.card/\M=(m+2)::ₘ(m+1)::ₘMultiset.replicate (M.card - 2) m)\/(3<= M.card/\M=(m+1)::ₘ(m+1)::ₘ(m+1)::ₘMultiset.replicate (M.card - 3) m)):=by
 have a:∀ S:Multiset ℕ,(∀ x ∈ S,m<= x)-> S.sum=m*S.card ->
     S=Multiset.replicate S.card m:=by
   intro S hS p;apply _l;intro x hx;have h1:=hS x hx;have d:x::ₘS.erase x=S:=cons_erase hx
   have f:(S.erase x).card+1=S.card:=by rw [← card_cons,d]
   have i:x+(S.erase x).sum=S.sum:=by rw [← sum_cons,d]
   have v:(S.erase x).card*m<=(S.erase x).sum :=
     _k (fun y hy=>hS y (mem_of_mem_erase hy))
   rw [← f,Nat.mul_succ,Nat.mul_comm m (S.erase x).card] at p;omega
 have b:∀ (S:Multiset ℕ) (e:ℕ),(∀ x ∈ S,m<= x)-> S.sum=m*S.card+e->1<= e ->
     ∃ x R,S=x::ₘR/\m+1<= x/\x<= m+e/\(∀ y ∈ R,m<= y)/\(∀ y ∈ R,y<= x) /\
       R.card+1=S.card/\R.sum=m*R.card+(e - (x - m)):=by
   intro S e hS p a0
   have w:S≠0:=by intro h0;subst h0;simp at p;omega
   obtain ⟨x,hx,hxmax⟩:=_ad w;have d:x::ₘS.erase x=S:=cons_erase hx
   have f:(S.erase x).card+1=S.card:=by rw [← card_cons,d]
   have i:x+(S.erase x).sum=S.sum:=by rw [← sum_cons,d]
   have v:(S.erase x).card*m<=(S.erase x).sum :=
     _k (fun y hy=>hS y (mem_of_mem_erase hy))
   have hsS':x+(S.erase x).sum=m*(S.erase x).card+m+e:=by rw [i,p,← f,Nat.mul_succ]
   have hmul:m*(S.erase x).card=(S.erase x).card*m:=Nat.mul_comm _ _;refine ⟨x,S.erase x,d.symm,?_,?_,?_,?_,f,?_⟩
   . by_contra hle
     have q:∀ y ∈ S,y=m:=by intro y hy;have h1:=hS y hy;have h2:=hxmax y hy;omega
     have r:=_l q
     have hss:S.sum=S.card*m:=by
       conv_lhs=>rw [r]
       simp [smul_eq_mul]
     have t:m*S.card=S.card*m:=Nat.mul_comm _ _;omega
   . omega
   . exact fun y hy=>hS y (mem_of_mem_erase hy)
   . exact fun y hy=>hxmax y (mem_of_mem_erase hy)
   . have h1:=hS x hx;omega
 refine ⟨?_,?_,?_,?_⟩
 . intro he0
   exact a M o (by omega)
 . intro a0
   obtain ⟨x,R,hM,hx1,hx2,hRge,_,hRc,hRs⟩:=b M 1 o (by omega) (by omega)
   have hx:x=m+1:=by omega
   have l:R=Multiset.replicate R.card m:=a R hRge (by omega)
   have g:R.card=M.card - 1:=by omega
   refine ⟨by omega,?_⟩
   rw [← g,← l,← hx];exact hM
 . intro he2
   obtain ⟨x,R,hM,hx1,hx2,hRge,_,hRc,hRs⟩:=b M 2 o (by omega) (by omega)
   have c:x=m+2\/x=m+1:=by omega
   rcases c with hx|hx
   . refine Or.inl ⟨by omega,?_⟩
     have l:R=Multiset.replicate R.card m:=a R hRge (by omega)
     have g:R.card=M.card - 1:=by omega
     rw [← g,← l,← hx];exact hM
   . obtain ⟨y,R2,hR,hy1,hy2,hR2ge,_,hR2c,hR2s⟩:=b R 1 hRge (by omega) (by omega)
     have hy:y=m+1:=by omega
     have j:R2=Multiset.replicate R2.card m:=a R2 hR2ge (by omega)
     have h:R2.card=M.card - 2:=by omega
     refine Or.inr ⟨by omega,?_⟩
     rw [← h,← j];rw [hx] at hM;rw [hy] at hR;rw [hM,hR]
 . intro he3
   obtain ⟨x,R,hM,hx1,hx2,hRge,hRle,hRc,hRs⟩:=b M 3 o (by omega) (by omega)
   have c:x=m+3\/x=m+2\/x=m+1:=by omega
   rcases c with hx|hx|hx
   . refine Or.inl ⟨by omega,?_⟩
     have l:R=Multiset.replicate R.card m:=a R hRge (by omega)
     have g:R.card=M.card - 1:=by omega
     rw [← g,← l,← hx];exact hM
   . obtain ⟨y,R2,hR,hy1,hy2,hR2ge,_,hR2c,hR2s⟩:=b R 1 hRge (by omega) (by omega)
     have hy:y=m+1:=by omega
     have j:R2=Multiset.replicate R2.card m:=a R2 hR2ge (by omega)
     have h:R2.card=M.card - 2:=by omega
     refine Or.inr (Or.inl ⟨by omega,?_⟩)
     rw [← h,← j];rw [hx] at hM;rw [hy] at hR;rw [hM,hR]
   . obtain ⟨y,R2,hR,hy1,hy2,hR2ge,_,hR2c,hR2s⟩:=b R 2 hRge (by omega) (by omega)
     have k:y ∈ R:=by rw [hR];exact mem_cons_self y R2
     have u:y<= x:=hRle y k
     have hy:y=m+1:=by omega
     obtain ⟨z,R3,hR2,hz1,hz2,hR3ge,_,hR3c,hR3s⟩:=b R2 1 hR2ge (by omega) (by omega)
     have hz:z=m+1:=by omega
     have s:R3=Multiset.replicate R3.card m:=a R3 hR3ge (by omega)
     have n:R3.card=M.card - 3:=by omega
     refine Or.inr (Or.inr ⟨by omega,?_⟩)
     rw [← n,← s];rw [hx] at hM;rw [hy] at hR;rw [hz] at hR2;rw [hM,hR,hR2]
private lemma _d6 {M:Multiset ℕ} (e:M.card=2):∃ x y:ℕ,y<= x/\M={x,y}:=by
 have k:M≠0:=by intro h0;subst h0;simp at e
 obtain ⟨a,ha⟩:=exists_mem_of_ne_zero k;have c:a::ₘM.erase a=M:=cons_erase ha
 have j:(M.erase a).card=1:=by have:=congrArg Multiset.card c;simp at this;omega
 have g:M.erase a≠0:=by intro h0;rw [h0] at j;simp at j
 obtain ⟨b,hb⟩:=exists_mem_of_ne_zero g;have d:b::ₘ(M.erase a).erase b=M.erase a:=cons_erase hb
 have h:((M.erase a).erase b).card=0:=by have:=congrArg Multiset.card d;simp at this;omega
 have i:(M.erase a).erase b=0:=card_eq_zero.mp h
 have f:M={a,b}:=by rw [← c,← d,i];rfl
 by_cases l:b<= a
 . exact ⟨a,b,l,f⟩
 . exact ⟨b,a,by omega,f.trans (pair_comm a b)⟩
private lemma _bN {d f k:ℕ} {c:Multiset ℕ} (hk:k=1\/k=2) (_hf:1<= f) (h:c≠0) (a:∀ v ∈ c,2<= v) (g:c.sum=d) (hd:d=f+2*k) (hrh:f+k=c.card+2):(k=1/\d=4/\f=2/\c={4})\/(k=1/\d=5/\f=3/\c={3,2})\/(k=1/\d=6/\f=4/\c={2,2,2})\/(k=2/\d=5/\f=1/\c={5})\/(k=2/\d=6/\f=2/\c={4,2})\/(k=2/\d=6/\f=2/\c={3,3})\/(k=2/\d=7/\f=3/\c={3,2,2})\/(k=2/\d=8/\f=4/\c={2,2,2,2}):=by
 have e:1<= c.card:=by
   by_contra h0
   exact h (card_eq_zero.mp (by omega))
 have hlb:c.card*2<= d:=g ▸ _k a;rcases hk with rfl|rfl
 . have b:c.card=1\/c.card=2\/c.card=3:=by omega
   rcases b with b|b|b
   . rcases (_e a (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨h2,_⟩
     . left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
     . omega
   . obtain ⟨_,hc⟩:=(_e a (m:=2) (ex:=1) (by omega)).2.1 rfl
     right;left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
   . have hc:=(_e a (m:=2) (ex:=0) (by omega)).1 rfl
     right;right;left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
 . have b:c.card=1\/c.card=2\/c.card=3\/c.card=4:=by omega
   rcases b with b|b|b|b
   . rcases (_e a (m:=2) (ex:=3) (by omega)).2.2.2 rfl with
       ⟨_,hc⟩|⟨h2,_⟩|⟨h3,_⟩
     . right;right;right;left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
     . omega
     . omega
   . rcases (_e a (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
     . right;right;right;right;left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
     . right;right;right;right;right;left
       refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
   . obtain ⟨_,hc⟩:=(_e a (m:=2) (ex:=1) (by omega)).2.1 rfl
     right;right;right;right;right;right;left;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
   . have hc:=(_e a (m:=2) (ex:=0) (by omega)).1 rfl
     right;right;right;right;right;right;right;refine ⟨rfl,by omega,by omega,?_⟩;rw [hc,b];rfl
private lemma _cg {d h f k:ℕ} {c:Multiset ℕ} (hh2:2<= h) (hk2:2<= k) (hk:k<=2*h) (p:∀ v ∈ c,2<= v) (q:c.sum=d) (hd:d=f+2*k) (hrh:f+k=c.card+2*h) (z:∀ v ∈ c,v<=4) (a6:(c.filter (3<= ·)).card<=1) (ih:∀ d'< d,∀ {h' f' k' s':ℕ} {c':Multiset ℕ}, 1<= h'-> k'<=2*h'->1<= f'-> c'≠0->(∀ v ∈ c',1<= v)-> c'.sum=d'-> d'=f'+2*k'+s'-> f'+k'=c'.card+2*h'-> _b d' f' k' s' {d'} c'):_b d f k 0 {d} c:=by
 by_cases x:(c.filter (3<= ·)).card=0
 . have n:∀ v ∈ c,v=2:=by
     intro v hv;have h2:=p v hv
     by_contra hne2
     have a0:v ∈ c.filter (3<= ·):=Multiset.mem_filter.mpr ⟨hv,by omega⟩;exact _an a0 (card_eq_zero.mp x)
   have s:c=Multiset.replicate c.card 2:=_l n
   have hd2r:d=2*c.card:=by have:=congrArg Multiset.sum s;simp [q,smul_eq_mul] at this;omega
   let r:=c.card
   have a:_b (d - 8) (f - 4) (k - 2) 0 {d - 8}
       (Multiset.replicate (r - 4) 2) :=
     ih (d - 8) (by omega) (h':=h - 1) (by omega) (by omega) (by omega)
       (by intro h0;have:=congrArg Multiset.card h0;simp at this;omega)
       (by intro u hu;rw [mem_replicate] at hu;omega)
       (by simp [smul_eq_mul];omega) (by omega) (by simp;omega)
   have a8:_b 8 4 2 0 {8} {2,2,2,2}:=_aG.2.2.2.2.2.2.2;have b:=_aq (w₁:=d - 8) (br₁:=0) (w₂:=8) (br₂:=0) a a8
   have e:=_P (d':=d) (f':=f) (k':=k) (s':=0)
     (by omega) (by omega) (by omega) rfl b
   have g:((d - 8+8)::ₘ((0:Multiset ℕ)+0))={d}:=by
     have:d - 8+8=d:=by omega
     rw [this];rfl
   have i:Multiset.replicate (r - 4) 2+{2,2,2,2}=c:=by
     have h4:({2,2,2,2}:Multiset ℕ)=Multiset.replicate 4 2:=rfl;rw [h4,← replicate_add,show r - 4+4=r by omega];exact s.symm
   rwa [g,i] at e
 . have a1:c.filter (3<= ·)≠0:=by intro h0;rw [h0] at x;simp at x
   obtain ⟨v₀,hv₀f⟩:=exists_mem_of_ne_zero a1;have o:v₀ ∈ c:=(Multiset.mem_filter.mp hv₀f).1;have t:3<= v₀:=(Multiset.mem_filter.mp hv₀f).2;have a2:v₀<=4:=z v₀ o;let cr:=c.erase v₀;have j:v₀::ₘcr=c:=cons_erase o
   have n:∀ u ∈ cr,u=2:=by
     intro u hu;have a9:u ∈ c:=mem_of_mem_erase hu;have hu2:=p u a9
     by_contra hne2
     have y:c.filter (3<= ·)=v₀::ₘcr.filter (3<= ·):=by rw [← j,filter_cons_of_pos _ t]
     have a3:u ∈ cr.filter (3<= ·):=Multiset.mem_filter.mpr ⟨hu,by omega⟩
     have h1:1<=(cr.filter (3<= ·)).card:=by by_contra h0;exact _an a3 (card_eq_zero.mp (by omega))
     have w:=congrArg Multiset.card y;simp at w;omega
   have m:cr=Multiset.replicate cr.card 2:=_l n;let r:=cr.card
   have a4:c.card=r+1:=by have:=congrArg Multiset.card j;simp at this;omega
   have a7:d=v₀ + 2*r:=by have h1:=congrArg Multiset.sum j;have h2:=congrArg Multiset.sum m;simp [q,smul_eq_mul] at h1 h2;omega
   have l:v₀=3\/v₀=4:=by omega
   rcases l with rfl|rfl
   . have a:_b (d - 7) (f - 3) (k - 2) 0 {d - 7}
         (Multiset.replicate (r - 2) 2) :=
       ih (d - 7) (by omega) (h':=h - 1) (by omega) (by omega) (by omega)
         (by intro h0;have:=congrArg Multiset.card h0;simp at this;omega)
         (by intro u hu;rw [mem_replicate] at hu;omega)
         (by simp [smul_eq_mul];omega) (by omega) (by simp;omega)
     have aa:_b 7 3 2 0 {7} {3,2,2}:=_aG.2.2.2.2.2.2.1;have b:=_aq (w₁:=d - 7) (br₁:=0) (w₂:=7) (br₂:=0) a aa
     have e:=_P (d':=d) (f':=f) (k':=k) (s':=0)
       (by omega) (by omega) (by omega) rfl b
     have g:((d - 7+7)::ₘ((0:Multiset ℕ)+0))={d}:=by
       have:d - 7+7=d:=by omega
       rw [this];rfl
     have i:Multiset.replicate (r - 2) 2+{3,2,2}=c:=by
       have a5:({3,2,2}:Multiset ℕ)=3::ₘMultiset.replicate 2 2:=rfl
       rw [a5,Multiset.add_cons,← replicate_add,
         show r - 2+2=r by omega,← m,j]
     rwa [g,i] at e
   . have a:_b (d - 6) (f - 2) (k - 2) 0 {d - 6}
         (Multiset.replicate (r - 1) 2) :=
       ih (d - 6) (by omega) (h':=h - 1) (by omega) (by omega) (by omega)
         (by intro h0;have:=congrArg Multiset.card h0;simp at this;omega)
         (by intro u hu;rw [mem_replicate] at hu;omega)
         (by simp [smul_eq_mul];omega) (by omega) (by simp;omega)
     have ab:_b 6 2 2 0 {6} {4,2}:=_aG.2.2.2.2.1;have b:=_aq (w₁:=d - 6) (br₁:=0) (w₂:=6) (br₂:=0) a ab
     have e:=_P (d':=d) (f':=f) (k':=k) (s':=0)
       (by omega) (by omega) (by omega) rfl b
     have g:((d - 6+6)::ₘ((0:Multiset ℕ)+0))={d}:=by
       have:d - 6+6=d:=by omega
       rw [this];rfl
     have i:Multiset.replicate (r - 1) 2+{4,2}=c:=by
       have ac:({4,2}:Multiset ℕ)=4::ₘMultiset.replicate 1 2:=rfl
       rw [ac,Multiset.add_cons,← replicate_add,
         show r - 1+1=r by omega,← m,j]
     rwa [g,i] at e
private lemma _a1 {d h f k s:ℕ} {c:Multiset ℕ} (hh:1<= h) (hk:k<=2*h) (hf:1<= f) (z:c≠0) (i:∀ v ∈ c,1<= v) (m:c.sum=d) (hd:d=f+2*k+s) (af:f+k=c.card+2*h):_b d f k s {d} c:=by
 suffices hmain:∀ d:ℕ,∀ {h f k s:ℕ} {c:Multiset ℕ},
     1<= h-> k<=2*h->1<= f ->
     c≠0->(∀ v ∈ c,1<= v)-> c.sum=d ->
     d=f+2*k+s-> f+k=c.card+2*h ->
     _b d f k s {d} c from
   hmain d hh hk hf z i m hd af
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro h f k s c hh hk hf z i m hd af
   have t:1<= c.card:=by
     by_contra h0
     exact z (card_eq_zero.mp (by omega))
   by_cases am:k=0
   . subst am
     have ak:_aT d f {d} c :=
       _bF h hh (by omega) (by omega) (by simp) z
         (by intro x hx;simp at hx;omega) i (by simp) m (by simp;omega)
     exact _P rfl rfl rfl (by omega) (_b7 hf (by omega) ak)
   . by_cases aj:1 ∈ c
     . let c':=c.erase 1;have a:1::ₘc'=c:=cons_erase aj
       have ae:c'.card+1=c.card:=by rw [← card_cons,a]
       have y:c'.sum=d - 1:=by have:=congrArg Multiset.sum a;simp at this;omega
       have a0:c'≠0:=by intro h0;rw [h0] at a;have:=congrArg Multiset.sum a;simp at this;omega
       have hcc2:2<= c.card:=by
         have:1<= c'.card:=by by_contra h0;exact a0 (card_eq_zero.mp (by omega))
         omega
       have b:_b (d - 1) (f - 1) k s {d - 1} c' :=
         ih (d - 1) (by omega) hh hk (by omega) a0
           (fun v hv=>i v (mem_of_mem_erase hv)) y (by omega) (by omega)
       have j:=_c0 (w:=d - 1) (br:=0) (c:=c') b
       have e:=_P (d':=d) (f':=f) (k':=k) (s':=s)
         (by omega) (by omega) rfl rfl j
       have g:((d - 1+1)::ₘ(0:Multiset ℕ))={d}:=by
         have:d - 1+1=d:=by omega
         rw [this];rfl
       rwa [g,a] at e
     . have p:∀ v ∈ c,2<= v:=by intro v hv;have:=i v hv;have:v≠1:=fun h=>aj (h ▸ hv);omega
       by_cases an:s=0
       . subst an
         by_cases ao:h=1
         . subst ao
           have ag:k=1\/k=2:=by omega
           have ah:=_bN ag hf z p m (by omega) (by omega);obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩:=_aG
           rcases ah with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ |
             ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ |
             ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
           . exact a1
           . exact _Z a2
           . exact _Z a3
           . exact a4
           . exact a5
           . exact a6
           . exact a7
           . exact a8
         . by_cases ap:k=1
           . subst ap
             by_cases ab:∃ v ∈ c,3<= v
             . rcases ab with ⟨v,hv,hv3⟩;let cr:=c.erase v;have a:v::ₘcr=c:=cons_erase hv
               have n:cr.card+1=c.card:=by rw [← card_cons,a]
               have o:v+cr.sum=d:=by have:=congrArg Multiset.sum a;simp at this;omega
               have b:_b (d - 2) (f - 2) 1 0 {d - 2} ((v - 2)::ₘcr) :=
                 ih (d - 2) (by omega) (h:=h - 1) (by omega) (by omega) (by omega) (by simp)
                   (by
                     intro u hu;rcases mem_cons.mp hu with rfl|hu'
                     . omega
                     . exact i u (mem_of_mem_erase hu'))
                   (by simp;omega) (by omega) (by simp;omega)
               have j:=_Z
                 (_aE (w:=d - 2) (br:=0) (v:=v - 2) (cr:=cr) b)
               have e:=_P (d':=d) (f':=f) (k':=1) (s':=0)
                 (by omega) (by omega) rfl rfl j
               have g:((d - 2+2)::ₘ(0:Multiset ℕ))={d}:=by
                 have:d - 2+2=d:=by omega
                 rw [this];rfl
               have l:(v - 2+2)::ₘcr=c:=by
                 have:v - 2+2=v:=by omega
                 rw [this,a]
               rwa [g,l] at e
             . have a9:∀ v ∈ c,v=2:=by intro v hv;have:=p v hv;have:¬ (3<= v):=fun h3=>ab ⟨v,hv,h3⟩;omega
               have q:c=Multiset.replicate c.card 2:=_l a9
               have hd2r:d=2*c.card:=by have:=congrArg Multiset.sum q;simp [m,smul_eq_mul] at this;omega
               let r:=c.card
               have b:_b (d - 6) (f - 4) 0 0 {d - 6} (Multiset.replicate (r - 3) 2) :=
                 ih (d - 6) (by omega) (h:=h - 1) (by omega) (by omega) (by omega)
                   (by intro h0;have:=congrArg Multiset.card h0;simp at this;omega)
                   (by intro u hu;rw [mem_replicate] at hu;omega)
                   (by simp [smul_eq_mul];omega) (by omega) (by simp;omega)
               have al:_b 6 4 1 0 {6} {2,2,2} :=
                 _Z _aG.2.2.1
               have aa:=_aq (w₁:=d - 6) (br₁:=0) (w₂:=6) (br₂:=0)
                 b al
               have e:=_P (d':=d) (f':=f) (k':=1) (s':=0)
                 (by omega) (by omega) rfl rfl aa
               have g:((d - 6+6)::ₘ((0:Multiset ℕ)+0))={d}:=by
                 have:d - 6+6=d:=by omega
                 rw [this];rfl
               have l:Multiset.replicate (r - 3) 2+{2,2,2}=c:=by
                 have h3:({2,2,2}:Multiset ℕ)=Multiset.replicate 3 2:=rfl;rw [h3,← replicate_add,show r - 3+3=r by omega];exact q.symm
               rwa [g,l] at e
           . by_cases ac:∃ v ∈ c,5<= v
             . rcases ac with ⟨v,hv,hv5⟩;let cr:=c.erase v;have a:v::ₘcr=c:=cons_erase hv
               have n:cr.card+1=c.card:=by rw [← card_cons,a]
               have o:v+cr.sum=d:=by have:=congrArg Multiset.sum a;simp at this;omega
               have b:_b (d - 4) f (k - 2) 0 {d - 4} ((v - 4)::ₘcr) :=
                 ih (d - 4) (by omega) (h:=h - 1) (by omega) (by omega) hf (by simp)
                   (by
                     intro u hu;rcases mem_cons.mp hu with rfl|hu'
                     . omega
                     . exact i u (mem_of_mem_erase hu'))
                   (by simp;omega) (by omega) (by simp;omega)
               have j:=_cV (v:=v - 4) (cr:=cr) b
               have e:=_P (d':=d) (f':=f) (k':=k) (s':=0)
                 (by omega) rfl (by omega) rfl j
               have g:({d - 4+4}:Multiset ℕ)={d}:=by rw [show d - 4+4=d by omega]
               have l:(v - 4+4)::ₘcr=c:=by rw [show v - 4+4=v by omega,a]
               rwa [g,l] at e
             . by_cases ad:2<=(c.filter (3<= ·)).card
               . obtain ⟨v₁,v₂,hv₁,hv₂,cr,hceq⟩:=_bR ad
                 have n:cr.card+2=c.card:=by have:=congrArg Multiset.card hceq;simp at this;omega
                 have o:v₁ + v₂ + cr.sum=d:=by have:=congrArg Multiset.sum hceq;simp at this;omega
                 have b:_b (d - 4) f (k - 2) 0 {d - 4}
                     ((v₁ - 2)::ₘ(v₂ - 2)::ₘcr) :=
                   ih (d - 4) (by omega) (h:=h - 1) (by omega) (by omega) hf (by simp)
                     (by
                       intro u hu;rcases mem_cons.mp hu with rfl|aq
                       . omega
                       . rcases mem_cons.mp aq with rfl|ar
                         . omega
                         . exact i u (by rw [hceq];simp [ar]))
                     (by simp;omega) (by omega) (by simp;omega)
                 have j:=_cc (v₁:=v₁ - 2) (v₂:=v₂ - 2) (cr:=cr) b
                 have e:=_P (d':=d) (f':=f) (k':=k) (s':=0)
                   (by omega) rfl (by omega) rfl j
                 have g:({d - 4+4}:Multiset ℕ)={d}:=by rw [show d - 4+4=d by omega]
                 have l:(v₁ - 2+2)::ₘ(v₂ - 2+2)::ₘcr=c:=by rw [show v₁ - 2+2=v₁ by omega,show v₂ - 2+2=v₂ by omega,← hceq]
                 rwa [g,l] at e
               . have ai:∀ v ∈ c,v<=4:=by intro v hv;by_contra h5;exact ac ⟨v,hv,by omega⟩
                 exact _cg (by omega) (by omega) hk p m
                   (by omega) af ai (by omega) ih
       . obtain ⟨v,hv⟩:=exists_mem_of_ne_zero z;have hv2:=p v hv;let cr:=c.erase v;have a:v::ₘcr=c:=cons_erase hv
         have n:cr.card+1=c.card:=by rw [← card_cons,a]
         have o:v+cr.sum=d:=by have:=congrArg Multiset.sum a;simp at this;omega
         have b:_b (d - 1) f k (s - 1) {d - 1} ((v - 1)::ₘcr) :=
           ih (d - 1) (by omega) hh hk hf (by simp)
             (by
               intro u hu;rcases mem_cons.mp hu with rfl|hu'
               . omega
               . exact i u (mem_of_mem_erase hu'))
             (by simp;omega) (by omega) (by simp;omega)
         have j:=_cQ (v:=v - 1) (cr:=cr) b
         have e:=_P (d':=d) (f':=f) (k':=k) (s':=s)
           (by omega) rfl rfl (by omega) j
         have g:({d - 1+1}:Multiset ℕ)={d}:=by rw [show d - 1+1=d by omega]
         have l:(v - 1+1)::ₘcr=c:=by rw [show v - 1+1=v by omega,a]
         rwa [g,l] at e
private lemma _c5:(∀ t:ℕ,_a (8+2*t) 4 1 (2+2*t) ((4+t)::ₘ(4+t)::ₘ0) ((4+t)::ₘ(4+t)::ₘ0))/\(∀ t:ℕ,_a (8+2*t) 3 2 (1+2*t) ((4+t)::ₘ(4+t)::ₘ0) ((4+t)::ₘ(4+t)::ₘ0)):=by
 refine ⟨?_,?_⟩
 . exact _bv (d:=8) (f:=4) (k:=1) (s:=2)
     (w₁:=4) (w₂:=4) (v₁:=4) (v₂:=4) (br:=0) (cr:=0)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     [[0,1,2,3],[4,5]] [[0,1,3,4],[2,5,6,7]] [[0,1,4,2],[3,7,6,5]]
     [1,2,3,0,5,4,6,7] [1,3,5,4,0,6,7,2] [1,4,0,7,2,3,5,6] [1,2,11,4,5,22,19,9] ⟨0,by omega⟩
     [0,1,2,3,0,2,2,2] [0,0,0,0,1,3,2,1] [0,1,2,3,2,3,3,3] [0,0,0,0,1,1,2,3]
     ⟨0,by omega⟩ 0 1 ⟨2,by omega⟩ ⟨3,by omega⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by simp only [_D];decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide)
 . exact _bv (d:=8) (f:=3) (k:=2) (s:=1)
     (w₁:=4) (w₂:=4) (v₁:=4) (v₂:=4) (br:=0) (cr:=0)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     [[0,1,2],[3,4],[5,6]] [[0,5,4,2],[1,6,7,3]] [[0,4,7,6],[1,2,3,5]]
     [1,2,0,4,3,6,5,7] [5,6,0,1,2,4,7,3] [4,2,3,5,7,1,0,6] [1,5,6,13,3,2,10,7] ⟨0,by omega⟩
     [0,1,2,1,2,2,1,1] [0,0,0,1,1,2,3,2] [0,1,2,1,0,1,0,0] [0,0,0,2,3,1,1,2]
     ⟨2,by omega⟩ 2 0 ⟨1,by omega⟩ ⟨4,by omega⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by simp only [_D];decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma _cs {k m p:ℕ} (hk:k=1\/k=2) (f:(4<= m/\2<= p)\/(m=3/\3<= p)):_a (m*p) (2*p+1 - k) k (m*p - 2*p - 1 - k) (Multiset.replicate p m) (Multiset.replicate p m):=by
 have b:∀ {q:ℕ},2<= m->2<= q->2*q+1+k<= m*q ->
     _a (m*q) (2*q+1 - k) k (m*q - 2*q - 1 - k)
       (Multiset.replicate q m) (Multiset.replicate q m) ->
     _a (m*(q+1)) (2*(q+1)+1 - k) k (m*(q+1) - 2*(q+1) - 1 - k)
       (Multiset.replicate (q+1) m) (Multiset.replicate (q+1) m):=by
   intro q g hq2 hle e;have hg:=_b0 g e;have hmul:m*(q+1)=m*q+m:=Nat.mul_succ m q
   have a:=_L (d':=m*(q+1)) (f':=2*(q+1)+1 - k)
     (k':=k) (s':=m*(q+1) - 2*(q+1) - 1 - k)
     (by omega) (by omega) rfl (by omega) hg
   simpa [replicate_succ] using a
 rcases f with ⟨h,i⟩|⟨rfl,j⟩
 . have c:_a (m*2) (2*2+1 - k) k (m*2 - 2*2 - 1 - k)
       (Multiset.replicate 2 m) (Multiset.replicate 2 m):=by
     rcases hk with rfl|rfl
     . have a:=_L (d':=m*2) (f':=2*2+1 - 1) (k':=1)
         (s':=m*2 - 2*2 - 1 - 1) (by omega) rfl rfl (by omega) (_c5.1 (m - 4))
       have d:(4+(m - 4))::ₘ(4+(m - 4))::ₘ(0:Multiset ℕ)=Multiset.replicate 2 m:=by rw [show 4+(m - 4)=m by omega];rfl
       rwa [d] at a
     . have a:=_L (d':=m*2) (f':=2*2+1 - 2) (k':=2)
         (s':=m*2 - 2*2 - 1 - 2) (by omega) rfl rfl (by omega) (_c5.2 (m - 4))
       have d:(4+(m - 4))::ₘ(4+(m - 4))::ₘ(0:Multiset ℕ)=Multiset.replicate 2 m:=by rw [show 4+(m - 4)=m by omega];rfl
       rwa [d] at a
   obtain ⟨r,rfl⟩:∃ r,p=r+2:=⟨p - 2,by omega⟩;clear i
   induction r with
   | zero=>exact c
   | succ r ih =>
     have hle:2*(r+2)+1+k<= m*(r+2):=by have:4*(r+2)<= m*(r+2):=Nat.mul_le_mul_right (r+2) h;omega
     exact b (by omega) (by omega) hle ih
 . have c:_a (3*3) (2*3+1 - k) k (3*3 - 2*3 - 1 - k)
       (Multiset.replicate 3 3) (Multiset.replicate 3 3):=by
     rcases hk with rfl|rfl
     . exact _aQ.2.2.1
     . exact _am.2.2.1
   obtain ⟨r,rfl⟩:∃ r,p=r+3:=⟨p - 3,by omega⟩;clear j
   induction r with
   | zero=>exact c
   | succ r ih =>
     exact b (by omega) (by omega) (by omega) ih
private lemma _bU {d f:ℕ} {b c:Multiset ℕ} (hb2:2<= b.card) (_hc2:2<= c.card) (e:∀ v ∈ b,3<= v) (g:∀ v ∈ c,2<= v) (o:b.sum=d) (p:c.sum=d) (hd:d=f+2) (hrh:f+1=b.card+c.card+1) (n:¬ (b={3,3}/\c={3,3})):_a d f 1 0 b c:=by
 have hblb:b.card*3<= d:=o ▸ _k e;have hclb:c.card*2<= d:=p ▸ _k g;obtain ⟨_,a2,a3,a4,a5,_,a7,a8,a9⟩:=_bh
 have k:b.card=2\/b.card=3\/b.card=4:=by omega
 rcases k with l|l|l
 . have h:d=6\/d=7\/d=8:=by omega
   rcases h with rfl|rfl|rfl
   . have s:f=4:=by omega
     have a:c.card=2:=by omega
     subst s;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl
     have i:b={3,3}:=by rw [hb,l];rfl
     rcases (_e g (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
     . have j:c={4,2}:=by rw [hc,a];rfl
       rw [i,j];exact _aA a2
     . have j:c={3,3}:=by rw [hc,a];rfl
       exact (n ⟨i,j⟩).elim
   . have t:f=5:=by omega
     have a:c.card=3:=by omega
     subst t;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl;obtain ⟨_,hc⟩:=(_e g (m:=2) (ex:=1) (by omega)).2.1 rfl
     have i:b={4,3}:=by rw [hb,l];rfl
     have j:c={3,2,2}:=by rw [hc,a];rfl
     rw [i,j];exact a3
   . have u:f=6:=by omega
     have a:c.card=4:=by omega
     subst u;have hc:=(_e g (m:=2) (ex:=0) (by omega)).1 rfl
     have j:c={2,2,2,2}:=by rw [hc,a];rfl
     rcases (_e e (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hb⟩|⟨_,hb⟩
     . have i:b={5,3}:=by rw [hb,l];rfl
       rw [i,j];exact a4
     . have i:b={4,4}:=by rw [hb,l];rfl
       rw [i,j];exact a5
 . have h:d=9\/d=10:=by omega
   rcases h with rfl|rfl
   . have w:f=7:=by omega
     have a:c.card=4:=by omega
     subst w;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl;obtain ⟨_,hc⟩:=(_e g (m:=2) (ex:=1) (by omega)).2.1 rfl
     have i:b={3,3,3}:=by rw [hb,l];rfl
     have j:c={3,2,2,2}:=by rw [hc,a];rfl
     rw [i,j];exact a7
   . have x:f=8:=by omega
     have a:c.card=5:=by omega
     subst x;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl;have hc:=(_e g (m:=2) (ex:=0) (by omega)).1 rfl
     have i:b={4,3,3}:=by rw [hb,l];rfl
     have j:c={2,2,2,2,2}:=by rw [hc,a];rfl
     rw [i,j];exact a8
 . have q:d=12:=by omega
   have r:f=10:=by omega
   have a:c.card=6:=by omega
   subst q;subst r;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl;have hc:=(_e g (m:=2) (ex:=0) (by omega)).1 rfl
   have i:b={3,3,3,3}:=by rw [hb,l];rfl
   have j:c={2,2,2,2,2,2}:=by rw [hc,a];rfl
   rw [i,j];exact a9
private lemma _bV {d f:ℕ} {b c:Multiset ℕ} (hb2:2<= b.card) (hc2:2<= c.card) (e:∀ v ∈ b,3<= v) (h:∀ v ∈ c,2<= v) (n:b.sum=d) (q:c.sum=d) (hd:d=f+4) (hrh:f+2=b.card+c.card+1) (o:¬ ((b={5,2}/\c={4,3})\/(b={4,3}/\c={5,2}))):_a d f 2 0 b c:=by
 have hblb:b.card*3<= d:=n ▸ _k e;have hclb:c.card*2<= d:=q ▸ _k h;obtain ⟨A1,_,A3,A4,A5,A6,_,_,A9,A10,A11,A12⟩:=_aP;obtain ⟨_,_,B3,B4,B5,B6,_,B8,B9,B10,B11,B12⟩:=_am;obtain ⟨C1,C2,C3,C4,C5,C6,C7,C8,C9,C10⟩:=_cf
 have l:b.card=2\/b.card=3\/b.card=4\/b.card=5\/b.card=6:=by omega
 rcases l with k|k|k|k|k
 . have i:d=7\/d=8\/d=9\/d=10:=by omega
   rcases i with rfl|rfl|rfl|rfl
   . have a2:f=3:=by omega
     have a:c.card=2:=by omega
     subst a2;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl
     have j:b={4,3}:=by rw [hb,k];rfl
     rcases (_e h (m:=2) (ex:=3) (by omega)).2.2.2 rfl with
       ⟨_,hc⟩|⟨_,hc⟩|⟨h3,_⟩
     . have g:c={5,2}:=by rw [hc,a];rfl
       exact (o (Or.inr ⟨j,g⟩)).elim
     . have g:c={4,3}:=by rw [hc,a];rfl
       rw [j,g];exact A1
     . omega
   . have a3:f=4:=by omega
     have a:c.card=3:=by omega
     subst a3
     rcases (_e e (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hb⟩|⟨_,hb⟩ <;>
       rcases (_e h (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
     . have j:b={5,3}:=by rw [hb,k];rfl
       have g:c={4,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact A3
     . have j:b={5,3}:=by rw [hb,k];rfl
       have g:c={3,3,2}:=by rw [hc,a];rfl
       rw [j,g];exact A4
     . have j:b={4,4}:=by rw [hb,k];rfl
       have g:c={4,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact A5
     . have j:b={4,4}:=by rw [hb,k];rfl
       have g:c={3,3,2}:=by rw [hc,a];rfl
       rw [j,g];exact A6
   . have r:f=5:=by omega
     have a:c.card=4:=by omega
     subst r;obtain ⟨_,hc⟩:=(_e h (m:=2) (ex:=1) (by omega)).2.1 rfl
     have g:c={3,2,2,2}:=by rw [hc,a];rfl
     rcases (_e e (m:=3) (ex:=3) (by omega)).2.2.2 rfl with
       ⟨_,hb⟩|⟨_,hb⟩|⟨h3,_⟩
     . have j:b={6,3}:=by rw [hb,k];rfl
       rw [j,g];exact A9
     . have j:b={5,4}:=by rw [hb,k];rfl
       rw [j,g];exact A10
     . omega
   . have s:f=6:=by omega
     have a:c.card=5:=by omega
     subst s;have hc:=(_e h (m:=2) (ex:=0) (by omega)).1 rfl
     have g:c={2,2,2,2,2}:=by rw [hc,a];rfl
     obtain ⟨x,y,hyx,hb⟩:=_d6 k;have hx3:3<= x:=e x (by rw [hb];simp);have hy3:3<= y:=e y (by rw [hb];simp)
     have hxy:x+y=10:=by have:=congrArg Multiset.sum hb;simp [n] at this;omega
     have p:(x=7/\y=3)\/(x=6/\y=4)\/(x=5/\y=5):=by omega
     rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
     . rw [hb,g];exact B4
     . rw [hb,g];exact B5
     . rw [hb,g];exact B6
 . have i:d=9\/d=10\/d=11\/d=12:=by omega
   rcases i with rfl|rfl|rfl|rfl
   . have r:f=5:=by omega
     have a:c.card=3:=by omega
     subst r;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl
     have j:b={3,3,3}:=by rw [hb,k];rfl
     rcases (_e h (m:=2) (ex:=3) (by omega)).2.2.2 rfl with
       ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩
     . have g:c={5,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact _aA A11
     . have g:c={4,3,2}:=by rw [hc,a];rfl
       rw [j,g];exact _aA A12
     . have g:c={3,3,3}:=by rw [hc,a];rfl
       rw [j,g];exact B3
   . have s:f=6:=by omega
     have a:c.card=4:=by omega
     subst s;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl
     have j:b={4,3,3}:=by rw [hb,k];rfl
     rcases (_e h (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
     . have g:c={4,2,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact B8
     . have g:c={3,3,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact B9
   . have a4:f=7:=by omega
     have a:c.card=5:=by omega
     subst a4;obtain ⟨_,hc⟩:=(_e h (m:=2) (ex:=1) (by omega)).2.1 rfl
     have g:c={3,2,2,2,2}:=by rw [hc,a];rfl
     rcases (_e e (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hb⟩|⟨_,hb⟩
     . have j:b={5,3,3}:=by rw [hb,k];rfl
       rw [j,g];exact B10
     . have j:b={4,4,3}:=by rw [hb,k];rfl
       rw [j,g];exact B11
   . have t:f=8:=by omega
     have a:c.card=6:=by omega
     subst t;have hc:=(_e h (m:=2) (ex:=0) (by omega)).1 rfl
     have g:c={2,2,2,2,2,2}:=by rw [hc,a];rfl
     rcases (_e e (m:=3) (ex:=3) (by omega)).2.2.2 rfl with
       ⟨_,hb⟩|⟨_,hb⟩|⟨_,hb⟩
     . have j:b={6,3,3}:=by rw [hb,k];rfl
       rw [j,g];exact B12
     . have j:b={5,4,3}:=by rw [hb,k];rfl
       rw [j,g];exact C1
     . have j:b={4,4,4}:=by rw [hb,k];rfl
       rw [j,g];exact C2
 . have i:d=12\/d=13\/d=14:=by omega
   rcases i with rfl|rfl|rfl
   . have t:f=8:=by omega
     have a:c.card=5:=by omega
     subst t;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl
     have j:b={3,3,3,3}:=by rw [hb,k];rfl
     rcases (_e h (m:=2) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
     . have g:c={4,2,2,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact _aA C3
     . have g:c={3,3,2,2,2}:=by rw [hc,a];rfl
       rw [j,g];exact C4
   . have a5:f=9:=by omega
     have a:c.card=6:=by omega
     subst a5;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl;obtain ⟨_,hc⟩:=(_e h (m:=2) (ex:=1) (by omega)).2.1 rfl
     have j:b={4,3,3,3}:=by rw [hb,k];rfl
     have g:c={3,2,2,2,2,2}:=by rw [hc,a];rfl
     rw [j,g];exact C5
   . have u:f=10:=by omega
     have a:c.card=7:=by omega
     subst u;have hc:=(_e h (m:=2) (ex:=0) (by omega)).1 rfl
     have g:c={2,2,2,2,2,2,2}:=by rw [hc,a];rfl
     rcases (_e e (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hb⟩|⟨_,hb⟩
     . have j:b={5,3,3,3}:=by rw [hb,k];rfl
       rw [j,g];exact C6
     . have j:b={4,4,3,3}:=by rw [hb,k];rfl
       rw [j,g];exact C7
 . have i:d=15\/d=16:=by omega
   rcases i with rfl|rfl
   . have w:f=11:=by omega
     have a:c.card=7:=by omega
     subst w;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl;obtain ⟨_,hc⟩:=(_e h (m:=2) (ex:=1) (by omega)).2.1 rfl
     have j:b={3,3,3,3,3}:=by rw [hb,k];rfl
     have g:c={3,2,2,2,2,2,2}:=by rw [hc,a];rfl
     rw [j,g];exact C8
   . have z:f=12:=by omega
     have a:c.card=8:=by omega
     subst z;obtain ⟨_,hb⟩:=(_e e (m:=3) (ex:=1) (by omega)).2.1 rfl;have hc:=(_e h (m:=2) (ex:=0) (by omega)).1 rfl
     have j:b={4,3,3,3,3}:=by rw [hb,k];rfl
     have g:c={2,2,2,2,2,2,2,2}:=by rw [hc,a];rfl
     rw [j,g];exact C9
 . have a0:d=18:=by omega
   have a1:f=14:=by omega
   have a:c.card=9:=by omega
   subst a0;subst a1;have hb:=(_e e (m:=3) (ex:=0) (by omega)).1 rfl;have hc:=(_e h (m:=2) (ex:=0) (by omega)).1 rfl
   have j:b={3,3,3,3,3,3}:=by rw [hb,k];rfl
   have g:c={2,2,2,2,2,2,2,2,2}:=by rw [hc,a];rfl
   rw [j,g];exact C10
private lemma _cO {d f k:ℕ} {b c:Multiset ℕ} (hk:k=1\/k=2) (hf:1<= f) (ai:2<= b.card) (aj:2<= c.card) (l:∀ v ∈ b,2<= v) (n:∀ v ∈ c,2<= v) (j:b.sum=d) (o:c.sum=d) (hd:d=f+2*k) (aw:f+k=b.card+c.card+1) (p:¬ (k=1/\b={3,3}/\c={3,3})) (q:¬ (k=2/\((b={5,2}/\c={4,3})\/(b={4,3}/\c={5,2})))):_a d f k 0 b c:=by
 suffices hmain:∀ d:ℕ,∀ {f k:ℕ} {b c:Multiset ℕ},
     (k=1\/k=2)->1<= f ->
     2<= b.card->2<= c.card ->
     (∀ v ∈ b,2<= v)->(∀ v ∈ c,2<= v) ->
     b.sum=d-> c.sum=d ->
     d=f+2*k-> f+k=b.card+c.card+1 ->
     ¬ (k=1/\b={3,3}/\c={3,3}) ->
     ¬ (k=2/\((b={5,2}/\c={4,3})\/(b={4,3}/\c={5,2}))) ->
     _a d f k 0 b c from
   hmain d hk hf ai aj l n j o hd aw p q
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro f k b c hk hf ai aj l n j o hd aw p q
   have t:∀ {b₀ c₀:Multiset ℕ},
       2 ∈ b₀->2 ∈ c₀->(b₀.erase 2).card=1 ->
       (∀ v ∈ b₀,2<= v)->(∀ v ∈ c₀,2<= v) ->
       b₀.sum=d-> c₀.sum=d-> f+k=b₀.card+c₀.card+1 ->
       _a d f k 0 b₀ c₀:=by
     intro b₀ c₀ h2b ad hb'1 ae af b4 b5 b6;let b':=b₀.erase 2;let c':=c₀.erase 2;change b'.card=1 at hb'1;have y:2::ₘb'=b₀:=cons_erase h2b;have r:2::ₘc'=c₀:=cons_erase ad
     have a5:b'.sum=d - 2:=by have:=congrArg Multiset.sum y;simp at this;omega
     have a6:c'.sum=d - 2:=by have:=congrArg Multiset.sum r;simp at this;omega
     have al:b'={d - 2}:=by
       have bb:b'≠0:=by intro h0;rw [h0] at hb'1;simp at hb'1
       obtain ⟨u,hu⟩:=exists_mem_of_ne_zero bb;have b9:=cons_erase hu
       have ax:(b'.erase u).card=0:=by have:=congrArg Multiset.card b9;simp at this;omega
       have ba:b'={u}:=by rw [← b9,card_eq_zero.mp ax];rfl
       have am:u=d - 2:=by have:=congrArg Multiset.sum ba;simp [a5] at this;exact this.symm
       rw [ba,am]
     have g:b₀={d - 2,2}:=by rw [← y,al];exact pair_comm 2 (d - 2)
     have a0:c'.card+1=c₀.card:=by have:=congrArg Multiset.card r;simp at this;omega
     have ak:b₀.card=2:=by have:=congrArg Multiset.card y;simp at this;omega
     have ay:c'≠0:=by
       intro h0;rw [h0] at r;have:=congrArg Multiset.sum r;simp at this
       have:=ae (d - 2) (by rw [g];simp)
       omega
     have a7:∀ v ∈ c',2<= v:=fun v hv=>af v (mem_of_mem_erase hv)
     have az:=_bN hk (f:=f - 2) (by omega) ay a7 a6
       (by omega) (by omega)
     rcases az with ⟨rfl,ag,ah,i⟩|⟨rfl,ag,ah,i⟩|⟨rfl,ag,ah,i⟩ |
       ⟨rfl,ag,ah,i⟩|⟨rfl,ag,ah,i⟩|⟨rfl,ag,ah,i⟩ |
       ⟨rfl,ag,ah,i⟩|⟨rfl,ag,ah,i⟩
     . have bc:d=6:=by omega
       have an:f=4:=by omega
       subst bc;subst an
       have a:c₀={4,2}:=by rw [← r,i];exact pair_comm 2 4
       rw [g,a];exact _bh.1
     . have b0:d=7:=by omega
       have a8:f=5:=by omega
       subst b0;subst a8;have hg:=_b0 (m:=2) (by omega) _aG.2.1;have w:=_L rfl rfl rfl rfl hg
       have a9:(2::ₘ({5}:Multiset ℕ))=b₀:=by rw [g];exact pair_comm 2 5
       have aa:(2::ₘ({3,2}:Multiset ℕ))=c₀:=by rw [← r,i]
       rwa [a9,aa] at w
     . have ab:d=8:=by omega
       have ao:f=6:=by omega
       subst ab;subst ao;have hg:=_b0 (m:=2) (by omega) _aG.2.2.1;have w:=_L rfl rfl rfl rfl hg
       have a9:(2::ₘ({6}:Multiset ℕ))=b₀:=by rw [g];exact pair_comm 2 6
       have aa:(2::ₘ({2,2,2}:Multiset ℕ))=c₀:=by rw [← r,i]
       rwa [a9,aa] at w
     . have b0:d=7:=by omega
       have bd:f=3:=by omega
       subst b0;subst bd
       have a:c₀={5,2}:=by rw [← r,i];exact pair_comm 2 5
       rw [g,a];exact _aP.2.1
     . have ab:d=8:=by omega
       have an:f=4:=by omega
       subst ab;subst an
       have a:c₀={4,2,2}:=by rw [← r,i];exact cons_swap 2 4 {2}
       rw [g,a];exact _aP.2.2.2.2.2.2.1
     . have ab:d=8:=by omega
       have an:f=4:=by omega
       subst ab;subst an
       have a:c₀={3,3,2}:=by rw [← r,i];decide
       rw [g,a];exact _aP.2.2.2.2.2.2.2.1
     . have ap:d=9:=by omega
       have a8:f=5:=by omega
       subst ap;subst a8
       have a:c₀={3,2,2,2}:=by rw [← r,i];exact cons_swap 2 3 {2,2}
       rw [g,a];exact _am.1
     . have b1:d=10:=by omega
       have ao:f=6:=by omega
       subst b1;subst ao
       have a:c₀={2,2,2,2,2}:=by rw [← r,i];rfl
       rw [g,a];exact _am.2.2.2.2.2.2.1
   by_cases au:2 ∈ b/\2 ∈ c
   . rcases au with ⟨h2b,ad⟩;let b':=b.erase 2;let c':=c.erase 2;have y:2::ₘb'=b:=cons_erase h2b;have r:2::ₘc'=c:=cons_erase ad
     have av:b'.card+1=b.card:=by have:=congrArg Multiset.card y;simp at this;omega
     have a0:c'.card+1=c.card:=by have:=congrArg Multiset.card r;simp at this;omega
     by_cases hb'1:b'.card=1
     . exact t h2b ad hb'1 l n j o aw
     . by_cases b3:c'.card=1
       . exact _aA (t ad h2b b3 n l o j (by omega))
       . by_cases a3:k=1/\b'={3,3}/\c'={3,3}
         . rcases a3 with ⟨rfl,x,z⟩
           have ab:d=8:=by have:=congrArg Multiset.sum y;rw [x] at this;simp [j] at this;omega
           have ao:f=6:=by omega
           subst ab;subst ao
           have aq:b={3,3,2}:=by rw [← y,x];decide
           have ar:c={3,3,2}:=by rw [← r,z];decide
           rw [aq,ar];exact _bh.2.2.2.2.2.1
         . by_cases a4:k=2/\((b'={5,2}/\c'={4,3})\/(b'={4,3}/\c'={5,2}))
           . rcases a4 with ⟨rfl,⟨x,z⟩|⟨x,z⟩⟩
             . have ap:d=9:=by have:=congrArg Multiset.sum y;rw [x] at this;simp [j] at this;omega
               have a8:f=5:=by omega
               subst ap;subst a8
               have aq:b={5,2,2}:=by rw [← y,x];decide
               have ar:c={4,3,2}:=by rw [← r,z];decide
               rw [aq,ar];exact _am.2.1
             . have ap:d=9:=by have:=congrArg Multiset.sum y;rw [x] at this;simp [j] at this;omega
               have a8:f=5:=by omega
               subst ap;subst a8
               have aq:b={4,3,2}:=by rw [← y,x];decide
               have ar:c={5,2,2}:=by rw [← r,z];decide
               rw [aq,ar];exact _aA _am.2.1
           . have a5:b'.sum=d - 2:=by have:=congrArg Multiset.sum y;simp at this;omega
             have a6:c'.sum=d - 2:=by have:=congrArg Multiset.sum r;simp at this;omega
             have ac:_a (d - 2) (f - 2) k 0 b' c' :=
               ih (d - 2) (by omega) hk (by omega) (by omega) (by omega)
                 (fun v hv=>l v (mem_of_mem_erase hv))
                 (fun v hv=>n v (mem_of_mem_erase hv))
                 a5 a6 (by omega) (by omega) a3 a4
             have as:=_b0 (m:=2) (by omega) ac
             have w:=_L (d':=d) (f':=f) (k':=k) (s':=0)
               (by omega) (by omega) rfl rfl as
             rwa [y,r] at w
   . have b2:2 ∉ b\/2 ∉ c:=by
       by_cases h2b:2 ∈ b
       . exact Or.inr (fun ad=>au ⟨h2b,ad⟩)
       . exact Or.inl h2b
     rcases b2 with b7|b8
     . have a1:∀ v ∈ b,3<= v:=by intro v hv;have:=l v hv;have:v≠2:=fun h=>b7 (h ▸ hv);omega
       rcases hk with rfl|rfl
       . exact _bU ai aj a1 n j o (by omega) (by omega)
           (fun h=>p ⟨rfl,h.1,h.2⟩)
       . exact _bV ai aj a1 n j o (by omega) (by omega)
           (fun h=>q ⟨rfl,h⟩)
     . have a2:∀ v ∈ c,3<= v:=by intro v hv;have:=n v hv;have:v≠2:=fun h=>b8 (h ▸ hv);omega
       rcases hk with rfl|rfl
       . exact _aA (_bU aj ai a2 l o j
           (by omega) (by omega) (fun h=>p ⟨rfl,h.2,h.1⟩))
       . exact _aA (_bV aj ai a2 l o j
           (by omega) (by omega)
           (fun h=>q ⟨rfl,h.elim (fun ⟨h1,h2⟩=>Or.inr ⟨h2,h1⟩)
             (fun ⟨h1,h2⟩=>Or.inl ⟨h2,h1⟩)⟩))
private lemma _cG {d f k s:ℕ} {b c:Multiset ℕ} (hk:k=1\/k=2) (hs:1<= s) (hf:1<= f) (ae:2<= b.card) (af:2<= c.card) (h:∀ v ∈ b,s+2<= v) (i:∀ v ∈ c,s+2<= v) (p:b.sum=d) (q:c.sum=d) (hd:d=f+2*k+s) (hrh:f+k=b.card+c.card+1) (u:¬ (∃ m,b=Multiset.replicate b.card m/\c=Multiset.replicate b.card m)):_b d f k s b c:=by
 have x:b.card*(s+2)<= d:=p ▸ _k h;have y:c.card*(s+2)<= d:=q ▸ _k i
 have n:(b.card+c.card)*(s+2)+1<=2*d:=by
   by_contra hle
   have ac:b.sum=(s+2)*b.card+0:=by have:b.card*(s+2)=(s+2)*b.card:=Nat.mul_comm _ _;nlinarith only [x,y,hle,p,this]
   have ad:c.sum=(s+2)*c.card+0:=by have:c.card*(s+2)=(s+2)*c.card:=Nat.mul_comm _ _;nlinarith only [x,y,hle,q,this]
   have a1:=(_e h ac).1 rfl;have a3:=(_e i ad).1 rfl
   have r:b.card=c.card:=by nlinarith only [ac,ad,p,q]
   exact u ⟨s+2,a1,r ▸ a3⟩
 have o:b.card+c.card+k+s+1=d:=by omega
 have z:s*d+1<=(s+2)*(k+s+1):=by nlinarith only [n,o]
 have a0:2*(s+2)+1<= d:=by nlinarith only [n,ae,af]
 have j:s*(2*s+5)+1<=(s+2)*(k+s+1):=by nlinarith only [z,a0]
 obtain ⟨_,a2,_,_,a5,a6,a7,a8,a9,a10⟩:=_aQ;rcases hk with rfl|rfl
 . have ag:s=1:=by nlinarith only [hs,j]
   subst ag
   have ah:d=7:=by omega
   have a4:f=4:=by omega
   have l:b.card=2:=by omega
   have a:c.card=2:=by omega
   subst ah;subst a4;obtain ⟨_,hb⟩:=(_e h (m:=3) (ex:=1) (by omega)).2.1 rfl;obtain ⟨_,hc⟩:=(_e i (m:=3) (ex:=1) (by omega)).2.1 rfl
   have e:b={4,3}:=by rw [hb,l];rfl
   have g:c={4,3}:=by rw [hc,a];rfl
   rw [e,g];exact a2
 . have aa:s=1\/s=2:=by
     have:s<=2:=by nlinarith only [hs,j]
     omega
   rcases aa with rfl|rfl
   . have t:d=8\/d=9\/d=10:=by omega
     rcases t with rfl|rfl|rfl
     . have ab:f=3:=by omega
       have l:b.card=2:=by omega
       have a:c.card=2:=by omega
       subst ab
       rcases (_e h (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hb⟩|⟨_,hb⟩ <;>
         rcases (_e i (m:=3) (ex:=2) (by omega)).2.2.1 rfl with ⟨_,hc⟩|⟨_,hc⟩
       . have e:b={5,3}:=by rw [hb,l];rfl
         have g:c={5,3}:=by rw [hc,a];rfl
         rw [e,g];exact a5
       . have e:b={5,3}:=by rw [hb,l];rfl
         have g:c={4,4}:=by rw [hc,a];rfl
         rw [e,g];exact a6
       . have e:b={4,4}:=by rw [hb,l];rfl
         have g:c={5,3}:=by rw [hc,a];rfl
         rw [e,g];exact _J a6
       . have e:b=Multiset.replicate b.card 4:=by rw [hb,l];rfl
         have g:c=Multiset.replicate b.card 4:=by rw [hc,l,a];rfl
         exact (u ⟨4,e,g⟩).elim
     . have a4:f=4:=by omega
       subst a4
       have w:(b.card=2/\c.card=3)\/(b.card=3/\c.card=2):=by omega
       rcases w with ⟨l,a⟩|⟨l,a⟩
       . have hc:=(_e i (m:=3) (ex:=0) (by omega)).1 rfl
         have g:c={3,3,3}:=by rw [hc,a];rfl
         rcases (_e h (m:=3) (ex:=3) (by omega)).2.2.2 rfl with
           ⟨_,hb⟩|⟨_,hb⟩|⟨h3,_⟩
         . have e:b={6,3}:=by rw [hb,l];rfl
           rw [e,g];exact a7
         . have e:b={5,4}:=by rw [hb,l];rfl
           rw [e,g];exact a8
         . omega
       . have hb:=(_e h (m:=3) (ex:=0) (by omega)).1 rfl
         have e:b={3,3,3}:=by rw [hb,l];rfl
         rcases (_e i (m:=3) (ex:=3) (by omega)).2.2.2 rfl with
           ⟨_,hc⟩|⟨_,hc⟩|⟨h3,_⟩
         . have g:c={6,3}:=by rw [hc,a];rfl
           rw [e,g];exact _J a7
         . have g:c={5,4}:=by rw [hc,a];rfl
           rw [e,g];exact _J a8
         . omega
     . have ai:f=5:=by omega
       have l:b.card=3:=by omega
       have a:c.card=3:=by omega
       subst ai;obtain ⟨_,hb⟩:=(_e h (m:=3) (ex:=1) (by omega)).2.1 rfl;obtain ⟨_,hc⟩:=(_e i (m:=3) (ex:=1) (by omega)).2.1 rfl
       have e:b={4,3,3}:=by rw [hb,l];rfl
       have g:c={4,3,3}:=by rw [hc,a];rfl
       rw [e,g];exact a10
   . have aj:d=9:=by omega
     have ab:f=3:=by omega
     have l:b.card=2:=by omega
     have a:c.card=2:=by omega
     subst aj;subst ab;obtain ⟨_,hb⟩:=(_e h (m:=4) (ex:=1) (by omega)).2.1 rfl;obtain ⟨_,hc⟩:=(_e i (m:=4) (ex:=1) (by omega)).2.1 rfl
     have e:b={5,4}:=by rw [hb,l];rfl
     have g:c={5,4}:=by rw [hc,a];rfl
     rw [e,g];exact a9
private lemma _c4 {d f k s:ℕ} {b₀ c₀:Multiset ℕ} (hk:k<=2) (ac:1 ∈ c₀) (a0:2<= b₀.card) (a1:2<= c₀.card) (e:∀ v ∈ b₀,1<= v) (i:∀ v ∈ c₀,1<= v) (j:b₀.sum=d) (a2:c₀.sum=d) (hd:d=f+2*k+s) (a3:f+k=b₀.card+c₀.card+1) (ih:∀ d'< d,∀ {f' k' s':ℕ} {b' c':Multiset ℕ}, k'<=2->1<= f'-> b'≠0-> c'≠0->(∀ v ∈ b',1<= v)->(∀ v ∈ c',1<= v)-> b'.sum=d'-> c'.sum=d'-> d'=f'+2*k'+s'-> f'+k'=b'.card+c'.card+1->¬ (k'=1/\b'={3,3}/\c'={3,3})-> _b d' f' k' s' b' c'):_b d f k s b₀ c₀:=by
 let c':=c₀.erase 1;have a4:1::ₘc'=c₀:=cons_erase ac
 have a:c'.card+1=c₀.card:=by have:=congrArg Multiset.card a4;simp at this;omega
 have l:c'.sum=d - 1:=by have:=congrArg Multiset.sum a4;simp at this;omega
 have a5:c'≠0:=by intro h0;rw [h0] at a;simp at a;omega
 have a6:∃ w ∈ b₀,2<= w /\
     ¬ (k=1/\(w - 1)::ₘb₀.erase w={3,3}/\c'={3,3}):=by
   have a7:∃ w ∈ b₀,2<= w:=by
     by_contra hno
     have n:∀ w ∈ b₀,w=1:=by intro w hw;have:=e w hw;have:¬ (2<= w):=fun h=>hno ⟨w,hw,h⟩;omega
     have a8:=_l n;have:=congrArg Multiset.sum a8;simp [j] at this;omega
   rcases a7 with ⟨w,hw,ab⟩
   by_cases x:k=1/\(w - 1)::ₘb₀.erase w={3,3}/\c'={3,3}
   . rcases x with ⟨_,g,_⟩
     have o:3 ∈ b₀.erase w:=by
       have b:(b₀.erase w).card=1:=by have:=congrArg Multiset.card g;simp at this;omega
       have ad:b₀.erase w≠0:=by intro h0;rw [h0] at b;simp at b
       obtain ⟨u,hu⟩:=exists_mem_of_ne_zero ad;have h3:u ∈ ((w - 1)::ₘb₀.erase w):=mem_cons_of_mem hu;rw [g] at h3;simp at h3;rwa [← h3]
     refine ⟨3,mem_of_mem_erase o,by omega,?_⟩
     intro ⟨_,hbad3,_⟩;have p:2 ∈ ((3 - 1)::ₘb₀.erase 3):=mem_cons_self 2 _;rw [hbad3] at p;simp at p
   . exact ⟨w,hw,ab,x⟩
 rcases a6 with ⟨w,ae,ab,y⟩;let br:=b₀.erase w;have a9:w::ₘbr=b₀:=cons_erase ae
 have z:br.card+1=b₀.card:=by have:=congrArg Multiset.card a9;simp at this;omega
 have aa:w+br.sum=d:=by have:=congrArg Multiset.sum a9;simp at this;omega
 have m:_b (d - 1) (f - 1) k s ((w - 1)::ₘbr) c' :=
   ih (d - 1) (by omega) hk (by omega) (by simp) a5
     (by
       intro u hu;rcases mem_cons.mp hu with rfl|hu'
       . omega
       . exact e u (mem_of_mem_erase hu'))
     (fun u hu=>i u (mem_of_mem_erase hu))
     (by simp;omega) l (by omega) (by simp;omega) y
 have q:=_c0 (w:=w - 1) (br:=br) (c:=c') m
 have r:=_P (d':=d) (f':=f) (k':=k) (s':=s)
   (by omega) (by omega) rfl rfl q
 have t:(w - 1+1)::ₘbr=b₀:=by rw [show w - 1+1=w by omega,a9]
 rwa [t,a4] at r
private lemma _bw {d f k s:ℕ} {b₀ c₀:Multiset ℕ} (hk:k<=2) (a7:2<= b₀.card) (a8:2<= c₀.card) (l:∀ v ∈ b₀,2<= v) (h:∀ v ∈ c₀,2<= v) (a9:b₀.sum=d) (n:c₀.sum=d) (hd:d=f+2*k+s) (aa:f+k=b₀.card+c₀.card+1) (am:∃ e ∈ c₀,(∀ u ∈ c₀,e<= u)/\e<= s+1/\∃ W ∈ b₀,e< W) (ih:∀ d'< d,∀ {f' k' s':ℕ} {b' c':Multiset ℕ}, k'<=2->1<= f'-> b'≠0-> c'≠0->(∀ v ∈ b',1<= v)->(∀ v ∈ c',1<= v)-> b'.sum=d'-> c'.sum=d'-> d'=f'+2*k'+s'-> f'+k'=b'.card+c'.card+1->¬ (k'=1/\b'={3,3}/\c'={3,3})-> _b d' f' k' s' b' c'):_b d f k s b₀ c₀:=by
 rcases am with ⟨e,ak,a3,hes,W,al,au⟩;have he2:2<= e:=h e ak;let c':=c₀.erase e;have a5:e::ₘc'=c₀:=cons_erase ak
 have i:c'.card+1=c₀.card:=by have:=congrArg Multiset.card a5;simp at this;omega
 have o:c'.sum=d - e:=by have:=congrArg Multiset.sum a5;simp at this;omega
 have ab:c'≠0:=by intro h0;rw [h0] at i;simp at i;omega
 have q:∀ (W₀:ℕ),W₀ ∈ b₀-> e< W₀ ->
     ¬ (k=1/\(W₀ - e)::ₘb₀.erase W₀={3,3}/\c'={3,3}) ->
     _b d f k s b₀ c₀:=by
   intro W₀ a1 ai a2;let br:=b₀.erase W₀;have r:W₀::ₘbr=b₀:=cons_erase a1
   have a6:br.card+1=b₀.card:=by have:=congrArg Multiset.card r;simp at this;omega
   have ac:W₀ + br.sum=d:=by have:=congrArg Multiset.sum r;simp at this;omega
   have p:_b (d - e) (f - 1) k (s - (e - 1)) ((W₀ - e)::ₘbr) c' :=
     ih (d - e) (by omega) hk (by omega) (by simp) ab
       (by
         intro u hu;rcases mem_cons.mp hu with rfl|hu'
         . omega
         . have:=l u (mem_of_mem_erase hu');omega)
       (fun u hu=>by have:=h u (mem_of_mem_erase hu);omega)
       (by simp;omega) o (by omega) (by simp;omega) a2
   have an:_b e 1 0 (e - 1) {e} {e} :=
     _P rfl (by simp) rfl (by simp)
       (_cF (d:=e) (c:={e}) (by simp)
         (by intro u hu;simp at hu;omega) (by simp))
   have t:=_aq (w₁:=W₀ - e) (br₁:=br) (w₂:=e) (br₂:=0) p an
   have w:=_P (d':=d) (f':=f) (k':=k) (s':=s)
     (by omega) (by omega) (by omega) (by omega) t
   have x:(W₀ - e+e)::ₘ(br+0)=b₀:=by rw [show W₀ - e+e=W₀ by omega,add_zero,r]
   have y:c'+{e}=c₀:=by rw [_j,a5]
   rwa [x,y] at w
 by_cases a0:k=1/\(W - e)::ₘb₀.erase W={3,3}/\c'={3,3}
 . rcases a0 with ⟨rfl,j,a4⟩
   have a:c₀=e::ₘ{3,3}:=by rw [← a5,a4]
   have he3:e<=3:=a3 3 (by rw [a];simp)
   have m:3 ∈ b₀.erase W:=by
     have g:(b₀.erase W).card=1:=by have:=congrArg Multiset.card j;simp at this;omega
     have ao:b₀.erase W≠0:=by intro h0;rw [h0] at g;simp at g
     obtain ⟨u,hu⟩:=exists_mem_of_ne_zero ao;have ad:u ∈ (W - e)::ₘb₀.erase W:=mem_cons_of_mem hu;rw [j] at ad;simp at ad;rwa [← ad]
   have ae:e=2\/e=3:=by omega
   rcases ae with rfl|rfl
   . apply q 3 (mem_of_mem_erase m) (by omega)
     intro ⟨_,hbad3,_⟩;have z:1 ∈ ((3 - 2)::ₘb₀.erase 3):=mem_cons_self 1 _;rw [hbad3] at z;simp at z
   . have ap:d=9:=by have:=congrArg Multiset.sum a;simp [n] at this;omega
     have aq:W=6:=by have h1:W - 3 ∈ ((W - 3)::ₘb₀.erase W):=mem_cons_self _ _;rw [j] at h1;simp at h1;omega
     have b:b₀={6,3}:=by
       have r:=cons_erase al
       have g:(b₀.erase W).card=1:=by have:=congrArg Multiset.card j;simp at this;omega
       have af:b₀.erase W={3}:=by
         have aj:=cons_erase m
         have h0:((b₀.erase W).erase 3).card=0:=by have:=congrArg Multiset.card aj;simp at this;omega
         rw [← aj,card_eq_zero.mp h0];rfl
       rw [← r,af,aq];rfl
     have ar:f=5:=by have ag:=congrArg Multiset.card b;have ah:=congrArg Multiset.card a;simp at ag ah;omega
     have as:s=2:=by omega
     subst ap;subst ar;subst as;rw [b,a];exact _aQ.2.2.2.1
 . exact q W al au a0
private lemma _a6 {d f k s:ℕ} {b c:Multiset ℕ} (hk:k<=2) (hf:1<= f) (y:b≠0) (a0:c≠0) (g:∀ v ∈ b,1<= v) (i:∀ v ∈ c,1<= v) (a:b.sum=d) (e:c.sum=d) (hd:d=f+2*k+s) (a9:f+k=b.card+c.card+1) (o:¬ (k=1/\b={3,3}/\c={3,3})):_b d f k s b c:=by
 suffices hmain:∀ d:ℕ,∀ {f k s:ℕ} {b c:Multiset ℕ},
     k<=2->1<= f ->
     b≠0-> c≠0 ->
     (∀ v ∈ b,1<= v)->(∀ v ∈ c,1<= v) ->
     b.sum=d-> c.sum=d ->
     d=f+2*k+s-> f+k=b.card+c.card+1 ->
     ¬ (k=1/\b={3,3}/\c={3,3}) ->
     _b d f k s b c from
   hmain d hk hf y a0 g i a e hd a9 o
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro f k s b c hk hf y a0 g i a e hd a9 o
   have a2:1<= b.card:=by by_contra h0;exact y (card_eq_zero.mp (by omega))
   have a3:1<= c.card:=by by_contra h0;exact a0 (card_eq_zero.mp (by omega))
   by_cases b0:k=0
   . subst b0
     have aw:_aT d f b c :=
       _bF 1 (by omega) (by omega) (by omega) y a0 g i a e (by omega)
     exact _P rfl rfl rfl (by omega) (_b7 hf (by omega) aw)
   . have a4:k=1\/k=2:=by omega
     by_cases hb1:b.card=1
     . obtain ⟨u,hu⟩:=exists_mem_of_ne_zero y;have j:=cons_erase hu
       have a5:(b.erase u).card=0:=by have:=congrArg Multiset.card j;simp at this;omega
       have aa:b={u}:=by rw [← j,card_eq_zero.mp a5];rfl
       have ae:u=d:=by have:=congrArg Multiset.sum aa;simp [a] at this;exact this.symm
       rw [aa,ae];exact _a1 (h:=1) (by omega) (by omega) hf a0 i e hd (by omega)
     . by_cases hc1:c.card=1
       . obtain ⟨u,hu⟩:=exists_mem_of_ne_zero a0;have j:=cons_erase hu
         have a5:(c.erase u).card=0:=by have:=congrArg Multiset.card j;simp at this;omega
         have ab:c={u}:=by rw [← j,card_eq_zero.mp a5];rfl
         have ae:u=d:=by have:=congrArg Multiset.sum ab;simp [e] at this;exact this.symm
         rw [ab,ae]
         exact _J (_a1 (h:=1) (by omega) (by omega) hf y g
           a hd (by omega))
       . have a1:2<= b.card:=by omega
         have a6:2<= c.card:=by omega
         by_cases ap:1 ∈ c
         . exact _c4 hk ap a1 a6 g i a e hd a9 ih
         . by_cases aq:1 ∈ b
           . exact _J (_c4 hk aq a6 a1 i g e a hd
               (by omega) ih)
           . have l:∀ v ∈ b,2<= v:=by intro v hv;have:=g v hv;have:v≠1:=fun h=>aq (h ▸ hv);omega
             have n:∀ v ∈ c,2<= v:=by intro v hv;have:=i v hv;have:v≠1:=fun h=>ap (h ▸ hv);omega
             by_cases b1:s=0
             . subst b1
               by_cases ar:k=2/\((b={5,2}/\c={4,3})\/(b={4,3}/\c={5,2}))
               . rcases ar with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
                 . have af:d=7:=by simp at a;omega
                   have ag:f=3:=by omega
                   subst af;subst ag;exact _aQ.1
                 . have af:d=7:=by simp at a;omega
                   have ag:f=3:=by omega
                   subst af;subst ag;exact _J _aQ.1
               . exact _Z (_cO a4 hf a1 a6 l n
                   a e (by omega) a9 o ar)
             . have ax:1<= s:=by omega
               by_cases t:∃ m,b=Multiset.replicate b.card m/\c=Multiset.replicate b.card m
               . rcases t with ⟨m,al,av⟩;let p:=b.card
                 have ah:d=m*p:=by have:=congrArg Multiset.sum al;simp [a,smul_eq_mul,Nat.mul_comm] at this;exact this
                 have ai:c.card=p:=by have:=congrArg Multiset.card av;simp at this;exact this
                 have hm2:2<= m:=by obtain ⟨u,hu⟩:=exists_mem_of_ne_zero y;have hu2:=l u hu;rw [al,mem_replicate] at hu;omega
                 have ay:(4<= m/\2<= p)\/(m=3/\3<= p):=by
                   have hne2:m≠2:=by intro hm;subst hm;omega
                   by_cases as:m=3
                   . right;refine ⟨as,?_⟩;subst as;omega
                   . left;exact ⟨by omega,a1⟩
                 have az:=_Z (_cs a4 ay)
                 have ac:=_P (d':=d) (f':=f) (k':=k) (s':=s)
                   ah.symm (by omega) rfl (by omega) az
                 rw [al,av];exact ac
               . by_cases x:(∀ v ∈ b,s+2<= v)/\(∀ v ∈ c,s+2<= v)
                 . exact _cG a4 ax hf a1 a6 x.1 x.2
                     a e hd a9 t
                 . obtain ⟨mb,hmb,hmb_min⟩:=_ar y;obtain ⟨mc,hmc,hmc_min⟩:=_ar a0;obtain ⟨Mb,hMb,hMb_max⟩:=_ad y;obtain ⟨Mc,hMc,hMc_max⟩:=_ad a0
                   have ad:mb<= s+1\/mc<= s+1:=by
                     by_contra hgt
                     apply x;constructor
                     . intro v hv;have:=hmb_min v hv;omega
                     . intro v hv;have:=hmc_min v hv;omega
                   by_cases au:mc<= mb
                   . have a7:mc<= s+1:=by omega
                     by_cases ak:mc< Mb
                     . exact _bw hk a1 a6 l n a e hd a9
                         ⟨mc,hmc,hmc_min,a7,Mb,hMb,ak⟩ ih
                     . have q:∀ v ∈ b,v=mc:=by intro v hv;have h1:=hmb_min v hv;have h2:=hMb_max v hv;omega
                       have aj:mb< Mc:=by
                         by_contra hge
                         have a8:∀ v ∈ c,v=mc:=by intro v hv;have h1:=hmc_min v hv;have h2:=hMc_max v hv;have h3:=q mb hmb;omega
                         have am:=_l q;have an:=_l a8
                         have z:0< mc:=by have:=n mc hmc;omega
                         have w:b.card=c.card:=by have h1:=congrArg Multiset.sum am;have h2:=congrArg Multiset.sum an;simp [a,e,smul_eq_mul] at h1 h2;exact Nat.eq_of_mul_eq_mul_right z (h1.symm.trans h2)
                         exact t ⟨mc,am,w ▸ an⟩
                       have r:mb<= s+1:=by have:=q mb hmb;omega
                       exact _J (_bw hk a6 a1 n l e a hd
                         (by omega) ⟨mb,hmb,hmb_min,r,Mc,hMc,aj⟩ ih)
                   . have r:mb<= s+1:=by omega
                     by_cases ak:mb< Mc
                     . exact _J (_bw hk a6 a1 n l e a hd
                         (by omega) ⟨mb,hmb,hmb_min,r,Mc,hMc,ak⟩ ih)
                     . have ao:=hMc_max mc hmc;omega
private def _be (d:ℕ):Prop :=
 ∀ (d' h' f' k' s':ℕ) (b' c':Multiset ℕ),
   d'< d->1<= h'-> k'<= h'->1<= f'-> b'≠0-> c'≠0 ->
   (∀ v ∈ b',1<= v)->(∀ v ∈ c',1<= v) ->
   b'.sum=d'-> c'.sum=d' ->
   d'=f'+2*k'+s'-> f'+k'=b'.card+c'.card+2*h' - 1 ->
   ¬ (h'=1/\k'=1/\b'={3,3}/\c'={3,3}) ->
   _b d' f' k' s' b' c'
private lemma _aM {M:Multiset ℕ} {a b:ℕ} (d:a≠ b) (hM:∀ x ∈ M,x=a\/x=b):M=Multiset.replicate (M.count a) a+Multiset.replicate (M.count b) b/\M.card=M.count a+M.count b/\M.sum=a*M.count a+b*M.count b:=by
 have c:M=Multiset.replicate (M.count a) a+Multiset.replicate (M.count b) b:=by
   ext z
   rw [count_add,count_replicate,count_replicate]
   by_cases e:z=a
   . subst e;simp [d.symm]
   . by_cases f:z=b
     . subst f;simp [d]
     . simp only [Ne.symm e,Ne.symm f,↓reduceIte,add_zero]
       exact count_eq_zero.mpr (fun hz=>by rcases hM z hz with rfl|rfl <;> contradiction)
 refine ⟨c,?_,?_⟩
 . conv_lhs=>rw [c]
   simp only [card_add,card_replicate]
 . conv_lhs=>rw [c]
   simp only [sum_add,sum_replicate,smul_eq_mul];ring
private lemma _K {d h f k s d₂ h₂ f₂ k₂ s₂ w₁ w₂:ℕ} {X Y X₁r X₂r Y₁ Y₂:Multiset ℕ} (t:X=(w₁ + w₂)::ₘ(X₁r+X₂r)) (u:Y=Y₁ + Y₂) (z:X.sum=d) (a0:Y.sum=d) (hd:d=f+2*k+s) (a4:f+k=X.card+Y.card+2*h - 1) (m:w₂ + X₂r.sum=d₂) (v:Y₂.sum=d₂) (a1:d₂=f₂ + 2*k₂ + s₂) (g:f₂ + k₂=X₂r.card+1+Y₂.card+2*h₂ - 1) (o:0< d₂) (a:h₂< h) (b:k₂<= k) (c:k - k₂<= h - h₂) (j:s₂<= s) (r:1<= w₁) (l:Y₁≠0) (n:∀ x ∈ X₁r,1<= x) (p:∀ y ∈ Y₁,1<= y) (q:¬ (h - h₂=1/\k - k₂=1/\w₁::ₘX₁r={3,3}/\Y₁={3,3})) (ih:_be d) (a2:_b d₂ f₂ k₂ s₂ (w₂::ₘX₂r) Y₂):_b d f k s X Y:=by
 have a5:X.card=X₁r.card+X₂r.card+1:=by have:=congrArg Multiset.card t;simp only [card_cons,card_add] at this;clear * - this;omega
 have a6:Y.card=Y₁.card+Y₂.card:=by have:=congrArg Multiset.card u;simp only [card_add] at this;exact this
 have a7:w₁ + w₂ + X₁r.sum+X₂r.sum=d:=by have:=congrArg Multiset.sum t;simp only [sum_cons,sum_add] at this;clear * - this z;omega
 have ab:Y₁.sum+Y₂.sum=d:=by have:=congrArg Multiset.sum u;simp only [sum_add] at this;clear * - this a0;omega
 have i:1<= Y₁.card:=card_pos.mpr l
 have w:d - d₂< d:=by clear * - o r a7 m;omega
 have ac:1<= h - h₂:=by clear * - a;omega
 have ad:1<= f - f₂:=by clear * - a4 g a5 a6 i a b c;omega
 have a8:(w₁::ₘX₁r).sum=d - d₂:=by simp only [sum_cons];clear * - a7 m;omega
 have a9:Y₁.sum=d - d₂:=by clear * - ab v;omega
 have ae:d - d₂=(f - f₂)+2*(k - k₂)+(s - s₂):=by clear * - hd a1 a4 g a5 a6 i a b c j;omega
 have aa:(f - f₂)+(k - k₂)=(w₁::ₘX₁r).card+Y₁.card+2*(h - h₂) - 1:=by simp only [card_cons];clear * - a4 g a5 a6 i a b c;omega
 have a3:_b (d - d₂) (f - f₂) (k - k₂) (s - s₂) (w₁::ₘX₁r) Y₁ :=
   ih (d - d₂) (h - h₂) (f - f₂) (k - k₂) (s - s₂) (w₁::ₘX₁r) Y₁
     w ac c ad cons_ne_zero l
     (fun x hx=>(mem_cons.mp hx).elim (fun e=>e ▸ r) (n x))
     p a8 a9 ae aa q
 have hg:=_aq a3 a2;rw [← t,← u] at hg
 exact _P
   (by clear * - a7 m;omega)
   (by clear * - a4 g a5 a6 i a b c;omega)
   (by clear * - b;omega)
   (by clear * - j;omega) hg
private def _T (L:List ℕ) (t:ℕ):ℕ :=
 match L with
 | []=>0
 | x :: xs=>if x<= t then 1+_T xs (t - x) else 0
private lemma _b8 (L:List ℕ) (t:ℕ):_T L t<= L.length/\(L.take (_T L t)).sum<= t/\∀ hlt:_T L t< L.length, t< (L.take (_T L t)).sum+L[_T L t]:=by
 induction L generalizing t with
 | nil=>simp [_T]
 | cons x xs ih =>
   simp only [_T]
   split_ifs with hx
   . obtain ⟨h1,h2,h3⟩:=ih (t - x)
     refine ⟨by simp;omega,?_,?_⟩
     . simp only [Nat.add_comm 1,List.take_succ_cons,List.sum_cons];have:=h2;rw [Nat.add_comm] at *;omega
     . intro hlt
       have hlt':_T xs (t - x)< xs.length:=by simp at hlt;omega
       have h3':=h3 hlt'
       have a:((x :: xs).take (1+_T xs (t - x))).sum =
           x+(xs.take (_T xs (t - x))).sum:=by
         rw [Nat.add_comm 1,List.take_succ_cons,List.sum_cons]
       have b:(x :: xs)[1+_T xs (t - x)]'hlt=xs[_T xs (t - x)]'hlt':=by have:1+_T xs (t - x)=_T xs (t - x)+1:=Nat.add_comm _ _;simp only [this,List.getElem_cons_succ]
       rw [a,b];omega
   . refine ⟨by simp,by simp,fun _=>by simp;omega⟩
private lemma _cJ (L:List ℕ) {t₁ t₂:ℕ} (h:t₁<= t₂):_T L t₁<= _T L t₂:=by
 induction L generalizing t₁ t₂ with
 | nil=>simp [_T]
 | cons x xs ih =>
   simp only [_T]
   split_ifs with h1 h2
   . exact Nat.add_le_add_left (ih (by omega)) 1
   . omega
   . exact Nat.zero_le _
   . exact le_rfl
private lemma _cr {L:List ℕ} {q_hi:ℕ} (a:∀ x ∈ L,2<= x) (hq:2*q_hi< L.sum) (hgap:3+L.length<= q_hi+1):∃ (j idx W:ℕ) (X2r X1r:Multiset ℕ), 3<= j/\j<= q_hi/\j=idx+3/\(L:Multiset ℕ)=W::ₘ(X2r+X1r)/\X2r.card=idx/\X2r.sum+2<=2*j/\2*j< X2r.sum+W/\(∀ x ∈ X2r,2<= x)/\(∀ x ∈ X1r,2<= x)/\2<= W:=by
 have m:_T L (2*q_hi)< L.length:=by
   have ⟨hle,hsum,_⟩:=_b8 L (2*q_hi)
   by_contra hge
   have n:_T L (2*q_hi)=L.length:=by omega
   rw [n,List.take_length] at hsum;omega
 have g:3<= q_hi - _T L (2*q_hi):=by omega
 obtain ⟨j,_,hj_hi,hj_ge3,hj_first⟩ :=
   _c7 (fun j=>3<= j - _T L (2*j)) (Nat.zero_le q_hi) g
 have p:3<= j:=by omega
 have l:¬ (3<=(j - 1) - _T L (2*(j - 1))):=hj_first (by omega)
 have o:_T L (2*(j - 1))<= _T L (2*j) :=
   _cJ L (by omega)
 set idx:=_T L (2*j)
 have d:_T L (2*(j - 1))=idx:=by omega
 have h:j=idx+3:=by omega
 have f:(L.take idx).sum<=2*(j - 1):=by rw [← d];exact (_b8 L (2*(j - 1))).2.1
 have hidx_lt:idx< L.length:=by
   have ⟨hle,hsum,_⟩:=_b8 L (2*j)
   by_contra hge
   have n:idx=L.length:=by omega
   change (L.take idx).sum<=2*j at hsum;rw [n,List.take_length] at hsum;omega
 have e:2*j< (L.take idx).sum+L[idx]'hidx_lt :=
   (_b8 L (2*j)).2.2 hidx_lt
 set W:=L[idx]'hidx_lt;set X2r:Multiset ℕ := ↑(L.take idx);set X1r:Multiset ℕ := ↑(L.drop (idx+1))
 have b:L=L.take idx ++ W :: L.drop (idx+1):=by have h1:=List.take_append_drop idx L;have h2:L.drop idx=W :: L.drop (idx+1):=List.drop_eq_getElem_cons hidx_lt;rw [h2] at h1;exact h1.symm
 have c:(L:Multiset ℕ)=W::ₘ(X2r+X1r):=by
   have i:L.Perm (W :: (L.take idx ++ L.drop (idx+1))):=by
     conv_lhs=>rw [b]
     exact List.perm_middle
   have k:(L:Multiset ℕ)=((W :: (L.take idx ++ L.drop (idx+1)):List ℕ):Multiset ℕ) :=
     Multiset.coe_eq_coe.mpr i
   rw [_ci,← Multiset.coe_add] at k;exact k
 refine ⟨j,idx,W,X2r,X1r,p,hj_hi,h,c,?_,?_,?_,?_,?_,?_⟩
 . simp [X2r,Nat.min_eq_left (Nat.le_of_lt hidx_lt)]
 . change (L.take idx).sum+2<=2*j;omega
 . change 2*j< (L.take idx).sum+W;exact e
 . intro x hx;exact a x (List.mem_of_mem_take (Multiset.mem_coe.mp hx))
 . intro x hx;exact a x (List.mem_of_mem_drop (Multiset.mem_coe.mp hx))
 . exact a W (List.getElem_mem hidx_lt)
private lemma _bg {d h f k s q q_hi:ℕ} {X Y Y_tail:Multiset ℕ} (hh:2<= h) (ab:1<= k) (ac:k<= h) (a1:∀ x ∈ X,2<= x) (a:∀ y ∈ Y_tail,2<= y) (a6:Y=Y_tail+Multiset.replicate q 2) (r:X.sum=d) (a2:Y.sum=d) (hd:d=f+2*k+s) (ad:f+k=X.card+Y.card+2*h - 1) (a3:q_hi<= q) (a4:2*q_hi< d) (a7:3+X.card<= q_hi+1) (z:Y_tail≠0\/q_hi< q) (g:h=2->2 ∈ Y_tail\/q_hi< q) (ih:_be d):_b d f k s X Y:=by
 obtain ⟨L,hL⟩:=Quotient.exists_rep X;change (L:Multiset ℕ)=X at hL;have t:∀ x ∈ L,2<= x:=fun x hx=>a1 x (hL ▸ Multiset.mem_coe.mpr hx)
 have u:L.sum=d:=by rw [← Multiset.sum_coe,hL,r]
 have w:L.length=X.card:=by rw [← hL,Multiset.coe_card]
 obtain ⟨j,idx,W,X2r,X1r,hj3,hj_hi,hj_eq,hM_split,hX2c,hX2s_le,hX2s_gt, hX2ge2,hX1ge2,_⟩ :=
   _cr t (u.symm ▸ a4) (w.symm ▸ a7)
 rw [hL] at hM_split;clear L hL t u w;set m:=2*j - X2r.sum;set a0:=W - m
 have a8:a0 + m=W:=by clear * - hX2s_le hX2s_gt;omega
 have a9:X=(a0 + m)::ₘ(X1r+X2r):=by rw [a8,add_comm X1r X2r,← hM_split]
 have n:Y=(Y_tail+Multiset.replicate (q - j) 2)+Multiset.replicate j 2:=by
   rw [a6,add_assoc,add_comm (Multiset.replicate (q - j) 2),
     ← _cl q j 2 (by clear * - hj_hi a3;omega)]
 have o:Y_tail+Multiset.replicate (q - j) 2≠0:=by
   rcases z with af|aa
   . intro h0;exact af (add_eq_zero.mp h0).1
   . intro h0
     have h2:2 ∈ Y_tail+Multiset.replicate (q - j) 2 :=
       mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hj_hi aa;omega,rfl⟩))
     rw [h0] at h2;exact notMem_zero 2 h2
 have i:∀ v ∈ Y_tail+Multiset.replicate (q - j) 2,1<= v:=by
   intro v hv;rcases mem_add.mp hv with h1|h2
   . have:=a v h1;omega
   . rw [(mem_replicate.mp h2).2];omega
 have l:¬ (h - 1=1/\k - 1=1/\a0::ₘX1r={3,3} /\
     Y_tail+Multiset.replicate (q - j) 2={3,3}):=by
   rintro ⟨hh1,_,_,hY33⟩
   have ae:h=2:=by clear * - hh hh1;omega
   have p:2 ∈ Y_tail+Multiset.replicate (q - j) 2:=by
     rcases g ae with h1|aa
     . exact mem_add.mpr (Or.inl h1)
     . exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hj_hi aa;omega,rfl⟩))
   rw [hY33] at p;simp at p
 have a5:_b (2*j) (2*j - 2) 1 0 (m::ₘX2r) (Multiset.replicate j 2) :=
   _a6 (d:=2*j) (f:=2*j - 2) (k:=1) (s:=0)
     (b:=m::ₘX2r) (c:=Multiset.replicate j 2)
     (by decide) (by clear * - hj3;omega) cons_ne_zero
     (fun h0=>by
       have h2:2 ∈ Multiset.replicate j 2:=mem_replicate.mpr ⟨by clear * - hj3;omega,rfl⟩
       rw [h0] at h2;exact notMem_zero 2 h2)
     (fun v hv=>(mem_cons.mp hv).elim
       (fun e=>by clear * - e hX2s_le;omega)
       (fun hv'=>by have:=hX2ge2 v hv';omega))
     (fun v hv=>by rw [(mem_replicate.mp hv).2];omega)
     (by simp only [sum_cons];clear * - hX2s_le;omega)
     (by simp only [sum_replicate,smul_eq_mul];omega)
     (by clear * - hj3;omega)
     (by simp only [card_cons,card_replicate];clear * - hj3 hj_eq hX2c;omega)
     (by
       rintro ⟨_,_,hY33⟩
       have h2:2 ∈ Multiset.replicate j 2:=mem_replicate.mpr ⟨by clear * - hj3;omega,rfl⟩
       rw [hY33] at h2;simp at h2)
 exact _K (d₂:=2*j) (h₂:=1) (f₂:=2*j - 2) (k₂:=1) (s₂:=0)
   a9 n r a2 hd ad
   (by clear * - hX2s_le;omega)
   (by simp only [sum_replicate,smul_eq_mul];omega)
   (by clear * - hj3;omega)
   (by simp only [card_replicate];clear * - hj3 hj_eq hX2c;omega)
   (by clear * - hj3;omega) (by clear * - hh;omega) ab (by clear * - hh ab ac;omega)
   (Nat.zero_le s) (by clear * - hX2s_le hX2s_gt;omega) o
   (fun x hx=>by have:=hX1ge2 x hx;omega) i l ih a5
private lemma _aD {d h f k s:ℕ} {b c:Multiset ℕ} (hh:2<= h) (a1:k<= h) (l:k< h\/h=2) (a8:b≠0) (a9:c≠0) (p:∀ v ∈ b,1<= v) (q:∀ v ∈ c,1<= v) (j:b.sum=d) (r:c.sum=d) (hd:d=f+2*k+s) (u:f+k=b.card+c.card+2*h - 1) (aa:∃ w ∈ b,3<= w) (ab:∃ v ∈ c,3<= v) (ih:_be d):_a d f k s b c:=by
 have m:1<= b.card:=card_pos.mpr a8;have n:1<= c.card:=card_pos.mpr a9
 have o:3<= f:=by clear * - hh a1 m n u;omega
 by_cases a7:h=2/\k=1/\b={5,3}/\c={5,3}
 . obtain ⟨rfl,rfl,rfl,rfl⟩:=a7
   have hd8:d=8:=by simp at j;omega
   have hf6:f=6:=by simp at u;omega
   have hs0:s=0:=by omega
   have a:_b 6 4 1 0 (1::ₘ{5}) (1::ₘ{5}) :=
     _a6 (d:=6) (f:=4) (k:=1) (s:=0) (b:=1::ₘ{5}) (c:=1::ₘ{5})
       (by decide) (by decide) (by simp) (by simp)
       (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega)
       (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega)
       (by simp) (by simp) (by decide) (by simp)
       (by rintro ⟨_,h1,_⟩;have:(1:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
   have hl:=_aE a
   have ac:((1+2:ℕ)::ₘ({5}:Multiset ℕ))={5,3}:=by change 3::ₘ5::ₘ0=5::ₘ3::ₘ0;exact cons_swap 3 5 0
   rw [ac] at hl;exact _L (by omega) (by omega) rfl (by omega) hl
 . obtain ⟨w,hwb,hw3⟩:=aa;obtain ⟨v,hvc,hv3⟩:=ab;obtain ⟨br,hbr⟩:=exists_cons_of_mem hwb;obtain ⟨cr,hcr⟩:=exists_cons_of_mem hvc
   have a2:b.card=br.card+1:=by have:=congrArg Multiset.card hbr;simp only [card_cons] at this;exact this
   have a3:c.card=cr.card+1:=by have:=congrArg Multiset.card hcr;simp only [card_cons] at this;exact this
   have y:w+br.sum=d:=by have:=congrArg Multiset.sum hbr;simp only [sum_cons] at this;clear * - this j;omega
   have a4:v+cr.sum=d:=by have:=congrArg Multiset.sum hcr;simp only [sum_cons] at this;clear * - this r;omega
   have g:∀ x ∈ br,1<= x:=fun x hx=>p x (by rw [hbr];exact mem_cons_of_mem hx)
   have i:∀ x ∈ cr,1<= x:=fun x hx=>q x (by rw [hcr];exact mem_cons_of_mem hx)
   have a:_b (d - 2) (f - 2) k s ((w - 2)::ₘbr) ((v - 2)::ₘcr):=by
     by_cases t:h=2
     . exact _a6 (d:=d - 2) (f:=f - 2) (k:=k) (s:=s)
         (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
         (by clear * - a1 t;omega) (by clear * - o;omega)
         cons_ne_zero cons_ne_zero
         (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hw3;omega) (g x))
         (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hv3;omega) (i x))
         (by simp only [sum_cons];clear * - hw3 y;omega)
         (by simp only [sum_cons];clear * - hv3 a4;omega)
         (by clear * - hd o;omega)
         (by simp only [card_cons];clear * - u a2 a3 t o;omega)
         (by
           rintro ⟨hk1,hb33,hc33⟩
           have a5:(w - 2) ∈ ({3,3}:Multiset ℕ):=hb33 ▸ mem_cons_self _ _;have a6:(v - 2) ∈ ({3,3}:Multiset ℕ):=hc33 ▸ mem_cons_self _ _;simp at a5 a6
           have ad:w=5:=by clear * - hw3 a5;omega
           have ae:v=5:=by clear * - hv3 a6;omega
           have z:br={3}:=_br (by rw [show w - 2=3 by omega] at hb33;exact hb33);have a0:cr={3}:=_br (by rw [show v - 2=3 by omega] at hc33;exact hc33)
           exact a7 ⟨t,hk1,by rw [hbr,ad,z];rfl,by rw [hcr,ae,a0];rfl⟩)
     . exact ih (d - 2) (h - 1) (f - 2) k s ((w - 2)::ₘbr) ((v - 2)::ₘcr)
         (by clear * - hw3 y;omega) (by clear * - hh;omega)
         (by clear * - l t;omega) (by clear * - o;omega)
         cons_ne_zero cons_ne_zero
         (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hw3;omega) (g x))
         (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hv3;omega) (i x))
         (by simp only [sum_cons];clear * - hw3 y;omega)
         (by simp only [sum_cons];clear * - hv3 a4;omega)
         (by clear * - hd o;omega)
         (by simp only [card_cons];clear * - u a2 a3 hh o;omega)
         (by clear * - hh t;omega)
   have hl:=_aE a;rw [show w - 2+2=w by omega,show v - 2+2=v by omega,← hbr,← hcr] at hl;exact _L (by clear * - hw3 y;omega) (by clear * - o;omega) rfl rfl hl
private lemma _cP (t r:ℕ):_a (5*(2+t+r)) (2*r+5+3*t) (2+t) (3*r+1) (Multiset.replicate (2+t+r) 5) (Multiset.replicate (2+t+r) 5):=by
 induction t with
 | zero =>
   have h1:_b (5*r+8) (2*r+3) 2 (3*r+1)
       (3::ₘMultiset.replicate (1+r) 5) (3::ₘMultiset.replicate (1+r) 5) :=
     _a6 (d:=5*r+8) (f:=2*r+3) (k:=2) (s:=3*r+1)
       (b:=3::ₘMultiset.replicate (1+r) 5) (c:=3::ₘMultiset.replicate (1+r) 5)
       (by decide) (by omega) cons_ne_zero cons_ne_zero
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (by simp [sum_replicate];omega)
       (by simp [sum_replicate];omega)
       (by omega) (by simp [card_replicate];omega) (by omega)
   have hl:=_aE h1
   have a:(3+2:ℕ)::ₘMultiset.replicate (1+r) 5=Multiset.replicate (2+0+r) 5:=by
     rw [show (3+2:ℕ)=5 by rfl,show 2+0+r=(1+r)+1 by omega,
       replicate_succ]
   rw [a] at hl;exact _L (by omega) (by omega) rfl rfl hl
 | succ t ih =>
   have g:=_cK ih
   have a:Multiset.replicate (2+t+r) 5+{5}=Multiset.replicate (2+(t+1)+r) 5:=by
     rw [_j,show 2+(t+1)+r=(2+t+r)+1 by omega,
       replicate_succ]
   rw [a] at g;exact _L (by omega) (by omega) (by omega) (by omega) g
private lemma _cH (t s:ℕ):_a (3*(5+3*t+s)) (11+2*s+7*t) (2+t) s (Multiset.replicate (5+3*t+s) 3) (Multiset.replicate (5+3*t+s) 3):=by
 induction t with
 | zero =>
   have h1:_b (13+3*s) (9+2*s) 2 s
       (1::ₘMultiset.replicate (4+s) 3) (1::ₘMultiset.replicate (4+s) 3) :=
     _a6 (d:=13+3*s) (f:=9+2*s) (k:=2) (s:=s)
       (b:=1::ₘMultiset.replicate (4+s) 3) (c:=1::ₘMultiset.replicate (4+s) 3)
       (by decide) (by omega) cons_ne_zero cons_ne_zero
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (by simp [sum_replicate];omega)
       (by simp [sum_replicate];omega)
       (by omega) (by simp [card_replicate];omega) (by omega)
   have hl:=_aE h1
   have a:(1+2:ℕ)::ₘMultiset.replicate (4+s) 3=Multiset.replicate (5+3*0+s) 3:=by
     rw [show (1+2:ℕ)=3 by rfl,show 5+3*0+s=(4+s)+1 by omega,
       replicate_succ]
   rw [a] at hl;exact _L (by omega) (by omega) rfl rfl hl
 | succ t ih =>
   have h:=_cv ih
   have a:Multiset.replicate (5+3*t+s) 3+{3,3,3} =
       Multiset.replicate (5+3*(t+1)+s) 3:=by
     have g:({3,3,3}:Multiset ℕ)=Multiset.replicate 3 3:=rfl;rw [g,← replicate_add];congr 1;omega
   rw [a] at h;exact _L (by omega) (by omega) (by omega) (by omega) h
private lemma _d4 (t r:ℕ):_a (6*(2+t+r)) (7+3*r+4*t) (2+t) (3*r+1) (Multiset.replicate (2+t+r) 6) (Multiset.replicate (2*(2+t+r)) 3):=by
 induction t with
 | zero =>
   have h1:_b (10+6*r) (5+3*r) 2 (3*r+1)
       (4::ₘMultiset.replicate (1+r) 6) (1::ₘMultiset.replicate (3+2*r) 3) :=
     _a6 (d:=10+6*r) (f:=5+3*r) (k:=2) (s:=3*r+1)
       (b:=4::ₘMultiset.replicate (1+r) 6) (c:=1::ₘMultiset.replicate (3+2*r) 3)
       (by decide) (by omega) cons_ne_zero cons_ne_zero
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (fun v hv=>(mem_cons.mp hv).elim (fun e=>by omega)
         (fun hv'=>by rw [(mem_replicate.mp hv').2];omega))
       (by simp [sum_replicate];omega)
       (by simp [sum_replicate];omega)
       (by omega) (by simp [card_replicate];omega) (by omega)
   have hl:=_aE h1
   have a:(4+2:ℕ)::ₘMultiset.replicate (1+r) 6=Multiset.replicate (2+0+r) 6:=by
     rw [show (4+2:ℕ)=6 by rfl,show 2+0+r=(1+r)+1 by omega,
       replicate_succ]
   have g:(1+2:ℕ)::ₘMultiset.replicate (3+2*r) 3 =
       Multiset.replicate (2*(2+0+r)) 3:=by
     rw [show (1+2:ℕ)=3 by rfl,show 2*(2+0+r)=(3+2*r)+1 by omega,
       replicate_succ]
   rw [a,g] at hl;exact _L (by omega) (by omega) rfl rfl hl
 | succ t ih =>
   have h:=_cu ih
   have a:Multiset.replicate (2+t+r) 6+{6}=Multiset.replicate (2+(t+1)+r) 6:=by
     rw [_j,show 2+(t+1)+r=(2+t+r)+1 by omega,
       replicate_succ]
   have g:Multiset.replicate (2*(2+t+r)) 3+{3,3} =
       Multiset.replicate (2*(2+(t+1)+r)) 3:=by
     have i:({3,3}:Multiset ℕ)=Multiset.replicate 2 3:=rfl;rw [i,← replicate_add];congr 1;omega
   rw [a,g] at h;exact _L (by omega) (by omega) (by omega) (by omega) h
private lemma _d5 {d h f s m:ℕ} {b c:Multiset ℕ} (e:3<= h) (hm3:3<= m) (hm6:m<=6) (a8:2<= b.card) (q:∀ x ∈ b,x=m) (r:∀ y ∈ c,y=m) (t:b.sum=d) (u:c.sum=d) (hd:d=f+2*h+s) (a9:f+h=b.card+c.card+2*h - 1) (ih:_be d):_b d f h s b c:=by
 set p:=b.card;have z:b=Multiset.replicate p m:=_l q;have i:c=Multiset.replicate c.card m:=_l r
 have a4:d=p*m:=by have:=congrArg Multiset.sum z;simp only [sum_replicate,smul_eq_mul] at this;clear * - this t;omega
 have aa:d=c.card*m:=by have:=congrArg Multiset.sum i;simp only [sum_replicate,smul_eq_mul] at this;clear * - this u;omega
 have a6:c.card=p:=Nat.eq_of_mul_eq_mul_right (by omega:0< m) (aa.symm.trans a4);have a7:c=Multiset.replicate p m:=a6 ▸ i;rw [z,a7]
 have g:p*m+1=2*p+3*h+s:=by clear * - hd a9 a4 a6 a8 e;omega
 have j:f=2*p+h - 1:=by clear * - a9 a6 a8 e;omega
 interval_cases m
 . have hp:p=5+3*(h - 2)+s:=by clear * - g e;omega
   exact _Z (by
     rw [hp]
     exact _L (by clear * - a4 hp e;omega) (by clear * - j hp e;omega)
       (by clear * - e;omega) rfl (_cH (h - 2) s))
 . have hp4:4<= p:=by clear * - g e;omega
   have a:_a (d - 8) (f - 4) (h - 2) s
       (Multiset.replicate (p - 2) 4) (Multiset.replicate (p - 2) 4):=by
     have a0:Multiset.replicate (p - 2) 4≠0:=by
       intro h0;have h4:4 ∈ Multiset.replicate (p - 2) 4:=mem_replicate.mpr ⟨by omega,rfl⟩;rw [h0] at h4;exact notMem_zero 4 h4
     have l:∃ w ∈ Multiset.replicate (p - 2) 4,3<= w :=
       ⟨4,mem_replicate.mpr ⟨by omega,rfl⟩,by omega⟩
     exact _aD (d:=d - 8) (h:=h - 1) (f:=f - 4) (k:=h - 2) (s:=s)
       (b:=Multiset.replicate (p - 2) 4) (c:=Multiset.replicate (p - 2) 4)
       (by omega) (by omega) (Or.inl (by omega)) a0 a0
       (fun v hv=>by rw [(mem_replicate.mp hv).2];omega)
       (fun v hv=>by rw [(mem_replicate.mp hv).2];omega)
       (by simp [sum_replicate];omega)
       (by simp [sum_replicate];omega)
       (by omega) (by simp [card_replicate];omega)
       l l (fun d' h' f' k' s' b' c' hd'=>ih d' h' f' k' s' b' c' (by omega))
   have a1:=_bW a
   have o:Multiset.replicate (p - 2) 4+{4,4}=Multiset.replicate p 4:=by have ab:({4,4}:Multiset ℕ)=Multiset.replicate 2 4:=rfl;rw [ab,← replicate_add];congr 1;omega
   rw [o] at a1;exact _Z (_L (by omega) (by omega) (by omega) (by omega) a1)
 . have a5:h<= p:=by clear * - g e;omega
   have a2:s=3*(p - h)+1:=by clear * - g e a5;omega
   have a3:p=2+(h - 2)+(p - h):=by clear * - e a5;omega
   exact _Z (by
     rw [a3]
     exact _L (by clear * - a4 e a5;omega) (by clear * - j e a5;omega)
       (by clear * - e;omega) (by clear * - a2;omega)
       (_cP (h - 2) (p - h)))
 . have a:_a (d - 6) (f - 2) (h - 2) s
       (Multiset.replicate (p - 1) 6) (Multiset.replicate (p - 1) 6):=by
     have a0:Multiset.replicate (p - 1) 6≠0:=by
       intro h0;have h6:6 ∈ Multiset.replicate (p - 1) 6:=mem_replicate.mpr ⟨by omega,rfl⟩;rw [h0] at h6;exact notMem_zero 6 h6
     have n:∃ w ∈ Multiset.replicate (p - 1) 6,3<= w :=
       ⟨6,mem_replicate.mpr ⟨by omega,rfl⟩,by omega⟩
     exact _aD (d:=d - 6) (h:=h - 1) (f:=f - 2) (k:=h - 2) (s:=s)
       (b:=Multiset.replicate (p - 1) 6) (c:=Multiset.replicate (p - 1) 6)
       (by omega) (by omega) (Or.inl (by omega)) a0 a0
       (fun v hv=>by rw [(mem_replicate.mp hv).2];omega)
       (fun v hv=>by rw [(mem_replicate.mp hv).2];omega)
       (by simp [sum_replicate];omega)
       (by simp [sum_replicate];omega)
       (by omega) (by simp [card_replicate];omega)
       n n (fun d' h' f' k' s' b' c' hd'=>ih d' h' f' k' s' b' c' (by omega))
   have a1:=_bX a
   have o:Multiset.replicate (p - 1) 6+{6}=Multiset.replicate p 6:=by
     rw [_j]
     conv_rhs=>rw [show p=(p - 1)+1 by omega,replicate_succ]
   rw [o] at a1;exact _Z (_L (by omega) (by omega) (by omega) (by omega) a1)
private lemma _ct {d h f mx:ℕ} {X Y Xr Yr:Multiset ℕ} (ao:3<= h) (bg:2<= X.card) (_hY2:2<= Y.card) (u:∀ x ∈ X,7<= x) (ap:∀ y ∈ Y,2<= y) (a3:∀ y ∈ Y,y=2\/y=3\/y=6) (i:X.sum=d) (e:Y.sum=d) (hd:d=f+2*h+0) (z:f+h=X.card+Y.card+2*h - 1) (a4:∀ x ∈ X,x<= mx) (hmx7:7<= mx) (a5:X=mx::ₘXr) (a6:Y=6::ₘYr) (a7:Y.count 3<=1) (ih:_be d):_b d f h 0 X Y:=by
 have p:7*X.card<= d:=by have:=_k u;clear * - this i;omega
 have aq:14<= d:=by clear * - p bg;omega
 have hXrc:X.card=Xr.card+1:=by have:=congrArg Multiset.card a5;simp only [card_cons] at this;exact this
 have j:∀ x ∈ Xr,1<= x:=fun x hx=>by
   have:=u x (by rw [a5];exact mem_cons_of_mem hx);omega
 have g:∀ y ∈ Y,1<= y:=fun y hy=>by have:=ap y hy;omega
 by_cases ah:3<= Y.count 2
 . obtain ⟨Ya,hYa⟩:=exists_cons_of_mem (count_pos.mp (by omega:0< Y.count 2))
   have bi:2 ∈ Ya:=by
     have hc:=congrArg (Multiset.count 2) hYa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc ah;omega)
   obtain ⟨Yb,hYb⟩:=exists_cons_of_mem bi
   have bj:2 ∈ Yb:=by
     have hc:=congrArg (Multiset.count 2) (hYa.trans (congrArg (2 ::ₘ ·) hYb));simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc ah;omega)
   obtain ⟨Yc,hYc⟩:=exists_cons_of_mem bj
   have w:Y=Yc+{2,2,2}:=by rw [hYa,hYb,hYc,show ({2,2,2}:Multiset ℕ)=2::ₘ2::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
   have b1:Yc≠0:=by intro h0;rw [h0,zero_add] at w;have:=congrArg Multiset.sum w;simp at this;omega
   exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=mx - 6) (w₂:=6)
     (by rw [show mx - 6+6=mx by omega,add_zero];exact a5) w
     i e hd z (by simp) (by simp) (by decide) (by simp)
     (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) b1 j
     (fun y hy=>g y (by rw [w];exact mem_add.mpr (Or.inl hy)))
     (by clear * - ao;omega) ih
     (_a1 (d:=6) (f:=4) (k:=1) (s:=0) (c:={2,2,2}) (h:=1)
       (by decide) (by decide) (by decide) (by simp)
       (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp))
 . by_cases an:3 ∈ Y/\2 ∈ Y
   . obtain ⟨Ya,hYa⟩:=exists_cons_of_mem an.1
     have b2:2 ∈ Ya:=(mem_cons.mp (hYa ▸ an.2)).resolve_left (by decide);obtain ⟨Yb,hYb⟩:=exists_cons_of_mem b2
     have w:Y=Yb+{3,2}:=by rw [hYa,hYb,show ({3,2}:Multiset ℕ)=3::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
     have b3:Yb≠0:=by intro h0;rw [h0,zero_add] at w;have:=congrArg Multiset.sum w;simp at this;omega
     exact _K (d₂:=5) (h₂:=1) (f₂:=3) (k₂:=1) (s₂:=0) (w₁:=mx - 5) (w₂:=5)
       (by rw [show mx - 5+5=mx by omega,add_zero];exact a5) w
       i e hd z (by simp) (by simp) (by decide) (by simp)
       (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) b3 j
       (fun y hy=>g y (by rw [w];exact mem_add.mpr (Or.inl hy)))
       (by clear * - ao;omega) ih
       (_a1 (d:=5) (f:=3) (k:=1) (s:=0) (c:={3,2}) (h:=1)
         (by decide) (by decide) (by decide) (by simp)
         (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp) (by decide) (by simp))
   . by_cases b0:2 ∈ Y
     . have aj:3 ∉ Y:=fun h3=>an ⟨h3,b0⟩
       have b4:2 ∈ Yr:=(mem_cons.mp (a6 ▸ b0)).resolve_left (by decide);obtain ⟨Y62,hY62⟩:=exists_cons_of_mem b4
       have n:Y=Y62+{6,2}:=by rw [a6,hY62,show ({6,2}:Multiset ℕ)=6::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
       have ae:Y62≠0:=by intro h0;rw [h0,zero_add] at n;have:=congrArg Multiset.sum n;simp at this;omega
       have a8:3 ∉ Y62:=fun h3=>aj (by rw [n];exact mem_add.mpr (Or.inl h3))
       by_cases hmx9:9<= mx
       . exact _K (d₂:=8) (h₂:=2) (f₂:=4) (k₂:=2) (s₂:=0) (w₁:=mx - 8) (w₂:=8)
           (by rw [show mx - 8+8=mx by omega,add_zero];exact a5) n
           i e hd z (by simp) (by simp) (by decide) (by simp)
           (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) ae j
           (fun y hy=>g y (by rw [n];exact mem_add.mpr (Or.inl hy)))
           (by rintro ⟨_,_,_,h33⟩;exact a8 (h33 ▸ (by simp))) ih
           (_a1 (d:=8) (f:=4) (k:=2) (s:=0) (c:={6,2}) (h:=2)
             (by decide) (by decide) (by decide) (by simp)
             (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp) (by decide) (by simp))
       . obtain ⟨x₂,hx₂⟩:=exists_mem_of_ne_zero (card_pos.mp (by omega:0< Xr.card))
         obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem hx₂;have a9:7<= x₂:=u x₂ (by rw [a5];exact mem_cons_of_mem hx₂)
         have r:X=x₂::ₘ(Xr2+{mx}):=by rw [a5,hXr2,_j,cons_swap]
         have l:∀ x ∈ Xr2,1<= x:=fun x hx =>
           j x (by rw [hXr2];exact mem_cons_of_mem hx)
         by_cases ai:2 ∈ Y62
         . obtain ⟨Y622,hY622⟩:=exists_cons_of_mem ai
           have t:Y=Y622+{6,2,2}:=by
             rw [n,hY622,show ({6,2}:Multiset ℕ)=6::ₘ2::ₘ0 from rfl, show ({6,2,2}:Multiset ℕ)=6::ₘ2::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
           have aa:Y622≠0:=by intro h0;rw [h0,zero_add] at t;have:=congrArg Multiset.sum t;simp at this;omega
           have q:_b 10 6 2 0 ((10 - mx)::ₘ{mx}) {6,2,2} :=
             ih 10 2 6 2 0 ((10 - mx)::ₘ{mx}) {6,2,2}
               (by omega) (by decide) (by decide) (by decide) cons_ne_zero (by simp)
               (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
               (fun y hy=>by simp at hy;rcases hy with rfl|rfl <;> omega)
               (by simp;omega) (by simp) (by decide) (by simp) (by omega)
           exact _K (d₂:=10) (h₂:=2) (f₂:=6) (k₂:=2) (s₂:=0)
             (w₁:=x₂ - (10 - mx)) (w₂:=10 - mx)
             (by rw [show x₂ - (10 - mx)+(10 - mx)=x₂ by omega];exact r) t
             i e hd z (by simp;omega) (by simp) (by decide) (by simp)
             (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) aa l
             (fun y hy=>g y (by rw [t];exact mem_add.mpr (Or.inl hy)))
             (by rintro ⟨_,_,_,h33⟩;exact a8 (by rw [hY622];exact mem_cons_of_mem (h33 ▸ (by simp))))
             ih q
         . have b5:∀ y ∈ Y,y=2\/y=6:=fun y hy=>by
             rcases a3 y hy with h|h|h
             . exact Or.inl h
             . exact absurd (h ▸ hy) aj
             . exact Or.inr h
           obtain ⟨_,hYc26,hYs26⟩:=_aM (by decide:(2:ℕ)≠6) b5
           have af:Y.count 2=1:=by have hc:=congrArg (Multiset.count 2) n;simp only [count_add,count_eq_zero.mpr ai,zero_add] at hc;simpa using hc
           have ar:d<=8*X.card:=by
             have:=_bp (L:=X.toList) (a:=8)
               (fun x hx=>by have:=a4 x (Multiset.mem_toList.mp hx);omega)
             simp only [Multiset.sum_toList,Multiset.length_toList] at this;omega
           have b6:2<= Y.count 6:=by clear * - hYs26 af e aq;omega
           have a1:3<= Y.count 6:=by
             by_contra hlt
             have h2:Y.count 6=2:=by clear * - b6 hlt;omega
             clear * - h2 hYc26 hYs26 af e p ar hd z ao;omega
           have b7:4<= h:=by clear * - hYc26 hYs26 af e p a1 hd z;omega
           have hd20:20<= d:=by clear * - hYs26 af e a1;omega
           have ab:6 ∈ Yr:=by
             have hc:=congrArg (Multiset.count 6) a6;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc a1;omega)
           obtain ⟨Y66,hY66⟩:=exists_cons_of_mem ab
           have b:Y=Y66+{6,6}:=by rw [a6,hY66,show ({6,6}:Multiset ℕ)=6::ₘ6::ₘ0 from rfl];simp only [← singleton_add];abel
           have m:Y66≠0:=by intro h0;rw [h0,zero_add] at b;have:=congrArg Multiset.sum b;simp at this;omega
           have q:_b 12 6 3 0 ((12 - mx)::ₘ{mx}) {6,6} :=
             ih 12 3 6 3 0 ((12 - mx)::ₘ{mx}) {6,6}
               (by omega) (by decide) (by decide) (by decide) cons_ne_zero (by simp)
               (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
               (fun y hy=>by simp at hy;omega)
               (by simp;omega) (by simp) (by decide) (by simp) (by omega)
           exact _K (d₂:=12) (h₂:=3) (f₂:=6) (k₂:=3) (s₂:=0)
             (w₁:=x₂ - (12 - mx)) (w₂:=12 - mx)
             (by rw [show x₂ - (12 - mx)+(12 - mx)=x₂ by omega];exact r) b
             i e hd z (by simp;omega) (by simp) (by decide) (by simp)
             (by decide) (by clear * - b7;omega) (by clear * - b7;omega) (by clear * - b7;omega)
             le_rfl (by omega) m l
             (fun y hy=>g y (by rw [b];exact mem_add.mpr (Or.inl hy)))
             (by rintro ⟨_,_,_,h33⟩;exact aj (by rw [b];exact mem_add.mpr (Or.inl (h33 ▸ (by simp)))))
             ih q
     . by_cases be:3 ∈ Y
       . have b8:3 ∈ Yr:=(mem_cons.mp (a6 ▸ be)).resolve_left (by decide)
         obtain ⟨Y63,hY63⟩:=exists_cons_of_mem b8
         have o:Y=Y63+{6,3}:=by rw [a6,hY63,show ({6,3}:Multiset ℕ)=6::ₘ3::ₘ0 from rfl];simp only [← singleton_add];abel
         have a0:Y63≠0:=by intro h0;rw [h0,zero_add] at o;have:=congrArg Multiset.sum o;simp at this;omega
         have ak:3 ∉ Y63:=by
           have hc:=congrArg (Multiset.count 3) o;simp only [count_add] at hc
           have bk:({6,3}:Multiset ℕ).count 3=1:=by decide
           rw [bk] at hc;exact count_eq_zero.mp (by clear * - hc a7;omega)
         by_cases ay:10<= mx
         . exact _K (d₂:=9) (h₂:=2) (f₂:=3) (k₂:=3) (s₂:=0) (w₁:=mx - 9) (w₂:=9)
             (by rw [show mx - 9+9=mx by omega,add_zero];exact a5) o
             i e hd z (by simp) (by simp) (by decide) (by simp)
             (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) a0 j
             (fun y hy=>g y (by rw [o];exact mem_add.mpr (Or.inl hy)))
             (by clear * - ao;omega) ih
             (_a1 (d:=9) (f:=3) (k:=3) (s:=0) (c:={6,3}) (h:=2)
               (by decide) (by decide) (by decide) (by simp)
               (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp) (by decide) (by simp))
         . obtain ⟨x₂,hx₂⟩:=exists_mem_of_ne_zero (card_pos.mp (by omega:0< Xr.card))
           obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem hx₂;have a9:7<= x₂:=u x₂ (by rw [a5];exact mem_cons_of_mem hx₂)
           have r:X=x₂::ₘ(Xr2+{mx}):=by rw [a5,hXr2,_j,cons_swap]
           have l:∀ x ∈ Xr2,1<= x:=fun x hx =>
             j x (by rw [hXr2];exact mem_cons_of_mem hx)
           by_cases bf:mx<=8
           . have q:_b 9 5 2 0 ((9 - mx)::ₘ{mx}) {6,3} :=
               ih 9 2 5 2 0 ((9 - mx)::ₘ{mx}) {6,3}
                 (by omega) (by decide) (by decide) (by decide) cons_ne_zero (by simp)
                 (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
                 (fun y hy=>by simp at hy;rcases hy with rfl|rfl <;> omega)
                 (by simp;omega) (by simp) (by decide) (by simp) (by omega)
             exact _K (d₂:=9) (h₂:=2) (f₂:=5) (k₂:=2) (s₂:=0)
               (w₁:=x₂ - (9 - mx)) (w₂:=9 - mx)
               (by rw [show x₂ - (9 - mx)+(9 - mx)=x₂ by omega];exact r) o
               i e hd z (by simp;omega) (by simp) (by decide) (by simp)
               (by decide) (by omega) (by omega) (by omega) le_rfl (by omega) a0 l
               (fun y hy=>g y (by rw [o];exact mem_add.mpr (Or.inl hy)))
               (by rintro ⟨_,_,_,h33⟩;exact ak (h33 ▸ (by simp))) ih q
           . have hmx9:mx=9:=by clear * - bf ay;omega
             have b9:∀ y ∈ Y,y=3\/y=6:=fun y hy=>by
               rcases a3 y hy with h|h|h
               . exact absurd (h ▸ hy) b0
               . exact Or.inl h
               . exact Or.inr h
             obtain ⟨_,hYc36,hYs36⟩:=_aM (by decide:(3:ℕ)≠6) b9
             have as:Y.count 3=1:=by have:=count_pos.mpr be;clear * - this a7;omega
             have ba:16<= d:=by have:=congrArg Multiset.sum r;simp only [sum_cons,sum_add,Multiset.sum_singleton] at this;clear * - this i hmx9 a9;omega
             have a1:3<= Y.count 6:=by clear * - hYs36 as e ba;omega
             have a2:5<= h:=by clear * - hYc36 hYs36 as e p a1 hd z;omega
             have ab:6 ∈ Yr:=by
               have hc:=congrArg (Multiset.count 6) a6;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc a1;omega)
             obtain ⟨Y66,hY66⟩:=exists_cons_of_mem ab
             have b:Y=Y66+{6,6}:=by rw [a6,hY66,show ({6,6}:Multiset ℕ)=6::ₘ6::ₘ0 from rfl];simp only [← singleton_add];abel
             have m:Y66≠0:=by intro h0;rw [h0,zero_add] at b;have:=congrArg Multiset.sum b;simp at this;omega
             have q:_b 12 6 3 0 (3::ₘ{9}) {6,6} :=
               ih 12 3 6 3 0 (3::ₘ{9}) {6,6}
                 (by omega) (by decide) (by decide) (by decide) cons_ne_zero (by simp)
                 (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
                 (fun y hy=>by simp at hy;omega)
                 (by simp) (by simp) (by decide) (by simp) (by omega)
             exact _K (d₂:=12) (h₂:=3) (f₂:=6) (k₂:=3) (s₂:=0)
               (w₁:=x₂ - 3) (w₂:=3)
               (by rw [show x₂ - 3+3=x₂ by omega,← hmx9];exact r) b
               i e hd z (by simp) (by simp) (by decide) (by simp)
               (by decide) (by clear * - a2;omega) (by clear * - a2;omega) (by clear * - a2;omega)
               le_rfl (by omega) m l
               (fun y hy=>g y (by rw [b];exact mem_add.mpr (Or.inl hy)))
               (by clear * - a2;omega) ih q
       . have ac:∀ y ∈ Y,y=6:=fun y hy=>by
           rcases a3 y hy with h|h|h
           . exact absurd (h ▸ hy) b0
           . exact absurd (h ▸ hy) be
           . exact h
         have au:Y=Multiset.replicate Y.card 6:=_l ac
         have ad:d=6*Y.card:=by have:=congrArg Multiset.sum au;simp only [sum_replicate,smul_eq_mul] at this;clear * - this e;omega
         have az:3<= Y.card:=by clear * - ad aq;omega
         have a2:5<= h:=by clear * - ad az p hd z;omega
         have ab:6 ∈ Yr:=by
           have bb:Y.card=Yr.card+1:=by have:=congrArg Multiset.card a6;simp only [card_cons] at this;exact this
           have al:Yr≠0:=card_pos.mp (by clear * - az bb;omega);obtain ⟨y0,hy0⟩:=exists_mem_of_ne_zero al;exact (ac y0 (by rw [a6];exact mem_cons_of_mem hy0)) ▸ hy0
         obtain ⟨Y66,hY66⟩:=exists_cons_of_mem ab
         have b:Y=Y66+{6,6}:=by rw [a6,hY66,show ({6,6}:Multiset ℕ)=6::ₘ6::ₘ0 from rfl];simp only [← singleton_add];abel
         have m:Y66≠0:=by intro h0;rw [h0,zero_add] at b;have:=congrArg Multiset.sum b;simp at this;clear * - this e ad az;omega
         by_cases bh:13<= mx
         . exact _K (d₂:=12) (h₂:=3) (f₂:=4) (k₂:=4) (s₂:=0) (w₁:=mx - 12) (w₂:=12)
             (by rw [show mx - 12+12=mx by omega,add_zero];exact a5) b
             i e hd z (by simp) (by simp) (by decide) (by simp)
             (by decide) (by clear * - a2;omega) (by clear * - a2;omega) (by clear * - a2;omega)
             le_rfl (by omega) m j
             (fun y hy=>g y (by rw [b];exact mem_add.mpr (Or.inl hy)))
             (by clear * - a2;omega) ih
             (_a1 (d:=12) (f:=4) (k:=4) (s:=0) (c:={6,6}) (h:=3)
               (by decide) (by decide) (by decide) (by simp)
               (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp))
         . obtain ⟨mn,hmn_mem,hmn_le⟩:=_ar (card_pos.mp (by omega:0< X.card))
           have bc:7<= mn:=u mn hmn_mem
           have av:mn<=11:=by
             by_contra hgt
             have ag:∀ x ∈ X,x=12:=fun x hx=>by
               have:=hmn_le x hx;have:=a4 x hx;omega
             have aw:=_l ag
             have ax:d=12*X.card:=by have:=congrArg Multiset.sum aw;simp only [sum_replicate,smul_eq_mul] at this;clear * - this i;omega
             clear * - ax ad hd z ao;omega
           obtain ⟨X1,hX1⟩:=exists_cons_of_mem hmn_mem
           have bd:X.card=X1.card+1:=by have:=congrArg Multiset.card hX1;simp only [card_cons] at this;exact this
           have am:X1≠0:=card_pos.mp (by clear * - bg bd;omega);obtain ⟨W,hW⟩:=exists_mem_of_ne_zero am;obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem hW;have bl:7<= W:=u W (by rw [hX1];exact mem_cons_of_mem hW)
           have r:X=(W - (12 - mn)+(12 - mn))::ₘ(Xr2+{mn}):=by
             rw [show W - (12 - mn)+(12 - mn)=W by clear * - bl bc av;omega,
               hX1,hXr2,_j,cons_swap]
           have q:_b 12 6 3 0 ((12 - mn)::ₘ{mn}) {6,6} :=
             ih 12 3 6 3 0 ((12 - mn)::ₘ{mn}) {6,6}
               (by clear * - ad az;omega) (by decide) (by decide) (by decide)
               cons_ne_zero (by simp)
               (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
               (fun y hy=>by simp at hy;omega)
               (by simp;omega) (by simp) (by decide) (by simp) (by omega)
           exact _K (d₂:=12) (h₂:=3) (f₂:=6) (k₂:=3) (s₂:=0)
             (w₁:=W - (12 - mn)) (w₂:=12 - mn) r b
             i e hd z (by simp;omega) (by simp) (by decide) (by simp)
             (by decide) (by clear * - a2;omega) (by clear * - a2;omega) (by clear * - a2;omega)
             le_rfl (by omega) m
             (fun x hx=>by
               have:=u x (by rw [hX1,hXr2];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
             (fun y hy=>g y (by rw [b];exact mem_add.mpr (Or.inl hy)))
             (by clear * - a2;omega) ih q
private lemma _cZ {d h f s mx:ℕ} {X Y:Multiset ℕ} (g:3<= h) (al:2<= X.card) (am:2<= Y.card) (t:∀ x ∈ X,2<= x) (u:∀ y ∈ Y,2<= y) (j:X.sum=d) (l:Y.sum=d) (hd:d=f+2*h+s) (z:f+h=X.card+Y.card+2*h - 1) (q:mx ∈ X) (a1:∀ x ∈ X,x<= mx) (hmx6:6<= mx) (aw:6 ∈ Y) (a6:∀ y ∈ Y,y<=6) (a7:4 ∉ X) (a8:5 ∉ X) (a9:4 ∉ Y) (aa:5 ∉ Y) (a0:7<= mx-> Y.count 3<=1) (ih:_be d):_b d f h s X Y:=by
 have ab:∀ y ∈ Y,y=2\/y=3\/y=6:=fun y hy=>by
   have:=u y hy;have:=a6 y hy;have:y≠4:=fun e=>a9 (e ▸ hy);have:y≠5:=fun e=>aa (e ▸ hy);omega
 obtain ⟨Yr,hYr⟩:=exists_cons_of_mem aw
 have ac:Y.card=Yr.card+1:=by have:=congrArg Multiset.card hYr;simp only [card_cons] at this;exact this
 have an:6+Yr.sum=d:=by have:=congrArg Multiset.sum hYr;simp only [sum_cons] at this;clear * - this l;omega
 have r:Yr≠0:=card_pos.mp (by clear * - am ac;omega)
 have n:∀ y ∈ Yr,2<= y:=fun y hy=>u y (by rw [hYr];exact mem_cons_of_mem hy)
 have a:∀ y ∈ Yr,1<= y:=fun y hy=>by have:=n y hy;omega
 have o:_b 6 2 2 0 (4::ₘ{2}) {6} :=
   _J (_a1 (d:=6) (f:=2) (k:=2) (s:=0) (c:=4::ₘ{2}) (h:=1)
     (by decide) (by decide) (by decide) (by simp)
     (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp) (by decide) (by simp))
 by_cases aq:6 ∈ X
 . obtain ⟨Xr,hXr⟩:=exists_cons_of_mem aq
   have ad:X.card=Xr.card+1:=by have:=congrArg Multiset.card hXr;simp only [card_cons] at this;exact this
   have ae:6+Xr.sum=d:=by have:=congrArg Multiset.sum hXr;simp only [sum_cons] at this;clear * - this j;omega
   have a2:Xr≠0:=card_pos.mp (by clear * - al ad;omega)
   have i:∀ x ∈ Xr,2<= x:=fun x hx=>t x (by rw [hXr];exact mem_cons_of_mem hx)
   by_cases ar:(∃ w ∈ Xr,3<= w)/\(∃ v ∈ Yr,3<= v)
   . have a3:_a (d - 6) (f - 2) (h - 2) s Xr Yr :=
       _aD (d:=d - 6) (h:=h - 1) (f:=f - 2) (k:=h - 2) (s:=s) (b:=Xr) (c:=Yr)
         (by clear * - g;omega) (by clear * - g;omega) (Or.inl (by clear * - g;omega))
         a2 r (fun x hx=>by have:=i x hx;omega) a
         (by clear * - ae;omega) (by clear * - an;omega)
         (by clear * - hd z al am g;omega)
         (by clear * - z ad ac g;omega) ar.1 ar.2
         (fun d' h' f' k' s' b' c' hd'=>ih d' h' f' k' s' b' c' (by clear * - hd';omega))
     have as:=_bX a3;rw [_j,_j,← hXr,← hYr] at as
     exact _Z (_L (by clear * - ae;omega)
       (by clear * - z al am g;omega) (by clear * - g;omega) (by omega) as)
   . by_cases ak:∃ w ∈ Xr,3<= w
     . have af:∀ v ∈ Yr,v<=2:=fun v hv=>by
         by_contra hgt;exact ar ⟨ak,⟨v,hv,by omega⟩⟩
       obtain ⟨v0,hv0⟩:=exists_mem_of_ne_zero r;have ao:2 ∈ Yr:=(show v0=2 by have:=n v0 hv0;have:=af v0 hv0;omega) ▸ hv0;obtain ⟨Yr2,hYr2⟩:=exists_cons_of_mem ao
       have ag:Y=(2+4:ℕ)::ₘ(Yr2+{2}):=by rw [hYr,hYr2,_j]
       have ah:X=Xr+{6}:=by rw [_j,← hXr]
       exact _J (_K (h:=h) (d₂:=6) (h₂:=1) (f₂:=2) (k₂:=2) (s₂:=0) (w₁:=2) (w₂:=4)
         ag ah
         l j hd (by clear * - z;omega) (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - g;omega) (by clear * - g;omega) (by clear * - g;omega)
         (Nat.zero_le s) (by decide) a2
         (fun y hy=>by have:=n y (by rw [hYr2];exact mem_cons_of_mem hy);omega)
         (fun x hx=>by have:=i x hx;omega) (by clear * - g;omega) ih o)
     . have ai:∀ w ∈ Xr,w<=2:=fun w hw=>by
         by_contra hgt;exact ak ⟨w,hw,by omega⟩
       obtain ⟨w0,hw0⟩:=exists_mem_of_ne_zero a2;have a4:2 ∈ Xr:=(show w0=2 by have:=i w0 hw0;have:=ai w0 hw0;omega) ▸ hw0;obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem a4
       exact _K (d₂:=6) (h₂:=1) (f₂:=2) (k₂:=2) (s₂:=0) (w₁:=2) (w₂:=4)
         (by rw [hXr,hXr2,_j]) (by rw [_j,← hYr])
         j l hd z (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - g;omega) (by clear * - g;omega) (by clear * - g;omega)
         (Nat.zero_le s) (by decide) r
         (fun x hx=>by have:=i x (by rw [hXr2];exact mem_cons_of_mem hx);omega)
         a (by clear * - g;omega) ih o
 . have p:7<= mx:=by by_contra hlt;exact aq ((show mx=6 by omega) ▸ q)
   obtain ⟨Xr,hXr⟩:=exists_cons_of_mem q
   have i:∀ x ∈ Xr,2<= x:=fun x hx=>t x (by rw [hXr];exact mem_cons_of_mem hx)
   have m:∀ x ∈ Xr,1<= x:=fun x hx=>by have:=i x hx;omega
   by_cases au:1<= s
   . exact _K (d₂:=6) (h₂:=1) (f₂:=1) (k₂:=2) (s₂:=1) (w₁:=mx - 6) (w₂:=6)
       (by rw [show mx - 6+6=mx by omega,add_zero];exact hXr) (by rw [_j,← hYr])
       j l hd z (by simp) (by simp) (by decide) (by simp)
       (by decide) (by clear * - g;omega) (by clear * - g;omega) (by clear * - g;omega)
       au (by clear * - p;omega) r m a (by clear * - g;omega) ih
       (_a1 (d:=6) (f:=1) (k:=2) (s:=1) (c:={6}) (h:=1)
         (by decide) (by decide) (by decide) (by simp)
         (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp))
   . have ax:s=0:=by clear * - au;omega
     subst ax
     by_cases av:2 ∈ X
     . have a4:2 ∈ Xr:=(mem_cons.mp (hXr ▸ av)).resolve_left (by clear * - p;omega)
       obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem a4
       exact _K (d₂:=6) (h₂:=1) (f₂:=2) (k₂:=2) (s₂:=0) (w₁:=mx - 4) (w₂:=4)
         (by rw [show mx - 4+4=mx by omega,_j,← hXr2,← hXr])
         (by rw [_j,← hYr])
         j l hd z (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - g;omega) (by clear * - g;omega) (by clear * - g;omega)
         le_rfl (by clear * - p;omega) r
         (fun x hx=>m x (by rw [hXr2];exact mem_cons_of_mem hx))
         a (by clear * - g;omega) ih o
     . by_cases ak:3 ∈ X
       . have ap:3 ∈ Xr:=(mem_cons.mp (hXr ▸ ak)).resolve_left (by clear * - p;omega)
         obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem ap
         have a5:_b 6 2 2 0 (3::ₘ{3}) {6} :=
           _J (_a1 (d:=6) (f:=2) (k:=2) (s:=0) (c:=3::ₘ{3}) (h:=1)
             (by decide) (by decide) (by decide) (by simp)
             (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp))
         exact _K (d₂:=6) (h₂:=1) (f₂:=2) (k₂:=2) (s₂:=0) (w₁:=mx - 3) (w₂:=3)
           (by rw [show mx - 3+3=mx by omega,_j,← hXr2,← hXr])
           (by rw [_j,← hYr])
           j l hd z (by simp) (by simp) (by decide) (by simp)
           (by decide) (by clear * - g;omega) (by clear * - g;omega) (by clear * - g;omega)
           le_rfl (by clear * - p;omega) r
           (fun x hx=>m x (by rw [hXr2];exact mem_cons_of_mem hx))
           a (by clear * - g;omega) ih a5
       . have aj:∀ x ∈ X,7<= x:=fun x hx=>by
           have:=t x hx;have:x≠2:=fun e=>av (e ▸ hx);have:x≠3:=fun e=>ak (e ▸ hx);have:x≠4:=fun e=>a7 (e ▸ hx);have:x≠5:=fun e=>a8 (e ▸ hx);have:x≠6:=fun e=>aq (e ▸ hx);omega
         exact _ct g al am aj u ab j l hd z
           a1 p hXr hYr (a0 p) ih
private lemma _cY {d h f s:ℕ} {X Y:Multiset ℕ} (a1:3<= h) (a7:2<= X.card) (a8:2<= Y.card) (b:∀ x ∈ X,2<= x) (g:∀ y ∈ Y,2<= y) (j:X.sum=d) (l:Y.sum=d) (hd:d=f+2*h+s) (a4:f+h=X.card+Y.card+2*h - 1) (a5:5 ∈ X) (n:∀ x ∈ X,x<=5) (a6:5 ∈ Y) (o:∀ y ∈ Y,y<=5) (p:4 ∉ X) (q:4 ∉ Y) (a:¬ ((∀ x ∈ X,x=5)/\(∀ y ∈ Y,y=5))) (ih:_be d):_b d f h s X Y:=by
 have m:∀ {A E:Multiset ℕ} {u:ℕ},
     2<= E.card->(∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     5 ∈ A->5 ∈ E-> u ∈ A->2<= u-> u<=3 ->
     _b d f h s A E:=by
   intro A E u a9 w z aa ab a0 ac ad ae hu2 hu3;obtain ⟨Ar,hAr⟩:=exists_cons_of_mem ac;obtain ⟨Er,hEr⟩:=exists_cons_of_mem ad
   have a2:E.card=Er.card+1:=by have:=congrArg Multiset.card hEr;simp only [card_cons] at this;exact this
   have a3:u ∈ Ar:=(mem_cons.mp (hAr ▸ ae)).resolve_left (by clear * - hu3;omega);obtain ⟨Ar2,hAr2⟩:=exists_cons_of_mem a3
   have r:_b 5 3 1 0 ((5 - u)::ₘ{u}) {5} :=
     _J (_a1 (d:=5) (f:=3) (k:=1) (s:=0) (c:=(5 - u)::ₘ{u}) (h:=1)
       (by decide) (by decide) (by decide) (by simp)
       (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega)
       (by simp;omega) (by decide) (by simp))
   exact _K (d₂:=5) (h₂:=1) (f₂:=3) (k₂:=1) (s₂:=0) (w₁:=u) (w₂:=5 - u)
     (by rw [show u+(5 - u)=5 by omega,_j,← hAr2,← hAr])
     (by rw [_j,← hEr])
     aa ab hd a0 (by simp;omega) (by simp) (by decide) (by simp)
     (by decide) (by clear * - a1;omega) (by clear * - a1;omega) (by clear * - a1;omega)
     (Nat.zero_le s) (by clear * - hu2;omega) (card_pos.mp (by clear * - a9 a2;omega))
     (fun x hx=>by have:=w x (by rw [hAr,hAr2];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
     (fun y hy=>by have:=z y (by rw [hEr];exact mem_cons_of_mem hy);omega)
     (by clear * - a1;omega) ih r
 by_cases i:∀ x ∈ X,x=5
 . have t:∃ y ∈ Y,y≠5:=by by_contra hall;push Not at hall;exact a ⟨i,hall⟩
   obtain ⟨u,huY,hu5⟩:=t;have hu2:2<= u:=g u huY
   have hu3:u<=3:=by have:=o u huY;have:u≠4:=fun e=>q (e ▸ huY);omega
   exact _J (m a7 g b l j (by clear * - a4;omega) a6 a5 huY hu2 hu3)
 . push Not at i;obtain ⟨u,huX,hu5⟩:=i;have hu2:2<= u:=b u huX
   have hu3:u<=3:=by have:=n u huX;have:u≠4:=fun e=>p (e ▸ huX);omega
   exact m a8 b g j l a4 a5 a6 huX hu2 hu3
private lemma _cX {d h f s:ℕ} {X Y:Multiset ℕ} (l:3<= h) (bi:2<= X.card) (bj:2<= Y.card) (g:∀ x ∈ X,2<= x) (i:∀ y ∈ Y,2<= y) (a:X.sum=d) (e:Y.sum=d) (hd:d=f+2*h+s) (r:f+h=X.card+Y.card+2*h - 1) (am:4 ∈ X) (ao:∀ x ∈ X,x<=4) (an:4 ∈ Y) (ap:∀ y ∈ Y,y<=4) (aq:¬ (3 ∈ X/\3 ∈ Y)) (aa:¬ (2<= Y.count 3/\2<= X.count 4)) (ab:¬ (2<= X.count 3/\2<= Y.count 4)) (ih:_be d):_b d f h s X Y:=by
 have m:12<= d:=by clear * - hd r bi bj l;omega
 obtain ⟨hXc,hXs⟩:=_b5 g ao;obtain ⟨hYc,hYs⟩:=_b5 i ap;have bp:1<= X.count 4:=count_pos.mpr am;have bk:1<= Y.count 4:=count_pos.mpr an
 have bl:X.count 3+Y.count 3+2*(X.count 4+Y.count 4)+2=6*h+2*s:=by clear * - hXc hXs hYc hYs a e hd r bi bj l;omega
 have t:_b 6 4 1 0 (2::ₘ{4}) {4,2} :=
   _a6 (d:=6) (f:=4) (k:=1) (s:=0) (b:=2::ₘ{4}) (c:={4,2})
     (by decide) (by decide) (by simp) (by simp)
     (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
     (fun y hy=>by simp at hy;rcases hy with rfl|rfl <;> omega)
     (by simp) (by simp) (by decide) (by simp)
     (by rintro ⟨_,h1,_⟩;have:(2:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
 have j:∀ {A E:Multiset ℕ},
     (∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     2<= A.count 4->4 ∈ E->2 ∈ E ->
     _b d f h s A E:=by
   intro A E a2 a3 bf ay a4 az bg bh;obtain ⟨Aa,hAa⟩:=exists_cons_of_mem (count_pos.mp (by clear * - az;omega:0< A.count 4))
   have b1:4 ∈ Aa:=by
     have hc:=congrArg (Multiset.count 4) hAa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc az;omega)
   obtain ⟨Ar,hAr⟩:=exists_cons_of_mem b1;obtain ⟨Ea,hEa⟩:=exists_cons_of_mem bg;have ac:2 ∈ Ea:=(mem_cons.mp (hEa ▸ bh)).resolve_left (by decide);obtain ⟨Er,hEr⟩:=exists_cons_of_mem ac
   have n:E=Er+{4,2}:=by rw [hEa,hEr,show ({4,2}:Multiset ℕ)=4::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
   have ad:Er≠0:=by intro h0;rw [h0,zero_add] at n;have:=congrArg Multiset.sum n;simp at this;clear * - this ay m;omega
   exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=2) (w₂:=2)
     (by rw [hAa,hAr,_j]) n
     bf ay hd a4 (by simp) (by simp) (by decide) (by simp)
     (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
     (Nat.zero_le s) (by decide) ad
     (fun x hx=>by have:=a2 x (by rw [hAa,hAr];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
     (fun y hy=>by have:=a3 y (by rw [n];exact mem_add.mpr (Or.inl hy));omega)
     (by clear * - l;omega) ih t
 have o:∀ {A E:Multiset ℕ},
     (∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     4 ∈ A->3 ∈ A->4 ∈ E->2 ∈ E ->
     _b d f h s A E:=by
   intro A E a2 a3 bf ay a4 bs bt bg bh;obtain ⟨Aa,hAa⟩:=exists_cons_of_mem bs;have b2:3 ∈ Aa:=(mem_cons.mp (hAa ▸ bt)).resolve_left (by decide);obtain ⟨Ar,hAr⟩:=exists_cons_of_mem b2;obtain ⟨Ea,hEa⟩:=exists_cons_of_mem bg;have ac:2 ∈ Ea:=(mem_cons.mp (hEa ▸ bh)).resolve_left (by decide);obtain ⟨Er,hEr⟩:=exists_cons_of_mem ac
   have n:E=Er+{4,2}:=by rw [hEa,hEr,show ({4,2}:Multiset ℕ)=4::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
   have ad:Er≠0:=by intro h0;rw [h0,zero_add] at n;have:=congrArg Multiset.sum n;simp at this;clear * - this ay m;omega
   have b3:A=(1+2:ℕ)::ₘ(Ar+{4}):=by rw [hAa,hAr,_j,cons_swap]
   exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=1) (w₂:=2)
     b3 n
     bf ay hd a4 (by simp) (by simp) (by decide) (by simp)
     (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
     (Nat.zero_le s) (by decide) ad
     (fun x hx=>by have:=a2 x (by rw [hAa,hAr];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
     (fun y hy=>by have:=a3 y (by rw [n];exact mem_add.mpr (Or.inl hy));omega)
     (by clear * - l;omega) ih t
 by_cases a1:2<= X.count 4/\2<= Y.count 4
 . obtain ⟨hX42,hY42⟩:=a1;obtain ⟨Xa,hXa⟩:=exists_cons_of_mem am
   have b4:4 ∈ Xa:=by
     have hc:=congrArg (Multiset.count 4) hXa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc hX42;omega)
   obtain ⟨Xr,hXr⟩:=exists_cons_of_mem b4
   have u:X=4::ₘ4::ₘXr:=by rw [hXa,hXr]
   obtain ⟨Ya,hYa⟩:=exists_cons_of_mem an
   have b5:4 ∈ Ya:=by
     have hc:=congrArg (Multiset.count 4) hYa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc hY42;omega)
   obtain ⟨Yr,hYr⟩:=exists_cons_of_mem b5
   have z:Y=4::ₘ4::ₘYr:=by rw [hYa,hYr]
   have ae:X.card=Xr.card+2:=by have:=congrArg Multiset.card u;simp only [card_cons] at this;clear * - this;omega
   have af:8+Xr.sum=d:=by have:=congrArg Multiset.sum u;simp only [sum_cons] at this;clear * - this a;omega
   have ag:Y.card=Yr.card+2:=by have:=congrArg Multiset.card z;simp only [card_cons] at this;clear * - this;omega
   have ah:8+Yr.sum=d:=by have:=congrArg Multiset.sum z;simp only [sum_cons] at this;clear * - this e;omega
   have ai:Xr≠0:=by intro h0;rw [h0,sum_zero] at af;clear * - af m;omega
   have aj:Yr≠0:=by intro h0;rw [h0,sum_zero] at ah;clear * - ah m;omega
   by_cases be:(∃ w ∈ Xr,3<= w)/\(∃ v ∈ Yr,3<= v)
   . have a8:1<= Xr.card:=card_pos.mpr ai;have a9:1<= Yr.card:=card_pos.mpr aj
     have ak:_a (d - 8) (f - 4) (h - 2) s Xr Yr :=
       _aD (d:=d - 8) (h:=h - 1) (f:=f - 4) (k:=h - 2) (s:=s) (b:=Xr) (c:=Yr)
         (by clear * - l;omega) (by clear * - l;omega) (Or.inl (by clear * - l;omega))
         ai aj
         (fun x hx=>by have:=g x (by rw [u];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
         (fun y hy=>by have:=i y (by rw [z];exact mem_cons_of_mem (mem_cons_of_mem hy));omega)
         (by clear * - af;omega) (by clear * - ah;omega)
         (by clear * - hd r ae ag a8 a9 l;omega)
         (by clear * - r ae ag l;omega) be.1 be.2
         (fun d' h' f' k' s' b' c' hd'=>ih d' h' f' k' s' b' c' (by clear * - hd';omega))
     have bm:=_bW ak
     have ar:Xr+{4,4}=X:=by rw [u,show ({4,4}:Multiset ℕ)=4::ₘ4::ₘ0 from rfl];simp only [← singleton_add];abel
     have as:Yr+{4,4}=Y:=by rw [z,show ({4,4}:Multiset ℕ)=4::ₘ4::ₘ0 from rfl];simp only [← singleton_add];abel
     rw [ar,as] at bm
     exact _Z (_L (by clear * - m;omega)
       (by clear * - r ae ag a8 a9 l;omega) (by clear * - l;omega) (by omega) bm)
   . by_cases bn:∃ w ∈ Xr,3<= w
     . have au:∀ v ∈ Yr,v<=2:=fun v hv=>by
         by_contra hgt;exact be ⟨bn,⟨v,hv,by omega⟩⟩
       obtain ⟨v0,hv0⟩:=exists_mem_of_ne_zero aj
       have av:v0 ∈ Y:=by rw [z];exact mem_cons_of_mem (mem_cons_of_mem hv0)
       have bq:2 ∈ Y:=(show v0=2 by have:=i v0 av;have:=au v0 hv0;omega) ▸ av;exact j g i a e r hX42 an bq
     . have aw:∀ w ∈ Xr,w<=2:=fun w hw=>by
         by_contra hgt;exact bn ⟨w,hw,by omega⟩
       obtain ⟨w0,hw0⟩:=exists_mem_of_ne_zero ai
       have ax:w0 ∈ X:=by rw [u];exact mem_cons_of_mem (mem_cons_of_mem hw0)
       have br:2 ∈ X:=(show w0=2 by have:=g w0 ax;have:=aw w0 hw0;omega) ▸ ax;exact _J (j i g e a (by clear * - r;omega) hY42 am br)
 . by_cases h1:2<= X.count 4/\2 ∈ Y
   . exact j g i a e r h1.1 an h1.2
   . by_cases h2:2<= Y.count 4/\2 ∈ X
     . exact _J (j i g e a (by clear * - r;omega) h2.1 am h2.2)
     . by_cases h3:3 ∈ X/\2 ∈ Y
       . exact o g i a e r am h3.1 an h3.2
       . by_cases h4:3 ∈ Y/\2 ∈ X
         . exact _J (o i g e a (by clear * - r;omega) an h4.1 am h4.2)
         . exfalso
           have al:X.count 3=0\/Y.count 3=0:=by
             by_cases bo:3 ∈ X
             . right;exact count_eq_zero.mpr (fun hy3=>aq ⟨bo,hy3⟩)
             . left;exact count_eq_zero.mpr bo
           have p:2 ∈ X↔1<= X.count 2:=by rw [← count_pos];omega
           have q:2 ∈ Y↔1<= Y.count 2:=by rw [← count_pos];omega
           have a5:3 ∈ X↔1<= X.count 3:=by rw [← count_pos];omega
           have a6:3 ∈ Y↔1<= Y.count 3:=by rw [← count_pos];omega
           rw [q] at h1;rw [p] at h2;rw [a5,q] at h3;rw [a6,p] at h4
           by_cases hX42:2<= X.count 4
           . have a0:Y.count 4=1:=by clear * - bk a1 hX42;omega
             have b6:Y.count 2=0:=by clear * - h1 hX42;omega
             have b7:Y.count 3<=1:=by clear * - aa hX42;omega
             clear * - a0 b6 b7 hYs e m;omega
           . have a7:X.count 4=1:=by clear * - bp hX42;omega
             by_cases hY42:2<= Y.count 4
             . have b8:X.count 2=0:=by clear * - h2 hY42;omega
               have b9:X.count 3<=1:=by clear * - ab hY42;omega
               clear * - a7 b8 b9 hXs a m;omega
             . have a0:Y.count 4=1:=by clear * - bk hY42;omega
               rcases al with b0|b0
               . have ba:1<= Y.count 3:=by clear * - a7 a0 b0 bl l;omega
                 have bb:1<= X.count 2:=by clear * - a7 b0 hXs a m;omega
                 exact h4 ⟨ba,bb⟩
               . have bc:1<= X.count 3:=by clear * - a7 a0 b0 bl l;omega
                 have bd:1<= Y.count 2:=by clear * - a0 b0 hYs e m;omega
                 exact h3 ⟨bc,bd⟩
private lemma _bM {d h f s:ℕ} {A E:Multiset ℕ} (j:3<= h) (l:∀ x ∈ A,2<= x/\x<=3) (m:∀ y ∈ E,2<= y/\y<=3) (r:A.sum=d) (t:E.sum=d) (hd:d=f+2*h+s) (a3:f+h=A.card+E.card+2*h - 1) (u:E.count 3<= A.count 3) (n:2<= E.count 3) (a5:¬ ((∀ x ∈ A,x=3)/\(∀ y ∈ E,y=3))) (ih:_be d):_b d f h s A E:=by
 obtain ⟨_,hAc,hAs'⟩:=_aM (by decide:(2:ℕ)≠3)
   (fun x hx=>by have:=l x hx;omega)
 obtain ⟨_,hEc,hEs'⟩:=_aM (by decide:(2:ℕ)≠3)
   (fun y hy=>by have:=m y hy;omega)
 have a4:A.count 3+E.count 3+2=6*h+2*s:=by clear * - r t hAc hAs' hEc hEs' hd a3 j;omega
 have a:3<= A.count 3:=by clear * - a4 u j;omega
 have g:1<= E.count 2:=by
   by_contra h0
   have o:E.count 2=0:=by clear * - h0;omega
   have v:A.count 2=0:=by clear * - r t hAs' hEs' u o;omega
   apply a5;refine ⟨fun x hx => ?_,fun y hy => ?_⟩
   . have:=l x hx
     have:x≠2:=fun e=>by have:=count_pos.mpr (e ▸ hx);clear * - this v;omega
     omega
   . have:=m y hy
     have:y≠2:=fun e=>by have:=count_pos.mpr (e ▸ hy);clear * - this o;omega
     omega
 obtain ⟨Aa,hAa⟩:=exists_cons_of_mem (count_pos.mp (by clear * - a;omega:0< A.count 3))
 have w:3 ∈ Aa:=by
   have hc:=congrArg (Multiset.count 3) hAa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc a;omega)
 obtain ⟨Ab,hAb⟩:=exists_cons_of_mem w
 have z:3 ∈ Ab:=by
   have hc:=congrArg (Multiset.count 3) (hAa.trans (congrArg (3 ::ₘ ·) hAb));simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc a;omega)
 obtain ⟨Ar,hAr⟩:=exists_cons_of_mem z
 have p:A=(1+2:ℕ)::ₘ(Ar+{3,3}):=by rw [hAa,hAb,hAr,show ({3,3}:Multiset ℕ)=3::ₘ3::ₘ0 from rfl];simp only [← singleton_add];abel
 obtain ⟨Ea,hEa⟩:=exists_cons_of_mem (count_pos.mp (by clear * - n;omega:0< E.count 3))
 have a0:3 ∈ Ea:=by
   have hc:=congrArg (Multiset.count 3) hEa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc n;omega)
 obtain ⟨Eb,hEb⟩:=exists_cons_of_mem a0
 have a1:2 ∈ Eb:=by
   have hc:=congrArg (Multiset.count 2) (hEa.trans (congrArg (3 ::ₘ ·) hEb));simp only [Multiset.count_cons_of_ne (by decide:(2:ℕ)≠3)] at hc;exact count_pos.mp (by clear * - hc g;omega)
 obtain ⟨Er,hEr⟩:=exists_cons_of_mem a1
 have i:E=Er+{3,3,2}:=by rw [hEa,hEb,hEr,show ({3,3,2}:Multiset ℕ)=3::ₘ3::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
 have a2:Er≠0:=by intro h0;rw [h0,zero_add] at i;have:=congrArg Multiset.sum i;simp at this;clear * - this t r hAs' a4 u j;omega
 have q:_b 8 6 1 0 (2::ₘ{3,3}) {3,3,2} :=
   _a6 (d:=8) (f:=6) (k:=1) (s:=0) (b:=2::ₘ{3,3}) (c:={3,3,2})
     (by decide) (by decide) (by simp) (by simp)
     (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
     (fun y hy=>by simp at hy;rcases hy with rfl|rfl <;> omega)
     (by simp) (by simp) (by decide) (by simp)
     (by rintro ⟨_,h1,_⟩;have:(2:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
 exact _K (d₂:=8) (h₂:=1) (f₂:=6) (k₂:=1) (s₂:=0) (w₁:=1) (w₂:=2)
   p i r t hd a3 (by simp) (by simp) (by decide) (by simp)
   (by decide) (by clear * - j;omega) (by clear * - j;omega) (by clear * - j;omega)
   (Nat.zero_le s) (by decide) a2
   (fun x hx=>by have:=(l x (by rw [p];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))).1;omega)
   (fun y hy=>by have:=(m y (by rw [i];exact mem_add.mpr (Or.inl hy))).1;omega)
   (by clear * - j;omega) ih q
private lemma _cW {d h f s mx:ℕ} {X Y:Multiset ℕ} (l:3<= h) (b9:2<= X.card) (be:2<= Y.card) (z:∀ x ∈ X,2<= x) (n:∀ y ∈ Y,2<= y) (i:X.sum=d) (a:Y.sum=d) (hd:d=f+2*h+s) (a6:f+h=X.card+Y.card+2*h - 1) (r:mx ∈ X) (a1:∀ x ∈ X,x<= mx) (hmx3:3<= mx) (ba:3 ∈ Y) (a2:∀ y ∈ Y,y<=3) (am:¬ (2<= Y.count 3/\7<= mx)) (an:¬ (2<= Y.count 3/\2<=(X.filter (4<= ·)).card)) (ay:¬ ((∀ y ∈ Y,y=3)/\(∀ x ∈ X,x=3\/x=6)/\6 ∈ X)) (o:¬ ((∀ x ∈ X,x=3)/\(∀ y ∈ Y,y=3))) (ih:_be d):_b d f h s X Y:=by
 have ao:12<= d:=by clear * - hd a6 b9 be l;omega
 have ap:∀ y ∈ Y,y=2\/y=3:=fun y hy=>by have:=n y hy;have:=a2 y hy;omega
 obtain ⟨hYeq23,hYc23,hYs23⟩:=_aM (by decide:(2:ℕ)≠3) ap;have a9:1<= Y.count 3:=count_pos.mpr ba
 have a0:∀ {A E:Multiset ℕ},
     (∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y/\y<=3) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     E.count 3=1-> _b d f h s A E:=by
   intro A E ax b5 bi b6 ah b7
   obtain ⟨hEeq,hEc,hEs'⟩:=_aM (by decide:(2:ℕ)≠3)
     (fun y hy=>by have:=b5 y hy;omega)
   have aa:E={3}+Multiset.replicate (E.count 2) 2:=by
     conv_lhs=>rw [hEeq,b7,add_comm]
     rfl
   exact _bg (q:=E.count 2) (q_hi:=E.count 2) (Y_tail:={3})
     (by clear * - l;omega) (by clear * - l;omega) le_rfl ax
     (by intro y hy;simp at hy;omega) aa bi b6 hd ah le_rfl
     (by clear * - b6 hEs' b7;omega)
     (by clear * - b6 hEc hEs' b7 hd ah l;omega)
     (Or.inl (by simp)) (fun hh2=>by clear * - l hh2;omega) ih
 by_cases af:Y.count 3=1
 . exact a0 z (fun y hy=>⟨n y hy,a2 y hy⟩) i a a6 af
 . have a3:2<= Y.count 3:=by clear * - a9 af;omega
   have hmx6:mx<=6:=by by_contra hgt;exact am ⟨a3,by omega⟩
   obtain ⟨Xr,hXr⟩:=exists_cons_of_mem r
   have aq:X.card=Xr.card+1:=by have:=congrArg Multiset.card hXr;simp only [card_cons] at this;exact this
   have t:∀ x ∈ Xr,2<= x:=fun x hx=>z x (by rw [hXr];exact mem_cons_of_mem hx)
   have m:∀ x ∈ Xr,1<= x:=fun x hx=>by have:=t x hx;omega
   have a4:4<= mx->∀ x ∈ Xr,x<=3:=by
     intro b8 x hx;by_contra hgt
     have ai:(X.filter (4<= ·)).card=(Xr.filter (4<= ·)).card+1:=by rw [hXr,filter_cons_of_pos _ b8,card_cons]
     have ar:x ∈ Xr.filter (4<= ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩;have az:1<=(Xr.filter (4<= ·)).card:=card_pos.mpr (_an ar);exact an ⟨a3,by clear * - ai az;omega⟩
   obtain ⟨Ya,hYa⟩:=exists_cons_of_mem ba
   have b0:3 ∈ Ya:=by
     have hc:=congrArg (Multiset.count 3) hYa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc a3;omega)
   obtain ⟨Y33,hY33⟩:=exists_cons_of_mem b0
   have g:Y=Y33+{3,3}:=by rw [hYa,hY33,show ({3,3}:Multiset ℕ)=3::ₘ3::ₘ0 from rfl];simp only [← singleton_add];abel
   have u:Y33≠0:=by intro h0;rw [h0,zero_add] at g;have:=congrArg Multiset.sum g;simp at this;clear * - this a ao;omega
   have j:∀ y ∈ Y33,1<= y:=fun y hy=>by
     have:=n y (by rw [g];exact mem_add.mpr (Or.inl hy));omega
   interval_cases mx
   . by_cases ag:X.count 3=1
     . exact _J (a0 n (fun x hx=>⟨z x hx,a1 x hx⟩)
         a i (by clear * - a6;omega) ag)
     . have as:2<= X.count 3:=by have:=count_pos.mpr r;clear * - this ag;omega
       by_cases bb:Y.count 3<= X.count 3
       . exact _bM l (fun x hx=>⟨z x hx,a1 x hx⟩)
           (fun y hy=>⟨n y hy,a2 y hy⟩) i a hd a6 bb a3 o ih
       . exact _J (_bM l (fun y hy=>⟨n y hy,a2 y hy⟩)
           (fun x hx=>⟨z x hx,a1 x hx⟩) a i hd (by clear * - a6;omega)
           (by clear * - bb;omega) as (fun ⟨h1,h2⟩=>o ⟨h2,h1⟩) ih)
   . by_cases bc:3 ∈ X
     . have b1:3 ∈ Xr:=(mem_cons.mp (hXr ▸ bc)).resolve_left (by decide)
       obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem b1
       have p:_b 6 4 1 0 (2::ₘ{4}) {3,3} :=
         _a6 (d:=6) (f:=4) (k:=1) (s:=0) (b:=2::ₘ{4}) (c:={3,3})
           (by decide) (by decide) (by simp) (by simp)
           (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
           (fun y hy=>by simp at hy;omega) (by simp) (by simp) (by decide) (by simp)
           (by rintro ⟨_,h1,_⟩;have:(2:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
       have aj:X=(1+2:ℕ)::ₘ(Xr2+{4}):=by rw [hXr,hXr2,_j,cons_swap]
       exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=1) (w₂:=2)
         aj g
         i a hd a6 (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
         (Nat.zero_le s) (by decide) u
         (fun x hx=>m x (by rw [hXr2];exact mem_cons_of_mem hx))
         j (by clear * - l;omega) ih p
     . have ab:∀ x ∈ Xr,x=2:=fun x hx=>by
         have:=t x hx;have:=a4 (by decide) x hx
         have:x≠3:=fun e=>bc (by rw [hXr];exact mem_cons_of_mem (e ▸ hx))
         omega
       have a7:=_l ab
       have au:d=4+2*Xr.card:=by
         have:=congrArg Multiset.sum (hXr.trans (congrArg (4 ::ₘ ·) a7))
         simp only [sum_cons,sum_replicate,smul_eq_mul] at this;clear * - this i;omega
       have a5:3<= Y.count 3:=by clear * - au aq hYc23 hYs23 a hd a6 l;omega
       have av:3<= Xr.card:=by clear * - au hYs23 a a5;omega
       have aw:3 ∈ Y33:=by
         have hc:=congrArg (Multiset.count 3) g;simp only [count_add] at hc
         have bf:({3,3}:Multiset ℕ).count 3=2:=by decide
         rw [bf] at hc;exact count_pos.mp (by clear * - hc a5;omega)
       obtain ⟨Y333,hY333⟩:=exists_cons_of_mem aw
       have ac:Y=(1+2:ℕ)::ₘ(Y333+{3,3}):=by rw [g,hY333,show ({3,3}:Multiset ℕ)=3::ₘ3::ₘ0 from rfl];simp only [← singleton_add];abel
       have ad:X=Multiset.replicate (Xr.card - 2) 2+{4,2,2}:=by
         conv_lhs=>rw [hXr,a7,show Xr.card=(Xr.card - 2)+2 by clear * - av;omega,replicate_add]
         have bg:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;have b2:({4,2,2}:Multiset ℕ)=4::ₘ({2,2}:Multiset ℕ):=rfl;rw [bg,b2,← singleton_add,← singleton_add]
         ac_rfl
       have ak:Multiset.replicate (Xr.card - 2) 2≠0:=by
         intro h0
         have h2:2 ∈ Multiset.replicate (Xr.card - 2) 2 :=
           mem_replicate.mpr ⟨by clear * - av;omega,rfl⟩
         rw [h0] at h2;exact notMem_zero 2 h2
       have p:_b 8 6 1 0 (2::ₘ{3,3}) {4,2,2} :=
         _a6 (d:=8) (f:=6) (k:=1) (s:=0) (b:=2::ₘ{3,3}) (c:={4,2,2})
           (by decide) (by decide) (by simp) (by simp)
           (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
           (fun y hy=>by simp at hy;rcases hy with rfl|rfl <;> omega)
           (by simp) (by simp) (by decide) (by simp)
           (by rintro ⟨_,h1,_⟩;have:(2:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
       exact _J (_K (h:=h) (d₂:=8) (h₂:=1) (f₂:=6) (k₂:=1) (s₂:=0) (w₁:=1) (w₂:=2)
         ac ad a i hd (by clear * - a6;omega) (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
         (Nat.zero_le s) (by decide) ak
         (fun y hy=>j y (by rw [hY333];exact mem_cons_of_mem hy))
         (fun x hx=>by rw [(mem_replicate.mp hx).2];omega)
         (by clear * - l;omega) ih p)
   . have al:Xr≠0:=card_pos.mp (by clear * - b9 aq;omega)
     obtain ⟨x₂,hx₂⟩:=exists_mem_of_ne_zero al;obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem hx₂;have a8:2<= x₂:=t x₂ hx₂
     have aj:X=(x₂ - 1+1)::ₘ(Xr2+{5}):=by rw [show x₂ - 1+1=x₂ by clear * - a8;omega,hXr,hXr2,_j,cons_swap]
     have p:_b 6 4 1 0 (1::ₘ{5}) {3,3} :=
       _a6 (d:=6) (f:=4) (k:=1) (s:=0) (b:=1::ₘ{5}) (c:={3,3})
         (by decide) (by decide) (by simp) (by simp)
         (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
         (fun y hy=>by simp at hy;omega) (by simp) (by simp) (by decide) (by simp)
         (by rintro ⟨_,h1,_⟩;have:(1:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
     exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=x₂ - 1) (w₂:=1)
       aj g i a hd a6 (by simp) (by simp) (by decide) (by simp)
       (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
       (Nat.zero_le s) (by clear * - a8;omega) u
       (fun x hx=>m x (by rw [hXr2];exact mem_cons_of_mem hx))
       j (by clear * - l;omega) ih p
   . by_cases bd:2 ∈ X
     . have b3:2 ∈ Xr:=(mem_cons.mp (hXr ▸ bd)).resolve_left (by decide)
       obtain ⟨Xr2,hXr2⟩:=exists_cons_of_mem b3
       have p:_b 6 4 1 0 (4::ₘ{2}) {3,3} :=
         _a6 (d:=6) (f:=4) (k:=1) (s:=0) (b:=4::ₘ{2}) (c:={3,3})
           (by decide) (by decide) (by simp) (by simp)
           (fun x hx=>by simp at hx;rcases hx with rfl|rfl <;> omega)
           (fun y hy=>by simp at hy;omega) (by simp) (by simp) (by decide) (by simp)
           (by rintro ⟨_,h1,_⟩;have:(2:ℕ) ∈ ({3,3}:Multiset ℕ):=h1 ▸ (by simp);simp at this)
       exact _K (d₂:=6) (h₂:=1) (f₂:=4) (k₂:=1) (s₂:=0) (w₁:=2) (w₂:=4)
         (by rw [hXr,hXr2,_j]) g
         i a hd a6 (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
         (Nat.zero_le s) (by decide) u
         (fun x hx=>m x (by rw [hXr2];exact mem_cons_of_mem hx))
         j (by clear * - l;omega) ih p
     . have bh:2 ∈ Y:=by
         by_contra h2nY
         apply ay;refine ⟨fun y hy => ?_,fun x hx => ?_,r⟩
         . rcases ap y hy with rfl|rfl
           . exact absurd hy h2nY
           . rfl
         . rw [hXr] at hx;rcases mem_cons.mp hx with rfl|hx'
           . exact Or.inr rfl
           . have:=t x hx';have:=a4 (by decide) x hx'
             have:x≠2:=fun e=>bd (by rw [hXr];exact mem_cons_of_mem (e ▸ hx'))
             exact Or.inl (by omega)
       have b4:2 ∈ Ya:=(mem_cons.mp (hYa ▸ bh)).resolve_left (by decide);obtain ⟨Y32,hY32⟩:=exists_cons_of_mem b4
       have w:Y=Y32+{3,2}:=by rw [hYa,hY32,show ({3,2}:Multiset ℕ)=3::ₘ2::ₘ0 from rfl];simp only [← singleton_add];abel
       have ae:Y32≠0:=by intro h0;rw [h0,zero_add] at w;have:=congrArg Multiset.sum w;simp at this;clear * - this a ao;omega
       exact _K (d₂:=5) (h₂:=1) (f₂:=3) (k₂:=1) (s₂:=0) (w₁:=1) (w₂:=5)
         (by rw [add_zero];exact hXr) w i a hd a6 (by simp) (by simp) (by decide) (by simp)
         (by decide) (by clear * - l;omega) (by clear * - l;omega) (by clear * - l;omega)
         (Nat.zero_le s) (by decide) ae m
         (fun y hy=>by have:=n y (by rw [w];exact mem_add.mpr (Or.inl hy));omega)
         (by clear * - l;omega) ih
         (_a1 (d:=5) (f:=3) (k:=1) (s:=0) (c:={3,2}) (h:=1)
           (by decide) (by decide) (by decide) (by simp)
           (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp) (by decide) (by simp))
private lemma _c6 {d h f s mx my:ℕ} {X Y:Multiset ℕ} (i:3<= h) (av:2<= X.card) (aw:2<= Y.card) (l:∀ x ∈ X,2<= x) (p:∀ y ∈ Y,2<= y) (a:X.sum=d) (n:Y.sum=d) (hd:d=f+2*h+s) (z:f+h=X.card+Y.card+2*h - 1) (j:mx ∈ X) (a3:∀ x ∈ X,x<= mx) (g:my ∈ Y) (q:∀ y ∈ Y,y<= my) (hmy3:3<= my) (hmy6:my<=6) (aa:my<= mx) (a2:¬ ∃ m,(∀ x ∈ X,x=m)/\(∀ y ∈ Y,y=m)) (ih:_be d):_b d f h s X Y:=by
 have a0:12<= d:=by clear * - hd z av aw i;omega
 have ac:6<= f:=by clear * - z av aw i;omega
 have ad:∀ {A E:Multiset ℕ} {w:ℕ},
     2<= E.card->(∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     5 ∈ E-> w ∈ A->6<= w-> _b d f h s A E:=by
   intro A E w br r t b6 b7 u c3 bj bs;obtain ⟨Ar,hAr⟩:=exists_cons_of_mem bj;obtain ⟨Er,hEr⟩:=exists_cons_of_mem c3
   have ae:A.card=Ar.card+1:=by have:=congrArg Multiset.card hAr;simp only [card_cons] at this;exact this
   have a6:E.card=Er.card+1:=by have:=congrArg Multiset.card hEr;simp only [card_cons] at this;exact this
   have af:w+Ar.sum=d:=by have:=congrArg Multiset.sum hAr;simp only [sum_cons] at this;clear * - this b6;omega
   have a4:5+Er.sum=d:=by have:=congrArg Multiset.sum hEr;simp only [sum_cons] at this;clear * - this b7;omega
   have o:_b (d - 5) (f - 1) (h - 2) s ((w - 5)::ₘAr) Er :=
     ih (d - 5) (h - 1) (f - 1) (h - 2) s ((w - 5)::ₘAr) Er
       (by clear * - a0;omega) (by clear * - i;omega)
       (by clear * - i;omega) (by clear * - ac;omega)
       cons_ne_zero (card_pos.mp (by clear * - br a6;omega))
       (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e bs;omega)
         (fun hx'=>by have:=r x (by rw [hAr];exact mem_cons_of_mem hx');omega))
       (fun y hy=>by have:=t y (by rw [hEr];exact mem_cons_of_mem hy);omega)
       (by simp only [sum_cons];clear * - bs af;omega)
       (by clear * - a4;omega) (by clear * - hd i ac;omega)
       (by simp only [card_cons];clear * - u ae a6 i;omega)
       (by clear * - i;omega)
   have hl:=_d3 o;rw [show w - 5+5=w by clear * - bs;omega,← hAr,← hEr] at hl;exact _P (by clear * - a0;omega) (by clear * - ac;omega) (by clear * - i;omega) rfl hl
 have ag:∀ {A E:Multiset ℕ} {w:ℕ},
     2<= E.card->(∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     4 ∈ E-> w ∈ A->5<= w-> _b d f h s A E:=by
   intro A E w br r t b6 b7 u c4 bj bz;obtain ⟨Ar,hAr⟩:=exists_cons_of_mem bj;obtain ⟨Er,hEr⟩:=exists_cons_of_mem c4
   have a6:E.card=Er.card+1:=by have:=congrArg Multiset.card hEr;simp only [card_cons] at this;exact this
   exact _K (d₂:=4) (h₂:=1) (f₂:=2) (k₂:=1) (s₂:=0) (w₁:=w - 4) (w₂:=4)
     (by rw [show w - 4+4=w by clear * - bz;omega,add_zero];exact hAr)
     (by rw [_j,← hEr])
     b6 b7 hd u (by simp) (by simp) (by decide) (by simp)
     (by decide) (by clear * - i;omega) (by clear * - i;omega) (by clear * - i;omega)
     (Nat.zero_le s) (by clear * - bz;omega) (card_pos.mp (by clear * - br a6;omega))
     (fun x hx=>by have:=r x (by rw [hAr];exact mem_cons_of_mem hx);omega)
     (fun y hy=>by have:=t y (by rw [hEr];exact mem_cons_of_mem hy);omega)
     (by clear * - i;omega) ih
     (_a1 (d:=4) (f:=2) (k:=1) (s:=0) (c:={4}) (h:=1)
       (by decide) (by decide) (by decide) (by simp)
       (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp))
 have ak:∀ {A E:Multiset ℕ} {w:ℕ},
     (∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     2<= E.count 3-> w ∈ A->7<= w-> _b d f h s A E:=by
   intro A E w r t b6 b7 u aj bj bt;obtain ⟨Ar,hAr⟩:=exists_cons_of_mem bj;obtain ⟨Ea,hEa⟩:=exists_cons_of_mem (count_pos.mp (by clear * - aj;omega:0< E.count 3))
   have b0:3 ∈ Ea:=by
     have hc:=congrArg (Multiset.count 3) hEa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc aj;omega)
   obtain ⟨Er,hEr⟩:=exists_cons_of_mem b0
   have a5:E=3::ₘ3::ₘEr:=by rw [hEa,hEr]
   have ae:A.card=Ar.card+1:=by have:=congrArg Multiset.card hAr;simp only [card_cons] at this;exact this
   have a6:E.card=Er.card+2:=by have:=congrArg Multiset.card a5;simp only [card_cons] at this;clear * - this;omega
   have af:w+Ar.sum=d:=by have:=congrArg Multiset.sum hAr;simp only [sum_cons] at this;clear * - this b6;omega
   have a4:6+Er.sum=d:=by have:=congrArg Multiset.sum a5;simp only [sum_cons] at this;clear * - this b7;omega
   have b1:Er≠0:=by intro h0;rw [h0,sum_zero] at a4;clear * - a4 a0;omega
   have o:_b (d - 6) (f - 2) (h - 2) s ((w - 6)::ₘAr) Er :=
     ih (d - 6) (h - 1) (f - 2) (h - 2) s ((w - 6)::ₘAr) Er
       (by clear * - a0;omega) (by clear * - i;omega)
       (by clear * - i;omega) (by clear * - ac;omega)
       cons_ne_zero b1
       (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e bt;omega)
         (fun hx'=>by have:=r x (by rw [hAr];exact mem_cons_of_mem hx');omega))
       (fun y hy=>by have:=t y (by rw [a5];exact mem_cons_of_mem (mem_cons_of_mem hy));omega)
       (by simp only [sum_cons];clear * - bt af;omega)
       (by clear * - a4;omega) (by clear * - hd i ac;omega)
       (by simp only [card_cons];clear * - u ae a6 i;omega)
       (by clear * - i;omega)
   have hl:=_d2 o;rw [show w - 6+6=w by clear * - bt;omega,← hAr,← a5] at hl;exact _P (by clear * - a0;omega) (by clear * - ac;omega) (by clear * - i;omega) rfl hl
 have a8:∀ {A E:Multiset ℕ},
     (∀ x ∈ A,2<= x)->(∀ y ∈ E,2<= y) ->
     A.sum=d-> E.sum=d-> f+h=A.card+E.card+2*h - 1 ->
     2<= E.count 3->2<=(A.filter (4<= ·)).card-> _b d f h s A E:=by
   intro A E r t b6 b7 u aj bu;obtain ⟨w₁,w₂,hw₁,hw₂,Ar,hAeq⟩:=_bR bu;obtain ⟨Ea,hEa⟩:=exists_cons_of_mem (count_pos.mp (by clear * - aj;omega:0< E.count 3))
   have b0:3 ∈ Ea:=by
     have hc:=congrArg (Multiset.count 3) hEa;simp only [count_cons_self] at hc;exact count_pos.mp (by clear * - hc aj;omega)
   obtain ⟨Er,hEr⟩:=exists_cons_of_mem b0
   have a5:E=3::ₘ3::ₘEr:=by rw [hEa,hEr]
   have ae:A.card=Ar.card+2:=by have:=congrArg Multiset.card hAeq;simp only [card_cons] at this;clear * - this;omega
   have a6:E.card=Er.card+2:=by have:=congrArg Multiset.card a5;simp only [card_cons] at this;clear * - this;omega
   have af:w₁ + w₂ + Ar.sum=d:=by have:=congrArg Multiset.sum hAeq;simp only [sum_cons] at this;clear * - this b6;omega
   have a4:6+Er.sum=d:=by have:=congrArg Multiset.sum a5;simp only [sum_cons] at this;clear * - this b7;omega
   have b1:Er≠0:=by intro h0;rw [h0,sum_zero] at a4;clear * - a4 a0;omega
   have o:_b (d - 6) (f - 2) (h - 2) s ((w₁ - 3)::ₘ(w₂ - 3)::ₘAr) Er :=
     ih (d - 6) (h - 1) (f - 2) (h - 2) s ((w₁ - 3)::ₘ(w₂ - 3)::ₘAr) Er
       (by clear * - a0;omega) (by clear * - i;omega)
       (by clear * - i;omega) (by clear * - ac;omega)
       cons_ne_zero b1
       (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hw₁;omega)
         (fun hx1=>(mem_cons.mp hx1).elim (fun e=>by clear * - e hw₂;omega)
           (fun hx2=>by have:=r x (by rw [hAeq];exact mem_cons_of_mem (mem_cons_of_mem hx2));omega)))
       (fun y hy=>by have:=t y (by rw [a5];exact mem_cons_of_mem (mem_cons_of_mem hy));omega)
       (by simp only [sum_cons];clear * - hw₁ hw₂ af;omega)
       (by clear * - a4;omega) (by clear * - hd i ac;omega)
       (by simp only [card_cons];clear * - u ae a6 i;omega)
       (by clear * - i;omega)
   have hl:=_ce o
   rw [show w₁ - 3+3=w₁ by clear * - hw₁;omega,show w₂ - 3+3=w₂ by clear * - hw₂;omega,
     ← hAeq,← a5] at hl
   exact _P (by clear * - a0;omega) (by clear * - ac;omega) (by clear * - i;omega) rfl hl
 by_cases aq:5 ∈ Y/\6<= mx
 . exact ad aw l p a n z aq.1 j aq.2
 by_cases b4:5 ∈ X/\6<= my
 . exact _J (ad av p l n a (by clear * - z;omega) b4.1 g b4.2)
 by_cases ai:4 ∈ Y/\5<= mx
 . exact ag aw l p a n z ai.1 j ai.2
 by_cases ar:4 ∈ X/\5<= my
 . exact _J (ag av p l n a (by clear * - z;omega) ar.1 g ar.2)
 by_cases as:2<= Y.count 3/\7<= mx
 . exact ak l p a n z as.1 j as.2
 by_cases au:2<= Y.count 3/\2<=(X.filter (4<= ·)).card
 . exact a8 l p a n z au.1 au.2
 by_cases b5:2<= X.count 3/\2<=(Y.filter (4<= ·)).card
 . exact _J (a8 p l n a (by clear * - z;omega) b5.1 b5.2)
 by_cases bw:3 ∈ X/\3 ∈ Y/\4<= mx/\4<= my
 . obtain ⟨h3X,h3Y,hmx4,hmy4⟩:=bw;obtain ⟨Xa,hXa⟩:=exists_cons_of_mem h3X
   have b8:mx ∈ Xa:=(mem_cons.mp (hXa ▸ j)).resolve_left (by clear * - hmx4;omega);obtain ⟨Xr,hXr⟩:=exists_cons_of_mem b8
   have a1:X=3::ₘmx::ₘXr:=by rw [hXa,hXr]
   obtain ⟨Ya,hYa⟩:=exists_cons_of_mem h3Y;have b9:my ∈ Ya:=(mem_cons.mp (hYa ▸ g)).resolve_left (by clear * - hmy4;omega);obtain ⟨Yr,hYr⟩:=exists_cons_of_mem b9
   have al:Y=3::ₘmy::ₘYr:=by rw [hYa,hYr]
   have am:X.card=Xr.card+2:=by have:=congrArg Multiset.card a1;simp only [card_cons] at this;clear * - this;omega
   have bk:Y.card=Yr.card+2:=by have:=congrArg Multiset.card al;simp only [card_cons] at this;clear * - this;omega
   have an:3+mx+Xr.sum=d:=by have:=congrArg Multiset.sum a1;simp only [sum_cons] at this;clear * - this a;omega
   have bl:3+my+Yr.sum=d:=by have:=congrArg Multiset.sum al;simp only [sum_cons] at this;clear * - this n;omega
   have o:_b (d - 6) (f - 2) (h - 2) s ((mx - 3)::ₘXr) ((my - 3)::ₘYr) :=
     ih (d - 6) (h - 1) (f - 2) (h - 2) s ((mx - 3)::ₘXr) ((my - 3)::ₘYr)
       (by clear * - a0;omega) (by clear * - i;omega)
       (by clear * - i;omega) (by clear * - ac;omega)
       cons_ne_zero cons_ne_zero
       (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hmx4;omega)
         (fun hx'=>by have:=l x (by rw [a1];exact mem_cons_of_mem (mem_cons_of_mem hx'));omega))
       (fun y hy=>(mem_cons.mp hy).elim (fun e=>by clear * - e hmy4;omega)
         (fun hy'=>by have:=p y (by rw [al];exact mem_cons_of_mem (mem_cons_of_mem hy'));omega))
       (by simp only [sum_cons];clear * - hmx4 an;omega)
       (by simp only [sum_cons];clear * - hmy4 bl;omega)
       (by clear * - hd i ac;omega)
       (by simp only [card_cons];clear * - z am bk i;omega)
       (by clear * - i;omega)
   have hl:=_c3 o
   rw [show mx - 3+3=mx by clear * - hmx4;omega,show my - 3+3=my by clear * - hmy4;omega,
     cons_swap mx 3 Xr,cons_swap my 3 Yr,← a1,← al] at hl
   exact _P (by clear * - a0;omega) (by clear * - ac;omega) (by clear * - i;omega) rfl hl
 by_cases bx:(∀ y ∈ Y,y=3)/\(∀ x ∈ X,x=3\/x=6)/\6 ∈ X
 . obtain ⟨hYall3,hX36,h6X⟩:=bx
   obtain ⟨hXeq36,hXc36,hXs36⟩:=_aM (by decide:(3:ℕ)≠6) hX36;have ah:=_l hYall3
   have ao:d=3*Y.card:=by have:=congrArg Multiset.sum ah;simp only [sum_replicate,smul_eq_mul] at this;clear * - this n;omega
   have ax:1<= X.count 6:=count_pos.mpr h6X
   by_cases h3X:3 ∈ X
   . have ay:1<= X.count 3:=count_pos.mpr h3X
     have ap:3<= X.card:=by clear * - hXc36 hXs36 a ao hd z i ax ay;omega
     have a7:4<= Y.card:=by clear * - hXc36 hXs36 a ao ax ay ap;omega
     obtain ⟨Xa,hXa⟩:=exists_cons_of_mem h6X;have bm:3 ∈ Xa:=(mem_cons.mp (hXa ▸ h3X)).resolve_left (by decide);obtain ⟨Xr,hXr⟩:=exists_cons_of_mem bm
     have a1:X=6::ₘ3::ₘXr:=by rw [hXa,hXr]
     have am:X.card=Xr.card+2:=by have:=congrArg Multiset.card a1;simp only [card_cons] at this;clear * - this;omega
     have an:9+Xr.sum=d:=by have:=congrArg Multiset.sum a1;simp only [sum_cons] at this;clear * - this a;omega
     have ba:Xr≠0:=card_pos.mp (by clear * - ap am;omega)
     have bn:Multiset.replicate (Y.card - 3) 3≠0 :=
       card_pos.mp (by simp only [card_replicate];clear * - a7;omega)
     have bo:∃ w ∈ Xr,3<= w:=by
       obtain ⟨w,hw⟩:=exists_mem_of_ne_zero ba
       have c0:w ∈ X:=by rw [a1];exact mem_cons_of_mem (mem_cons_of_mem hw)
       rcases hX36 w c0 with rfl|rfl <;> exact ⟨_,hw,by omega⟩
     have bp:∃ v ∈ Multiset.replicate (Y.card - 3) 3,3<= v :=
       ⟨3,mem_replicate.mpr ⟨by clear * - a7;omega,rfl⟩,by decide⟩
     have o:_a (d - 9) (f - 5) (h - 2) s Xr (Multiset.replicate (Y.card - 3) 3) :=
       _aD (d:=d - 9) (h:=h - 1) (f:=f - 5) (k:=h - 2) (s:=s)
         (b:=Xr) (c:=Multiset.replicate (Y.card - 3) 3)
         (by clear * - i;omega) (by clear * - i;omega) (Or.inl (by clear * - i;omega))
         ba bn
         (fun x hx=>by have:=l x (by rw [a1];exact mem_cons_of_mem (mem_cons_of_mem hx));omega)
         (fun y hy=>by rw [(mem_replicate.mp hy).2];omega)
         (by clear * - an;omega)
         (by simp only [sum_replicate,smul_eq_mul];clear * - ao a7;omega)
         (by clear * - hd z ap a7 i;omega)
         (by simp only [card_replicate];clear * - z am a7 i;omega)
         bo bp (fun d' h' f' k' s' b' c' hd'=>ih d' h' f' k' s' b' c' (by clear * - hd';omega))
     have bv:=_cB o
     have bb:Xr+{6,3}=X:=by rw [a1,show ({6,3}:Multiset ℕ)=6::ₘ3::ₘ0 from rfl];simp only [← singleton_add];abel
     have bc:Multiset.replicate (Y.card - 3) 3+{3,3,3}=Y:=by
       have bq:({3,3,3}:Multiset ℕ)=Multiset.replicate 3 3:=rfl;rw [bq,← replicate_add,show Y.card - 3+3=Y.card by clear * - a7;omega,← ah]
     rw [bb,bc] at bv
     exact _Z (_L (by clear * - an;omega)
       (by clear * - z ap a7 i;omega) (by clear * - i;omega) (by omega) bv)
   . have ab:X.count 3=0:=count_eq_zero.mpr h3X
     have bd:X=Multiset.replicate (X.count 6) 6:=by rw [hXeq36,ab];simp
     have hYa:Y.card=2*X.count 6:=by clear * - ao a hXs36 ab;omega
     have a9:h<= X.count 6:=by clear * - hXc36 hXs36 a ab hYa hd z i;omega
     have be:s=3*(X.count 6 - h)+1:=by clear * - hXc36 hXs36 a ab hYa hd z i a9;omega
     have b2:X.count 6=2+(h - 2)+(X.count 6 - h):=by clear * - i a9;omega
     rw [bd,ah,hYa,b2]
     exact _Z (_L (by clear * - hXs36 a ab a9 i;omega)
       (by clear * - hXc36 hYa ab z a9 i;omega) (by clear * - i;omega)
       (by clear * - be;omega) (_d4 (h - 2) (X.count 6 - h)))
 interval_cases my
 . exact _cW i av aw l p a n hd z
     j a3 (by clear * - aa;omega) g q as au bx
     (fun h=>a2 ⟨3,h⟩) ih
 . have hmx4:mx=4:=by by_contra hne;exact ai ⟨g,by clear * - aa hne;omega⟩
   have c1:4 ∈ X:=hmx4 ▸ j;have az:∀ x ∈ X,x<=4:=fun x hx=>hmx4 ▸ a3 x hx
   have bf:¬ (3 ∈ X/\3 ∈ Y):=fun ⟨h3X,h3Y⟩=>bw ⟨h3X,h3Y,by clear * - hmx4;omega,by decide⟩
   have bg:(X.filter (4<= ·)).card=X.count 4:=by
     have:X.filter (4<= ·)=X.filter (4 = ·) :=
       Multiset.filter_congr (fun x hx=>by have:=az x hx;omega)
     rw [this,Multiset.count_eq_card_filter_eq]
   have bh:(Y.filter (4<= ·)).card=Y.count 4:=by
     have:Y.filter (4<= ·)=Y.filter (4 = ·) :=
       Multiset.filter_congr (fun y hy=>by have:=q y hy;omega)
     rw [this,Multiset.count_eq_card_filter_eq]
   exact _cX i av aw l p a n hd z
     c1 az g q bf (bg ▸ au) (bh ▸ b5) ih
 . have b3:mx=5:=by by_contra hne;exact aq ⟨g,by clear * - aa hne;omega⟩
   have c2:5 ∈ X:=b3 ▸ j;have bi:∀ x ∈ X,x<=5:=fun x hx=>b3 ▸ a3 x hx
   exact _cY i av aw l p a n hd z
     c2 bi g q
     (fun h4=>ar ⟨h4,by decide⟩) (fun h4=>ai ⟨h4,by clear * - b3;omega⟩)
     (fun h=>a2 ⟨5,h⟩) ih
 . exact _cZ i av aw l p a n hd z
     j a3 aa g q
     (fun h4=>ar ⟨h4,by decide⟩) (fun h5=>b4 ⟨h5,by decide⟩)
     (fun h4=>ai ⟨h4,by clear * - aa;omega⟩) (fun h5=>aq ⟨h5,by clear * - aa;omega⟩)
     (fun h7=>by by_contra hgt;exact as ⟨by omega,h7⟩) ih
private lemma _cI {d h f k s:ℕ} {b c:Multiset ℕ} (hh:1<= h) (hk:k<= h) (hf:1<= f) (ah:b≠0) (ai:c≠0) (j:∀ v ∈ b,1<= v) (l:∀ v ∈ c,1<= v) (g:b.sum=d) (i:c.sum=d) (hd:d=f+2*k+s) (t:f+k=b.card+c.card+2*h - 1) (ad:¬ (h=1/\k=1/\b={3,3}/\c={3,3})):_b d f k s b c:=by
 induction d using Nat.strong_induction_on generalizing h f k s b c with
 | h d ih =>
   have av:1<= b.card:=card_pos.mpr ah;have aw:1<= c.card:=card_pos.mpr ai
   by_cases bl:k=0
   . subst bl
     have bg:_aT d f b c :=
       _bF h hh (by omega) (by omega) ah ai j l g i (by omega)
     exact _P rfl rfl rfl (by omega) (_b7 hf (by omega) bg)
   by_cases bm:h=1
   . subst bm
     exact _a6 (by omega) hf ah ai j l g i hd (by omega)
       (fun ⟨h1,h2,h3⟩=>ad ⟨rfl,h1,h2,h3⟩)
   have a3:2<= h:=by omega
   have aj:1<= k:=by omega
   by_cases bn:b.card=1
   . obtain ⟨x,rfl⟩:=card_eq_one.mp bn
     have bh:x=d:=by simpa using g
     subst bh;exact _a1 hh (by omega) hf ai l i hd (by omega)
   by_cases bo:c.card=1
   . obtain ⟨y,rfl⟩:=card_eq_one.mp bo
     have bi:y=d:=by simpa using i
     subst bi;exact _J (_a1 hh (by omega) hf ah j g hd (by omega))
   have a4:2<= b.card:=by omega
   have a5:2<= c.card:=by omega
   have aa:_be d:=fun d' _ _ _ _ _ _ hd'=>ih d' hd'
   have a6:∀ {A E:Multiset ℕ},
       2<= A.card->2<= E.card ->
       (∀ v ∈ A,1<= v)->(∀ v ∈ E,1<= v) ->
       A.sum=d-> E.sum=d-> f+k=A.card+E.card+2*h - 1 ->
       1 ∈ E-> _b d f k s A E:=by
     intro A E b9 ar as au bf bp r bq;obtain ⟨Er,hEr⟩:=exists_cons_of_mem bq
     have ak:E.card=Er.card+1:=by have:=congrArg Multiset.card hEr;simp only [card_cons] at this;exact this
     have ae:1+Er.sum=d:=by have:=congrArg Multiset.sum hEr;simp only [sum_cons] at this;clear * - this bp;omega
     have al:∃ w ∈ A,2<= w:=by
       by_contra hall;push Not at hall
       have bj:A.sum<= A.card:=by
         have:=_bp (L:=A.toList) (a:=1)
           (fun x hx=>by have:=hall x (Multiset.mem_toList.mp hx);omega)
         simp only [Multiset.sum_toList,Multiset.length_toList,mul_one] at this;exact this
       clear * - bj bf hd r ar a3 aj;omega
     obtain ⟨w,hwA,hw2⟩:=al;obtain ⟨Ar,hAr⟩:=exists_cons_of_mem hwA
     have ax:A.card=Ar.card+1:=by have:=congrArg Multiset.card hAr;simp only [card_cons] at this;exact this
     have ay:w+Ar.sum=d:=by have:=congrArg Multiset.sum hAr;simp only [sum_cons] at this;clear * - this bf;omega
     have u:_b (d - 1) (f - 1) k s ((w - 1)::ₘAr) Er :=
       aa (d - 1) h (f - 1) k s ((w - 1)::ₘAr) Er
         (by clear * - ae;omega) (by clear * - a3;omega) hk
         (by clear * - r b9 ar a3 hk;omega)
         cons_ne_zero (card_pos.mp (by clear * - ar ak;omega))
         (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hw2;omega)
           (fun hx'=>as x (by rw [hAr];exact mem_cons_of_mem hx')))
         (fun y hy=>au y (by rw [hEr];exact mem_cons_of_mem hy))
         (by simp only [sum_cons];clear * - hw2 ay;omega)
         (by clear * - ae;omega) (by clear * - hd r b9 ar a3 hk;omega)
         (by simp only [card_cons];clear * - r ax ak a3 hk;omega)
         (by clear * - a3;omega)
     have hl:=_c0 u;rw [show w - 1+1=w by clear * - hw2;omega,← hAr,← hEr] at hl;exact _P (by clear * - ae;omega) (by clear * - r b9 ar a3 hk;omega) rfl rfl hl
   by_cases bc:1 ∈ c
   . exact a6 a4 a5 j l g i t bc
   by_cases bd:1 ∈ b
   . exact _J (a6 a5 a4 l j i g (by clear * - t;omega) bd)
   have a1:∀ v ∈ b,2<= v:=fun v hv=>by
     have:=j v hv;have:v≠1:=fun e=>bd (e ▸ hv);omega
   have a2:∀ v ∈ c,2<= v:=fun v hv=>by
     have:=l v hv;have:v≠1:=fun e=>bc (e ▸ hv);omega
   by_cases n:∀ v ∈ c,v=2
   . have ab:=_l n
     have am:d=2*c.card:=by have:=congrArg Multiset.sum ab;simp only [sum_replicate,smul_eq_mul] at this;clear * - this i;omega
     exact _bg (q:=c.card) (q_hi:=c.card - 1) (Y_tail:=0)
       a3 aj hk a1 (by intro y hy;exact absurd hy (notMem_zero y))
       (by rw [zero_add];exact ab) g i hd t
       (by clear * - a5;omega) (by clear * - am a5;omega)
       (by clear * - am hd t a3 aj;omega)
       (Or.inr (by clear * - a5;omega)) (fun _=>Or.inr (by clear * - a5;omega)) aa
   by_cases o:∀ v ∈ b,v=2
   . have ac:=_l o
     have an:d=2*b.card:=by have:=congrArg Multiset.sum ac;simp only [sum_replicate,smul_eq_mul] at this;clear * - this g;omega
     exact _J (_bg (q:=b.card) (q_hi:=b.card - 1) (Y_tail:=0)
       a3 aj hk a2 (by intro y hy;exact absurd hy (notMem_zero y))
       (by rw [zero_add];exact ac) i g hd (by clear * - t;omega)
       (by clear * - a4;omega) (by clear * - an a4;omega)
       (by clear * - an hd t a3 aj;omega)
       (Or.inr (by clear * - a4;omega)) (fun _=>Or.inr (by clear * - a4;omega)) aa)
   have ba:∃ w ∈ b,3<= w:=by
     push Not at o;obtain ⟨w,hwb,hw2⟩:=o;exact ⟨w,hwb,by have:=a1 w hwb;omega⟩
   have bb:∃ v ∈ c,3<= v:=by
     push Not at n;obtain ⟨v,hvc,hv2⟩:=n;exact ⟨v,hvc,by have:=a2 v hvc;omega⟩
   by_cases z:k< h\/h=2
   . exact _Z (_aD a3 hk z ah ai j l
       g i hd t ba bb aa)
   have a8:3<= h:=by clear * - a3 z;omega
   have az:k=h:=by clear * - hk z;omega
   rw [az] at hd t ⊢;obtain ⟨mb,hmb_mem,hmb_ge⟩:=_ad ah;obtain ⟨mc,hmc_mem,hmc_ge⟩:=_ad ai
   have ao:3<= mb:=by obtain ⟨w,hw,hw3⟩:=ba;have:=hmb_ge w hw;omega
   have b0:3<= mc:=by obtain ⟨v,hv,hv3⟩:=bb;have:=hmc_ge v hv;omega
   by_cases p:7<= mb/\7<= mc
   . obtain ⟨hmb7,hmc7⟩:=p
     by_cases be:d=12/\h=3/\b={9,3}/\c={9,3}
     . obtain ⟨hd12,hh3',rfl,rfl⟩:=be
       have hf6:f=6:=by simp at t;omega
       have hs0:s=0:=by omega
       have bk:_b 6 4 1 0 (6::ₘ0) (6::ₘ0) :=
         _a1 (d:=6) (f:=4) (k:=1) (s:=0) (c:={6}) (h:=2)
           (by decide) (by decide) (by decide) (by simp)
           (by intro v hv;simp at hv;omega) (by simp) (by decide) (by simp)
       have hl:=_c3 bk;exact _P (by omega) (by omega) (by omega) (by omega) hl
     . obtain ⟨br,hbr⟩:=exists_cons_of_mem hmb_mem;obtain ⟨cr,hcr⟩:=exists_cons_of_mem hmc_mem
       have b1:b.card=br.card+1:=by have:=congrArg Multiset.card hbr;simp only [card_cons] at this;exact this
       have b2:c.card=cr.card+1:=by have:=congrArg Multiset.card hcr;simp only [card_cons] at this;exact this
       have af:mb+br.sum=d:=by have:=congrArg Multiset.sum hbr;simp only [sum_cons] at this;clear * - this g;omega
       have b3:mc+cr.sum=d:=by have:=congrArg Multiset.sum hcr;simp only [sum_cons] at this;clear * - this i;omega
       have u:_b (d - 6) (f - 2) (h - 2) s ((mb - 6)::ₘbr) ((mc - 6)::ₘcr) :=
         aa (d - 6) (h - 2) (f - 2) (h - 2) s ((mb - 6)::ₘbr) ((mc - 6)::ₘcr)
           (by clear * - hmb7 af;omega) (by clear * - a8;omega) le_rfl
           (by clear * - t a4 a5 a8;omega) cons_ne_zero cons_ne_zero
           (fun x hx=>(mem_cons.mp hx).elim (fun e=>by clear * - e hmb7;omega)
             (fun hx'=>j x (by rw [hbr];exact mem_cons_of_mem hx')))
           (fun y hy=>(mem_cons.mp hy).elim (fun e=>by clear * - e hmc7;omega)
             (fun hy'=>l y (by rw [hcr];exact mem_cons_of_mem hy')))
           (by simp only [sum_cons];clear * - hmb7 af;omega)
           (by simp only [sum_cons];clear * - hmc7 b3;omega)
           (by clear * - hd t a4 a5 a8;omega)
           (by simp only [card_cons];clear * - t b1 b2 a8;omega)
           (by
             rintro ⟨hh',_,hb33,hc33⟩
             have b4:mb - 6 ∈ ({3,3}:Multiset ℕ):=hb33 ▸ mem_cons_self _ _;have b5:mc - 6 ∈ ({3,3}:Multiset ℕ):=hc33 ▸ mem_cons_self _ _;simp at b4 b5;have b6:br={3}:=_br (by rw [show mb - 6=3 by omega] at hb33;exact hb33);have b7:cr={3}:=_br (by rw [show mc - 6=3 by omega] at hc33;exact hc33)
             have ap:b={9,3}:=by rw [hbr,show mb=9 by omega,b6];rfl
             have b8:c={9,3}:=by rw [hcr,show mc=9 by omega,b7];rfl
             have aq:d=12:=by rw [← g,ap];simp
             exact be ⟨aq,by clear * - a8 hh';omega,ap,b8⟩)
       have hl:=_cA u
       rw [show mb - 6+6=mb by clear * - hmb7;omega,
         show mc - 6+6=mc by clear * - hmc7;omega,← hbr,← hcr] at hl
       exact _P (by clear * - hmb7 af;omega)
         (by clear * - t a4 a5 a8;omega) (by clear * - a8;omega) rfl hl
   by_cases a0:∃ m,(∀ x ∈ b,x=m)/\(∀ y ∈ c,y=m)
   . obtain ⟨m,hbm,hcm⟩:=a0;have a7:mb=m:=hbm mb hmb_mem;have ag:mc=m:=hcm mc hmc_mem
     exact _d5 a8 (by clear * - ao a7;omega)
       (by clear * - p a7 ag;omega) a4 hbm hcm g i hd t aa
   by_cases a9:mc<= mb
   . exact _c6 a8 a4 a5 a1 a2 g i hd t
       hmb_mem hmb_ge hmc_mem hmc_ge b0 (by clear * - p a9;omega) a9 a0 aa
   . exact _J (_c6 a8 a5 a4 a2 a1 i g hd
       (by clear * - t;omega) hmc_mem hmc_ge hmb_mem hmb_ge ao
       (by clear * - p a9;omega) (by clear * - a9;omega)
       (fun ⟨m,h1,h2⟩=>a0 ⟨m,h2,h1⟩) aa)
private lemma _cm {d h:ℕ} {a b c:Multiset ℕ} (hh:2<= h) (ha:Branch d a) (hb:Branch d b) (hc:Branch d c) (hrh:a.card+b.card+c.card+2*h=d+2) (a0:(a.filter (3<= ·)).card=1) (a5:a.count 2<= h):∃ x y z:Perm (Fin d),fullCycleType x=a/\fullCycleType y=b/\fullCycleType z=c/\x*y*z=1/\Transitive x y z:=by
 have n:∀ x ∈ a,1<= x:=fun x hx=>ha.1 x hx;have o:∀ x ∈ b,1<= x:=fun x hx=>hb.1 x hx;have p:∀ x ∈ c,1<= x:=fun x hx=>hc.1 x hx;have q:a.sum=d:=ha.2.1;have g:b.sum=d:=hb.2.1;have i:c.sum=d:=hc.2.1;obtain ⟨f,hf_eq⟩:=card_eq_one.mp a0
 have r:f ∈ a.filter (3<= ·):=by rw [hf_eq];simp
 obtain ⟨hfa,hf3⟩:=Multiset.mem_filter.mp r;have e:f::ₘa.erase f=a:=cons_erase hfa
 have j:((a.erase f).filter (3<= ·)).card=0:=by
   have h1:a.filter (3<= ·)=f::ₘ(a.erase f).filter (3<= ·):=by
     conv_lhs=>rw [← e]
     exact filter_cons_of_pos _ hf3
   have h2:=congrArg Multiset.card h1;rw [card_cons] at h2;omega
 set k:=a.count 2;set s:=a.count 1
 have l:a.erase f=Multiset.replicate k 2+Multiset.replicate s 1:=by
   have h0:(a.erase f).filter (3<= ·)=0:=card_eq_zero.mp j
   ext x
   by_cases a3:x=1
   . subst a3
     rw [Multiset.count_erase_of_ne (by omega:(1:ℕ)≠ f)];simp [s,count_add,count_replicate]
   . by_cases a4:x=2
     . subst a4
       rw [Multiset.count_erase_of_ne (by omega:(2:ℕ)≠ f)];simp [k,count_add,count_replicate]
     . simp only [count_add,count_replicate,Ne.symm a3,Ne.symm a4,
         ↓reduceIte,add_zero]
       apply count_eq_zero.mpr;intro hx;have hpos:=n x (mem_of_mem_erase hx)
       have a2:x ∈ (a.erase f).filter (3<= ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩;rw [h0] at a2;exact notMem_zero x a2
 have m:a=_D f k s:=by
   unfold _D
   rw [← e,l]
 have t:d=f+2*k+s:=by
   have u:=q;rw [m,_D,sum_cons,sum_add,sum_replicate, sum_replicate] at u;simp only [smul_eq_mul,mul_one] at u;omega
 have w:a.card=1+k+s:=by rw [m,_D,card_cons,card_add,card_replicate, card_replicate];omega
 have a6:b≠0:=by intro h0;rw [h0,sum_zero] at g;omega
 have a7:c≠0:=by intro h0;rw [h0,sum_zero] at i;omega
 have v:=_cI (by omega) a5 (by omega) a6 a7 o p g i
   t (by omega) (by omega)
 rcases v with ⟨x,y,z,_,a1,a8,a9,aa,ab,_⟩;exact ⟨x,y,z,a9.trans m.symm,aa,ab,a1,a8⟩
def H1 : Prop :=
∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
 Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
 3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
 ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
 ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
 (a.filter (3≤ ·)).card=1 →
 2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ 2≤ h→ h < a.count 2→ (2 ∈ b∨2 ∈ c) →
 ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c} ∧ ∃ f ∈ a,3≤ f ∧
   ∃ p q u k r,2≤ p∧2≤ q∧u≤ B.count 1∧1≤ k ∧ ∃ M D E F:Multiset ℕ,
   let cf:=M - (E+F);let dc:=D - (E+F);let rs:=E.sum - E.card+(F.sum - F.card);
   E+F≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
   M.card+u=k∧M.sum=p+q+u∧2 * k+r=M.sum ∧
   rs+dc.card≤ r∧r - rs≤ cf.sum - 2 * cf.card ∧
   (cf.filter Odd).card+2 * (dc.filter Even).card≤ r - rs+E.card+F.card ∧
   cf.card+E.sum+E.card≤ p∧cf.card+F.sum+F.card≤ q ∧
   ((D=0∧k=a.count 2∧r≤ a.count 1 ∧ ∃ W ∈ B,q ∈ B.erase W∧p < W ∧
     ∃ V ∈ C,∃ v < V,2≤ v∧3≤ W - p+(V - v)∧v ∈ cf∧v ∈ M∧M - {v}≤ C.erase V) ∨
    (p ∈ B∧q ∈ B.erase p ∧ ∃ m:Bool,let p1:=if m then f - 2 else f - 1;
     (m→ 4≤ f)∧k=(if m then a.count 2 else a.count 2 - 1) ∧
     (if m then 1 else 2)≤ r∧p1+1≤ d - M.sum ∧
     r+(d - M.sum - p1)=(if m then a.count 1+2 else a.count 1+3) ∧
     ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,(if m then 1 else 2)≤ L1∧2≤ L2 ∧
     2≤ V2 - L2∧D=(if m then {L2} else {L1,L2})∧{L1,L2}≤ M∧M - {L1,L2}≤ (C.erase V1).erase V2 ∧
     (∃ w ∈ (B.erase p).erase q,2≤ w∧5≤ w+(V2 - L2)) ∧
     (2≤ h∨u < B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2}))))) →
 ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   x * y * z=1∧Transitive x y z
def H2 : Prop :=
∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
 Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
 3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
 ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
 ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
 (a.filter (3≤ ·)).card=1 →
 2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ 2≤ h→ h < a.count 2→ 2 ∉ b→ 2 ∉ c →
 ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c} ∧ ∃ f ∈ a,3≤ f ∧
   ∃ p q u k r,2≤ p∧2≤ q∧u≤ B.count 1∧1≤ k ∧ ∃ M D E F:Multiset ℕ,
   let cf:=M - (E+F);let dc:=D - (E+F);let rs:=E.sum - E.card+(F.sum - F.card);
   E+F≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
   M.card+u=k∧M.sum=p+q+u∧2 * k+r=M.sum ∧
   rs+dc.card≤ r∧r - rs≤ cf.sum - 2 * cf.card ∧
   (cf.filter Odd).card+2 * (dc.filter Even).card≤ r - rs+E.card+F.card ∧
   cf.card+E.sum+E.card≤ p∧cf.card+F.sum+F.card≤ q ∧
   ((D=0∧k=a.count 2∧r≤ a.count 1 ∧ ∃ W ∈ B,q ∈ B.erase W∧p < W ∧
     ∃ V ∈ C,∃ v < V,2≤ v∧3≤ W - p+(V - v)∧v ∈ cf∧v ∈ M∧M - {v}≤ C.erase V) ∨
    (p ∈ B∧q ∈ B.erase p ∧ ∃ m:Bool,let p1:=if m then f - 2 else f - 1;
     (m→ 4≤ f)∧k=(if m then a.count 2 else a.count 2 - 1) ∧
     (if m then 1 else 2)≤ r∧p1+1≤ d - M.sum ∧
     r+(d - M.sum - p1)=(if m then a.count 1+2 else a.count 1+3) ∧
     ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,(if m then 1 else 2)≤ L1∧2≤ L2 ∧
     2≤ V2 - L2∧D=(if m then {L2} else {L1,L2})∧{L1,L2}≤ M∧M - {L1,L2}≤ (C.erase V1).erase V2 ∧
     (∃ w ∈ (B.erase p).erase q,2≤ w∧5≤ w+(V2 - L2)) ∧
     (2≤ h∨u < B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2}))))) →
 ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   x * y * z=1∧Transitive x y z
theorem main :
   H1→ H2 →
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H3:=by
 intro hh1 hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh2g hndt
 by_cases hkh:a.count 2≤ h
 · exact _cm hh2g ha hb hc hrh har3 hkh
 · push Not at hkh
   by_cases h2:2 ∈ b∨2 ∈ c
   · exact hh1 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh2g hkh h2 hndt
   · push Not at h2;exact hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh2g hkh h2.1 h2.2 hndt
end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1
